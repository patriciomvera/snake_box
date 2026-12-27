import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x19a31446885)) (.fork (leaf 0x2e05009912c25044018) (leaf 0x154878))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1318b2)) (leaf 0x10e1d9))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xd85a9248)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xf21dc3a839) (leaf 0x13e84c)) (leaf 0x1f23dc6c879)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0xbf57723a)) (leaf 0x15a29442825)) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0x11a62d26e)) (leaf 0x1e23a4648a9))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xee5d5254)) (leaf 0x1b63346588b)) (.fork (.fork (leaf 0x15623c45883) (leaf 0x153ea028e)) (leaf 0x4e01c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0xb4561234)) (leaf 0x1be2844f88f)) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x10e615266)) (leaf 0x1fe37c6d85f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xe1dbc24e)) (leaf 0x1fe3045f8bb)) (.fork (.fork (leaf 0xfe1ec2f83f) (leaf 0x14167b284)) (leaf 0x1fa3d4768dd)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0xccd92242)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x13b8c6)) (leaf 0x1e23bc768b1))) (.fork (.fork (.fork (leaf 0xca13422805) (leaf 0xf8dea25a)) (leaf 0x1b634c49853)) (.fork (.fork (leaf 0x13a2644a885) (leaf 0x168eca29a)) (leaf 0x12223c0880f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 24 1 (by decide))⟩,(bitC h 43 1 0 (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(inc h 11 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 60 [59, 58, 28] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 124 [123, 108, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(inc h 4 3 (by decide))⟩,(up h 82 [86, 66, 18] (by decide))⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(inc h 30 3 (by decide))⟩,(up h 116 [120, 100, 84] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 17 6 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(inc h 46 6 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(inc h 1 2 (by decide))⟩,(up h 79 [80, 71, 111] (by decide))⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 26 7 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 14 2 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨⟨(up h 63 [61, 47, 31] (by decide)),(inc h 41 4 (by decide))⟩,(up h 126 [122, 118, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(inc h 8 2 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 120 [119, 118, 88] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 2] (by decide)),(inc h 20 6 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩,⟨⟨(up h 74 [76, 78, 66] (by decide)),(inc h 52 6 (by decide))⟩,(cycle h [7, 8, 71, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x2023f4788ed)) (.fork (leaf 0x1422744d88d) (leaf 0x15787e))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x109e0c416)) (leaf 0x1ba36c6689d))) (.fork (.fork (.fork (leaf 0x1660ec19823) (leaf 0xdd5b3364)) (leaf 0x17e2ec5989b)) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0x137e6827e)) (leaf 0x1fa3ec6d8bb)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0xc5d84306)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xde19c31847) (leaf 0x120e3a272)) (leaf 0x1fa3c4768ad))) (.fork (.fork (.fork (leaf 0x820e418821) (leaf 0xf3de03be)) (leaf 0x1a233c668c9)) (.fork (.fork (leaf 0x19e23c4580f) (leaf 0x15deb4294)) (leaf 0x3905a0ac15021012))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0xba56d2d8)) (leaf 0x1c629c528a3)) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x11462126a)) (leaf 0x1ee3a4738e3))) (.fork (.fork (.fork (leaf 0xf21041c835) (leaf 0xe7dc838e)) (leaf 0x19a32462845)) (.fork (.fork (leaf 0x2904a08c11021441004) (leaf 0x14585a)) (leaf 0x4007f8fa1ec3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0xd2d9e33a)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0x1ea1f43a835) (leaf 0x12ce524a2)) (leaf 0x1fe3e47b8b7))) (.fork (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x12f82e)) (leaf 0x1ee35c69897)) (.fork (.fork (leaf 0x1ae2dc4c897) (leaf 0x1736df2a0)) (leaf 0x19231c24847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(cycle h [118, 120, 126, 128] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(prev h 25 5 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 89] (by decide)),(prev h 12 7 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(inc h 38 6 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(prev h 6 2 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 32 2 (by decide))⟩,(up h 118 [120, 126, 86] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 24, 16] (by decide)),(prev h 19 3 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩,⟨⟨(up h 71 [69, 103, 7] (by decide)),(inc h 49 5 (by decide))⟩,(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(prev h 2 7 (by decide))⟩,(up h 81 [82, 83, 113] (by decide))⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(inc h 28 5 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 60] (by decide)),(prev h 15 7 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(pinD h 44 0 (by decide))⟩,(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(prev h 9 7 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 58 [62, 26, 122] (by decide)),(prev h 35 5 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩,⟨⟨(up h 75 [76, 91, 107] (by decide)),(inc h 55 6 (by decide))⟩,(cycle h [35, 36, 99, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x2023c4608b1)) (.fork (leaf 0x13a26c4581b) (leaf 0x1847012aa))) (.fork (.fork (leaf 0xb215429815) (leaf 0x132834)) (leaf 0x1be36c6989b))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xdb5af35c)) (leaf 0x1ee2dc53897)) (.fork (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x1346614c0)) (leaf 0x4007c8f61e83a05c078)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xc257d23c)) (leaf 0x1ce2a453827)) (.fork (.fork (leaf 0xd219431825) (leaf 0x11de34466)) (leaf 0x1d638c658ab))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xf0dda3b2)) (leaf 0x3b06e0d019a3284604c)) (.fork (.fork (leaf 0x15a27446885) (leaf 0x1576a754c)) (leaf 0x64048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x11b886)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x111e1c268)) (leaf 0x1ce39471863))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xe55c3250)) (leaf 0x1fe2fc5d83f)) (.fork (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x145e84286)) (leaf 0x4007e8fa1e83b05e07c)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xd0599244)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x129e4c496)) (leaf 0x1f23d4728d5))) (.fork (.fork (.fork (leaf 0xd212423845) (leaf 0xfb5ef25c)) (leaf 0x1ea35469895)) (.fork (.fork (leaf 0x16a2744a885) (leaf 0x14f8ee)) (leaf 0x13a26c0e81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(cycle h [88, 96, 120, 128] (by decide))⟩,⟨(up h 77 [78, 69, 13] (by decide)),(inc h 60 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(prev h 12 3 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(prev h 37 6 (by decide))⟩,(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(inc h 5 2 (by decide))⟩,(up h 83 [84, 115, 19] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(prev h 31 3 (by decide))⟩,(up h 117 [113, 101, 85] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 18 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 70 [66, 78, 86] (by decide)),(prev h 47 6 (by decide))⟩,(filled h 35 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 27 7 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(inc h 15 2 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 42 6 (by decide))⟩,(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(inc h 9 2 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(prev h 34 6 (by decide))⟩,(up h 122 [124, 114, 106] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 52] (by decide)),(inc h 21 4 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩,⟨⟨(up h 74 [78, 66, 90] (by decide)),(pinD h 54 1 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0xb155b2b4)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x2b7))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x10c611266)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0xdfdb824c)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0x1fa1f43a86d) (leaf 0x13be70280)) (leaf 0x1fa3ec7a8ed)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0xc958b240)) (leaf 0x15a2944682d)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x124641274)) (leaf 0x1e23bc738cf))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x12d8aa)) (leaf 0x1e2384688c9)) (.fork (.fork (leaf 0x1a62cc4d893) (leaf 0x14c868)) (leaf 0x11221404805))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0xbc5712e0)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xc217c2e851) (leaf 0x116e2626c)) (leaf 0x1f23a4738a9))) (.fork (.fork (.fork (leaf 0xf60ec1982b) (leaf 0xeb5cf252)) (leaf 0x1ce35c678c7)) (.fork (.fork (leaf 0x1922a444885) (leaf 0x14f69728c)) (leaf 0x2023fc7c8e1)))) (.fork (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0xd55a3344)) (leaf 0x1ea2d452895)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x12fe5827a)) (leaf 0x1fe3dc5b877))) (.fork (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x130830)) (leaf 0x1b235464899)) (.fork (.fork (leaf 0x1b22644b889) (leaf 0x179eec2a4)) (leaf 0x1f23643c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(prev h 0 3 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 26 3 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(inc h 13 5 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 62 [58, 54, 126] (by decide)),(inc h 39 7 (by decide))⟩,(up h 126 [125, 122, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(inc h 7 2 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 33 2 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩,⟨⟨(up h 73 [77, 89, 105] (by decide)),(pinD h 51 0 (by decide))⟩,(cycle h [2, 4, 66, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(prev h 3 4 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 48 [47, 46, 40] (by decide)),(inc h 29 3 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 61] (by decide)),(inc h 16 7 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨⟨(up h 68 [66, 84, 100] (by decide)),(inc h 45 4 (by decide))⟩,(up h 128 [127, 124, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(prev h 10 5 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(inc h 36 4 (by decide))⟩,(up h 123 [127, 91, 59] (by decide))⟩⟩,⟨⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 108 [106, 100, 76] (by decide))⟩,⟨⟨(up h 76 [75, 68, 108] (by decide)),(inc h 57 5 (by decide))⟩,(cycle h [44, 60, 108, 124] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1422744c895)) (.fork (leaf 0x1762744d893) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xc214424811) (leaf 0x105e04262)) (leaf 0x1f63746d8d3))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x12581a)) (leaf 0x1ee2dc598a7)) (.fork (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x13365f4bc)) (leaf 0x4007c8f41d03605c078)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0xc157b2f4)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0x11c63126e)) (leaf 0x1f63bc758e3))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0xefdd8256)) (leaf 0x19a32c4584b)) (.fork (.fork (leaf 0x19a2744688b) (leaf 0x1488e0)) (leaf 0x5d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0xb5d642c6)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x10fe18268)) (leaf 0x1c237c6c861))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xe3dc024e)) (leaf 0x17e2ec5b8af)) (.fork (.fork (leaf 0xfe1bc2f83f) (leaf 0x143856)) (leaf 0x4007e8f41d83705e07c)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0xced96242)) (leaf 0x1822c454831)) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x128e4a492)) (leaf 0x1fa3e47a8e5))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0x12e8ac)) (leaf 0x1ba354698c5)) (.fork (.fork (leaf 0x16a2644a885) (leaf 0x16bed029c)) (leaf 0x3a06c0a813))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 8] (by decide)),(inc h 24 4 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩,⟨⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(prev h 37 4 (by decide))⟩,(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(prev h 4 7 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(inc h 30 7 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(inc h 18 2 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 47 1 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(prev h 1 5 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(inc h 27 3 (by decide))⟩,(up h 112 [111, 108, 48] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 14 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨⟨(up h 63 [55, 47, 31] (by decide)),(pinD h 42 0 (by decide))⟩,(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(inc h 8 6 (by decide))⟩,(up h 88 [84, 96, 24] (by decide))⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(prev h 34 4 (by decide))⟩,(up h 122 [124, 126, 114] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩,⟨⟨(up h 74 [76, 66, 90] (by decide)),(inc h 53 5 (by decide))⟩,(cycle h [9, 10, 13, 14] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0x119802)) (.fork (leaf 0x1ba2744d895) (leaf 0x158880))) (.fork (.fork (leaf 0xf21842c857) (leaf 0x10ae0e41a)) (leaf 0x1fa3846e8cd))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0xdedb624c)) (leaf 0x1f62ec5989b)) (.fork (.fork (leaf 0x1fa1f43d875) (leaf 0x139e6c280)) (leaf 0x1fe3ec5d87b)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0xc7d8830e)) (leaf 0x1d62b45582b)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x122e3e272)) (leaf 0x1e23bc758cf))) (.fork (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0xf4de23c2)) (leaf 0x1e2344668c9)) (.fork (.fork (leaf 0x1a62cc4a893) (leaf 0x14b8e6)) (leaf 0x1201c02803))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0xbb56f238)) (leaf 0x1c62cc538a3)) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0x11562326a)) (leaf 0x1ee39c718a7))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0xe95cb252)) (leaf 0x1aa33462885)) (.fork (.fork (leaf 0x15222443885) (leaf 0x14ce9228a)) (leaf 0x2023fc7e8f9)))) (.fork (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0xd45a1246)) (leaf 0x16a2cc52835)) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0x12de544a6)) (leaf 0x1f23dc5b877))) (.fork (.fork (.fork (leaf 0x19616c2684b) (leaf 0xfedf625e)) (leaf 0x1b235c64899)) (.fork (.fork (leaf 0x13225c4a889) (leaf 0x176ee62a2)) (leaf 0xc21742884d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(pinD h 0 0 (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 63 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(prev h 25 7 (by decide))⟩,(up h 110 [112, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(inc h 13 3 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨⟨(up h 62 [61, 58, 126] (by decide)),(inc h 39 3 (by decide))⟩,(up h 125 [127, 93, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(prev h 6 6 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 32 6 (by decide))⟩,(up h 119 [120, 117, 103] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(prev h 19 5 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩,⟨⟨(up h 73 [74, 89, 105] (by decide)),(pinD h 50 1 (by decide))⟩,(cycle h [1, 2, 3, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(inc h 3 2 (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(inc h 28 7 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(inc h 16 3 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩,⟨⟨(up h 68 [67, 66, 84] (by decide)),(inc h 44 6 (by decide))⟩,(up h 128 [127, 126, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(inc h 10 3 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(prev h 35 7 (by decide))⟩,(up h 123 [124, 91, 59] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 22 4 (by decide))⟩,(up h 108 [107, 100, 76] (by decide))⟩,⟨⟨(up h 76 [75, 74, 68] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [38, 40, 46, 48] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a0940a805) (leaf 0x1a2334648c5)) (.fork (leaf 0x17626c4981b) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x108e0a412)) (leaf 0x3e86f0dc1b63284d05a))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xdc5b1360)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x1f61fc3e87b) (leaf 0x13f8ce)) (leaf 0x1fe3f47d8bb)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0xc3d802fe)) (leaf 0x1d22c4548a7)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x11f63746c)) (leaf 0x1fa3b4758cd))) (.fork (.fork (.fork (leaf 0x820fc1c831) (leaf 0xf25dd3b8)) (leaf 0x1be33c6588f)) (.fork (.fork (leaf 0x19a2b44e88d) (leaf 0x15aeae55a)) (leaf 0x7c078))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0xb85692d0)) (leaf 0x1822844c821)) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0x11361f26a)) (leaf 0x1da394718a5))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xe6dc6250)) (leaf 0x400608be1782e050040)) (.fork (.fork (leaf 0x113183) (leaf 0x148689288)) (leaf 0x1fe3ec6f8bf)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xd1d9c336)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x12be50278)) (leaf 0x1fa3d46a8b5))) (.fork (.fork (.fork (leaf 0xd214424809) (leaf 0xfc5f125c)) (leaf 0x1ee3646b8d3)) (.fork (.fork (leaf 0x16e2644b893) (leaf 0x1706d929e)) (leaf 0xf21d41c835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [10, 18, 34] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 25 3 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(prev h 12 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 61 [62, 63, 125] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 125 [126, 127, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(prev h 5 5 (by decide))⟩,(up h 84 [83, 88, 116] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(prev h 31 6 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 28, 24] (by decide)),(prev h 18 7 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩,⟨⟨(up h 70 [78, 86, 102] (by decide)),(prev h 48 6 (by decide))⟩,(filled h 59 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(prev h 2 3 (by decide))⟩,(up h 80 [76, 96, 16] (by decide))⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(inc h 28 3 (by decide))⟩,(up h 114 [113, 118, 82] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 15 5 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨⟨(bitC h 0 1 3 (by decide)),(inc h 43 4 (by decide))⟩,(up h 127 [125, 111, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(prev h 9 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(inc h 35 3 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 21 6 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩,⟨⟨(up h 75 [76, 73, 91] (by decide)),(inc h 54 7 (by decide))⟩,(cycle h [26, 28, 58, 60] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0xb355f2bc)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x2bf))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x10d613266)) (leaf 0x1fa3744e85d))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0xe0dba24c)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0xfe1ec3b85f) (leaf 0x13ee764ea)) (leaf 0x2023f47a8ed)))) (.fork (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0xcb58f240)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x125e44274)) (leaf 0x1fe3c4778af))) (.fork (.fork (.fork (leaf 0xaa12422805) (leaf 0xf7de825a)) (leaf 0x1b635469853)) (.fork (.fork (leaf 0x13225449885) (leaf 0x165ec4298)) (leaf 0x6a0940a805))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0d80b) (leaf 0x11d80a)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xc21742c821) (leaf 0x118e2a26c)) (leaf 0x1f23a4728a9))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xecdd2254)) (leaf 0x1b633c668cb)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x14785e)) (leaf 0x2023e4788e1)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xd65a5348)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0x130e5a27a)) (leaf 0x1f23dc7a8d9))) (.fork (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x102dfe260)) (leaf 0x1f236464899)) (.fork (.fork (leaf 0x3605c0a013225844018) (leaf 0x1538f6)) (leaf 0xf21d434865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(prev h 0 7 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 26 5 (by decide))⟩,(up h 110 [126, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(inc h 13 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 63 [61, 59, 47] (by decide)),(prev h 40 6 (by decide))⟩,(up h 126 [128, 122, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(inc h 7 6 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(inc h 33 5 (by decide))⟩,(up h 119 [120, 127, 87] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 2] (by decide)),(inc h 20 4 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩,⟨⟨(up h 74 [73, 76, 66] (by decide)),(inc h 51 7 (by decide))⟩,(cycle h [2, 10, 18, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [5, 29, 77] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 48 [46, 44, 16] (by decide)),(inc h 29 7 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 17 3 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 128 [124, 120, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(prev h 10 7 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(inc h 36 6 (by decide))⟩,(up h 124 [123, 122, 108] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 23 5 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩,⟨⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [50, 52, 58, 60] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x1b23244c889)) (.fork (leaf 0x1b627c4e89b) (leaf 0x180efa2a8))) (.fork (.fork (leaf 0xc214426849) (leaf 0x105603262)) (leaf 0x1be3746d8d3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xd95ab248)) (leaf 0x1ee2fc5b8b3)) (.fork (.fork (leaf 0xf21dc2c839) (leaf 0x132e5e27c)) (leaf 0x1f23d46c879)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0xc057923a)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0x11b62f26e)) (leaf 0x1f23a4648a9))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x12b826)) (leaf 0x1d63346588b)) (.fork (.fork (leaf 0x1962ac4788b) (leaf 0x1546a128e)) (leaf 0x5a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0xb4d622c2)) (leaf 0x17e27c4d88f)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x1348b8)) (leaf 0x3bc3f8700df1ac3384f05e))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xe2dbe24e)) (leaf 0x1fe3045f8b7)) (.fork (.fork (leaf 0xfe1dc2f83f) (leaf 0x14267d284)) (leaf 0x1fa3d46e87d)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0xcdd94242)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x128649490)) (leaf 0x1e23b4688b1))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0xf95eb3d4)) (leaf 0x1b2354698c5)) (.fork (.fork (leaf 0x1aa2744c895) (leaf 0x14e86c)) (leaf 0x15e23c1780f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(cycle h [68, 76, 100, 108] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 59 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 24 3 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(inc h 11 6 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩,⟨⟨(up h 60 [59, 44, 28] (by decide)),(inc h 37 3 (by decide))⟩,(up h 124 [122, 108, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(inc h 4 5 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(inc h 30 5 (by decide))⟩,(up h 116 [124, 100, 84] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩,⟨⟨(up h 69 [71, 85, 101] (by decide)),(inc h 46 7 (by decide))⟩,(filled h 25 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(prev h 1 3 (by decide))⟩,(up h 79 [77, 71, 95] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 14 4 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨⟨(up h 63 [59, 47, 31] (by decide)),(inc h 41 6 (by decide))⟩,(up h 126 [122, 110, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(inc h 8 4 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(prev h 34 3 (by decide))⟩,(up h 120 [118, 104, 88] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 20 7 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩,⟨⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 53 0 (by decide))⟩,(cycle h [7, 23, 71, 87] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0x2023f47c8f5)) (.fork (leaf 0x1422744d81d) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x10a60d418)) (leaf 0x1c23746a8cd))) (.fork (.fork (.fork (leaf 0x105133) (leaf 0x12689c)) (leaf 0x17e2ec5583b)) (.fork (.fork (leaf 0x102a03) (leaf 0x140850)) (leaf 0x1fe3ec758bb)))) (.fork (.fork (.fork (.fork (leaf 0xc210410811) (leaf 0xc6d8630a)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x121e3c272)) (leaf 0x1fa3b4728cd))) (.fork (.fork (.fork (leaf 0x300400410780e018020) (leaf 0xf45e13c0)) (leaf 0x1e2384688cf)) (.fork (.fork (leaf 0x1a625c4a893) (leaf 0x15eeb6294)) (leaf 0x3906a0cc19021022))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x11c888)) (leaf 0x1c62cc528a3)) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x114e2226a)) (leaf 0x1de39c718a7))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1298a2)) (leaf 0x1ca32462885)) (.fork (.fork (leaf 0x14e23c43883) (leaf 0x14be9028a)) (leaf 0x4007f8fa1ec3b86f07e)))) (.fork (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x123896)) (leaf 0x16a2cc52895)) (.fork (.fork (leaf 0x10a175) (leaf 0x12d6534a4)) (leaf 0x1f23dc738b7))) (.fork (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0xfddf425e)) (leaf 0x1f23846c8d7)) (.fork (.fork (leaf 0x1ae2644b817) (leaf 0x151872)) (leaf 0xf21a42c849))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(cycle h [122, 124, 126, 128] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 25 6 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 2 (by decide)),(pinD h 13 1 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨⟨(conC h 0 (by decide)),(pinD h 39 0 (by decide))⟩,(up h 125 [127, 117, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [8, 32, 48] (by decide)),(prev h 6 4 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(inc h 32 4 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩,⟨⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(prev h 19 4 (by decide))⟩,(up h 104 [103, 112, 120] (by decide))⟩,⟨⟨(up h 73 [74, 75, 105] (by decide)),(inc h 49 7 (by decide))⟩,(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(pinD h 3 1 (by decide))⟩,(up h 81 [82, 89, 113] (by decide))⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(inc h 28 6 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩,⟨⟨(up h 67 [65, 71, 83] (by decide)),(inc h 44 4 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨⟨(bitC h 57 0 4 (by decide)),(prev h 35 6 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(inc h 22 2 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩,⟨⟨(up h 75 [76, 107, 11] (by decide)),(pinD h 56 0 (by decide))⟩,(cycle h [36, 44, 52, 60] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x1fe3dc5f8b7)) (.fork (leaf 0x1762744d81b) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xba15429815) (leaf 0x108609264)) (leaf 0x1b634c6589b))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xdbdb035e)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xfe1f43d85b) (leaf 0x134e624c2)) (leaf 0x1fe3f47d8eb)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xc357f2fc)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x11ee36270)) (leaf 0x1fa3c4768eb))) (.fork (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0xf15db3b4)) (leaf 0x3b06e0d019a3286204c)) (.fork (.fork (leaf 0x13a2344280d) (leaf 0x157ea854e)) (leaf 0x73))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0xb7d68236)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x1358ba)) (leaf 0x1d639c71863))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xe5dc4386)) (leaf 0x1822fc58841)) (.fork (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x144858)) (leaf 0x1fe3ec7b8ef)))) (.fork (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0xd159b244)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xf21d432855) (leaf 0x13c848)) (leaf 0x1fa3d4728d5))) (.fork (.fork (.fork (leaf 0xd212423809) (leaf 0xfbdf025c)) (leaf 0x1be3646b8d3)) (.fork (.fork (leaf 0x1aa2d44e895) (leaf 0x16fed829e)) (leaf 0x1c628c31823))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(inc h 25 2 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(prev h 12 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 61 [62, 63, 45] (by decide)),(prev h 37 7 (by decide))⟩,(up h 125 [126, 127, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(prev h 5 4 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 31 5 (by decide))⟩,(up h 118 [117, 120, 126] (by decide))⟩⟩,⟨⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(prev h 18 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨⟨(up h 70 [66, 78, 6] (by decide)),(prev h 47 7 (by decide))⟩,(forced h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 2 2 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 15 3 (by decide))⟩,(up h 96 [95, 88, 32] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 127 [125, 123, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(inc h 9 4 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 122 [126, 114, 106] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 21 5 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩,⟨⟨(up h 74 [78, 90, 106] (by decide)),(inc h 54 6 (by decide))⟩,(cycle h [17, 49, 81, 113] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0xb255d2b8)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x2bb))) (.fork (.fork (leaf 0x1b21842c849) (leaf 0x10ce12266)) (leaf 0x1fa3746689d))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0xe05b924c)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x1fa1f43685d) (leaf 0x13de744e6)) (leaf 0x1fa3ec7a87d)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xca58d240)) (leaf 0x1622bc5588f)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x124e42482)) (leaf 0x1e23bc7386f))) (.fork (.fork (.fork (leaf 0x9a12422805) (leaf 0xf75e725a)) (leaf 0x1e238468851)) (.fork (.fork (leaf 0x2c84d09612824c41012) (leaf 0x164ec2298)) (leaf 0x5a09406805))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0xbd5732e4)) (leaf 0x15a2a452825)) (.fork (.fork (leaf 0xc217c2c821) (leaf 0x117e2826c)) (leaf 0x1e23a4728c9))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x12a8a4)) (leaf 0x1b2324638c5)) (.fork (.fork (leaf 0x1922a44c889) (leaf 0x15069928c)) (leaf 0x2023f4788e1)))) (.fork (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0xd5da4346)) (leaf 0x1ea2d44a835)) (.fork (.fork (leaf 0xfe1dc33857) (leaf 0x13065927a)) (leaf 0x3ec3f87c0f71e43986b076))) (.fork (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x101dfc260)) (leaf 0x1c236464899)) (.fork (.fork (leaf 0x1b22844c889) (leaf 0x17aeee2a4)) (leaf 0x1ce38c33863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(prev h 0 5 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(inc h 26 4 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(inc h 13 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 62 [54, 46, 126] (by decide)),(prev h 40 4 (by decide))⟩,(up h 126 [125, 122, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(inc h 7 4 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(prev h 33 3 (by decide))⟩,(up h 119 [120, 115, 55] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 2] (by decide)),(inc h 20 3 (by decide))⟩,(up h 104 [112, 120, 40] (by decide))⟩,⟨⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(inc h 51 5 (by decide))⟩,(cycle h [2, 6, 18, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(prev h 3 6 (by decide))⟩,(up h 82 [84, 86, 18] (by decide))⟩,⟨⟨(up h 48 [47, 44, 16] (by decide)),(inc h 29 5 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 100 [99, 98, 108] (by decide))⟩,⟨⟨(up h 68 [76, 84, 100] (by decide)),(inc h 45 6 (by decide))⟩,(up h 128 [126, 120, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(prev h 10 6 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨⟨(up h 59 [63, 51, 43] (by decide)),(inc h 36 5 (by decide))⟩,(low h 123 [124, 121, 127, 115, 107, 59] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 23 3 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩,⟨⟨(up h 76 [80, 68, 108] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [49, 51, 113, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x1622b4548a5)) (.fork (leaf 0x1762744d88b) (leaf 0x15587a))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x106e06262)) (leaf 0x1be36c698cb))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xdadae24a)) (leaf 0x17e2dc53897)) (.fork (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x133e604be)) (leaf 0x3e47b0f41d03605c078)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x11e88c)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x11d633270)) (leaf 0x1de3ac718ab))) (.fork (.fork (.fork (leaf 0xfe1041f81f) (leaf 0xf05d93b0)) (leaf 0x3b06e0d019a3104604c)) (.fork (.fork (leaf 0x13a24446885) (leaf 0x156ea6290)) (leaf 0x43))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0xb6d662ca)) (leaf 0x1422744c891)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x110e1a268)) (leaf 0x1c234450861))) (.fork (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x128820)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x144e82286)) (leaf 0x4007e8fa1d83705e07c)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x122814)) (leaf 0x1e22c454831)) (.fork (.fork (leaf 0xfa1e43a865) (leaf 0x12964b494)) (leaf 0x1fa3e47a8b5))) (.fork (.fork (.fork (leaf 0xce12423807) (leaf 0xfadee25c)) (leaf 0x1ba35469895)) (.fork (.fork (leaf 0x13225442815) (leaf 0x16ced229c)) (leaf 0x13a2540e815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 24 6 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 12 2 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(prev h 37 5 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(inc h 31 2 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 15, 63] (by decide)),(prev h 18 3 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 70 [72, 66, 78] (by decide)),(inc h 47 5 (by decide))⟩,(forced h 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(prev h 1 7 (by decide))⟩,(up h 80 [78, 76, 72] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 27 5 (by decide))⟩,(up h 112 [104, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 59] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 42 4 (by decide))⟩,(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 88 [84, 120, 24] (by decide))⟩,⟨⟨(up h 58 [60, 62, 50] (by decide)),(prev h 34 5 (by decide))⟩,(up h 122 [124, 126, 90] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 51, 3] (by decide)),(inc h 21 3 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩,⟨⟨(up h 74 [76, 66, 10] (by decide)),(inc h 53 7 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0xb0559232)) (.fork (leaf 0x1422744681d) (leaf 0x2b3))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1338b6)) (leaf 0x1fa3846e85d))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0xdf5b724c)) (leaf 0x1762ac4d83b)) (.fork (.fork (leaf 0x1fa1f43d86d) (leaf 0x13ae6e280)) (leaf 0x2023f47d8f5)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x120810)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0xde1b435863) (leaf 0x13a844)) (leaf 0x1e23bc7586f))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0xf5de4258)) (leaf 0x1e2384688cd)) (.fork (.fork (leaf 0x1a62cc4b893) (leaf 0x161ebc296)) (leaf 0x10a20c02803))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0xbbd702de)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x13683c)) (leaf 0x1f23c4748e7))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xea5cd252)) (leaf 0x19a31442845)) (.fork (.fork (leaf 0x15226444885) (leaf 0x14685c)) (leaf 0x2023fc7e8e1)))) (.fork (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0xd4da2246)) (leaf 0x16a2cc4a835)) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0x13d8ca)) (leaf 0x1fe3dc738b7))) (.fork (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xffdf825e)) (leaf 0x1f23846c8d5)) (.fork (.fork (leaf 0x1422644b889) (leaf 0x152874)) (leaf 0x1ae34c2b853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(inc h 0 1 (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 110 [112, 126, 46] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(inc h 13 4 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨⟨(up h 62 [61, 54, 126] (by decide)),(inc h 39 5 (by decide))⟩,(up h 126 [125, 128, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 119 [120, 117, 55] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(inc h 19 7 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩,⟨⟨(up h 73 [75, 89, 105] (by decide)),(inc h 50 6 (by decide))⟩,(cycle h [1, 2, 65, 66] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(prev h 3 3 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 116 [115, 120, 124] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(inc h 16 5 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨⟨(up h 68 [66, 76, 84] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 128 [127, 126, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(inc h 10 4 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 123 [127, 115, 91] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 22 6 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩,⟨⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [41, 43, 105, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x2023f4708dd)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x10960b414)) (leaf 0x1fa3846e8db))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xdcdb2362)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x136e6627e)) (leaf 0x1fa3ec758db)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xc4581300)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xd219c31847) (leaf 0x11fe3846e)) (leaf 0x1e23b4728cd))) (.fork (.fork (.fork (leaf 0x820fc18821) (leaf 0xf35df258)) (leaf 0x1de37c6788f)) (.fork (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x14a864)) (leaf 0x2702e03c04005006))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0xb956b2d4)) (leaf 0x10e1a1)) (.fork (.fork (leaf 0x2b83703e05d0b41502601c) (leaf 0x113e2026a)) (leaf 0x1ea394718a5))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0xe75c738c)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0x3105209411822042804) (leaf 0x14968b288)) (leaf 0x4007f8f61dc3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0x1560b41580b) (leaf 0xd259d338)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x12c6514a0)) (leaf 0x1fe3e47b8e7))) (.fork (.fork (.fork (leaf 0x320340580a012422008) (leaf 0xfcdf225c)) (leaf 0x1be35c69897)) (.fork (.fork (leaf 0x16e27c4c897) (leaf 0x150870)) (leaf 0xfe1ec1f83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(cycle h [110, 112, 126, 128] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(prev h 25 4 (by decide))⟩,(up h 110 [109, 112, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(prev h 12 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(inc h 38 4 (by decide))⟩,(up h 125 [126, 117, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(prev h 5 6 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(prev h 31 7 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 16] (by decide)),(inc h 19 2 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩,⟨⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 49 0 (by decide))⟩,(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(prev h 2 5 (by decide))⟩,(bitC h 15 1 0 (by decide))⟩,⟨⟨(low h 46 [45, 42, 38, 62, 14, 110] (by decide)),(inc h 28 4 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(prev h 15 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 43 6 (by decide))⟩,(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 5, 85] (by decide)),(prev h 9 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(prev h 35 4 (by decide))⟩,(up h 123 [124, 127, 115] (by decide))⟩⟩,⟨⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(inc h 21 7 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩,⟨⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 55 0 (by decide))⟩,(cycle h [29, 31, 61, 63] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x11a884)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0xf61742d853) (leaf 0x10de14266)) (leaf 0x1fe3846f8d7))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x12781e)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x1fe1fc3d877) (leaf 0x142854)) (leaf 0x2023f47a87d)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x121812)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x126e46274)) (leaf 0x1e23bc6786f))) (.fork (.fork (.fork (leaf 0x18a12422805) (leaf 0xf85e925a)) (leaf 0x1b635c69853)) (.fork (.fork (leaf 0x13a25449885) (leaf 0x14d8ea)) (leaf 0x11e22c0780b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xbe57523a)) (leaf 0x1ca2a452885)) (.fork (.fork (leaf 0x1c21842c821) (leaf 0x1378be)) (leaf 0x1f23c4748c9))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xed5d3254)) (leaf 0x19e3346584b)) (.fork (.fork (leaf 0x15623c4688b) (leaf 0x152e9e28e)) (leaf 0x42004)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xd75a7248)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0x105177) (leaf 0x13165b27a)) (leaf 0x2023e47b8d9))) (.fork (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x103e00260)) (leaf 0x1f23644c859)) (.fork (.fork (leaf 0x3605c0a01322584a018) (leaf 0x17def42a6)) (leaf 0x13225444885))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(pinD h 1 1 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 26 6 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 63 [61, 59, 127] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 126 [128, 122, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 33 7 (by decide))⟩,(up h 119 [120, 103, 55] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 2, 98] (by decide)),(inc h 20 5 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩,⟨⟨(up h 74 [73, 78, 66] (by decide)),(pinD h 52 1 (by decide))⟩,(cycle h [5, 7, 69, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 4 1 (by decide))⟩,(up h 82 [84, 66, 114] (by decide))⟩,⟨⟨(up h 48 [44, 16, 112] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 17 4 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩,⟨⟨(up h 69 [70, 71, 85] (by decide)),(inc h 46 4 (by decide))⟩,(filled h 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 11 2 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(bitC h 58 0 2 (by decide)),(inc h 36 7 (by decide))⟩,(up h 124 [123, 128, 108] (by decide))⟩⟩,⟨⟨⟨(up h 39 [37, 47, 7] (by decide)),(inc h 23 7 (by decide))⟩,(up h 108 [124, 76, 44] (by decide))⟩,⟨⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [66, 68, 74, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x16a2944a885)) (.fork (leaf 0x17627c4e89b) (leaf 0x1548f8))) (.fork (.fork (leaf 0xc214427849) (leaf 0x104e02262)) (leaf 0x1141d9))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0xd8daa248)) (leaf 0x17e2dc59897)) (.fork (.fork (leaf 0xf21dc34839) (leaf 0x13e8cc)) (leaf 0x1f23d4748d9)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xbfd7823a)) (leaf 0x1ca2d452885)) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0x11ae2e26e)) (leaf 0x1e23a454869))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0xeedd63aa)) (leaf 0x1b63346584b)) (.fork (.fork (leaf 0x15626c4788b) (leaf 0x153ea053e)) (leaf 0x5602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0xb45612c0)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x10e615428)) (leaf 0x1fe37c6b85f))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xe25bd24e)) (leaf 0x1822fc5d83f)) (.fork (.fork (leaf 0xfe1dc3783f) (leaf 0x141e7c284)) (leaf 0x1fa3d47687d)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0xcd593242)) (leaf 0x1e2304588ad)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x128649276)) (leaf 0x2023c4778b1))) (.fork (.fork (.fork (leaf 0x18a13422805) (leaf 0xf8dea3d2)) (leaf 0x1ba3646a8d3)) (.fork (.fork (leaf 0x16a2744c895) (leaf 0x1696cb29a)) (leaf 0x13e23c0f80f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(cycle h [66, 74, 82, 90] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 24 2 (by decide))⟩,(bitC h 43 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(inc h 11 5 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩,⟨⟨(up h 60 [59, 52, 28] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 124 [122, 116, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(inc h 4 4 (by decide))⟩,(up h 82 [90, 66, 114] (by decide))⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(inc h 30 4 (by decide))⟩,(up h 116 [120, 84, 52] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(prev h 17 7 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩,⟨⟨(up h 69 [71, 77, 85] (by decide)),(prev h 46 6 (by decide))⟩,(filled h 21 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(prev h 1 2 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(prev h 26 7 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 14 3 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨⟨(up h 63 [59, 55, 31] (by decide)),(inc h 41 5 (by decide))⟩,(up h 126 [122, 118, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(inc h 8 3 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 34 3 (by decide))⟩,(up h 120 [119, 128, 88] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 2, 98] (by decide)),(prev h 20 6 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩,⟨⟨(up h 74 [76, 78, 90] (by decide)),(inc h 52 7 (by decide))⟩,(cycle h [7, 15, 71, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x2023fc788ef)) (.fork (leaf 0x1ba2844e89b) (leaf 0x1578fe))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x10a60d264)) (leaf 0x1fa3746d89d))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0x12681c)) (leaf 0x17e2ec5589b)) (.fork (.fork (leaf 0x1f61fc3d83b) (leaf 0x13866927e)) (leaf 0x1fa3ec5d87b)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xc6585308)) (leaf 0x15a2ac5182b)) (.fork (.fork (leaf 0xee19c31847) (leaf 0x12163b272)) (leaf 0x1fa3c47686d))) (.fork (.fork (.fork (leaf 0x1821041c821) (leaf 0xf45e1258)) (leaf 0x1e2344678cd)) (.fork (.fork (leaf 0x1422444788d) (leaf 0x15e6b5294)) (leaf 0x790da1ac35061092))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a812) (leaf 0x11c808)) (leaf 0x1c62ac528a3)) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x114621440)) (leaf 0x1ee3bc738e3))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x129822)) (leaf 0x1ca354648c5)) (.fork (.fork (leaf 0x12e23c44887) (leaf 0x1458da)) (leaf 0x4007f8fa1ec3b85f07e)))) (.fork (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x123816)) (leaf 0x16e2cc51893)) (.fork (.fork (leaf 0x2e83d03e0750e41902a034) (leaf 0x12d653278)) (leaf 0x1fe3e47b877))) (.fork (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x12f8ae)) (leaf 0x3d86f0d81ae3184b056)) (.fork (.fork (leaf 0x16e2644b817) (leaf 0x173ee02a0)) (leaf 0xc216428849))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 25 6 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩,⟨⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨⟨(up h 61 [63, 29, 125] (by decide)),(inc h 38 7 (by decide))⟩,(up h 125 [126, 93, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(prev h 6 3 (by decide))⟩,(up h 85 [86, 81, 21] (by decide))⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(inc h 32 3 (by decide))⟩,(up h 118 [120, 126, 54] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 16, 96] (by decide)),(inc h 19 4 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩,⟨⟨(up h 72 [71, 70, 80] (by decide)),(inc h 49 6 (by decide))⟩,(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 26, 42, 74] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 81 [82, 85, 113] (by decide))⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(prev h 28 5 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨⟨(up h 67 [68, 71, 75] (by decide)),(pinD h 44 1 (by decide))⟩,(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 89 [91, 81, 73] (by decide))⟩,⟨⟨(low h 58 [57, 62, 50, 42, 26, 122] (by decide)),(inc h 35 6 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨⟨(up h 75 [76, 91, 11] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [36, 40, 44, 48] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x1328b4)) (leaf 0x1f636c698cb))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xdbdb024a)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0xfe1f43d86b) (leaf 0x134e6227c)) (leaf 0x4007c8f61e83a06c0b8)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xc2d7e23c)) (leaf 0x1622a4538a5)) (.fork (.fork (leaf 0xea1b432863) (leaf 0x11e635270)) (leaf 0x3e8770ec1d63285506a))) (.fork (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0xf15db256)) (leaf 0x3b0680cd1943104604c)) (.fork (.fork (leaf 0x19a27446885) (leaf 0x157ea8290)) (leaf 0x6604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0xb7567236)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x13583a)) (leaf 0x1d639471863))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xe5dc4250)) (leaf 0x1fe2fc5b83f)) (.fork (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x146685286)) (leaf 0x4007e8fa1e83b06e0bc)))) (.fork (.fork (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0xd0d9a244)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x1ea1f43c875) (leaf 0x12a64d498)) (leaf 0x1f23d45a875))) (.fork (.fork (.fork (leaf 0xd214424847) (leaf 0xfb5ef3dc)) (leaf 0x3d06e0d81aa3104a054)) (.fork (.fork (leaf 0x1aa2744a885) (leaf 0x16f6d729e)) (leaf 0x1422741081d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 12 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 61 [62, 63, 53] (by decide)),(inc h 37 7 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(inc h 5 3 (by decide))⟩,(up h 84 [83, 82, 88] (by decide))⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(inc h 31 4 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 63, 95] (by decide)),(inc h 18 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨⟨(up h 70 [66, 78, 102] (by decide)),(inc h 47 7 (by decide))⟩,(filled h 37 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(inc h 2 1 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 15 3 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 42 7 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 5] (by decide)),(inc h 9 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 58 [60, 62, 122] (by decide)),(prev h 34 7 (by decide))⟩,(up h 122 [124, 90, 58] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 40, 52] (by decide)),(prev h 21 4 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨⟨(up h 74 [78, 66, 106] (by decide)),(inc h 54 5 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0xb1d5c2b6)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x2b9))) (.fork (.fork (leaf 0xf21842c849) (leaf 0x10c611420)) (leaf 0x1fa3746a89d))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0xdfdb836e)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1fa1f43a85d) (leaf 0x13be704de)) (leaf 0x1fa3ec7a8dd)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xc9d8c240)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x124e42274)) (leaf 0x1e23bc738af))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0xf6de625a)) (leaf 0x1e234464851)) (.fork (.fork (leaf 0x1a62cc49883) (leaf 0x14c8e8)) (leaf 0x3a05406805))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0xbcd722e2)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xc217c2e821) (leaf 0x11762726c)) (leaf 0x1f23c4748e5))) (.fork (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x12a824)) (leaf 0x1ce35c63847)) (.fork (.fork (leaf 0x15226448889) (leaf 0x14fe9828c)) (leaf 0x2023f47c8f1)))) (.fork (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0xd5da4246)) (leaf 0x1ea2d452835)) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0x12fe584ae)) (leaf 0x1ee39c6b8b7))) (.fork (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1015fb260)) (leaf 0x1f23646a899)) (.fork (.fork (leaf 0x1b22844c895) (leaf 0x17a6ed2a4)) (leaf 0x1ca38c32863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(prev h 0 4 (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(prev h 26 3 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(prev h 13 5 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 62 [58, 46, 126] (by decide)),(prev h 39 7 (by decide))⟩,(up h 126 [125, 122, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(inc h 7 3 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(inc h 33 3 (by decide))⟩,(up h 119 [120, 115, 87] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 20 2 (by decide))⟩,(up h 104 [100, 120, 40] (by decide))⟩,⟨⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 51 1 (by decide))⟩,(cycle h [2, 6, 10, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(prev h 3 5 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 48 [47, 46, 16] (by decide)),(inc h 29 4 (by decide))⟩,(up h 116 [114, 120, 124] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 61] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩,⟨⟨(up h 68 [72, 76, 84] (by decide)),(inc h 45 5 (by decide))⟩,(up h 128 [126, 124, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(inc h 10 6 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(prev h 36 4 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 23 2 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩,⟨⟨(up h 76 [74, 80, 108] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [49, 50, 113, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1c236450899)) (.fork (leaf 0x13a26c4981b) (leaf 0x181efc5f6))) (.fork (.fork (leaf 0x1a218428849) (leaf 0x106605262)) (leaf 0x1ba36c6989b))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x12589a)) (leaf 0x1ee2dc59897)) (.fork (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x133e6027c)) (leaf 0x4007c8f61d03605c078)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x11e80c)) (leaf 0x16e2a453887)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x1388c0)) (leaf 0x1de3ac718cb))) (.fork (.fork (.fork (leaf 0xfe1041f82f) (leaf 0xf05d9256)) (leaf 0x1a23346588d)) (.fork (.fork (leaf 0x19a2b44688b) (leaf 0x1566a5290)) (leaf 0x60040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0xb65652c8)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x110619268)) (leaf 0x1c237450861))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xe45c124e)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0x1fe1fc2f83f) (leaf 0x1438d6)) (leaf 0x3f47d0f41d83705e07c)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xcf597242)) (leaf 0x1e22c454891)) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0x12964b276)) (leaf 0x1fa3e47a8d5))) (.fork (.fork (.fork (leaf 0x18e15c24847) (leaf 0xfa5ed25c)) (leaf 0x1ea3746a8d3)) (.fork (.fork (leaf 0x1aa2644a885) (leaf 0x16c6d129c)) (leaf 0x1a624c29813))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(cycle h [76, 80, 108, 112] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(prev h 59 7 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 104] (by decide)),(inc h 24 5 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(inc h 37 5 (by decide))⟩,(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 83 [84, 91, 67] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 117 [119, 113, 101] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 63] (by decide)),(inc h 18 3 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩,⟨⟨(up h 70 [69, 86, 102] (by decide)),(inc h 47 4 (by decide))⟩,(filled h 31 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(prev h 1 6 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 27 4 (by decide))⟩,(up h 112 [110, 80, 48] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(inc h 14 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(up h 63 [47, 31, 127] (by decide)),(pinD h 42 1 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(inc h 8 7 (by decide))⟩,(up h 88 [84, 72, 120] (by decide))⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(inc h 34 5 (by decide))⟩,(up h 122 [124, 126, 106] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 99] (by decide)),(inc h 21 2 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩,⟨⟨(up h 74 [76, 66, 106] (by decide)),(inc h 53 6 (by decide))⟩,(cycle h [9, 41, 73, 105] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x119882)) (.fork (leaf 0x1ba2844e88d) (leaf 0x18ff182b0))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x133836)) (leaf 0x1fa3846e89d))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0xdedb636a)) (leaf 0x1f62ec5589b)) (.fork (.fork (leaf 0xfa1ec3685d) (leaf 0x13a66d280)) (leaf 0x10ea1b)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0xc8589310)) (leaf 0x1762ac5182b)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x12363f272)) (leaf 0x1e23bc758af))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0xf55e3258)) (leaf 0x1a233464891)) (.fork (.fork (leaf 0x1a626c4b893) (leaf 0x1616bb296)) (leaf 0x2a04c02803))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xbbd70238)) (leaf 0x1c62cc558a3)) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0x115623444)) (leaf 0x3d8770e81ce31853066))) (.fork (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0xe9dcc252)) (leaf 0x1ca33462885)) (.fork (.fork (leaf 0x15226444887) (leaf 0x14d69328a)) (leaf 0x2023fc7e8f1)))) (.fork (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0xd45a1340)) (leaf 0x1ea2d459895)) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x13d84a)) (leaf 0x1fe3dc738d7))) (.fork (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xff5f725e)) (leaf 0x1f23646b899)) (.fork (.fork (leaf 0x1b22644b895) (leaf 0x1776e72a2)) (leaf 0x1aa34c2a853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(pinD h 0 1 (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 63 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 110 [112, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(prev h 13 3 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨⟨(up h 62 [61, 54, 46] (by decide)),(inc h 39 4 (by decide))⟩,(conC h 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(prev h 6 7 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 32 7 (by decide))⟩,(up h 119 [120, 117, 87] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(inc h 19 6 (by decide))⟩,(up h 104 [102, 100, 72] (by decide))⟩,⟨⟨(up h 73 [75, 77, 105] (by decide)),(inc h 50 5 (by decide))⟩,(cycle h [1, 2, 9, 10] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 3 3 (by decide))⟩,(up h 81 [85, 89, 113] (by decide))⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(prev h 28 7 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 61] (by decide)),(inc h 16 4 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩,⟨⟨(up h 68 [67, 76, 84] (by decide)),(inc h 44 7 (by decide))⟩,(up h 128 [127, 126, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(prev h 10 3 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 22 5 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩,⟨⟨(up h 76 [75, 74, 108] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [41, 42, 105, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x1fa3b46e8cd)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x188709610))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x10960b264)) (leaf 0x1c23746d8cd))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0xdcdb224a)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xfa1ec3585b) (leaf 0x13666527e)) (leaf 0x1fe3f47d87b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0xc458123c)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x11fe38270)) (leaf 0x1fa3c4768e5))) (.fork (.fork (.fork (leaf 0x820fc1c821) (leaf 0x12c828)) (leaf 0x1de33c6588f)) (.fork (.fork (leaf 0x15a2744680d) (leaf 0x15b6af55c)) (leaf 0x7f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0xb8d6a2d2)) (leaf 0x340380600a113c27048020)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x11361f43c)) (leaf 0x1ea394718c5))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0xe75c7250)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0x14a23444885) (leaf 0x148e8a288)) (leaf 0x3fc7d0f61dc3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xd259d244)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0x1ea1e43a835) (leaf 0x12c651278)) (leaf 0x1fa3d45a875))) (.fork (.fork (.fork (leaf 0x1921a428849) (leaf 0xfc5f13e0)) (leaf 0x1b235c69897)) (.fork (.fork (leaf 0x13225c49817) (leaf 0x1706d95b0)) (leaf 0x820fc1c837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 61 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 25 4 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(inc h 12 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 61 [62, 53, 45] (by decide)),(inc h 38 3 (by decide))⟩,(up h 125 [126, 127, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(inc h 5 6 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 31 7 (by decide))⟩,(up h 118 [120, 114, 126] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 28, 16] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩,⟨⟨(up h 70 [78, 86, 6] (by decide)),(prev h 48 7 (by decide))⟩,(filled h 62 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(prev h 2 4 (by decide))⟩,(low h 80 [79, 78, 72, 96, 112, 16] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 28 3 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 15 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(up h 66 [68, 70, 82] (by decide)),(inc h 43 5 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(inc h 9 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 58 [60, 26, 122] (by decide)),(inc h 35 4 (by decide))⟩,(up h 122 [126, 90, 58] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 52, 100] (by decide)),(prev h 21 6 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩,⟨⟨(up h 75 [76, 73, 11] (by decide)),(prev h 54 7 (by decide))⟩,(cycle h [27, 28, 31, 32] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x11a804)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x63e))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x10d613424)) (leaf 0x1fe3846f8db))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0xe0dba372)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0xfe1ec3b83f) (leaf 0x13f6774ec)) (leaf 0x2023f47a8dd)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0xcbd90240)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x126645274)) (leaf 0x1fe3c47786f))) (.fork (.fork (.fork (leaf 0xca12422805) (leaf 0xf7de83ce)) (leaf 0x1aa34c49853)) (.fork (.fork (leaf 0x16a2644a893) (leaf 0x14d86a)) (leaf 0x11e21c07807))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x11d88a)) (leaf 0x16a2a452825)) (.fork (.fork (leaf 0xc216428821) (leaf 0x13783e)) (leaf 0x1d2394648a9))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xecdd23a2)) (leaf 0x1d633c668cb)) (.fork (.fork (leaf 0x13623c4688b) (leaf 0x1478de)) (leaf 0x2023e4788c1)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x124818)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0x101177) (leaf 0x130e5a4b2)) (leaf 0x1f23dc7a879))) (.fork (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1035ff260)) (leaf 0x1b23244c859)) (.fork (.fork (leaf 0x3605c09912c25044018) (leaf 0x17d6f32a6)) (leaf 0x1fa3ec3e87b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(pinD h 1 0 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(finish h)⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(prev h 26 5 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(prev h 13 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 63 [61, 59, 31] (by decide)),(prev h 40 7 (by decide))⟩,(up h 126 [128, 122, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(inc h 7 7 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 33 6 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 50, 2] (by decide)),(prev h 20 4 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩,⟨⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 52 0 (by decide))⟩,(cycle h [3, 7, 67, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 82 [84, 90, 18] (by decide))⟩,⟨⟨(up h 48 [44, 40, 16] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 116 [114, 100, 84] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 17 3 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩,⟨⟨(up h 69 [70, 71, 77] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 128 [124, 120, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(bitC h 58 0 0 (by decide)),(prev h 36 6 (by decide))⟩,(up h 124 [123, 122, 60] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 23 6 (by decide))⟩,(up h 108 [100, 76, 44] (by decide))⟩,⟨⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(inc h 58 5 (by decide))⟩,(cycle h [61, 62, 125, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1ba3344e88d)) (.fork (leaf 0x13e2744d81b) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x105603404)) (leaf 0x1ba36c698cb))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xd9dac248)) (leaf 0x16e2cc53897)) (.fork (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x13365f27c)) (leaf 0x2023e46c879)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0xc0d7a2f2)) (leaf 0x15229c51827)) (.fork (.fork (leaf 0x380400610bc1702c050) (leaf 0x11be3026e)) (leaf 0x1f63b4758e3))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0x12b8a6)) (leaf 0x1d63346584b)) (.fork (.fork (leaf 0x13a23445885) (leaf 0x1546a1540)) (leaf 0x5b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0xb55632c4)) (leaf 0x1be2fc4f88f)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x10f617268)) (leaf 0x10d1df))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xe35bf24e)) (leaf 0x1822fc5b83f)) (.fork (.fork (leaf 0x1fe1fc3b83f) (leaf 0x142e7e284)) (leaf 0x1fa3b46e87d)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0xce595242)) (leaf 0x1e2304588a9)) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0x128e4a276)) (leaf 0x400788ee1d83a068070))) (.fork (.fork (.fork (leaf 0x18e13c24847) (leaf 0x12e82c)) (leaf 0x1ea3646a8d3)) (.fork (.fork (leaf 0x13a2644a815) (leaf 0x14e8ec)) (leaf 0x19e23c2780f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 24 3 (by decide))⟩,(up h 109 [110, 105, 101] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(inc h 11 7 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(inc h 37 4 (by decide))⟩,(up h 124 [128, 108, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(prev h 4 6 (by decide))⟩,(up h 83 [84, 81, 19] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(inc h 30 6 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩,⟨⟨(up h 70 [69, 66, 78] (by decide)),(prev h 46 7 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(prev h 1 4 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 27 2 (by decide))⟩,(bitC h 46 1 0 (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 14 5 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨⟨(up h 63 [59, 31, 127] (by decide)),(inc h 41 7 (by decide))⟩,(up h 126 [118, 110, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(inc h 8 5 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(inc h 34 4 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 99] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩,⟨⟨(up h 74 [76, 78, 10] (by decide)),(pinD h 53 1 (by decide))⟩,(cycle h [7, 39, 71, 103] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x2023fc7c8f7)) (.fork (leaf 0x13a26c4a88d) (leaf 0x18c711620))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x10ae0e264)) (leaf 0x1fa3846e8d5))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0xde5b524c)) (leaf 0x1762cc5589b)) (.fork (.fork (leaf 0xfa1ec3a86d) (leaf 0x1408d0)) (leaf 0x1fe3ec6d8bb)))) (.fork (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0xc758730c)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xce18c23827) (leaf 0x12263d272)) (leaf 0x1fe3c4778eb))) (.fork (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0xf4de2258)) (leaf 0x1c2344668c9)) (.fork (.fork (leaf 0x1a626c4a893) (leaf 0x14b866)) (leaf 0x790ea1cc390610a2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0xbad6e238)) (leaf 0x1c62ac538a3)) (.fork (.fork (leaf 0x1be1842f857) (leaf 0x114e22442)) (leaf 0x1ee39c718c7))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xe8dca252)) (leaf 0x19231442845)) (.fork (.fork (leaf 0x14e25c47887) (leaf 0x14c69128a)) (leaf 0x4007f8fa1ec3b86f0be)))) (.fork (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0xd3da0246)) (leaf 0x1ea2d4598a5)) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x12de54278)) (leaf 0x1f23dc6b8b7))) (.fork (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xfe5f525e)) (leaf 0x1c23646b899)) (.fork (.fork (leaf 0x1422644b895) (leaf 0x1766e52a2)) (leaf 0x19a32c2684b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 62 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 25 7 (by decide))⟩,(up h 110 [112, 106, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(inc h 13 2 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨⟨(up h 62 [61, 58, 54] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(prev h 6 5 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(inc h 32 5 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(inc h 19 5 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩,⟨⟨(up h 73 [74, 77, 105] (by decide)),(pinD h 50 0 (by decide))⟩,(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(inc h 3 1 (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(prev h 28 6 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(inc h 16 2 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨⟨(up h 67 [71, 75, 83] (by decide)),(inc h 44 5 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(inc h 10 2 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(inc h 35 7 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 22 3 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩,⟨⟨(up h 76 [75, 74, 80] (by decide)),(inc h 56 5 (by decide))⟩,(cycle h [37, 38, 101, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a05404805) (leaf 0x1fe3ec5f8bb)) (.fork (leaf 0x1b62744d81b) (leaf 0x15687c))) (.fork (.fork (leaf 0xea15429815) (leaf 0x108e0a264)) (leaf 0x1f636c6989b))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xdc5b124a)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0x13f84e)) (leaf 0x1fe3f47d8db)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xc3d8023c)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x11f637270)) (leaf 0x1e23b4758cd))) (.fork (.fork (.fork (leaf 0x10613f) (leaf 0xf1ddc3b6)) (leaf 0x19e32c6388f)) (.fork (.fork (leaf 0x15a2344280d) (leaf 0x15a6ad558)) (leaf 0xf3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0xb8569236)) (leaf 0x1c230450899)) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x112e1e26a)) (leaf 0x1d638c51863))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xe65c5250)) (leaf 0x1822fc50841)) (.fork (.fork (leaf 0x3043085109211421842083) (leaf 0x1448d8)) (leaf 0x1fe3ec7b8df)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xd1d9c244)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x13c8c8)) (leaf 0x1fa3d4728b5))) (.fork (.fork (.fork (leaf 0xd214424845) (leaf 0xfbdf03de)) (leaf 0x1b235c698c7)) (.fork (.fork (leaf 0x13e2644b893) (leaf 0x16fed85ae)) (leaf 0x1822c420831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 10, 18] (by decide)),(cycle h [93, 95, 125, 127] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 25 3 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 12 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 61 [62, 63, 29] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 125 [126, 127, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 5 5 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 31 6 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 2 (by decide)),(prev h 18 6 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩,⟨⟨(up h 70 [66, 86, 6] (by decide)),(prev h 48 5 (by decide))⟩,(forced h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(inc h 2 3 (by decide))⟩,(up h 80 [76, 96, 112] (by decide))⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(inc h 28 2 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 15 4 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩,⟨⟨(low h 65 [66, 67, 69, 73, 81, 97] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 127 [125, 123, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(inc h 9 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 40, 52] (by decide)),(prev h 21 5 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩,⟨⟨(up h 75 [76, 73, 79] (by decide)),(prev h 54 6 (by decide))⟩,(cycle h [24, 32, 88, 96] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0xb2d5e2ba)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x2bd))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x10ce12422)) (leaf 0x1fa3746685d))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0xe05b9370)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x13e6754e8)) (leaf 0x1fa3ec6e87d)))) (.fork (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0xcad8e240)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x125643274)) (leaf 0x1fe3c4778cf))) (.fork (.fork (.fork (leaf 0x18a13424845) (leaf 0xf75e73cc)) (leaf 0x1ae35469853)) (.fork (.fork (leaf 0x13a2644a893) (leaf 0x1656c3298)) (leaf 0x9a11406805))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0xbdd742e6)) (leaf 0x16a2a452885)) (.fork (.fork (leaf 0xc217c28821) (leaf 0x11862926c)) (leaf 0x1e23a4728a9))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xec5d1254)) (leaf 0x3a06c0d019231044048)) (.fork (.fork (leaf 0x15226444809) (leaf 0x150e9a28c)) (leaf 0x2023f4788c1)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xd65a5246)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0x1306594b0)) (leaf 0x10d1f7))) (.fork (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1025fd260)) (leaf 0x1f23846c899)) (.fork (.fork (leaf 0x3605c0a013225044018) (leaf 0x153876)) (leaf 0x1d638c35863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(prev h 0 6 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(prev h 26 4 (by decide))⟩,(up h 110 [102, 126, 46] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(prev h 13 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(prev h 40 5 (by decide))⟩,(up h 126 [125, 110, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(inc h 7 5 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(inc h 33 4 (by decide))⟩,(up h 119 [120, 127, 103] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 98] (by decide)),(prev h 20 3 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩,⟨⟨(up h 74 [73, 76, 78] (by decide)),(inc h 51 6 (by decide))⟩,(cycle h [2, 6, 34, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(prev h 3 7 (by decide))⟩,(up h 82 [84, 90, 66] (by decide))⟩,⟨⟨(up h 48 [47, 40, 16] (by decide)),(inc h 29 6 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 17 2 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(inc h 45 7 (by decide))⟩,(up h 128 [126, 120, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 10 7 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(prev h 36 5 (by decide))⟩,(bitC h 58 1 0 (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 23 4 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩,⟨⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [49, 53, 113, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x1e23a4588a9)) (.fork (leaf 0x1b62744d88b) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x107607262)) (leaf 0x1f637c6d8d3))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xdb5af24a)) (leaf 0x1ee2fc5b897)) (.fork (.fork (leaf 0x3e0400790ec1d034058) (leaf 0x13466127c)) (leaf 0x4007c8f61e83605c078)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xc1d7c23c)) (leaf 0x16e2a453827)) (.fork (.fork (leaf 0xda1a432863) (leaf 0x11de34270)) (leaf 0x1f63ac718ab))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0xf0dda256)) (leaf 0x3b06e0cd1943104604c)) (.fork (.fork (leaf 0x19a2744888d) (leaf 0x1576a7290)) (leaf 0xc3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x11b806)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0xfa1842e855) (leaf 0x11161b268)) (leaf 0x400708de1b8360680a0))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1288a0)) (leaf 0x17e2ec5b83f)) (.fork (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x145683286)) (leaf 0x4007e8fa1e83705e07c)))) (.fork (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x122894)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xfa1e43a855) (leaf 0x129e4c276)) (leaf 0x1fa3e47a875))) (.fork (.fork (.fork (leaf 0x18e12423807) (leaf 0xfadee3da)) (leaf 0x1ea354698c5)) (.fork (.fork (leaf 0x1aa2d44c895) (leaf 0x14f86e)) (leaf 0x16e25c1b817))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 24 7 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 12 3 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(inc h 37 6 (by decide))⟩,(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(inc h 5 1 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(inc h 31 3 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(inc h 18 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 70 [72, 78, 102] (by decide)),(inc h 47 6 (by decide))⟩,(forced h 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(inc h 27 6 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩,⟨⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 42 5 (by decide))⟩,(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 58 [60, 62, 42] (by decide)),(inc h 34 6 (by decide))⟩,(up h 122 [124, 126, 58] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 3, 99] (by decide)),(prev h 21 3 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩,⟨⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 54 0 (by decide))⟩,(cycle h [11, 27, 75, 91] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0xb0d5a2b2)) (.fork (leaf 0x1ba2844e81d) (leaf 0x2b5))) (.fork (.fork (leaf 0xf21842c855) (leaf 0x10be10266)) (leaf 0x1fa3746a8cd))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xdf5b736c)) (leaf 0x1f62ec4d83b)) (.fork (.fork (leaf 0x1fa1f43d85d) (leaf 0x13b66f280)) (leaf 0x2023f47d8dd)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x120890)) (leaf 0x15a2ac5288d)) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x13a8c4)) (leaf 0x1fe3c4778e7))) (.fork (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x12d82a)) (leaf 0x1e234466851)) (.fork (.fork (leaf 0x1a626c49883) (leaf 0x1626bd296)) (leaf 0x9211404805))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xbc571238)) (leaf 0x15229451885)) (.fork (.fork (leaf 0x10aa13) (leaf 0x11662526c)) (leaf 0x1e23a4738a9))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xeadce252)) (leaf 0x1ce33c648c7)) (.fork (.fork (leaf 0x19226444885) (leaf 0x1468dc)) (leaf 0x2023fc7c8f1)))) (.fork (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0xd4da2342)) (leaf 0x1ea2d459835)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x12f65727a)) (leaf 0x1fe3dc6b8b7))) (.fork (.fork (.fork (leaf 0x19616c2580b) (leaf 0x1005f925e)) (leaf 0x1c23646a899)) (.fork (.fork (leaf 0x1b22844c897) (leaf 0x1528f4)) (leaf 0x1b634c2d853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(inc h 26 2 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(prev h 13 4 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨⟨(up h 62 [61, 46, 126] (by decide)),(inc h 39 6 (by decide))⟩,(up h 126 [125, 128, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩,⟨⟨(up h 73 [77, 65, 105] (by decide)),(inc h 50 7 (by decide))⟩,(cycle h [2, 4, 34, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 3 4 (by decide))⟩,(up h 82 [81, 84, 66] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(inc h 29 2 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 16 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨⟨(up h 68 [66, 76, 100] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 128 [127, 124, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(prev h 10 4 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(inc h 36 3 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 37 [45, 5, 101] (by decide)),(inc h 22 7 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩,⟨⟨(up h 76 [75, 80, 108] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [41, 45, 105, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x2023e4788e9)) (.fork (leaf 0x1422744d895) (leaf 0x188f0a612))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x109e0c264)) (leaf 0x1fa3746d8cd))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xdd5b324a)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0x13766727e)) (leaf 0x1fa3ec758bb)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081f) (leaf 0xc4d82302)) (leaf 0x3a05c0a914c29044028)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x139842)) (leaf 0x1fa3c4768cd))) (.fork (.fork (.fork (leaf 0x1821041f821) (leaf 0xf3de0258)) (leaf 0x3b86f0d019e3286304e)) (.fork (.fork (leaf 0x11318d) (leaf 0x14a8e4)) (leaf 0x670ae13c24045086))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0xb9d6c2d6)) (leaf 0x1141a1)) (.fork (.fork (leaf 0x10215d) (leaf 0x113e2043e)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0xf21041c837) (leaf 0xe7dc8250)) (leaf 0x19a32462885)) (.fork (.fork (leaf 0x3105209411021441004) (leaf 0x149e8c288)) (leaf 0x4007f8fa1dc3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xd2d9e244)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x12ce52278)) (leaf 0x1fe3e47b8d7))) (.fork (.fork (.fork (leaf 0x320340580a012423008) (leaf 0xfcdf23e2)) (leaf 0x1ee35c698c7)) (.fork (.fork (leaf 0x16e2644b887) (leaf 0x172ede2a0)) (leaf 0xa213424845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 61 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(inc h 25 5 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 12 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(inc h 38 5 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 48] (by decide)),(prev h 5 7 (by decide))⟩,(low h 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 118 [120, 126, 102] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 96] (by decide)),(inc h 19 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨⟨(bitC h 5 1 3 (by decide)),(pinD h 49 1 (by decide))⟩,(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(prev h 2 6 (by decide))⟩,(bitC h 15 1 3 (by decide))⟩,⟨⟨(bitC h 45 0 0 (by decide)),(prev h 28 4 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 60] (by decide)),(inc h 15 7 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 43 7 (by decide))⟩,(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(inc h 9 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(inc h 35 5 (by decide))⟩,(up h 123 [124, 127, 107] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(prev h 21 7 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩,⟨⟨(up h 75 [76, 67, 91] (by decide)),(inc h 55 5 (by decide))⟩,(cycle h [34, 36, 38, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0xb3d60234)) (leaf 0x14227c4d88f)) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x10de14426)) (leaf 0x1fe37c6d8cf))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x12789e)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0xfe1ec3785f) (leaf 0x1428d4)) (leaf 0x2023f46e87d)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x121892)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x13b846)) (leaf 0x114a27))) (.fork (.fork (.fork (leaf 0xaa13422805) (leaf 0xf85e93d0)) (leaf 0x1ae34c49853)) (.fork (.fork (leaf 0x16a2744a893) (leaf 0x1686c929a)) (leaf 0xda1341680d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0xbed7623a)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0x119e2c26e)) (leaf 0x1f23c4748a9))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xeddd4254)) (leaf 0x1d636c668cb)) (.fork (.fork (leaf 0x19623c4688b) (leaf 0x15369f28e)) (leaf 0x4c018)))) (.fork (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xd7da8248)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x106a0b) (leaf 0x13165b4b4)) (leaf 0x2023e47b879))) (.fork (.fork (.fork (leaf 0xde17c2780f) (leaf 0x131832)) (leaf 0x3b03e0700d91ac35064058)) (.fork (.fork (leaf 0x3605009912c25044018) (leaf 0x17e6f52a6)) (leaf 0x13a25446885))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(inc h 1 1 (by decide))⟩,(up h 79 [80, 77, 71] (by decide))⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(prev h 26 6 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 63 [61, 55, 47] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 126 [128, 110, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 34 0 (by decide))⟩,(conC h 9 (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 2] (by decide)),(prev h 20 5 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩,⟨⟨(up h 74 [73, 78, 90] (by decide)),(inc h 52 5 (by decide))⟩,(cycle h [6, 22, 38, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(inc h 4 2 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(inc h 30 2 (by decide))⟩,(up h 116 [120, 124, 84] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 17 5 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩,⟨⟨(up h 69 [70, 71, 101] (by decide)),(inc h 46 5 (by decide))⟩,(filled h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 11 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(prev h 36 7 (by decide))⟩,(up h 124 [123, 128, 60] (by decide))⟩⟩,⟨⟨⟨(up h 39 [47, 55, 7] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 108 [107, 106, 112, 100, 124, 44] (by decide))⟩,⟨⟨(low h 76 [75, 74, 80, 68, 108, 12] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [66, 70, 74, 78] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x23ec4814da79b4e31044624da79b4e35d445a4da79b46369c4524da39b66368c4494db3911622346d4cda90f020e541cd877d00821e0a6d4c03d008a1df41cb87829b6336946d889709b4b258c6bf89649b6336c46d78dab12be253c47d8da5120a23cc47a88e511ae233c1f3877e9b4b32f46d88da31b4e35d46d58c4112be23ec4b089491b5a24d448d8da5112622946d488b5118a23626d6c94f129a248c3e989249b53368c6d38d751882253c4a6891b123a2424485890311e2369444988a5116a231446a88cd119e01f420f87809b4b242c484894f129a222c446807f08421e026d8ccbd1b62252a65ec93d1aee24fa6d8cdb11b5636bc49c893b1246249465e88d711ea30fc48d8da192121f444854c3f91f6241265ec925124623343e688ce9b5f36ac6d788dc9b5736ac62088c69b5736ac6ba88b69b57369c6d588a69b63368c6d84da79b46369c44a4da39b4635cc4404da39b4635c46cf886b10da218c4328855108220ec3d8883c9b6336c46d38dab1b5e31046ba892111f6241448f890b1212225445388b7118e237447a88d711b2233446788c5116a2294449888b111a020c21387809b5f36bc62088c89b5f36bc6ba88b89b5f36ac6d788a89b57369c6d588989b4f369c6b988829b4f368c6d388709b4735c46d188569ae3213c6b888509b6336c447d89069b6336c46d58daf188235d46b98da311ee23e447188e5197a220c44c88a91172232446d88dd119e231c45b88a7112a220461f885710d621941f4877e987f213c61f8850997b369c6d1886f10e2219442b8cbd10a136c66d88c411aea36bc6d58d731b4e368c6cf88df11c2233446488b91152225c44c888b110621bc438886310b2005441d88409b5735cc6d588849ae721e46b9887a9b6331046d888ca988322f46be88be9b6335d46d888ba9aeb22b46ba88ae9b6336bc6d888aa9b5f36bc6d5889b113a222c4428879188221ea6d8cdb11b5e227a6d8cdb11b4222226d8cdb11b4a21da6d8cdb11b5221826d8cdb11b5a21326d8cc39186e20e26d7cda11b56221a6d0cda51b4221d26d2cda91b4a217a6d4cdad1b52212a6d6cc37186a20da6d5cda11b4e21ca6d0cda51b4221726d2cda91b4a21226d4cc35186620d26d3cda11b46216a6d0cda51b42211a6d2cc33186220ca6d1cda11b3e21126d0cc31185e20c26cfcc2f185a20ba6cccd9917d536766cc8be89b372f9c6ccc79517c936366c68aaa9b2f36345544d959b1a2a9a6c9cd8d154936466c68aa29b1f2a846c6c78d153d362e00487f70015362600487f50015361e00487f30015361600287ef000d360e00287ed000d360600287eb000d35fe00487d5001535f600287cb000d35ee00087c7000535e600087c5000535de00087c3000535d600087c1000535ce00087bd000535c600087bb000535be3cb878f0f4d35b63ca878d0f4935ae3c787970f4535a63c687950f41359e348800a9acb1a3c0054d638d1a002a6b0c68b0015357e344800a9abb1a1c0054d5b8cd2002a6acc6670015355e332800a9aab198c0054d538cc2002a6a8c65d0015353e32d800a9a9b19640054d4b8016195c0044d49801619540044d478016194c0044d45801619440044d438c2e001a6a0c615000d34fe30980069a7b18440034d3b8c1e001a69cc60d000d34de30580069a6b18240034d338c0e001a698c605000d34be2f080069a5b177c0034d2b8bba001a694c5db000d349e2ec80069a4b175c0034d238baa001a690c5d1000d347e2e780069a3b17340034d1b8b96001a68cc5c9000d345e2e380069a2b17140034d138b86001a688c0070b820012687c0070b7e0012686c0070b7a0012685c0070b760012684c0070b720012683c0070b6e0012682c59d0005340e2cd80029a0316640014cff8b2e000a67ec4b7000533ee25a800299f311ac0054cf788d2002a67ac467001533ce232800a99e3118c0054cef88c2002a676c447000533ae222800299d3110c0014ce78882000a672c43f0005338e1d9800699c30ec40034cdf875e001a66ec3ad000d336e1d5800699b30ea40034cd7874e001a66ac3a5000d334e1d1800299a3000c1d08000999f0e140014ccd8706000a665c381000533261bf8002998f0df40014cc586f6000a661c379000533061b38002997f0d940014cbd86c6000a65dc2bb001132e615c8008996f0adc0044cb5856a0022659c2b3001132c61588008995f0abc0044cad855a0022655c2a7001132a61528008994f0a8c0044ca585420022651c29f0011328614e8008993f0a6c0044c9d8532002264dc295001132661498008992f0a440044c95851e0022649c009051a002a648c0090516002a647c245000932361218004991709040024c89847e0012643c23d0009321611d8004990708e40024c818446001263fc221000931f610f800498f708740024c798436001263bc217000931d610a800498e7084c0024c7184220012637c005041e001a636c005041a001a635c1ff000131a60fe800098cf07ec0004c6582060002631c0b300113186058800898bf02bc0044c5d815a002262dc0ab00113166054800898af026c0004c5581320002629c051000931460278004989f01340024c4d80960012625c049000931260238004988f00cc0004c4580620002621c02f000131060168000987f009c0004c3d804a) (q (ReplayFast.packedGroup 6 0x3d1e3c580a103493d161238261050d3d0e03b8ea71ad13ca679486f10f0d3d063c3811f02ad3cfe0f8879299571df40108ea318ba32ac6b64f3d9ba61e12721c62b1c853cee0658d6c9e7310ec3c04f378efe0dd42fc83f69e6b0b340dd8e8c9dcf3b9c3c34f338e360c8c3cd4f318d2a1d42797c7990cfe39543884f2d83e61e4a793cf270f5e3772795c7110f313ca672a82f30f313c9e3be8c4b189e0072792c0950f013c8e200877e9e43350c6b54ddf9896313c6ef877e9e3f312c6b44f1d8f0e3c5426d811f0f113c6e38487989e333bcc7758e3e9e2f16bc3c94f1582aa1e1a789c30b0ff20c22788c3090f313c3e3c38c4d18920552786c4cf09aa3c2e0bc87889c530b4c71487989e131e0c3c0809102d203ea783c0a7089e0692782c793040a3c0e0da81f098b7316c6b64f018f0210dc3ff84349dff1e6433e87089dfb023c3c04efb8f0e133c2a7851a9df3061c0bf81890f361e2438c87629b9b37343cc4ef783ba1e4277ac781086e201c21d4ef38d5e1a9c6b74cc78f121e042068435198e14ca778c403081a1e7a777c183035939662428e589ddb060c0d54eeb8d6a1ab46b74ee9831e060c75a8ee7899e1e22772c3d109ed3b8e26187829cb71e1c72d851a9dc30f4423b84fe9dbf054c3c34dc78f321dc46e34ed19da22d3a76eced116993b3e7678baa9db73b3c5d64ed99da22d4276bced116a53b567678bae9da7104c21a4ed19692360c5a54ecf974e36245d44ecd9d6635ac26984fe9cfb129473e4ecb84c209241424ec9830e1e1c0c38183031e1e2426785189d2b3a545b34ec79d2a2d92762ce9516d13b0e74a8b6a9d832de41368b7a9d7f093c10c4ebd82821e1275dc781086210d46908cd71ad53ae63c08eb31ad610242194eb79b0e0a5a75ac5370f113ace1df83d51ad53ac60ac87869d5f360416782189d5b1e1416881409d5707943c84ea59b063a92754c2ff02493a9e20a807b0f113a9613282249d47078c3c84ea1883210746b54e9f83c21e426f2c7890f0e13846f24e9d891e03243c34e9b81b20afc07c4e999b0e0b0c14b4e978c3a189c6b54e9596c236145b14e9385b63a4636d87849d1f12ac71e4e8d85560a5a745c187035d32ce1a68cb306a13a2638787989d0f18843188d6a9d0b1e1436684fa9d071b2c31785d29d0334bc1f08d2b0f0e061c73fc7610f3539f62508d6e9cf7133c3c481831bb139e63c284cf09f939de6db83c9078639d60478e5780721df272fc70d104e1c22739cd870d3a39ca735c79b0eba34ec3b14e71830605fc0c28e710ce61e6c3b486cd0f0e1b843898e6b0142029c3c0877f0786397c38b86230ec234f421b4e6b8f361e1c37087690d9a1c4438987f11cd6395c73a8e5f0efd39d63cd87171cea1d8432082809ceb1e6c38b87610c8234c414287530fd21a943c94e578bca395a739c56b0cbd39ae3c384d31cd61462738c18502fe060c33f879b0f0e1b8471987691ce235bc38a86a70ec539c63cd86af1ce1395e3cd87690bda395a738c7870f361b843b486cd0e261d743b18d3b1cbe1dfa737c0a308a61e02736c2850fd20a02735c3d90efd39a666a8d6a9ccf1e1c28d851509a639966958d6a9cc71a9c3b14e618c7635aa72fc7870be617ac72ecd6b09a60f6428c4e5b9c6639662468d6e9caf35ac31d87170ec1395637486e30f0e0bdc3cd4e5384ae094c3c083990f25394636687509c9f1e0c06180f69c9b0c64394879a9c971e0c07e8e4981a203646b64e478f06020c0b480fe9c8b1e24390841d0a6d390e3c0862d0c520244720c0430f2538fe1a9879a9c7b12b406a8d6f1b1235b271dc22f045235a271cc1450f0938de1e483f69c6b0d443cd4e338f0e1214268851a9c631e1423b83c909ed38be050878a9c5b1e64387881f0e1938ae0f387909c531b4c17087849c4f30ac61d4db59b6a2c8a712cdb51641388e6da8b1e9c4336d458e4e1f9b6a2c6a61fcc3f13dd387661f89ec9c3730fc4f54e19987e27a270bcc3f13cd385661f89e49b6336c44c14da59b4a25ba709cda512d938466d2896a9c1f36944b44e0d9b4a259a65eccbd1291382e65e89469c1332f44a24e07997a250a702ccbd128136be6d789369c0736bc49a4dab9b562462700cdab122d369e6d388ee9bff369c4764db99b72234a6fecdb911a1310662088c29bf731044604d759aea22ca6fccd751161368e6d188a29b6736cc4484df79b66223a6b9cd7310fd37d66b9887c9ae335c442a4df39ae2214a6cfcd9f108537c66cf88409bdf30b44164ded8f2e1bd26f5c78f06ad37a63ca82f89bcf1e541714de58f2a048a6f1c1490f0937863be801b0f5200726efc36d06ee3776011877c9bb70bac3c34dd98f120c5c068812102f5375e26784db02ae1e1a6eac7851ba711c427b4dd18f0a061c0c187870f12133c27d4dcf81421dfc3c0837507860fda6e6c6cd0e21372e3cc86cd0e1137263cc8dc78dc21c2a63cc27f18f20a0a6e2c78908261c842994dc3890e12446b74dc18f2206d410281dc9b7f1e442d685b50f2606d40ee4dbd82c21dfc3cc85f70cfe1c226ddc7190e9936d658b8d7b163130fe4f08d7913c536be6d5891d1b5e30fa6d5cda71b5636d26d7cdab1b5e23d26d3cdb91b4e23526d5cda71b5623626dcc8cd119e36de6db8781078e1dfa6dbc05d0efa0f343bf4db591e2) (ReplayFast.packedGroup 6 0x57c3c39027205a1e041e18329065a1fec197902b0e7a345c36b903b014e068421884371b5240cc81e84d309a2133c3c48317063a1e6c779900f1b521e0c07d80f701a2036c7948d6d0182326c3be83931e7d3ca63cc82371b120aa46b7830f0d263ca46a08d231ad540f63c284ff1dc211c4727877ca06736a43c28205206a40cc3c9903907321e6c07b831708f631643c4503b84fe40ec142502d8f0a0cbc050827f050a08143c9869f205e40b439e86d7207740d481c879b0682133426381a8a0731e14779901f206f134427f50358416203c3635033897e1e0a818cd631add40be73b84bf0f0540b610287930d3e40ae3c287fb0ea613ec3b584cf0f3640a618b87889ba7374c3c250278f32405c0b087850efe0cb419787451c621df481387810142133425f8783007239dc72784f6a04f1e141e186351baa40843c150258bce3a5a7f2c78509a63f92794cf29067a1d92811ccd91d6936ce66d8cdd1d6940763c384df07b2146280dc0551ad1316626784fe996f10242098d6aa02f1e6411b83290616405c3b5879b06764062739c47d1ce5405e3cc823706520c1c15582a906160cb43fd832f202e1a8434f869b0e8e1e4c1028cb704fe0a2432483390f363ca43b287611de640346bf81ab1ada150418e8788996f1e0c810877d0f2608143cc8237060e0aac15480a1014e1e043bf83c1086236a40fa8cb71ada133407b8c5901f5405e80b84bf0f05405e80b84cd098e069280bc32d202e0ca41978799046e0c2c80d879b0ff63ca480e8db31a26028405387810c6a188c3c98205050e322c63f90212046348c6b58d7d1ad206c48128da903e140963c0877f0efa0f041b68f3919b61002811c79b0ec2403480c50218f2600fc782501f88f211b4779501d8f3619243b0900d2031405608a90149d7702ec3be50178f3208dc194830b065a1fec39e87451a2e12fc3c1901b0f36405c69184cd098e40640d280a1014e1dfc3c08ebb1a7a10dc7808db707861df475680bb0f093aee3c087831ad63aec1db8da9086e03ec204816b0f11406e19d9019899a131c0d650178f3208dc1858f29067a1d848068555099a06b280ac0b51ebd404e1af877ca02336a4807c39107323c143be500d8312154c3c3500b8f0e35bc72c84e30a3540263be801b0f560082701c0bb00ae3ab26d7c77f07f60fe46db8e6f10123bf2717c7771c5d37c61e28f829b3f1dfc1fb84010bd617cc66d8d6a9b5b01cc6b44d739cb2146a6d9c7530e921c6c19b4cbd91f624026d8cdb11b4b369465e8da71b7231046ba8da31b6635cc6b8886910ca218c1bb877e997b32f46d588fb120132f665e895d1c16256c6d689309ae335c46cf8def105620a46f8883b0f5a20f265eccbd1b5e380448589091c06248c3e889249eab3d543c184c113e13d567bd89f0a00f401c3c48f550f1629f40c28a7aa00f401c3cd8a7d0aa229ea7aaca7d1eaa29ea803ca7d1ea629ea802cb3d1b022cfa801d0030f022dbc12c8b6ca0072dbc31c8b6ca0032e746c38b9e9fff2ecc3418bb09ffb2eec6c58bbc9d2730346078e931ff71c8c3c44e93981e3ccc6064ff997da3fe43cc8e9317dd3fe65f686cf17dd3f2e5fb8bf91f963f56794879a9f973f2c7ea87989fef04340a24ff584ae09643a64ff3822a050a65fc3b91ad5332e6658cbf0f3d32363c08091011e1f246464ff18cfa1b1a646c27f050631e46388c8d1ad13fbe01087b3003d3fb672a86e11c693fae5568561155d3fa605d80f89fcf1e2c05381a89fcb0eec27d4fe38a321e1a7f0cf830efd3f7e25e87829fbb06a43c54fdb8f26165421585929fb336146b54fd789aa047c3c34fd597ee0bb45fc4fd38842108c7b94fd189fe1e127e7cc2318493f3605384550f153f2e5fb8e5517f13f2631a874c9f8f05ec3c44fc587f61dfa7e1c1cd0f393f06217842d1ee539d627d84fd1b6e200c73a4f17840e3c5a7dfc80f0d8d3ef61608d6c98a301540498c5102853eee3c386f907de14627d1cfa30f353ee63c180bb007203fa7dbc8e307c623927dacd7d1ad53ece07f87bf01f93ec603082189f5f261424789869f5b122c3cf4f698f063da407e4f8f80863e3a7d5c1610f313ea63c985911032163a7d3c24b04a235a27d2c35d0ef93e8e3708f969f431e6c7948f969f3f08cc3cc4f9d82c219fc3cc4e2b83be1ebc7154f9b9ae636ca7ccc11702853df63c080391ef93e5e3b1879a9f2b08cc13f4e838ad23a0a7c9caad0ada2aba7c8cabf1582071c0e7879c9f1f1e4c6d480390b26157c3be4f8d989a35a27c5cf870492093c7b18d691f13089c1404f87850609fc1168f629ef33de47b94f8580aa017c7b14f8387b20f846b54f81901e1b1a7bfcda900863dca7bec0591df93dee08584c90f153de63c988010b293dde25680db0f113dd63cd875f102a1d927b9c5910f253dc60c181851edf1d7c3cd4f6d8f02015403680929ea30fe43bf4f559eaa3d427b5c79303ea1edc0fc4f698f061ed407d4f678a8215143c4810d0f0d3cf63c286cd1e793d9603080571ec709841328d689ec3146c3c34f5f828e1e12772c4771dc93d76035806f1ad13d6e3c4817718a205ea7acc785021a051a7abc57b0b0a1e7a7aac1910a861e227a9c18f03261e2c7a8c5470f0d3d3e36684f707921dfa7a6c043011d3d2e3c58187034d3d262f485f11ad5))) (q (q (ReplayFast.packedGroup 6 0x401c53f5005a00a2d0a84dd0051681400e8018b72a133400c5b85001a0022e8284bd00117453ffe7ff8bb4a12b3ffc5db4ffd9ffa2efa849cffd17813fe67fc8bf0a1233fe45f94fcb9f962fea847cfcb17f93a4e7498c10a11b3a4c609508b9eaa27e2844cf5513f5421e5228a4ca10b29145275083948a2942840ca6d14e941fe5368a76a0fb29b453c507ba00e2a1283cd007150d41de8028b44a0eb40145a35073a0062dd2838d00316ed41be8008ba4a0db3ffc5dc506b9ffa2f0a834cf5513f9419e8038a88a0cb3a4c60a4da59b4a2602831cff917e941867e58bfe9b6336c44cc505f8952128c6b7505d9f2e09b43b34e5585da39543cc505b858e0b2c6b64e418f061a8c34f8e4101f13f363c186a30d3e390407b50418f06010c16280f69c7b38a416887089e0f11dc238877d0f0600e47274dc589fe1e12805c785012602446db87b309fe11dc3be50178f36348c6938760a0af0c2c3cc502d8bf61dfa827d04f1ef640b482b8781098e3d1a816d02d209e415c3c090170ff60cbc0b0815b0efe1e1c2fb85f30bfa17ac050827f050a08143b98f9d0f261a7c7bd9035098e06a41a0879b201a1abc35386e11e561d843648641201635aa7a7c6e11e5540b680b90570f02413c3c286cd065a1fec197877f0bee17cc2fe85eb014209fc73a8e77040a1dcc27b8793097e1a7c3a9861f1ad613643c48e71205a06bc3eb81aaa09f12fc3c15057a0ae1dfc80b904f1a2e3d3c2f58dc51ef63c1a6e2c3290d9a3b843a28dc501423dec71e4ee18f0a36dc1e08ebb028137162188437196e1e246e284cd1c793716197832d20221e146e28ee10f0d413e8278235202e1dcc19687fb065e41043c290330f26081413f8fcd01421dfc2f985eb07863a1482d87832042412c3be505b8d4240443a98f390c464112820cf4f209e08d480b8773065a1fec19790330f26081413f8fcd01421dfc2f985eb20821e2465b877f20ae40843be83c106da3c0420086231f0635ac3c38db303124062820d0410f0e05fc80c4ee182fe4062820d04120af12fc3c15041865e1fec3b990330f2608143bf827f097e371473890189b8b0c5c3b9832d06521fec7e680a11b8a406405d819d0efa41041b690570802398e3118f829b8b0cb4194832f02823d7c6db817101f236a42188f390c6a188c8108d9f20b30db43be505586e60dac3cf50578efe1e0c80c80bb033a05ac817877d208e0db46d48401087234f47c14f298dc21e6a7a7c4bf209e08d480b8773065a0ca43fd832f0f063d3c3c2816102b63e743bf87870be617ac79487430e8a1b2437c8f7b20ae1df41e0836d20aa03dc82380bf098e127c72c8f7720b210047c1850d0a0e371418b8e630f3541563bf85f30bd6415c3be836d07821e1c3c28783046a36a482a80bf098e127c72c9059087a10c46cf8cb7014234f43c48ee1035141660538fe704fe0a141a090350d4e1e6a82acda90be617ac82b877d07821e1c3c2878301fa41543c48cb7086610f4044844f02863f9c270854f1f7541566d4878502e205ac0a1808920a9415e3c2878301763da407b8da90072414c65b8789208205ac82ac431089e3f9a829cda9007210d440484329e531dcc19687fb065e3cac37086e50f360c5c794877d204240ce31a90329e531e2465b877f06da3ca46b586230ea61a6c34a90519cb235bc237849e9e531dfc1b683c10f120f6426f84011d6a113c2a78f7b1fcd3d3e3c1904f046a405c19683290ff60cbc3668f4f1a2618d43c99021040a1df413f828707a23f3405081a119161dfc2f585f91c6204d407b8da91e513d3e36687830ee61d4c34f8793204208143be827f07a23f340d0904d01ee04d423d8f4ea09f405c2fb877ea09b36a40218430a0973b943c250499aae35ba823c0fb0f0541166708d6aa087056c0bf81aca0831e0c3c28db707821df405d8f6902e2050a81fc0b91fe53ca62188f390c6a188c3c98d6b1b3e35f41b683770efa06d47d881e518fa35a2819c69f0ea538f626381a49dc30c5c817c17f030a1e6c3c3902b8dc21d82750ccf51add40ee34f8792a04f1e1426983bb09fd40b63c0878308ee3cd43be8173007202440d08e4ea02f1e6480b877f205a17bc2f3880b0eea409c0b0878502be1e1c19687fb065e40ec3c08ea10f3640ac36b902f20723dd431d8f831ad61004269849b09fd40be050902e9e6b11dc238847b0efa1e0c01c80f8a0571dd43a98e310d4240ac3be80390f053a863cc901702c2057c3c39027205a40ec3bf85ef0bce1dd419687fb065e0c4c18b87891d421d4c73c869b1e693a860af878702c21e143c484cf0f021dfc2f785e70dae3cd427f80a1205d3cd60af878702c21e143c484cf0f0211dc238847b0efa1e0c79a80391c9e03e40d08e8f01223a84299503b8efe17bc2f3880b0f0a0cb43fd83c320761e6c18983170f12133c65b84ff09f63b8421e853308da3544238847b0efa36a43c18f351c7a03e281dc77f0f0a0f0c2f785e710161dd43fd903b20663ca418b8f752072407c64dc6d709ed3ca63c484cf0a9a403e2098eb4a0671dfc3c283c31f063b3424d8400a0771dfc2f785e7101618ec3bf878507863e0c766849b080140ae34f87431c623c143be502d8f32405c0b0877f065a0cbc81686a10d3e1d0c3c18e3120421df2816c799202e1dfc0b08785046e) (ReplayFast.packedGroup 6 0x2f646cc506fa0de2f3283dd07b179941d683a9068a0f341e483450afa0ea2e126dacaff1b69419e57f9066a15b2bf4833508b95a62b9a83ecad315d136366c68abc9d8f3b1c55e5083a10641f2839d07320f93b168418ec4a11341cc7624fcb941e289a705ca0f145130fe4e28c3ea12b271484a4db19b6226b2700ce011c1536ae6d58fca9f373e6c47f4da39b4623fa803cc21184937ce41e8df2a0c320f48305097a12e2f2a800d001179141de83b9006a0d341dc5c350a1a0ee2e02802d00516fd401e8028b82a137426c5be4da39b4623a26d3cda31b4d3e6e6d18f9aa0cb302c832509f98124192846cc0721193a4e6028e929b332f8c6cc4d9d97c236726cdcbdf1b3541be5ca906ea0f72e4c8375075966641d283ccb3120e936d658a8db4a0cf2c4c6da4e259622389276ecb0f1c49388e5868e229da32c2c7114e219612388276ccb071c41387e5828e1e9daf3b5c5624df99bf22ad276bcdf91561363654e8d8c9d8f2a6c6c64d979532365a6c8ca971b2d365654a8d949b272a4c6c94e959d2a36426c7ca8f1b2137e66fc8d8e9d2b37e4548507d94d641f2762ca6920f941fe533907e9d87299483f508194c6420284cca612101428e52f90a2a14b29748515003a006429284eca59214937e66fc909ca00737e452d50839486420a839ca412105421651f9084a0e328f484250879476421a767ca39210d42a651b90a8a15728d48544edb9db642aa853ca31215537e66fc90a69db728cc6fccdf914293b5650c8df99bf2280a7ffcdf9140d30fe4ee8c3ea12b277c61f4e1d93b63872836c9d91c39386e4eb8e1a9ffb275470d4e1993a6386270bc9d11c31424e8498e169eab273470b4df99bf23d52849c9cf1bf337e44d9506b936e37e66fc899c9ff326846fccdf9131142464c68df99bf225da707cdf912f5384e4ac8e129c23255c7085063a0c6383a706c9531c1d37e66fc8e0ca0c737e44aa4e0b9266382a7e5c9311c1538264978e089c0f24b4704508fa11e381a702c9291c0d37e66fc8e04a11f24ac6fccdf9121932f66fc89109b4f369c65e4dff9bfe32f26fcc8fd1bf2239a7cdcdf911d535c66b88f9a9c4f30a47134df3905237ca830c82b1be536666cc90609b3b36748474d9b9b363f2a6cccd9920c536766ce90909b37366c7fc506fa0de41aa84bd097212540068008ffca0df41bc8365097a12e4252800d0011ffd41be8378ed4a12f425c76d5001a0023b3a837cb9b20dd425e5cc9096a0032e5c8005075a0ea41c283bd07720e540168029002a137426c84c5075a0ea3b0a83bd0771d8940168028e94a137426c7635075a0ea2d7a83bd07716b940168028b5aa137426c5ac5075a0ea3b5a83bd0771db140168028ed0a137426c76e5075967641d283bcb3920ed401659b9004a1372cd484d4d8f951a363a83ed07d20cd41fe83f9078a103420483d50a3a146427a852d0a5200d427684e8a572141429e51790a6987f30fc8344e1d9c3a422270dce1b2115386670c90ac9c2f385c8574f559eaa272c70a4e0d92a23832702c9271c09368e6d18db89bf337e46fe4da39b4631026fccdf91bf5368e6d18d749bf337e44508df710ce37d26f9cdf31bde20fa7fdcf331ff5451e11a902d0f2145166138c291c4d39d673a8784a017402c3c04ecd9d9a1e126e7c0a71b9d42fe85f87829f6336047d84e039c061e12770c3c31dc140be0c1902e9f9b1a847e6503fa07e1e12771c0391dc53a0e6c08e829dcb3b943c25143834a1e2a746ceef0f15361e6c38e8c9d7f360475f4e9b9d361e0a6dfc5b11b7d45066d4839c999736dc0314fef9fde1df267eccfd19953c4e7898798996732cc3cd513f82fa1e2289ec1770f1144ee29d8788a27315643c5513789661e0a89ac5310f1144ce2998788a26314d43c4512f81f21e0a896c1df0f2144ae1838798a2531d743cd51278eb61e6a892c4370f01448e010877ca24300743be511f8a2a1e1a88ec70b0f31446e29c8788a23313e43c251178a261e1a88ac51d0f0d444e28d8786a223145c3c3510f89fa1e12886c4fb0f09442e21987809bd339546f451099af6167a883cd850c3144166c58692a20735f41da51019b1219aa87fcd830bc535de6bb809ca1fb0d3c3cd50fb82ea1e2287cc3550f3543de2c98792a1eb16543c950f39b0e197a878c1430f0937b672a8deca1df069c3c550ed81fe1e0a875c0f70f0543a60d6878aa1cf0c3c3cc50e5861a1e6272fce5f0f31438e3868798a1c306943c550df83561e2a86ec4350f01436e2188780a1b30d843be50d781221e0286ac3f70efd434e1ff877ea1a313dc3c250cf83ea1e4a866cd810431432e0fb8792a1930ff43bf50c780361df2862c5770f21355e6b18d569d1f037c74750c3822613843c350c18f1233d467b8538a17f02ec07b50bd8f06411c07b80d901a2325e64b8d6ca17719cc79550b98b1a1e4a726cf331c9a1e2285bcd810ba542d60bf81870f121c643cd4f6b990632247b550b382fe061c3c48dbb0f353f5635b86b90f3d3a863cc82eb20ad355e6ab8ea09cab39547ea504588623ce46898d37208942c63c283c31ba935e66bc81049ae335c44344f559eaa27ca857cf5513e942b67aa89f6a157291452450a9948a292a853ca45148d42965368a70a14729b453950a194da29ba803d0071501427e8038a82a13b)) (q (ReplayFast.packedGroup 6 0x4762931c4071211498637d9112a4bf3ba43cd525d8f0a3acc7668d1721a1412685a817f2091491631a92450f25496e0dd8d86a3730b0c8dc51e19df6478292ccac10fc22afa92bcaad03862aba92ac0bb1d79494e3c59251830e437a927c17f21bd49362368fd0a0971e14366904aa497242c20a8908a493282450d4dc3930e370c4c2524793623a3c4d750c185563bda74dd12f1d3603446b64c6582c63192922c2052489412682490c11df2356c6b75245a41a18ac13f51b985560b5c05e91b8a48742f415f8d6d01a202dc876524181b643b291fcaed0fce2baa91ec2ab1ad939ce33b8e72a4771df401f90eaa4731e6c6b78ef30dda3e5a91bc6a71f4148d65568567155d48ce33a856521e548c67b78d551cfd48be33786771add48b66bb879ca4572b040e58abea45313cc3a45227a36a11d43c14cb5993a32d46b652259dfa1f4404b518f8f123a3c8c75223901e127a910c1171c71487e90686290c563d343c9521d8e3e1c548f1521b83061e6a90cd0b5031247ba824d0c12091485e23c846d1add48562d4920aa42736a486d521195da07ac5755207882e481a907cef7194235b2906c6390c6e1e04905c2550f2548263708f2a9e771e0c01c90be9b87370c6c58f3a99b3335c66c9134a40f3d0c20592059b0635aa901c66d24031b9479551ff995e432a730ce611cfd47f67a18f0aa01b40343cd51179aae445a8fdcaed03d22baa8fcc3bd07a635aa8bfc79b1d6a44c467c917ea3ef1c5c38a8e592226447c8faccdd1a5235aa732cd3d1cc93aa65bc8b7b04c6099c6b44de58c6a1e4a632cc6518be06546f28ea9032d47ce38c874ea3e3044c0869132a3df044c0868eb4a3db2f4482d8bcea3d7188c31991e6a3d31e0c34f86a30f2643ac01f904d07a21df28f3c7811ad632dc1de8f38a3cb42d43a751e38f3647860c18788a3bf32dc3c48d6b021a102c78551dd882e102c6b551db8f1204548ecc0d11f8d475e34a869b1cb1475688f8cdd2225474e8348e14a3a31014207879ea39f2ab40db8aaea39b26c406d89aea39706d48e4c03f218d471e3c38d430e2a35ac72c8cdb2221471638f86990ea1470e26690e0a3831e14268846d221d46fe65b87890232338478584171ad5335666c8cd49f5b12247d64cd599aa3f8a8dec7870dce34ac88f4f419ef61e0a6ebcdd71e821e2273bce7707861e028ddc7871f0635ac26f9114a37306cc75b51b7895a12ac6b751b588f602fc3c24e2b9c561e428d9c781072246c61e090daa35f36a40438e570f0218e486d4c7b86ee4352751cea318f63bda82fc9b120be26ba72bc3c30792395c3c051ad93fe3f5c5004ca995da2bac654857d0f3d46ae5e88eeb179d46a61348203050d469e3be8da900863e942b687929f8707147e151958f06035c8ca4e618c7a39828d2c06900ce35a279dce9d1e753c0e3c9803f1e05468e6db805920b243528d0c90b00e22422654caed0b122baa78acf1519523ac2781cf030f25467e7798fa099e333cc678911aa33b33cc67791129ccb336c732519b8cfa1e428ccccf7223d465e3c08043040a32328cac037225d464e3be9013100243628c8c6e11fc531463c28c510f01463e861911aa31b3e0c3738fe2a2bb36a48ae4c8b84fe0a0c6458e3aa3173c6c88e86cb0dce35aa8c4c10f1ebd32fe1e58cbea30f3bcc36351858d2e35ba8c1cda9008600e48c14d539e36354c74451839f4a157c3c9517f9ade3bcc8bf4eff8f3217e477f51819b6e0164868517f8dba3e5a8b7c64322dd45f65e886bb179d45ee7ca8790a2f335a471d8267050945de14287e3050545d62f98d6aa2a717cc8a951738b521e4a8abc7910bf21e442af867d06de455a8b8c1b91ad145be3208d6a9887310c006879ca2db1e24747911aa2d731c46b4516995da160c57550af95a22b3485690aea2cf1e4c1ef8f830f3e350469b91658b463dca857cae315be2be457a8edd1da22cbc59690af21422e3c83d51639a3635aa8b0cef30f35457e0b990d6a2bb12c48754ca5994a35b2699d0b921ee344c6998d6aa2b7395482b51598f363bcc7cb51578b5243128aac05300b635a28a9c5eb1ad545461789056a29f31846b6514d9ec638ec142514b8efe0dd47a85149871e1e7a70fce1f1651368e56c8af2a0c72b645774e0f95662b0a6c7cab31591400e8018d8ea13b42746c750a9942e42a2853ca17214d424e8498a049eab3d545024ff99ff226d27ffc99f13693b567fc89ba9d2b267c4dd4df992f2262a706c9791321423e8478e0c9c0b38147064ed79dae37e474a9003a0063b6e76d8ed51ffe424e849906ba0d63fe68488ff89ceb39d43c05091a122383c831908f997a423a821d0430f1535c66b88da29bff35c46ff4da79ae2369a6dccd711b713b5e6b88ed69bf335c46fc4e959ae23a52801cd7120053b6e6b88eda9dab35c476a4fff9ae23ffa849cd71212541ae6b8906a9ff335c47fc50919ae24242707cd711c1d418e6b89062a11f35c48474f9b9ae23e6a65ecd71197937f66b88dfc9bdf1afc1cf4df58d7e0d626fbc26f00c935d617f82fc9bf71cac37b4c418e56191a6d5c32505f5369e6d38daa9b73369c4894dfd9b4e37f26ffcdff1b713e6e7cd890e9b47368c4874dfd9f3624526dccda3122932f66d18cbca0cb419460f509fa13e307a70ad09f183936665ed8d98a0d3) (ReplayFast.packedGroup 6 0x129c4d7507b965e41d4850907aa3070f146b54c79901a127a8e7c5f90efd4c0665b87889ed71e4c7b59300a4af495c8e7877ca42b015c6b4507b971e41ea730c79b0e3239828d6c9ff140246b426d8788a41726c44d784a701c21e22816c787222a205488853038efe3d444048fc499171dfc3c28c8b0f321dcc9814c8b8142322c816920aa50f2e3c6cc8b8d212d33963bf83dd19ca3c8a913c7931f5a4b6c1c48fa8991b127c2838fd0a5b712242458f571cb1322e2668c8aa51720849454c8b8d8a322c05092db0efe1e142638f1706ea3234913847108ee11e43c1877d00724b448708fdd21da057c8068787250e060c0b4879b242a1dac6d78c791cee460c04b90d5085e45543a48d8524631b647c152878f0e1e0c64580a10f0a1e2426787890efe3c5c1ba85a9242a1e4c73b918305864a1c86a4c8d898e1dfc3c28c8d24620dd47e283c90efa4c4c2d48792a62b19ec36b90f2a20f187c2bf9106a627095401d8daea5eb1e1c2679114a4630284918878702be4382918c3e706ea3f442838681093d323664580a10efe1e1478b837521aa0f0c6468783242a460a646c77f0f0a0dd486a83cf1c6e3d442638c8d0f2616ac2d092310f0e0f7c1ee8f830c3e4bd425c879ea5eb1e4c1c592f499f733ec3cf52318142057c8704c8d8f0a1dfc1e1877d1916028478b825500763232645c0a10efe1e141ba85f50b4e1934988879321aa38dc12a8db70efa00ec77e530f8e9a1d2490e86d720914c463bf83c308a2435296dc2570efe1e142638f1706ea028496d827f205a4c441e190d51f8a10bc212930f0d0245cc98680a10f0a0f0c64590d1099a3c1a645d00d05061b6c36686d90dae1cd439e83370f323a041a08c8b0f3635f46b5864124623dbc8838d61209235bc236849ea6231dfc78b878504ae028496d9183261f12fc3c1530d899a3f7296dc77f06ea17d42d3864d0f26435471b8db707864b6c3be5173858a45ca7ecc3db1fb1460e3c08375191a39dc01c877d08ee460a985c3e10f0d4c263cc822905d23c42983c5070a014c1620484131e914c0e3cc86cd25fd469612a8efc9fb30f947ec91a4a603091c14152ff8f321a142fc8f1aa5fb36dc1e18e389f7b0af47de52fb87821e0297bd2f721b54be601f877ca5ef4bac79c52f58b023ea2709ce8721b93afe16f8ebe987f1e4c2d48fa9217235042ad8d6a9daf3d4c0c39138a46b1e6c36f8643215f1c6473f52efa1da4bbc87552bd9e2e16b413f52bba5764af48575077a57a41da84dd2bd21354ae695c92351dad3b6e95c92351db541ae91a92b920d5424695c9235212136c66d88c3ea12b36c484a4d71a46a35c26ffd2351bfd3e6e91a8f9a997b48d465e4dfda46a37f276ad23525723b52706d2b91c19423e91a908e9b4f369c7094db9a46a36e283cd2bd20f141d695e9074a0df4aec8374df9a57237e283dd2bb20f5425e95d9096a0034aec80050a1a57a4282802d2bd20093fe691a92b91ff1400e91a92b92005424e91a92b921254bce95c897ca5e34ae44bf4da59b4a265a81dc25520764bb2977ccb118be35b2905c5b1241541268068e5920921e1a976c25904ae1d22905c5b30b52482c13f52eb99b634dc6b54f67a18604347b3878725d31b847c18fe2a5cf1a8435190eaa5cb1b3c16d8798a50b1e442af92849df7403477d91151d6a34bc65b52e387864432970c781196e449296fd00d030e42d474092dd8ed61e6a8f5d1eb0f014b6e01d825b1df94b6672a86e11c7d4b5e2878f50a5ab1e6c3709128a5a71e1416881611ebd4b462388e4ea59f0f4423b8500a5971dfc1e092caa59b1e24898881322654b2e1b690d4a59336a41cc90eaa58f06f42b08790988b2bb42c38aea9bc344846f08c450f3938de3bf836d1c6d4a4694884cf0f094b162ad90b6a5873b6471092c1a47e418a95fc6231c031c843a64da182b63d62861c11921861e226d8cda5133636c26d3d2351b4e24944918da11c0148fe580923f16054af65aa914716ad4aee5e386a3178936966d292b992e6489c4ba52358efe21941bb88629c0336e470051cfa39e48d43c84d199a6a35aa68ecd1d1a323e9295bc37521a94ad67e691d7236a127a923d1cd248e1e22959c6df22394a76350929d1ef61e0a872c7e521c94ac677f8790a55f1ff486452ad8bee17f494c52ab91c6469447252a99d1e44d2953caad037a2aba952d0b50f0d4a8e18b8e3ea543010c1b68ebb06ea1e441b692a09bfb23ec6fe52a18efa016494fc37706da433e3be81b5218d3cb679687df219d4a763bf86a30d423f343c18f3b236a1df494e879902c2131c870529d86da19fc263849f21c2475c94dc15b0f0d4a66102825504fd4a5e3c3900d222a447c26e86e123c54a563578f96a527242c20c890899bf337c6718eb4a523430c2678de2a51f1e2473e911aa51b044c2778e38a517403434a9048a01b3d4c80652899cb213748895287884a3a3c89d528586e24312941c25b1e994a063cc86e5223949fe26c910ca4fb1e0c15f80d9208d49066d49240a4f7058c6f14e679a761d5c3ac8e66a4f31df46db9254a4ef1e0c06880b521d949d605c8de2a4e71e0c01f90bea4e31e041c883d121b549be68b8d29196d416e82d8e3ea4db036c89e526b88fa49a62b590f2a4cf133c72d5189816a4622932c2a905ce3c428ecc789023a)))) (q (q (q (ReplayFast.packedGroup 6 0x47fc79f51b5a36a33bc3c14d5d8e9235743a752718e9e206c3a84d1ba1b6346c97b53ab958e3b445708af49c531b648078f82a49f493c3c551e1830e47828c3c78321d61a8c8b99186a24344843c084c70f1602847144e5b8f0e352472d4e299e82131c09d90e0a7633bcc7df512185a21e648908793276238a43bf93a18bee451c2fc879104a64e82714c2d10f3238a433f87731e354ec6890879305a21e6409e813f1cde4ec43bf92cb078631ec3be8f370f22433c01f84bf0f054ec63bf91210f26131c3c582d10f32473c3c88e2905ba04fc16f813d025e04ec9d88e6f01424eac938877d036a4e649ae83c30bee451c2f990db224a14049708da904a6027c052937f040a1e248658327050e31a490391bf030237829d5d3b10f161e649ae80a11cde1dfc1e185f327564b843c453b1a7621e2a9d5c7830f323dec33f93aaa7631e649ae93b11a26473c3c880a11cde1e4c9da93ad1b524ecc9cc83910a021df4867802b1e46141c91153b38f261e0c1628f4121d54eb69d692f70a024b3c238877d0f0606d401f90c700563c8a9dac79926ba4ec40508e6f0f264ed49d68501259e11c43be8783007e4eca9dad3b11a2648348e787911b5212fc3c38e6f0f261e0c162912f21d63cb40ce93b51e2a316c75853b58f261dfc94f8fd91e454ece3c98783058a3d0487553b187861dfa9aec5eb0efd4eb62769044a2434484263878b01423d0409d84c721c13f863c58e8d21d2410c3cd900d0f0e3f848c853ab8f323a34821879b0f0e3d3e3b78f4ea243131c3c582d10f3204bc09e813f1c5244843bf83c31dea3cdc3c893ab0f364eb49a18e2d26ba104c20b93b0a6bb1df486d8da90efe367c01590c7037a4d749d94e2d8efe1e642f590c91a5e38b29d9d2e1276635aa9d6c7990efe18c43108d9f093a4eb42f58e87196e4ece20593b18f12060c9d7c3171e154eae168879922421dfc1e18ef5098e1e2c09d8e290cfe1dbc9d59018a75b43248718d2f25d54eae3cc8f1b1e5617ac2f98cb70f123ca60bf81831e521e1a9d4c7990ef24e9e2fb8f1aa24339bc09d936ea40f1e2490390faa0233a1c962537f8f0217e42f583c30f2214049bf9011208935966b2913a9bbb37743d79120a4031e643389200a74b19fc79553a3a4e61e4a9d0c20504fd4e7e2fb914705094e761328284a73706447a987870aa61e6a8bdcf170b5a16a48bd539999de11c46f14f6d996e3db297dcda900864bec86d5397879e4b129cac1171ad14e4e1cc90daa7231e6c803917d23a53cb63c98cb119763cb26bac2330f220dd43bf4c57868a315c6f481951aea065a8a4c38922914e3e3cd8e7f1046449a9c6cdb31ad54e2e31192e0a7131dfc7c190c8a70f350c7c153859d0e436a9c0cda927014e0e01f8792a70318e404690daa6ff18e4729ce5304ae436a65cd13f19723c2a647cfc7191e44fa9becad724b22b529bdd1d70f0d4de60b084c70f154dde3c48d490e3e4a3a9bac6cd0f32131c3c581611cde3d0487053739cde155c80690dea01f1e24390900e9ebb3d746b4878900da1c642a08eb4a2a31e641149150a6e31e2c0b090e0a42b018490a536f9e82131c8704e6f9cde1dfa72dc6e51cb53d062628f409cfb1e2473e8cb72276205c899536d9f8a4dae24b9114a6d34a7c3c85367858a1e4a9b2c7810c724b82978c77f0bd60f848645001a0024bc26ccd00117a5459e1ee9166a12f425c6cc52f1a12e2f5a6d2cda51355369e6d392f099df12043be80c708fe1e12737c4591cde1e2a921c03f248547a635091e89d373a6c3c14d519aa233ba822d0450f014a3662c8784a6874d0c3c0533fa67e1e02776ceed0f153a267448798a5cb4b9494652e3a5c61e128c4d1890f09405680a8784a4cb49943cc51a78072469a720c6a11c813a068068e80a62b11e498a51078e3a441a6d0cda10f0945768da915ca6c74474288849ea6af1df41e09356a6c30c6c19b535f9fae3f1a9aec5f3216d4d6e3c48183062e3f1a9acc50724454d5e1b6877d07263e9272fc67f1cbd461634e9184a3f346d48fc878507aa1b6486851f98f26342468391b501761df41c991f90ad23e941b6877ea6ab0db43bf53538d3e1d229a8c7191d694cc656d8add26622b5a9a7c78b02be3d2a9a6c69f26971dac3a653499a4e3caa933d2670f0d4d1e3668e9120ad4ade3bf83c31e924ada9a2c4c70f154c56352855d26294d0e1e893418726436a7f5d2571fd61e4a99fc44f0786436a99ece9106523fec3a8533b8f02114486d4e91a5ca3a4299cc79b1ea638d299bc2330f214cd64ff90c3140139a683a8e6922294cce7288d350e914cc656a92591c1d33be6b78cef19e64452997c2690f3935de1358d76a65b1e1c7c19110a6570dd47e253299cb231e2811c61f0e9946663c386e12332464289bcda9007244da66bccd7204536b60368daca64f389483d8b2d264b3b44711923f15e14c8e3c3853f1f064452990c61f1c013a2636f85eb1d114c7e7c1911ea63b099c98e5191a3221e1a98ec26322de35f46b4531b8f121c6488d4cef9aa233bc6b75075a22634bc88a517fa2fe1dbc3cd50ada15a2be476e8b2f15ea3b44596907515e23b64595907720de2e447609004a6330b64117824d037e3ec298bc90b1212492c7a187889d4f242c7538908a5e72e3484b8bd49c23384497953139362) (ReplayFast.packedGroup 6 0x11248848793275e123496d91851f814ebe3c9877f06ea1e141e18f23089e322c23c87871e82373c783900d1ba21a8c88f879b1f821bb42bf8d6e9c531e143bf83c325c64344281850b1e82131c6e78dd10f36407c3b58e6aa3d31dfc0b093b502be1e1c7f28f490f0a0f0c8f487930d3e38a49d7874a9c53478c6a19125089e38a29d7c77f0f0e3f947a485f10bd21e1425f92e3099e1e241e18375275e0fbc22784491e821e4c3c1878521a211e48da878723823f9c8068dd10f36407c91386ed1ade46142bf8c3f24824412913c79b0f261e1c88f938f091a18fc8c29226a75f1e143bf92e3099e1e2426a83c31e464494281850b1cca105c9c78dd1275d47a63bf8161276a057c3c38fe51e9217c42f48785097e4b8c1e190d108f246d48e0868106ea4424791912507be140c283850b1a8639949c78f41098e12ec6e891e8a2131dfc2278e6f02c21e1425f8783276a38c43be803f02be1e1c7f28f49078643448da8f6f1e8243ac97382c50e953dbe8f18f411fb94ed60af81610f0a1dfc1ba8681276a3dbc88493030bd217c48ac902d240e1dac3cd925f07863c8c2278e6f2619497e92f81832601481e816915902c21e143bf910906ea4ed41e18f23089e39bc0af8f6f0d023d047ee900d261e481a816c1610f0a1dfc8848375276a0f0c791844f1cde057c340878723ae481c7a0900d1fb9497e36b8787201a481c72c930f243a1dac92f515982c244240af93b50e6a1cf48ac510982c21e1425f910902be4ed43c386d70db240b43bf83750f0202843c284bf0f06488c8138f41098e39647ee900d243a35647e28fd1228e17d42848ec904aa1e6c9c7916f050935663c082551ced40b63c1878100861dfc1ba80a108ee139c278877d1f8a40b48a385f50f3609546ac510982be05849da8f6f22121dfc1ba878101421e1425f87830dae1e4c34087871e82131c2658fdd201a481c2498e59204e48747d48fdb1e463f146728ce7220e3d227edc7810db236dc2758e571cee3f6c7924fa98f0a1b5c72c921d0efe409c24283750f0202843c187930d3e1b642d492db1ef23ea47c78cd31b6e13ac73b8f251fb7403412b934d0f363ba40c1916180da39149028fa699a71dfc813900d0f0202843c28f231f8a3f442f48f490a12334c76491611cd544263c9815f02c24ed47b7869f0f0a1b5c2d4877f06ea1e1c1e193031e46113c22684491e82442491184bb09164b6c7e08fdb1fcd44263bf8375276a05843c283c302be1a04884900d0926481a884c77f06ea3c8c7a0844f1cde3f727edc781089217c42f4878507861e4c2d49027251a3b343c481830f3630fc8a485790c7e1adc7ed8575221130fe61f910a9edf057c0b093b50f0a1dfc34083750f0e3dbc399873b22b2133426384930f02481c8068dce9edf48343c2877f097e1e0c34083752446409c2638f6f0f02322c050930d1cee1b5c3a0873b20923f4436386a70a123b243cd4f6f8efe0dd498186231e9138a67a08fe6a05b124c81653b5a76a48340b08e290f021e143bf84bf0f063dbc340837502be1e1c0508e77092632329dac1611c521e046458f6f02be1e1c3bf8785097e1e0c34083750dae1b648eb8e591f0602849da87930afe3de47bf900b07ce124c6464cd399a61ddc3b587750f36116c22f845d1bde31048a08cd1198a441c1368644a0171df43bf83750f0202843c286d71cb21b647c1871d23ae12fc3c1850d0a0e1a048058ff50eee1dac3cd917921aa36dc792930d030639128bcc3eb09263232805cd850f021dfc1ba87851cee402c77e90d51c8a01c402d80530bea45e488353b582be1e1c7b781610f0a1dfc25f87831c521e0434083750926323412a8e769ab33bf4142805b00a63d8a714c16102be1e1c7b787850efe0dd41e18681092632327b7c1610f0a1dfc1ba84bf0d023d04263849f09e23dbc8068dcf02be1e1c287847908da46d426584bb07be0f8436c8f8323d31e0431187831fce436c8f492e1224a36a43c491d11a86350487680db237e35bc358856f22013dbe0b087850efe0dd4340849f09ce132c25d84c71e82057c3c384bf24c2444c72a8f6f1c521e046e7c0a11fb938a63bf86d91f0613c4273847908da46d41ef8e910f0638a43118fdd1fce02846e790db23d244948a38da922ba47446a18d4121ce43b464a80db1c9236246b791bf8d5244127b7c15f02c21e143bf83750d02127c27391130f0e066c3c2877f06ea1a0424f84770efa139c23c846d236a132c25d8f4107be0f741f084bf0f061b647c18f6f0f02322c7838039256a43b48f191bf0ed61b0c3cd81831dd21e2488d8e65083635048db879f1ab244228f1c7210e2e478a8dfd0ed0f0646fc75a916d25d60b043a651bfa1da060c0b4879b2016461c906874c9edf1b647c187831c52188c0c1879b0dda3bcc3b587171ade3dbc34a8e650e9a414c8c351598f0a1b5c3bf84c70d020f0c7a083750f0e3c8c7378fdd201a481c2498485251a3f443c4850903064562903c49f09ce4452634c2c31c914dfe1ec8f48a4671b5c2419232a037017c80d505ba0b61e6a9c9c7810c6a4e4a8b5cb271e2e2c92787cf0f22d5486e90d8fdca733403485a8e7e99df02e46b64f4d8f0209547a650af8f3615348574f4d9e9a1e029b3c39326ce1e0a98fc7870dce3434683931ea37b46f48ea8d6aa3ff)) (q (ReplayFast.packedGroup 6 0x3bf405093449ebb3d741e18db71fbe483477e80a1268948165608573157d36c656f8ac715f636c2757c2311d5d3f7e7fd869f0e99439687290569c8f242c8d08e469b972f748344ee385ce4cce15490e69e4f0b3415581bb0582030475b4f5d9eba1e2c0508f411fb9313e3be8c4f1e4d3abe0dc8eae9ebb0f243be83c31b6e3d749998257268a02847718efca6671e643bd83cf07761a7c36693331ad617ac33f8dca9ebb1ddc7ae934504ae0f243be83c31b6e02847718efc9ebb3d741e183cf1b6e1a7c9a280a102be1e1c7ef92051dfa3c94906903b04a213ac36b92c50f124c849cb8e5926453f7e72b8fdea40b0f0c1e783bb1b6e3bf47928ff52076092c12884eb24094eae0e48e2a9ebb4d140508f41035d4b163cd806b2589481638b92051eb94aee72a932ca0f745ac5688acd15ca2be476e8db520f64aec596937d275539ae7358d6aa4af238c3e788e49b632b6c993d16b264d4b0e6d192c2a0bf473482f8782a64f2bdc9934f879f123e9c7c34f8984ca3e2299ac05f11f635c4955cfb725561e1a6b9cd730f0d42566d29095266a1e246d8931313914cd66d290951b6247344e34da59b4e266c6d251ada35a4cd43c24feb9fd61e4492b8f930f2542564e090949dbf3d8c8bb50bb8f321dcc36490ba9f4b1df41b785651f493f667ec8edea2971dfc3cc85f9223a143c8a552a78f0600fc7274da79b4e45c64a78e6f1299377e0158ddf22e2431a924d16b0f0a46b450889b91c36282c50f8ecf2132365455c92bb156e364c8528fff215638649244f939f264a9c3be4e298f0a133c97151cba3961df2884d1091c520cb419787730ed61e643cd8e79205138a68848e290f220cb41978e4d0f0a1dfc97c81a124e2322c819847720421df2938c791209e49c4197877f0f0a39dc6e9832d1cf21e240af87871b8a1a6c71891c121a246d47e64dc58f020c5c3cd832d065e1e146e2846d1e6a39d48af4dc58f020cbc3bf87851cee374c18b879b063e0c7419687911b8a134473a8efd21ae05cc897919706da1df40609155002e006405b8d6d04560aa40e48e9e9ceb010c01c87930efa39cc8bd93b0a5f34424196877f1c9a1e1497c87811e0e39d28c0c36d232f4d647e24e758f0a37b486852f98f0a322c8589033236a11dc87592f90f2539e60af87870efe1e142678e7925c6443473a91b508e2395c0d090eaa4e31e6433f8f1aa2131dfc8848e310ef944263bf910919163fec714879124e2465c4109181241a3fec3a55271a2121dfc64580a10f0146063bf910919161e0401c80a123023bf2884cffb1c521e443c284770efa442493887510e9e1a8c90690209c831e440da82a91f8638ac74f820100521e727e6c77d0f0200e40af87870f221a8c34f8fcd1c821a548ca879303420664083810902e648bc6b781b521ae3c9495a8d89190e45540158e9b04563fbc1558e9f1d46319c63e8c3d190248b2884ce2922121e647fd878508ee1df40af87870f2239440d088210ed61dd43a5879b241a453411992449ca31e1423b877d08e246d472888210e953946906881d0ed61e6c728878101424532728c791046648343bf8785248a0f0c97186330c4618d473780a5013e133c7c1879320421e24791803f036a0b0c102802b21da3aac06b80cd1f863922884cffb1c521e448848e510efa412c3c087730142465e3c090d124e21d3c6db8793241a487c8cb4e518ee63fec71487911ca21ed493887510e9e1a8c9068f049ca33d047288784a2131e147a084770efa46d47fd8e50a707133c8864e518ee63944938938325cd322e64587849c534ed43bf8eff276a1dcc3cc4c8b878643429a8c7890a9a4d4289bd00d0a7e3f7280fc3c90efa395c80f9136a72f1c7c3a64f6f9ade1bb43cd53159cde3c8a81bc78508da40da8c3c789099e32dc75a4ded8142095c73b4dfb9bf637b26e7cdf300264182723c41d0f11407e2508782a2c30f243be83cf07860eec6db80391cee4584792525995a22b8c5728ad524b22b2a8f4ce5521cd40467a490111ad54bce8509005171e4bca9dad3b502c2057c3c391e9241a1dfc718877d1fca1e1425f878306ea407c3c080390142435c73b8efd1cea434426791b50f123dec2638e471b9d407e3bf86230c663d247c19302a3d305849da877f1c621df40af878723823f943c284bf0f061a041ba91e90f0200e480f80a1256a461c3bb8775229a095412b87930e964c547b78f49272e3e0c6b58fc51b0636dc7d38f2500d61e24267871f1cb235bc379932ca29b1e0401c914d0f09461e3bf83750d0212fc3c18781256a02848c38e310efa00e43a987491ff6322c0c182571dfa435c625805b258b01bc7b18d6905d238d2645c785097e1e0c3c08789099e095c73a5187a30e1e028a6cefd21ae39d4625805b099e45340378788a30f1dfc25f87830d020dd48c3501f8efe12fc3c187810d020dd43cd91878ed6461c3a492b59e824ad28c3c77f1c621df43c284bf0f0600e48e0918721a2028412b8e76a30f1a048da84791e82461a8f4c161276a1dfc718877d02be1e1c3c284bf06ea0f0c97190d1236a47a498190d50a06142c2278f411fce37443cd901f19161e4c9628f830ed639aa645c783007e43ac35182c50ed61d228f4c15f0f0e1dfc1ba81610f0a0f0c9da84cb21a211e48e08fe51e9247a46458e291e46) (ReplayFast.packedGroup 6 0x34ca6e3d3230f121e143c581611f3a1e643bf85f71b8e1e6c0c18f4101423f72991cf41098e1e2c05090e0a0db1a0c33f912aa74f4e9c3cc523785ce0c429cdc1832736487491b879a9c3b1f7487d5363a6c63d42710c7990ce24a02960d2f5258238826e9c7990cf21b2478d506f9caa439284dcf110fb2439a7f9c785016a3fca70fce1f213541e683c906e9c4338846e95271a4e238726d2cda520d93f7e938906c9b4f369c4d44e0d9b4e269a72bce57134d423e8478e0c9c0b38147064e259c4a3f7a711ce232645365e6cb8f929c3b3874814506da0da40a270dce1b25f13ff67fe92f89c1338248b84efb9df61e22648cc911925377e6ef877ca61b4c343c45243a4861e0a63fcc7f18ad4a2e34d928aa27344e43c54f259e4a1dfa62ccc590f09397e72f8798a5e74bcc3bf5399830e4e62771cee30f3135166a28e5aa4a349443c54d479a8e4dda63dce6f18f546be73791ae989f483412e4e8387963a0a805d00b0efd48ce34d9232a1cb43943cc4c4b9896313a941d2830f01379e7488de6a6a718d49a94cd19362037c4d74db18f222b5c9158db09db3286c4d18ed8a28317bc6b5519399c6464a620cb79263a2dea741c5f31d0544e622791389e4b17dc86a4dc58efe402c86a85ef1f054aae697938ea21f443c9554fcd95c6496456b4e199c323f326c9c0e3227d385e9928d9d211942e68da849ea0471c5c8114cc9a1ea332485c4d73a186053c6b94e79a63e46ea76ecedd1fbd36466c88f929b2b42646ca8e791d2a385c7e68a1b215642946c98dc5159a42548448ec715a241f47928ded20d242745e88bcf214e1ad47aa92b91ffd37be5668ac7159e2b9456f8e7595b639d2805cfc510163c8a646cf171ded443e6c088e311ca443c669c3db1ad5391e6988f74a52724249498e4699cf42b47ff4f9b91f63e6a91fc79b0e4a48fa979c44b07ba432291fc79b0a9a3e8a7d4cfa91f2536d67678a1b213242ac6ca8e7915a241f48ca5067a0ce36d491f8af8a3f71e4c58191fa9db326e480f53259b1e4cc45708af715e24c9476c93231ba64bca6bfd1ed1afe46aa7edc7150d4e3dd27eccf831fb14ace3cc85eb256546563c48a53257242948ca4fa99d8636428acd15921494b5e96b911ca4d71b249354df99ae237e26acc67f0e254a1e16e8ebca5874c94707932325864a1a980c4bf0f054c36724930d1ad949ae33c86a524d54c361908fc6a4931e0c05d9248a4bf1c643a952078bce32fa703ce0722e147ee8fd907aa05b0afc796912ea2b342ac920c9b9203e286a700c61d1c0130fe3778d6a9bf338146fc503ba07642726fcd09d1bf240ee81d90a6a44f45c47038e09124a46969258d709da33b4499150ad9c0a37e296dd2db07921df4856879300760f0c6db91a4a5b7131c3c553af9cde115c870535fa6be1e228d2c0a123493cc638f8f30a29b12f43c54c879e82131c7ee52118e2e1d3a649cb030f26324c90891ed190d39468408fcaa45b3d8c1434c81936203544d74f3f8f260b0c0e08f3ea32b3ffc6c98f551b8a429c566909d2329319e60c91449cc31e6c3b68e60a50f374c8509005250d3a8e6c98dc5159a457a7f7cfcd1c2e38644e391cd1ffd321e83d9068a56b35a47b18227050d4656572915e9be71df48308df3001e00443ce515f9b1e2b849988e7595f639d26e7cdcf0ef946363c3918d1ad539d66da93269c8f391c6b552f59db2374a6adcfe31ab64bd279ad0991f97365473c52b9936246dc4d74dad921636b4484532f84d64cba80fce171f9939de84c90a51cd336546c98e791cd1443e47183e511c933d66c98dc49cd3371483d4ee7a16a060c7734e459c8e2422792ce951c2e3f3450d90ab2102365473c907b1b8a364c8b0d0a52146294c85391cd20773ffc7aa4ddd9bba1df2924c03921d54a56390861f0e954a3e3cd928f0dd64a526f6cd8f15c24cc457a932515e24c8c76c90a11ba62e3c8028b8d1ebb2f7484b50ada15a3d746f68e109ebb3d7485692490f3640ec70887730f321ddc0c18789030e1e1c267900d01420f243be83c3079e36dc01c91611e4a3ba489d8e450e5a48747348f8319ea3b246ad8d6f08f2443c7a09370a07742b47ae92490f36060c3c481870f0e133c34f900d01420f3c1dd93211ad639a47c18d831d92356c81d8e771c2140ee3c483c31b6e4834128903b272e13c436b8d6f203e33d47928dad2275492634f90ad01421dac92487890e323fd473b8e10a49342b434f80a11eba05fc9248e771c2149263c3876b201a0f3c1dd903b1fea13ac8f18d6b1f064922856c4c70f15384625f8782a4931bbc7f153a98f3219fc9d44feb9fd64922998cfeb266145c68b88e10a2d745ac85651ada35a45c47f592b89db746b48b88edaa0d745c48355091a2e2424276ad1711da9387e8b58e1ea11f45c48474e05a2e238126c6cfeb1b19383e7f58e0ea0f345ac83c4d8f9fd6363a7fcd1711ff1400e8d6917120053b1e7f58ec6a12745c48d690929eab46b47aa5095a12a46b47e54e0ba35a42547054fcda35a28226e2cfeb156d374e8b58b2a9b4b36944e04da79b4e2652938cda513854be68d68a0aa05346b45064e799fd62ae27c9cfeb15754c8e8b58b2c9fbf45ac5974e579b4e264a7aecf5d0eee38bc7a08fdc9ebb3d7472b84bf0f054e465ee93909ebb3d746db83c304ae))) (q (q (ReplayFast.packedGroup 6 0x389c3b98f9d1c79389e263878b01423d048705391a722389a7e7cfcf1c4d401e8038e269a7312fc3b98d390f0a131c3c5815b0f0e1dfc7c980a1253a496402f80590efa0db499a85f90be6451c3c892990f2649ac75492d58f361e2c33f8f411fba40347bc903525aa365698e82809ef31a9c35790509d53389c3c2925900b21df469c84c70f163e4c050877f266a17e43c8914725321e4c9358b0115ae17cc1b6805f00aa3aa494e878311f6056c3c38fb71bfe3ebc0b08c011456266c5458c171712284c7b18f87273e3c5c33f920d011602147bd8f811ef224944848fdd1ac2381c6b8900d03063964828898f0f1239e435789a322d23f3c6ca8e14a66b1e1469c84c70f16056c3c38161266a1e6c33f8dc8a66b1e14263878b24b2028494e89c91c4e1e1469c84c70f161dfc0ad87871b6e01643be836d1f8a0f640b08e211ba6017c7c980551d522a2c509899b1f5e395c7ef8a23212a28ac83890831d8e23ec7db8dff1802028460b8b8917ba19fc6e4918b20a23f3c6c28e451a96385499a91ab20d23d047048fdd131e060c4d1878914a626fc95c92bf1d863ff44dc89251b22287c80f90ad1b69496671392591f26131c3c580a10f0a2a2c5098d391336056c3c38faf1cae27247ef8a23212a28ac83890831d8e1e0c47d877f1f6e37fc0b08c01182e2e2433f8f8925821b849598dc90f222b5c2f9914726c64ab413f828118821e4c580931d26424e44857878914aa46848e68ec31ae226f46c88e091ffa422c4c78a1f13463b3c4dc9099203e3f2c50d8ad121562b8c852906719ea2b3483d8db122d23ed47d353218f1602841a58f411fb93e26263878b01421e6c7c493211ea63d047ee4f899c4e1e1469c84c70f1605846008c171f9e38547c9879b1d824964050929d11f61dfc0ad87871f6e37fc7d78a2b13362a2c5c48a130bf217cc2f591470f222b5c13f929926c63e247c3920d0f262c046d68d7d1ae235ac7049169131e268c6ca81831e823f726cace5713923f7c5119071137e3ff450f8ecf20fe36445ee87830f12294c3a492bf21321b244928fcb215a2b446ca8ae319b14c863cd84c70f16028499081831e823f72990c4c71a721e143c5815b0f0e05846e9867f223a1b9c78d86cb01424a743c187890f0e1dfc9908d6b1cf23e0c26f8e5926da1c7c66b5259898e1e2c05087830f0a4a7478b8f7b1fba403469c867f02b61e1c3bf81611f0249643708dc90d4e1abc85d8e591ade447c8ce8f4d87e2488a92cce27098e1e143c580a1253a1e0c7bd8fdd1a72056c5158a1313361e1c7d78e5713923f7c511907111f61dfc7db8dff02c230045458c170f363f3c0c18e150f12294c9138ec3131e36444d189bf1ffa287c76790991f962b4492c879115ae0814571879316023d343c28d39098e1e2c3bf85eb0be619fc0508f7b1fba40340ad8787264235ac73c901d091a124c37c92ed26a647147be92690ef93d3669c8785098e1e2c0ad8a2b142627244cd87871f5e395c3bf8fb711f637fc7c980a10f064a7478b8f7b1fba060c3c49227131e268c4df8ffd143e3b3c5458fdf144641c45298ec31b223b0433f8f8117ba40340b08b891ba63c6c88e86cb0dce4a4c6ab8d71257e45a44928af9215a3b746ca52599c4e131c5458f930f1602843c18785253a3c5c7bd8fdd0f36060c5298d3902b628ac50989c913361e1c7d78e570efe3edc47d8dff0f12489c4c789a3137e3ff450f8ecf21323f2c7ef8a2320e23b0c6c881611802305c7e78e151d8219fc7c08bdd201a2e242fc8eff24b2374c88e86cb0dce4a4c6b88d57257e24947a690ad0f262c048b48d9519b32be476e4d578f121e1c6b584df1aad4c8699092bf1e9a1e4a6abc7890f0e1dfc6b58e791f0639646ab936d0e3e3362960c5f90d0a3722711cda31c4642845c792c11eb93a0e3bf8e831f0632fc79153639f260944116827e9a73131c7a08f46a55f17e43c852a1937a49c28d1c98f1b4d49a61b6926920a1314e6298ddc9f271dd43c28f930f324de48d14dbd857a0c7419b5361857a4d828d1cf41098e3d1a7fbc78502b63fda941c78b02b6493a944c787251235ba7c9c4c70f16028425f87831e82131c3c5867f0efe1e147c985f71c7a4a0c12b91a321c23f749b8929d1b7a056c806911d0e6a1e1c37386e10f36060c95087930b5a4abc3be80bb007243c491290c31d694abe3c9836d255e3de486a864f1a7232fa950c78320824a848da9362a5071e147c98e6f0efe1144941877d097e1e0c12b8f7ca5071dfc22b878b0cfe17dc3c28e6f06da12fc3c1929d25061e4c2d68f7b1f7e4ebc9b8815b223a1e1c6aa879324d618a4903d0511ac23de2941c77f097e1e0c2288e6f0f0a3e4c9418f41208204c49d752af8c3618947c192aea5832e349609004a71b3a049c652af8efe4abc9034d8f9b1e4cc27c9c4c70f1602843c58785253a1dfc7c987990cfe4e9c36585f720521e143c59323241a1874314921f1c861e4c04192a11b5e3dec7c1929b21c14c8e7c987990cfe4e9c36586c90f0a1e2c9918f4121c23f740ad900d1c021e1a814c4bf0f0538069cb8e011cb239e2816d02d0f25481e80592071ea13cb63c98f2d057e411a7c9c4c70f161e147a081611e8d456e8ad8fe29b8f3bcc38a8f96a6471e149918dc70f0e056c263878a9b8f131c6e34d338ada) (ReplayFast.packedGroup 6 0x4d3270ece1d227d3db66d48f878f2618d486d51578f0218cc1e290da9da71e043118ed29f73350c86e51fda3fa1e227c2cd2925ed3ece7d987829fd31e0c01f8fe8a3631e041c991b09c43452486e4d0b8f02342c68783b725c1398e3198e629ba70e441e08f38a0a310242148f4921a53f365688fcc9ac31a8c350869f0f061e4c7bfce49007e44ba67dc78306ea1e441b6877d241a18d481087930586490c6ad4d038d461a8434f93a299371e1423c8c9aa697188c80691e3201e060c9a5879a9a63348c69590d2999f333c6b58d3125c1333e6918d2b21913f0626c91029a6746d48754e839caa4e3a628c5ad0c9d469e1b6802b0ef939ae3cd84d109a63bcc735520781ae3e426b9d3750a0142ee748912121a1377e8b78f749dfb035c8764f81a24244326fbcdf705c9356e1b683750efa1e440158dc09cc326e485689a49ccf399c8944ddb9caa13642678ddb1cc1339e85590a9145a3d547d78ce69acf1e1c2678d411ace3e0c6ad8d6ea327451c6ba8fc49dcf3b9c3cd524d89ae49326a8d1471aea435266ac7590f3546f638e8752a5ab478c3a94c698f06010c93e8c6924d702dc0608d6ca2673a3c899530b9caa0bac7f1930b1cb94e7e9cf877ea0570c5c19b4c6998d21e0a74cce990f253fc62d48ff09efb3fec18b875098d3010c8768c6921d5480e9018798a3874a643c94eb79d6e392272ece5d0f0d4e7e86488051e454bb674886cd22554ab6245836924454e0e26b8fd0a03734bc80d4fd79fae1e2294ecf930f32131c3bf92db253a3d049c1529d8efe1e0c263929d0f323e4c36687731dfe4ea433f8f2b1e361e4495687930be6451c69387731f264b6c3c586cd25da4e7c13f91c3206a13340ad8d551fba1e1c8068e710dc21e243cd84cf04da1404236847908ee124c6b7877d23763df42099106a53b4a743c5501b99ba35aa726c7490ea6393419b53838f161b348708fdd1ce21f6c3c493830f0d3d1e267910ca0bb1b9c2698d6a9f271e147c98799098e1e2c0508f4126e14926162874ca6f344ac64f9056a66f1a0499b906c9a731dfc1ec83b91e45489e7c18f229f2719fc7a08f93244e451c69c82570f0a4de49248e4d20ba1e6c3b784c70f163d1c050815b050a3f743c3901b201a40aa82ed2270f0a4de43bf85f90f22017c7c980551a72095c76f80a1098e1e2a924d249244e1e149bc877f0bf21e442f980590efa017c7a08f93228e34e412b83370ee61a8c82e84c70f163d1c05093a102b61e4c3c3836d24d64b5282ecf931a72095c3c2922726f21dfc2fc879100aa017c76f80a1098e1e2a924c78526f23d0409b84c71e8d4de67a08f93244e451c69c82570f0a131c3c58f4701424de40ad877f050a3f743c385f90be64e8480687910f26492472683410f361dbc3708f4f20ba4e3c74886af0d4e190498e916f1f0646f48668cd52322354424b81b9232549263c284c70f163e4c7a08f47097e1e0c9138d3901421dfc9d0879309963f74806914704ae09fc78b815b0f0e4de434f9249066e1dcc16082bd1f023bf48788ddf0f361b8435390bb1ae5377e80692271a7202843bf93a10306377a77ec79301ea02d405d8efd1ada1df431a8d8906da49ac9034ddf9a723e4c91391471d96095c9ce877f0bf21e4413f8f170bd617cc3c3878521e2377c86191a718a2403c7c18d6b076e3c8a628c7930efe17e43c885eb228e1e1477e8f7d18a236a43be8edf1d0643346888d32a34f1e1469c90f121863e4c12b9227228e4e7476585f90f22377c3c4827f1e2e17ac2f9878707de0fcc88a84930916469c65b84491f8244ec6678d0319f5469e7c99227228e34e412b87851dfa31448d38ebf1dbd4926263878b0f0a3d047a3815b0f0e4de47488f4f0f36489c3c28d391f263d04263877f0bf21e2c7a384bf0be617ac09982df0f0602849d087930f22451c12b827f1e2e4de49ce8ecb1dbe377c6be8d6b0ee61e2c3c28f4702b61e1c0998e911f02480474887830662187c87592491efe1df46b08e7320a137263b48dc8a44f12fc913501b8f0a098c133901aa02335ac1e29010a573312c04b4ddf86da1df401c8ddf012d389e70a8fcea44f1dcc263878b0f0a489c7ce8785098e1e2c3c18e2725723e4c0508d3904ae1dfc913816102b61e1c6e98e210506372478d911d0f361b2c39a86e71f0a09b47a08fdd201a060c1a08789066e0b0416287931f721df41b6915720a23e1c6be8d6b1eda441a7dcc7830f0a02ec7dc918f21e1489e3c580a11e82438295cc7731f261e1469c84c70f061e2c050867f1e2e095c7bd937121c2056c3c38dc90f364ae402f805500b204c476f877d20824a143c952b9898e2a2c7c9878b01421e1469c87831e2e4a747bd8fdd21c2056c3c393710cfe1dfc6e4879b0306294c5158a131392266c7d78e571fbe288c8388ec31b2244743728f1b0d921e2495c89bd1ffa287c76790991f962b4447d8fb71bfe489c4c789a31372407c50d90ab214a33d45668ae5212a4224763907d0d961b9c9498d711d823f3c39a900d1802389c5c48bdd1f7e355c79d82c1058a35fc3c98b0122d241ec57c90691dba427c8468d9d264a42748538f551ffe42b44928cb7201e4b3426e90309e77060c7c980a10f06095c3c283371e760d043be917706da41443c88d611ac63e3c91292cc9c4f131c3c58d390f0a)) (q (ReplayFast.packedGroup 6 0x19fc78d9147248a17ac26393a523060f043be8f411fba340c96a53a5898e056c3cc8773274a1e6c9d4929d0f023bfc3c8867f1e36451c92285eb0be63cac9d385050a123d047ee81830f124b8465b91bb07ea442c39090b91b524b9c3a953a78f324ea43b9867f1e364a7477f8791274a131c0ad93a71e5e1e6c3c09147248a17ac2f9867f0ee63d0425f84cb1fba40340c18789201e46ec9708cb71f0635ac8eb84930892442c75a8d65220644ec6be87491b523fec8248cfd1f164e8487990350f261af49ab90f9217e06f41388f651ec60cc4866529da75212fc94e53a9a75212fc3c153a98342066c73787990ee63bfc3c8867f27523c6c795914726ba0284052809f0f023c543c2815b0f0e4e943cd8db51b6e460c1e08d850c461df405d8d030e921d4c7dc904f0e4236a47f68f3304ee09cc62592b503723afa6dac7990ee63c543c2815b0f0e4e943cd867f1e3602843c093a9013e02942f9935d228e06840cd8e6f1dfe1e448e4912521b64b848ee8f33024e3c2c7fd904f0e9d3cce3c48da90f321dcc78d91471e561e4497387491e663df46da827704e6476c78592d9227a1df409580d71c9a44cc7de51c9a41a188c31a8e631ad61e4c7918d7d040a3d148d3836d256a1df40dc80610176472278ac7990ee619fc78d80a10f0217cc9ae8f2b0342066c7378eff0f220f0c669815b027204b409a878724063c5428092cf242e1df434a92290c6a398c3c98f23007e4a7a914c781224a4b8491491dd209e3c2a78ac7810ee6411478a905d1b523fec827862325ce1d32669c0a10f020f0c2f9935d034239bc3b98c8b221a46d48228da925ce3c843118d6b19ba126c7914f21a24a1d4c6708f209e2b1e04786905d23ba188c892536d99ea39d29c3c69b1add39867679087145a286c7d78e61203d463e073913ca233448488c526386da488a9d2c7990dc24e9276cce051db2339a654cea91ae1495e5168a2b24ae32f266cc06119b21df291ec7992256405491e4da394aa1e248e68da5144641c47618d911cae26f47fe91a5203e288476790991f963f3450d90ab214a33d45668d9b15f62b1c56d8af71c4a382c7628ec715a241f473a879316023b448508b8f1eba2e3480292f515e2368c6548e0f207642b46b89263121544ce1648fc3193a38aa799cf2b1fda3ccc18b8750a3331a7c7f487929e9b0aa46ad4ced99da1e7a9abc77d08fa15ac9ab4ca58f221e1411680611c563fcc6524f998f0a015c7cc4efd8f0600d477e519d8f0e19fc7798dc9090a46747a6919899a31e6c7a084bb20861e1c7c183df07ba1c5c7ea879f0c7e3dd26d6c77f1b6e0db47918781259617ac7c785f31e8236b49a0879319b21e6c3c187731f6633446da86a3058644cc8c79387098e1e2a9c3c10d0efe36dc3b993870f02056c0bf936d1e2a188c66951338f1232dc38c92bf0ea2337436491329b5b3d043bf87730f0e36dc978938706da3c8a66cccd9098e1e2a66cccd90f0e061c6d6901899af34bc68d536d8f0e36dc3b987810efe449486d8db519a21a8c749874d1ff6350c8ef85eb25954e1e3c08e631f1e44946da8cd10d463a4c9c3874c99b336dc978877f1b5a1e04965836d0be63c8c73192e10f12060c80c4dad8f0636dc9a087930ee61e043bf81290262056c3c392cb06da4bc469c85f31e4635ac731912525c241346a191dd0f12060c78583170e9a3d049734fa78f16061c0ad90e89f6b366c8af8e75213a429c7aa8fff136226bc06e80cf1f214c8673780a125961e026b2cd651d694d8e6d4803f1c261e4a683cd091a0e1dfc8c190d49a8b351490b52b3a39e1e42960d09d2006492c52a4fb99f721d4a9c2c78107324e127c4cd6b1cff34f46a18e7e9b6b33449b3c39126cd33466d4839121d5482e9058cd10f054e969d287989d53242c8ee89089d271b2c3198748a48339d483452118c46484266acb7b1d8233528d2cdff1c0e263c4d189b91d2a473485691a50f11420684c908114a642ac8e692409ceb2b3c5638ae31ce939a672b8dff1c0e263c4d189bf24e2288c8388e1b143e3b3c83f8d91203e286c8559081252639a26cdcae115be4df45634d999b32366c7494c419d8231043cd53358e4e3ad292ccd71215a1e248e68a55207642744e490a7072241848494e3d8f123f0497086231ad53f063c48cdf1b6632dc7e04ea3a1863d7a93acd69242a046c93a51f7a3ee1e1a81dc78914aa473481d50a3a13a428c7514f038f2608147815225849e365289cc54122714b1e3be87930b461a7c2bc8f7321ea36a496390c69c431e048e88e20a3070edc8c1536986ea4da28b1cca71c553db60dc822d1f61384e70987809e071e4c1298f029bf337fc7038e0d137a3ff450f8ecf21323f2c4c789a31372407c50d90ab214a33d45668da5144641c47618d91212a3b147638ad120fa3f348338db122be4c5c6fc518f8f061e04724918f1eda43b29c5cd0927154afe95f875122c61d327c7d15725ed384e65b8e12a0631dfc7a0849b22ba3c8c86a91571f094ca62399328a64b48343158287219631f46449214a13f17a41f09302a0f71e043bf877d0782436c68e8f389e77058489552eb88523c8c86a8d1325d5347679190d51a3a4bae69492ea9aaf1ee471c5293a14a458452a91a52159463e7248fb2a6831e0431a9340a6c309249b0534d8c6a) (ReplayFast.packedGroup 6 0x1e1c36c92171f061cc439a8161206e1b5c883900d030648749878f6f223d441e0508c86a42f1dfc69091e31a8644940508c869a434a746908db713363a4496d878514263e4c0b0815b1f3a131c84a878112461e6460088fb0f0e28ac545880907821b243b98faf1f6e1df472b8dff1c0e263c4d189bf24e2288c83890831d8e485c05d91a521e2386c8618a1f1d9e41fc6c8918b1a1a188c7548d71215a441c38b871d0e4234ec69f91e31a863fec39a8fcf1cb21e2452a8aed21ba305c8e68f99213238547ff8fcb1c323f345688a1b20fa42ac8528cf5159a4ce437c83eb22214ce63cd862302c21e643b984c71516056c51587871f3a4a744cd8e91223a4ce47b18fb115f2366c57a8e2516f61e4c5808399139240ec6c7916b1bda31445c45107a5b63e4c3c0878502c23e740ad87870f321dcc8c586231b6e4a7474883c10efa485c05d90f121860edc4048d21220e37243cd8cc7207e0c5c0b8874d0d461a848cc503f8f0a02ec94e8e911f3240fc7c9878121e2430c0b087991f3a056c3c38dc90f363b4c3b9911d1caa188c99c92d91ec6416c3c98fb1837e09347d88275190d416e3cd878501763e647b187730d3e1d3412783371b7a0b047de905b193a321c7f882771949331e3c086231a1a1df43cc87730f12403c66393630a96452c2a492d70f22469c9b492c720a93b4e8068ed2a67339543cd8fed26723b4e0c1900ea20f4b6c7c987810f0a05847ce815b0f0e1e643b9918b0c4634346db929d1d220f043be9217017643c486186c91012348437c85f907d644447f18791091612248eb8e59201a1d348278f41097e132c8838ed321ba47746a091d1227a3ddc8df5107817636a421390bf21da0b147bb87930afe0e2488391bf19d9462e96d8f930f020edc3cc91830bd6462a90bc4bf0f054a7694e81610f0a1dfc90b92db87864b6a90bd217188d31566d480390f0218ac99d4c47988e315494e81610f0a1dfc64584710f06057c3c3910d099e1e2488484d508f246d4718877d23824d7c9ad92c503321e6c01f921b254e3da47798793066a45ec7df5217a53a4ed43c8823302c21dfc718877d0f0a322c2388783188e3c9c62a815f0f0e443426787891c92362490b93a91b5200e4072803f0f02486c3c9924520664cfc86d921d1fcd4ea694e815f0f0e05843c2910d099e1e243bf8e310efa4ed43c88c8b08e21e0c6238f271c92035c066823318aa44249d491b51c9e1dac3ba921b0f36066408480e71dc63c34997833318963b7a727d29d02c21e143bf8c8b08e2311c0af87872382443426787891c621df49da87910f063c9c7248d89270e08cc62a93a908f23d047278331058a0cd4771879322f64ec43cd4c47a53a05843c2877f191611c43c1815f0f0e44342679109236a38c43be8c17188e435c74c92c5a1da06649af50d7807200fc3c093530f253a6694e93b50f2205843c2877f191611c40af8787221a133c3c48e99098e305c6238c551c621df41198f41254e3f9c3a48169241a491486b4c4798aa4a740b087850efe322c238878302be1e1c88684cf0f1244248e68a552752300c8e08479235627248da8e311f6e3ebc47d899b145628449da876b0eea1ddc90d879b1f9e2e2454581990212041c7608e1526be3c345ee9069188e0394073932f258a1e044918df8a65f1e4469a82330f361df40dc8c3d265e45dc71a8c7305ce3ada61ec77d0f2200a48918c3d1d3d3a6694e81610efe322c24d8e989a6b0aa41558e48a54f1a8c34f92a69a331d4468c87489d33315494e81610f0a1dfc645815f0f0e4434267878921aa3c8c6948f411d32486c35187510e9234d46898f82a4371dac3bb921a98ab4a740b087850efe322c238878302be1e1c88684cf22124ea4718877d276a066c0d0935f1e1a31546c692029d3311c43c18f0722ba3e3a68ccd131a31363694e81610f0a1dfc64584710f061e24718877d236a068477e81a315164ea4601815f0f0e470423c91ab13923edc7d788fb276a2b5c3c8899b145628441808305060636342388783019a46d43c880a1014a1e0474c8e491b123b8c72092170f361e4c38a90329d333c9c0dd93531d3136363c480cd14aa395c8e689bd1ffa287c76790991f963f7c511909520e2420c7618d8d1b2e422c3b587751c5e1e6c7e78b890f02248c17380a51d8246947248f91203e3c9c5658a1b182e2f7456f90ab1c2a42949b69068a40711c43c184cf0f123c3462a935f01a203348da8efd0f22480c3b5879b1c7e38d4635827704ea02943ce9133005239240dd90c0a40739bc901849b1e454a9e9538792a40711c43c19203228e4ccc0508780a66739bc3bf80811cc640c4351874906624ccc7de52039cde126c86a53a9a53a05843c2877f1916057c3c387730cfe4ea427292031cde334c864850b0e25322e3c28c8b25b64342901d29d02c21e140af87870efe4ea426787891ce2321a9d4c7851d0a4b8c96dd2db0f014a7694e877ea70f1a549c3529da53a1e049d487990ee63bfc3c8867f1e36451c92292030f0e056c3ed87852162322c82583c30efa44349d286a30d3e1e4c7a092a6a74b1e642f585f30f023c842278f411fcd480e9d4929d0f021e643b98eff0f2219fc78d9147248a17ac2f99203274a1dcc3c28c8b1fca485c6b5869523794e969d4929d0f021e643b98eff0f22))))) (q (q (q (ReplayFast.packedGroup 6 0x11448bd90fb0d9a1e649da8791046639bc0af878702c21b5c36c8eeb0d3e1e6c81c8717204640d49128f749dd74a74366879902be1e1c3bf8d2102c2485c864917b18b21e247378183190d45ee90b877f1a42126c7e250098efa06d401f824d201235a287dd217253a1dfc69087811f8a0db43be91c30d9a1e640b0815f0f0e40dc9da87910db23b3487d86a30d421a7c9c387310f0636248bd9020a1f74a74366879902be1e1c0b0877f1a42409c62c93b50f22485c864878108a208cc7e2836d0efa39bc8d386d91d223c6487d90e71dd640d48968ef704fe0a040dc8ca7189e377c3cd4c4f8f12060c6434ca79906329c72a8d83253a1b343cc92170efe3484864816102be1e1c81b86d70e6a313c12f8dab1bd209b487f8573243a35ba775d2170efe34848648e6f253a1b343cc815f0f0e1dfc690816118b21e2436b90390f36060c64350fba53a1b343cc815f0f0e1dfc690816118b21e247e891c3206e1b5c18190fb20723bac773879b0e9a060c95150fba53a1b343cc93b50f220aa490b877f1a4243243c084511e321e4c0af878702c23f4426a8c590f1208cc2248e6f1f8a0dac8e186d71f7e12fc25d8e470b461e0c8bd9055229234d47fd910b082243ea78cd29d0d9a1e640af87870efe34840b08c590f124ed43c88233242e3f141b6877d1ab60aa41558f41097e490a773cffb253a1b343cc81610efe34840af8787206e1b5c81c8ee71e31470e90b929d0d9a1e649da879102be1e1c36c877f1a42470c3c086231cc64e248c98e6f2489470e94e92170d9a1e649da879102be1e1c36c877f1a4208cc05091c3204a0f6474b502589363f128e1d29d0d9a1e649da8791046602843a0920d242e057c3c381610dae1b643bf8d2118b2409c3c48e972192192c7234e9787c23e0c74b861f238546068c0877e9e0f12549965217a53a485c3a287330e8248348a386cd0f324ed43c8815f0f0e058436b877f1a423d0425f8f0718b2409c3c490251c8e02843c08fc9262a1e4c7a68cfa9c8f09fc643903503064aee81c879a9e0f4a7425f8f41242e1ccc8a386cd0f324ed43c8815f0f0e058436b86d90efe348474891b508ee124c273849b0efa4c543c08f0725760aa477190e70f36395481c8e4726594c563bf92451cc64c5295dc7830f0e1dfc01c90ed25761e2488a879305863a3c8b692cd226e34dc7379226a22b1e1c30f8f83014244dc88a52bb8f061e646348d350f26439c30f92baa42f4a74366879902c21dfc690815f0f0e40dc9da87910dae485c6a48e591ade362425f8d551e8245ec91184770efa392c953874c9c974a7423b877d09ce46d47a087830d9a1e649da879102be1b643bf83351e4e4b447838e4b235e1e0477d8c86a2f73d043c1836d09361df462c878924fa1e4c34f874d066a3c9c7248f68a4fb1e0c01f927d24d643ac97392489aab4a7436b86cd0f32057c3c38d490efe12fc72c9217276a1e446aa874d0d3e1a8c3c1917b244611dc810877ca2f71e0c1b690210ef9355694e86d70d9a1e640af87871a9205843bf8d21206e12fc3c193b50f221b647488743209e0cdc16287930976132c6aa8fbf0b4645ec73780a10f02436c89283891cf63c8c1b591d11a7539ee1ef83dd229135563c39037097e1e0c81c879b0f0e39646b78d5523c21acc3588d89066e0b147de87931cf6444499683ef07be0f742658e21190d352690b9147253a1b343cc93b50f22057c3c381610dae1b643bf8d211d22352434a874d209e3d0425f84c70f063c3419b82c1058a1e4c8188d631bf631647e8878926be03a47248ee30f3640e47ca4dfb8e9a12fc3c18c87066e0b143c984cb0976057c3c3877f236a126c79183df07ba3e0c6fd8f958f061d3419b82c50f263efc78b85ad1f2937ee3548e21814238826b1c2c50f261e649da879102be1e1c0b0900d033645ec7df90391ac61e6c77181831f7a39ec88d5031a28e1e64737880b07de45ec7ee8fbf206240e42ff879b0c0237ec7644f0da42e1a543a6929d098e3d048a386cd0f324ed43c8815f0f0e058436b86d90efe34847868257049e1e049b28e6f07de3f9c8069031230e060c3cd9039206a36547ba5031a01a349c7649016a6cb485c34a874d04ae1e041278335253a12fc3c186cd0f324ed43c8904f228e057c3c381610efe34849b29031224a360c1f08d2718b23f4479184d5092e47f4806911e9e1b485c34a874d066a4a743668799276a1e4482791470efe179c405825726cb4a7425f87831e821b343cc93b50f22057c3c381610db21dfc6908e910f024d94818912523ba4e043c48fd11e1a411c9cd8d3521cd3e563a693b50f223e548838e6f0342028488290db1eee36a487651079f2a0cdc73780a1058a436c3c9858b1f7d485e90b84bf0f05485e94e86d70d9a1e643bf815f0f0e485c73783f507de487472c922309ce44548068c86a43b39bc90e8c869edf3924073925aa42f4a7439891470d9a1e640b0877f1a42057c3c39037276a1e4436b86d91d22485c7c18f23234e0db43be8f6f0f12441c3c0912521b633146d48d3b1b161c546af879b1dc649ac3c88f41097e43b469a8e491f7e06ec6464d3b86e60dac3c38f83245e39646b78d3b265a447c2738ceb24ba12ec3cf8d250d62440269dcd27093649727b7c78709363162883d29d0efe3484366879902be) (q (ReplayFast.packedGroup 6 0x28ac508899b2076457c5ee9068a3a34a743668799276a2b5c90b877715160584508899b02be1e1c7d78e5711f61dfc7db8dff1ae238244c789a3137e49c45119095145641c48418ec7124642b474a8e1b143e3b3c83f8d9121161e046fc876b0f361dd476087910466300c39e8c171f9e38545c4873b0dae348481b91ab0db234448e88f232192436c89292e106d60db42ff8cc514aa180c84c8df51f9637ac7e6906120d6386450d90ab214a33d45668e1d24b2457c5ee90689c3b12fc3c151d19cde321a6fccdf91cde321a722ce4523a137e694e86cd0f32057c3c381610efe34846fc83f11c3a11c49ac8fd09c3b4a743bf86cd0f32057c3c383e10db238748d0929d0d9a1e640af8a2b02c228444e4899b0f0e3ebc47d86d90efe3edc1f08ca9131e268c3c18e1d239a26e480f8a1b2156485c3bb8a8b1cae26fc9388a2320e23ff450f8ecf20fe36448408fcb1f9a4ed456b909521063b1c8458d710f221dac3cd87751d82300c39e8c171f9e38545c4873b0dae348481b91ab190e38bc052809f0f02248c97090ad2526295467a8acd1f6a2f748344e1da53a1b343cc921702be1e1c36c877f07c21cec690878925c238bc6434df98efe348486a849b1bf146868d091d19d521e02654cdff1c0e382465489249bf34a7471b877d0efe348486a83730d9a1e640af87870db23e0c1f083df276a1e4490b876b0f363a443ba82331dc63b04601873d182e3f3c70a877715162e2439d86d702c240dc8d58fb71f5e28ac50888fb133631647e8878914aa135425f87831392473425d8c8717ba38bc052809f20d21e0449190db224a37e46d491dd23a206e470e8cb91af634d406680d724d630f43ce5217a53a1b343cc93b50f22057c3c381610dae1b643bf8d211d22485c8bd83e118aa31647e884d52302142c281877d1cd6465c9ad91c3097e1e0a8e1c7890f323c9c72482331dc5465e94e86cd0f32057c3c3917b02c21dfc6908c551fa2140c1f086d70db2142c735850723c2485c8cb83ed23021df462c87891f06470c81b8eeb1ade12fc6c48f41190e358434f873124fa1e4a6b0cf830e9a02846a1912498ab4a743bf86cd0f32057c3c386d922f63e0c6c291c302c234849da87910dae46d423884770f061df462a82331ac2131c01c80a125321e4c34f939d0e9a478c2668fdca73b08cc3be825704fe40d481c879b273a455495c8eaf1dbd358624d929d0efe1b343cc815f0f0e1b648bd8f831ac2350c23b877d08e2470c820874d1e824a9a820d217253a1dfc69086cd0f32057c3c390d51cde1b648bd8f831ac2350c82093b50f223154119847102c240dc36b87431a8239646b78d891c96391a6a0d29d0e8635843c084210efe113473786cd0f32057c3c386d922f63e0c2078d4107c247747328d431a424ed43c891c308e211dc3be9041262208cc3c192d1007e1e4c7e99167257a1aac19791051ee249b2968d29d0e86131c737877f0d9a1e640af87870db245ec7c18d611a821e041f091dd1a863a4469086d7276a1e440b091c308e211dc3be91b520824c44119878325a206647b7912f065a44f27b7c7991ede036c95d4d61a0821e043bf91c308e211dc3be87831a4244948298e6f1ac236fa95dcee325764412968d29d0e6a1d0c748877f0dae1b343cc93b50f2211c423b877d04661e0c6908fdd25a20cd46b14d61a53a1d0c3bf86d70d9a1e649da879102be1e1c23b877d18aa08cc0b08d211e82391c19a92d09b7f4a743bf86d90d9a1e640af878722f63e0c8da84e71e82321c973934a9dd71a5477553118f021e0c8da877f07c2131c9708cb71cde414c7a08fdd02da43b2820c781253a1dfc36c86cd0f32470c0af878722f60f847c184e71a421e2480792e1201a39bc6434c55a53a1dfc69086cd0f32057c3c386d922f63e0c1f091c3242e4ed43c88c550142410262ac77f08e21e0c23b877d18aa46d43c084512622449497091a71a86399411987890c9e36fc2d682a905561e4c74d8d612491410694e877f08e21e0c23b877d1a42315427391b50d9a1e640af87870db245ec7c191c3276a1e440b086d7190e40340cc91e325ce43b43a690411e4e1e4c8b685ad03064aec7df517ba42e1dfc6908fc509364a743668799276a1e44119929d0d9a1e640af87870efe34840b08c590f12485c8bd90fb0d3e432473793b50f221b5c63490271fea391a813d29d0d9a1e640af878702c21dfc6908c590f12409c87d869f242e432473791c30db21cd461f8c8698d34a74366879902be1e1c0b0877f1a4231643c4902721f61a7c90b90c91cde470c36c8c690e6a321c61fc787201a4c3c0c191e3223e30fc3cd4c69a42e1dfc690917b1f8a0db43be90fb0d3e31a48e1874d04ae3c22634c0391c213c2687d869f23861d3490b929d0efe348486484510d9a1e640af878702c231643c48e6f206e1b5c7488f41097e321c3c1900d03063c246b19238a1f74a743bf8d210d9a1e640b0815f0f0e45ec90b8fc506da1df48648e6f276a1e447488793046643ec62c8c690f1143ee3bf92171a42126c7e24c698f323d0425f8497190e31a480682a923d2447a8bdd17b21f63c643c950fba53a1b343cc815f0f0e1dfc6908161242e43243c0845122f631643c493b50f2208cc73786d70d3e43ec7234eeb8e3a1d3287dd29d0f02485c3bf8d212192) (ReplayFast.packedGroup 6 0x1b2c3b9903725e21e4495f914719f6436c93e8793071e1a7c05d912523ba36a497086f917122b5c4e48fb71f5e1b242638a8b145630044918a1311f6266c0cd81a1014a027c77e90ed019a3e4493b8c171f923fec78590c3238e3f8c8888fcf19aa12246d18e14a4ef40dc94e877f1a42485c3c28f9302b61e1c0b087990d961dcc9788f370f224afc05d84bf0f02451c67d90db1b52068487680cd1dfa49dc93e87932592027c052819b1d223e6489291dd25c21be4364904f1f7a0cd47858fc3050e430c7158eab2222327464f81b91cb238fc7b1931d1fb549f68a392170f0a05843cc877f1a423cdc3c8927d234e0db4867527da06e485c3c280bb097e4a743bf8d211f26056c3c381610f321b2c3b992f11e6e1e4495f8e911f32284c2638a8b1f5e248c47d8fb70f023aa46b890ad1456266c4e4914719f64b8481d91251712395c6ff8e07131e268c4df91a51c36287c76790811f96407c50d90ab252633d45669271144641c483f8d91212a420c7638ad120fa3f346008f231b3e39946a18b7b22be49f40d08d03249249ca93ed147274209fc1408c17049a3d8c9c850cfa42e1e140b08799253a1dfc6908f370f2206d481b80bb0d963e4c3c0815b0f0e4bc425f8773257e33ec89291dd21b636a49708dc1219e3aac0948ca124fa09fc1408c8318fa402293ec19b03423c2c7fd927c99f71e443bf86351cc649143c98f23034208148d3836d1ab633ec3be8ca1036a3aaa95fc7810efe1e249708cb70e821ccc3a286230c564afc9c484df228e4d448e4879aa06f12fc3c14fdb9fb61e6a90bd29d0d9a1e649da8791242e08cc3b5879b0e5a208439d81610efe34840af8787206e1b5c36c8e911c1240340cc81831dd21e242678c59223646d42388477199a359c3c1877d23d23ecc87687931b5200e486d8f730f02112422685a31f5a3bea8f4c7870f12133c88d879922da12b415591e924cd382690b8e091c5e321a704ce091212242c6fc9217253a1b343cc81610efe34840af8787206e1b5c36c87811d5210442038ee3245e39646b786f32222139c91184bb0d8641542b891009dc74a743668799276a2b5c90b87771516057c5158161142242547048781249629548448ec713361e1c7d78e570efe348436c86d70e761cf43c8876b0f363a443ba82331dc637e47088789239a4a8451190711d863644845890b121201d47548d83262e101c208892311f63edc8d28ec11806305c7e78e151712208481b91ab1b16310c3c98b01188a3fac65e8f570efa373c0dc926b1ada361c101820917ba37cc83481071cd23f9c9c989c89eaf1e4c3c0847724c64ab49a18393091211347ab91650f3d361e47d91a50f2208cc545877f0556361c77b8bdd234e41a47918e691fce03cc4e44feba53a1dfc69086cd0f32485c39d87750ed61e6c9da87911d2208cc7718df91c12242436c86d702c2057c3c3873d1c221e049258ea91b064c5c485878900ea362c6218793188a2c0456b8777151628ac508909514aa4224763899b1f5e395c8e692a1144641c47618d91211626f447d8fb71bfe248c703898f13463b046018c171f9e38545c49037235642b47f58dca98871e249da879104661dfc102824d036209fc14391a91cde06840528f23209a469c1b68d5b0efa0aac69a926b1ada448c6318c5d18863f1c19f8d789c13485c7048e2f190d382690b877715164a74366879902c228444cd815f0f0e3ebc72b88fb0efe3edc6ff8d711c12263c4d189bf24e2288c84a8a2b20e2420c7638df9276a1e443b5879b1d221dd41198ee31d82300c39e8c171f9e38545c486d71a4240dc8d58ad70db2248c8568e951c36287c767907f1b22422c8e88f070f12295484c8fcb1f9a34b47e884d51fde286c85590a519ea2b346cd8bdd20d239d48af8ac1240a42746928d6f20be429c86491811b163ffc7aa90931fce1df44e389c91b9e49ac079925b261934b690b877715164a74366879902be28ac0b08a1113361e1c7d78e5711f61dfc7db8dff1c12263c4d189bf215a3a5470d8a1f1d9e348436c93b515ae1b5c81b91ab0eea2e24601873d182e1dac7e78e150f363b046fc8f0714aa42647e5878924e2288c84a907121063b1c83f8d91211611c42738d2d0f06272456091cd15963b6456f916119ea39d45ee90689e0f2a2c50887871f5e395c4df927114464254515907121063b1c74a8e1b143e3b3c83f8d912116133c62c84710f06272480f908114363f2c855916119ea2b346cd8d2d158239d45ee90689a5b34343bf8d251a5a3c1c7e251d1a53a1b343cc93b515ae485c3bb8a8b02c228444cd815f0f0e3ebc72b88fb0efe3edc6ff8d711c12263c4d189bf24e2288c84a8a2b20e2420c7638923215a3a5470d8a1f1d9e41fc6c8908b0f0237e43b5879b0eea3b043c8823318061cf460b8fcf1c2a2e2439688210e761b5c690903723561b6474891d11d9a35ac8da847108ee139c6be87831392407c8408a1b1f9642ac7e68ad122c233d45668d9b1bea4b8475c8cb71cde11242268da92206330c5ee90691cea2b0455f930b21ce07540e981d104fe0a048638c751ec54c2e51587871caa4c2c996848d1cb23eb48ca8cff0a4a46fa6fac9c90f06485c3b5879b0eea3b0494e86cd0f32300c39e8c171f9e38543bb8a8b17121b5c0b0877f1a42057c3c390372356))) (q (q (ReplayFast.packedGroup 6 0x322c742904519ba13646d48f230f120d6c3be81b51e0a00ac77b8eab192a328479e92429ab3432466e8d6b1a5e356280dce6f0cfa473c9cf901b0e253a2e90b8e8b0f1239c40d74e8ba42e06bc7e286330c4640347458787099e3acc687918d0efd3ace7458787099e39c48068fc50c66188c75991870a021c7c6a24e8b9ce2403490b8fc50c66188c315920d216a3a2c8bb8eb31f8235aa8bbc79b0ee6405c36f92350e2645dc8cd4dc9a42e131c0508dc91ef643826e4c4bf0f053f163c080a1242e131c7a090e0a57f32dc8bf4e59a1a233cc8864dc7890a371c72c5217a53a1dfc90b878502c2056c7ce87990f0e1b2c36492bf1cde3f143cd8dc9233a4034643519d8f321e1c3cd86e10ee646748fb8fa29f8b485c3c2815b0f0e05843cc87731f3a4afc94e877f1f8a0fd488e86e725020fb481b8d210efa02ec7c98781210218d473784bf0d921b2c7a08c87092e060c94b8789259a35ba7e2d037242e1e14690877d01763e4c3c090810c6a4afc73784bf253a05843cc86c90d96056c3c3877f1f8a1be42f583ef1e82321c8068183223e1e242468e59259b32dc38f9053259a46dc8764d21a42e3e4c3c090810c6a4a743bf92bf1cde1e140b087990d9634841b683931f8a442c2f58cb70f12060c6435081a42e3e4c3c0929d0efe4afc2288e6f0f0a05843cc87730d921b2c0ad87870f2642043be836d1f8a451c37c85eb0bf20fbc9d08e6d0f220814922827f049a3de47b18d7d1ad63bac72c911f201a321a7bcd2171f261e0494e877f257e11443c98e6f21021df41b68fc5228e1e140b087990bf21e44102827f049a39b437c87730d921b2c0ad87871f3a1e6c7bc931d2252403464350818f2642049b44fc5a57e39bc90b878502c21e643b9929d0d96056c3c38f930f023e743bf8d211b9244747e2879b1f06142c9385369a42e1e1481b80bb007e4afc73781610f324a74365815b0f0e3e4c3c08f9d0efe348474890f126d2430c7dd8dc91f8a1e6c7c192719da6321a7ddd2bf1cde485c3c281610f324a740ad877f1f76403464350818f2612fc90b8785206e3e4c3c0929d0efe4afc2288b891cde05842638a8b02b628ac509899b0f0e3ebc72b892311f63edc6ff8e07131e268c4df91a51c36287c76789c921023f2c80f8a1b21564a4c67a8acd24e2288c838907f1b223f3484a90831d8e2b4483e90670f321b2c600806100ae310475491470bf24e847368c171ec64e446d891fb24293aa690b8f930f024a743bf92bf08a21e140b087990d96018462084bf206e2f745c48e6f098e2a2c0ad8a2b1426266c3c38faf1cae248c47d8fb71bfe381c4c789a3137e49c45119071234a386c50f8ecf20fe364484a90831d8e27248408fcb15a241f480f8a1b21561dcc3648c011f3a4a046e4911d0f363f3c3738ea91ae242b497991951e8249cc16282c3182e35fc8e952f38306321a95fd2170f0a05843cc8773253a1b2c0ad87871f261e043bf8d21257e17dc31592f326763c948649125198a399432785a50976415295fd29d0efe348490b87851f26056c3c381610f321b2c3b9903725e23cdc3c892bf0f023e7467d8dc9259643249c4879b0efa398c0c1912525c247746a190cf0f261a7c7e483171e1604a481f50cfa42e1e140b0879902b61e1c94e877f1a424bc47c98cfb21923e3c6d490370f024b2c3be80bb0d964e246c28f370f2243548d3820526d2433c113921499f74a743bf8d21242e1e147c9815b0f0e05843cc86cb0ee640dc9788f370f224afc25f87811d22451c67d90db224a38943be836d2682367c3c98d43258e1d3435191d71e82457493152c7858a094c668d04f066d389694e92170f0a05843cc86cb1f261e040ad87870efe348497884bf1e6e1dcc81b8791257e451c67d912523ba436c6628da925c21be426380bb1c4a080c10282090f261a7c9a0838f099a3bf487684bb019a334496383f1092e447c888900d21863c2c7fd904f1f914b1e3c9869f02c21e640ad878725e247743b9877f1e46367c7328e7b1a8640bc9638fc90252413c7854cd18efe469c0148f230f3a0f8c668809f031a35da712d2170f0a4a743bf8d211f26056c3c381610f321b2c3b9903725e23cdc3c892bf1d2202ec7cc84c7151628ac509899b1f5e395c49188fb1f6e37fc703898f134626fc9388a2320e21e048d28e1b143e3b3c83f8d91097e27248408fcb1f9a407c50d90ab252633d45668d9b15f63aa46b890ad228e33ec970903b1b1e2bdc712912523ba2e2456b909521063b1c568907d180249f43c98b010d3e3b4493b87af234e3c8c6cf8e651b0a350c8b48b7b205e3f247348af12142413c97a8b8f17ba3c2c8028129171a3afc84b8d692456383c8318e1f171640046ce908d20ca45147e78c1b22fa366293bd2171f264a743bf8d210f0a1e040ad8787097e05843cc8f370d961dcc81b92f10f224afc8a38cfb21b649f43c9838f26821a7c05d912523ba331497092771e4633946cf83df1cca350c8178fc9209e3c2c09492c709761e7a93bd27d0f261a7c90b8785253a1dfc6908f9302b61e1c0b087990d961dcc81b92f11e6e1e4495f8781097e451c67d90db1b52449437c83f124ee09fc8e38fc9066a3d0485f51c79a8635ac6708497222149de94e877f07e20dac90b8f931a421e143c0815b0f0e12fc0b087991e6e) (ReplayFast.packedGroup 6 0x3362971d2e319b140fe9658cd8a19f4b2c66c50db9b92436a967d2cf19b1492e9258cd8a48b491466c51e79b92479a8d9cdc9236546b66f091ac9dab378476a4ff99bc23fe2801cde1200541166e49044a16342c466c5053a0a633627e4cfc919b140ce8198cd89dc33b8466c503da07a336265bccb719b141368268cd89e873d0c66c4f019b923c02772cee519b13bd66e48ef49de33bc466c4cfb870e3362662c38d19b13c961c48cd8a67718c466c51259b924492743ce8719b1442e6e4910aa3a7188466c5195900e3362979c39919b147ee3198cd8a723188c66c4ea98c6a3362620c62b19b13eee1c98cd8a4e30e4466c536988923362894c3c519b14c762288cd89ef310ac66c53a1889e3362966c80919b142061df8cd89f270edc66c4d218782336281bc3d119b1332e6e48ccaa503103466c4fa3880633628fbc41719b1321e2098cd8a33b102466c4f399b923ce28cdcdc921b53f063bf8f831e453a8e7518784a6ff1dfc1ba937ea71733646e48d0d271545de0bf84c721d135163cd86d7268e135c8cf52aba1923acc7f14e3d99b2372473183e125c14b7e36c900d25be38f28e4d1c90efd343e6878d312556434a687cd311a4e4e3a66dc62b19b14c169828cd89a2733646d4839921d939b66e490da9fff131c8745313898e1e2a70cd01f1c3227249898ffea2df45bc7364cd79b92335c8644e3d9b921e2497087331c793e1e6e48cd91b5200fc7c34de59b9233648da878322ba43ac86d803f1bc94bde6e48f231a524bdc68990da9f0b37247c24ce199c2336c8c852139b923af48758db724253ace8a38e911caa1be482b52439b92436c8ae90d09e7b372466c8ef50826367a650d2db1e6d3a3e33f8f2a9eb73d6c3cd4de19b92248a66ccdc90f013c7e6388f1ea5871e4456b922b258545060bf9234a0171dfc80590d519ba45028d4c50b0a064e3a718ce911c6135f61ef911e9def0db4791506fa446141c7914f5b9eb638d2781c793058a3c0a930d00d030e4784930906ea4df49bc791519f8ed6467a9c6d00d271935663c2815b1eb21ee47fb4dd39ba61e0280dc4c30f1532563c5818321d1386e7fe8e1b13924c4c4dc50c7a4fe35aa92fd35d24bd4afe95f8788a3eb3b5c8fa8f22a4ff49fc3c24edb8f16485c74650a3934a3ebc8564fcb89b2443284cc15f21c9382e73790ee9d871e1496d84faa123131c3cd818702b6437a6d3cda51b72381c6b88e051b4e26f47fe8a25212226944dc901f144242147618d911c163b147638fff1eaa287484390991f962b4483e8fcd1db2428c8488fff1eaa429c76d8faf1459388e7608b891c454b063b9935d0e9132f665e90ad1ffe3d5485392c0a3934b6c9bfd0d526fe3c8a8efc4cf1d45427e84f877ea67b1d2c410874ea46b3d040d75349a6923c6a8bac77f25e245d27adcf5b1ec53e067488f809daf39bc86a53378cfe4cdc3cc4d739ae64492729d20d1ca5371e3b58dc69faf136c7eb4f7fa4d63dfa976c77f25b635449764ded8f0a4b6c868526fa4de43526eccdd924ca4c32629cc4d18a5446674891189ae735cc7e85241a4823852642cb01190a2bac6f64f67a5b6140262cd2db18b137266e484c70f153f1696d877e9d3b261474e8986a0a32b346cd523f8f363bcc91f531b8f12153498d4e3d9c7a1e0269bc4231a6d44e689c878a9c8b34247224d379a6e414293ad2750f0940b681687829e5b3cb43c14f3b9e761e62926d24d0f093d3e7a78798a5d7108c975509ba1361e62722cd0d1c89468e7d791a29d1740342a090e89e9739bc2278f4aa6bb4d7474592171f8a1e447b384c721d13f169ae8e6f1d16485c7e284c721d13f167e287730cfe403431a87930c5608143bf86330c46483478d871304660a1c7be878702fe42d476b8789246a35ac8c18db321913df67be877e9ecf3f143bf8e6f0c66188c3b9867d0e263d9c3cd81870f0e3df6373918327113d9e806877f1cde18cc31186df0dc235ac8c18787273e05fc7b3535da42e131c8704e8b9d161e442fc877e9d17451c74587851f8a18cc31192451cde4d743bf8d6b23063df499e84bf0f054cf690b8fc50c66188c26390e9201a1dfc05d877d06da3c8c69c8cdd0f0e3f847b3d0b51b653df67e28623228e49149ae86350f261dfc8c18205239e39bc7458785242e1dcc25f87831efa36a487582c50ea23d9c85a87871cc63c8c1b691a70efa06d49924f67898e43a27bece8b0f0a12fc7e28623228e49149ae877f230639bc90b86331b921dcc8228f39196e47743c48fe1033e3df43cd8f671e164cf47af4f7d8c5618cc65b87890f06188c3bf9183248a39bc7be91df23921e1a992ceab0efa18d499290c69d173f1431a87930c66188c9068dc90ee63a2c737877f25b63254742901b0f2208146ac935d1dee35aa64acc951f8a3a2c3bf92db1cde485c31986231b921dcc6be90c927121e1c26392db0c6643a482190b51d0238f26becc951f8a3a2c3bf92db014a027c73786330c46451c9ae91cf1ad61e446be850109a613643c38789098e410a6becfc50efe4b6c90b8dc91afa39c426390e89afb13a48da862b241a18d43c98205050e18cc3118d6b1afa1e2471e8cb70e323ce489d879b1b5212bc8d48f630f063ecc87581b119b2033c1618de109063a3a64ad217201a15548744ef7a28e1e443bf92db0f26)) (q (ReplayFast.packedGroup 6 0x3c8c8fa91bb20864dd28c5cf4126a61e4c7a884bf0f061dfc263878b242e43847d38e6f0f0e462c3a486a323ae340c3be92fb1a66498a8c5cf511e821dfc263878b1f4e1e1c90b90e11cde398c8c58d211ded462e7a88f410efe131c3c584bf0f063e9c3c38e63242e43848c5914719ce43a4806931f1cde48049a987930efa02ec93990d7057e4e1c9cf8f230f22469c10292651b814e1e3c38db723064a446938fe2a31739bc3c38f51098e12fc3c18f410f16485c67393210efa340c3a491fb1f264e2298fc7872582475c681931f23761df42f99320a4031e1c263878b1e82485c8748ce70f32480433f92c12316362c9c38f1b23ae0fc494b4e0b898e479690b90e09ea3339c3c284c70f163d447a0877f1c524b6c6f68787221a49fc0af91e523f635ac70590ef269e491480690b5202e1e44740932a9c171dfc96d8e6f093647d28f2c4c70f163d443bf8e290f0e057c3c292db1e821d3c8f28e0b25d93d463cc8f51269235743a48ce70efe37b47618cf31a9a35bc8a98d529ea31e14840927ea693339c8fd8d6b0f3219fc9a452eda24a14a48864c7986ea31e2677d37f213e460a992d1b51ebd491611992449b831e440da8dc1264a0aac6774df1a1621dfa77fcd210efa3bfc7818790a2530b1493951ad971235c48568fb520d247b46408dcf1bc246b46c78e229f27131c7a090e925b636dc690877d0f0a02ec263878b1f26378c0b39291201a403a7c9d2db0f0a131c3c58d210efa02ec7a092cd1f2644a46db8d6b1be24bb43cc81612522378c7a8814f20e93d463c5816121d141d63c5900d20ea3f8c24b8d271ea14bb66f891291f2635ac96d8785098e1e2c690877d01763d046db85eb0dce4bb473c8c6102c2413480690e8a5db1e2c3c2815b1bc6053c8744c6189324472709d2f31c253c7e3bf90d51ea234bc8c14c8f9216242492580790f1144fe3cc82331e7548866b4921524413fde3c28789021a05fc7fb913f191e3c7a6e1cfaf1b85341e2f98d069cf339e440991109cf339e40ad92910a3d45b63c292db22d946e6285850f201d3d9e2678d731ecd34763bf91291f0634748c1518ba3061b9c2f590e3104a462a6c5c77f1f8217cc86a4d1d8bd64c0a9aac74b104a1d32826cdb725224632987d391190e442a8c6cf932252463262ccc590f093bbe777878aa2db1e142678e84a36746cc6e991fb196d4e0e96d939e9c2f3c0c3be4dc39b861e1a70ccfbb0f254d0e906825326861e4a74ace951c3141de6c7907698cf49c481b9045259d479e93891e699cf4e446734fc59f8a3542803cd431de941de57892f520ee2e3c83c90691c2a401c6338ec11c2d33c63c4878519e24e0a673c7210e9d495e4cd90ab24ae339a73ec6dd0dbe39f29bac7891d6a3a0465b53358f12321c99a4d1b9d02346a9a2d2e10f1135ce25f8d730e8a4d1490b9374a4c3354482b53758f064dd4930879326861df405d84f5233636a46b9934509de3a4436686d70e6a1e647a090191a2642fc80682c122da39246a893789ae74d1427a937524c21e4c6b984ef1d221b34754869f0f3205846a890571caa4064806930f21663d82930c78326ea13d427992611b523e1c8268f390efa4d5468e5261a4c21b343cc934502c21b5c6b984f31e82362c8dc9223209240628dcc77f0f061b343cc934502c24dd41b683750efa1e4485f80bb036a00ac8dc82bf1f66448c6308d6d05524bb26c5cf410efe1e0c3668799268a05849ba8d8b25be0db41ba877d0f2202ec0da802b23723ecc8918c611ada0aa497652df8d2a1dfc3668799268a058436c8d7326ea13d42778e9121aa3c8c8a38d292032415c759900d27364d2c96f8e5ca4c3131c3c592170f1649847a090e8a4c349843c182c526ea13d43a2904d1e8243aa930d00d0f0635cc9ba84f509de13cc05d877d24c2060c0bf879b0f0e4ab43a287351b92466c67d8cc51c4a3f8c7cb8ce91fa938969ba8eb31c6d498639a900d1e821e0c05e82c526ea13d42778745209a411c36b916c9ae735cc3bb878a9ae71cf43b5879b0e721b64366879902c24dd427a84ef1d22354475087871ae649843bf4d73a0324d2c7e0526186ea1e443b5879b0d9a1e640b084ef1d22406424b926099b33a442778cbd9d46430c6ab4de19bc232f466c526fa4de33626d3cde11b4d4afe95f8cd89b9337246b950a39bc2428a84fd09f19b1374e6e48dd29db3378476c4f7d9efa336273dce7b19b14d9e9b38cd89a0f341c66c5325a64a3362731ce6319b14c5698a8cd89e973d2c66c4dad9b9236b27c7cdc91f1d39866f08e609da73b4c66c53859b924e12790cdc91e4147768ee8cd8a307460c66c4df19be23362685cdc91a15455e6e49156a36337248d853419b924d029a6d34d19b13a4e7498cd89c273724709534ba696336269bcd3719b141ee6e4907aa5d74bac66c529399b2378494951a599b237848d24ccf9b92333a89cd13919b148469088cd899cf37846735353a6a63362856cde1215938166f08e049c0f37847034e299c5233629c9cdc92725461e8c38cd8a023404466c4d1b9b92346a8a4d14919b1412e8258cd8a7034e0466c51f9a3f2336273ece7d19b14d0e6e49342a01f403c66c52b7a56e3362753cea719b14c0e9818cd8a5fb4bf466c5317a62e3362964d2c919b147ae6e491eaa5c3372497052cba596) (ReplayFast.packedGroup 6 0x1e0c7e4877322ed4b960c390b5269a1e6a885ccd922164b927e3c6cd2315384e6438e12a46b48d43c55151a2a21e22650cca10efd45466848d0d25c1350e3bf92db25c13f267e487890f0a410c7e4878902fe1e140ad8d0d1a223a1c6a1934d22a21e6a6a1c7850f1204347fd8d431f8e038c6f18db71dea39bc94151518d3e1e243c2815b267a4d547488ea11eb245440718ff69f931e140ad8d0d1a223a1c6c287210d3e3f249aa92950ed61e64748879b21223a847378e3b0efe4e2c08892fca49f485c6868d111d0e493c737876b0ee61e6c3cc82eb276a1dfc9a392db200e4cf28bbc4c722ee3a44366879902be1a7c811879b0efe494c17592db1cde4982885c77d1b6e3eec8854fd5898e3d0482152cd93363b62709d2f31a1a34447438d091c264b34885536185a21e62756cdb725b634843be878501763ab43b987989d5b485c7564d298f064b6c3c284c70f1634843be80bb201a36dc1f586fd1fc6430c90b8de2a74339bc9d090e09f8b133c7e2928ca29b485c8a64d7389861e2c90b84c321d1473e8a391cf225535f63b591769f5b1e1c7d68d7d0f3d48469088f411ae634a494e91770ee61e649b093b50ed61e6c263937121d23e9c777877f1cde40343c492db27163d9c25f937f236a11dc7ea849b0f221df472a8cc11dae4bdc9328f871e2604fc8ae90ed1bba32c48a74d298efe4b6c694879926f6447c89084c71ae631e47378e2d1e6e1e4490b87731aa2373482785f319a21a8c16287931d5240cc77a92e11e42350c8ee87891e52463c7f04e898be632da7a7c9a3137d31e690b936ea23f447c1398e6f1a521e6463c878704a635cc9bd8f4f0f363a243c48183062e3fb43b98e8e9d131e4c3bf92db0f0e1e647b3849b1e79447e2638f41242e438263cc77f18f205fc3c48d731a521e6488f879b0ede3a2496d815b241a397c2f992e11cde4dba63cc15b098e3d04874511f898e3d047d34cc19caa1bfc82b4dc79b8e1e6a694d37b098e35cc7a093710efe39bc96d8d290efa330488f87931e0644a43c8847118f24c1c9cf511f99823d04263877f25b60584874900d26e239bc77a911f1ce2126c24990d51b3e1c0438391e11cfd39c63bf8f671ce21e2288fcf411a521df405d84c70efe4b6c9b88e6f19820584874900d276a44846b98f3b20ae39540a88fd50a023d9c83784d30f120dd424b8791223e34d41f08d131d0e39b27eac4e909263d82660cf411a521df4263877f25b605849b88e6f0f0e410c3c484bf22521e4c660849b1e7a4d82660c4c71e821e1c82184bf0f124dc4737877f25b634a43be91290f263bd47d19281099612ec7d3879b02c243a405d900d26f64ed48908d730a02135c2948cc106d641547ea85a325923efc7d08f97230a1b7482b52c98ed61e6a660ce6f0f263bd42948fa3190e4a043cd8f23093e435497b8f3d25d647d466092c92292415c68a8fd50d46168c72a91271a0243d2694c4c70efe4b6c9b88e6f26f635cc23b932106da3c8c24f8d29259e4bdc63385071f764d9c9d184c70efe0db49b8932108ee39bc0b09121268641ec9b38cd125664d863c393b526c244848ec90571d4211b423c8e550f363bcc3b58ef920314d863c38d7322ee1dac3cd8187203147663bf92db276a4dec89090571d421e6c3bf91d9098e35cc9b0877d26864d043c982c5066e3fec1b685011c6e127c8278cf71e821e448749233201a467a8ecc4c71cde3d048a15361a76a4484750879b22a24de426393611cde3d048a15361817644846b985011fae052c90a8d8526c247643c8939f19ba4ada8eccf031e4e1dac8198d6d1ff61c6485a91d8a42312fc3c1537b8d064ed433f91211e754ed68a393b526f635428e5cfdd0fb643829bdd3b50cfe1e627e2cd730a0148c63c484cf1c52403c91853b5898e1e2c1198791276a3f14737936ea5174a2c9bd4d518f321b343b98f1aa1af3d0426181a4a317462c3bf5177a3161dfa75dcd211d7636b29a9cd43224933be1ba8ceea317131c3c5921723161e249a987871e8245da9a9c4bf0f064d4c772877d21ae4d4c6f691b50f0a4b6c263878b242e3d049b7849b25ce39bc3a48e631e454d4e263878b242e4d4c7378f4103494d4e9a98793097e1e0c6a891cb24224b043be8d21219e34e479192f71a5236a468c8f411df94b0625f878326a61e4c6a891cb24224b0484f93190e924e448c1937ea6333d0468152c1a6a61e4c9608799263212fc3c190d70176131c3c58d512396484490b918b0f121e441028233036a31043a48f411a0531069068c4127224c5414390cb230636b46448d832729472e1b683750efa1e4405d91a723954846263918b0f121e1c7a090429aa33d042638d510efa433c6db836d1e4634a497b8da923161e2482187871a72346477ec80f25ce475c85c4d51a5821e6425f8783098e1e2c6db8d5126a61e4c90b918b0f1202ec7a08eef2086069487492731dfa3ecc3cd8787013e02940c082c31c9248449bf8e40a583131c8c5878925821e1c7a090429b5b36dc96d8de2a5834d4c3c984c723161e2425f8f410f16485c87492c11ce2340c3be8dad236a475c9314dad9f6636b493d508ba3d6466a83ed07d21164df4567518b8efe462c3cd87190ea21a6c8f991fb1e823cc47a88ce7098e44e490b8e0b1a0643a47458e6f0efa4124690836d1a1e)))) (q (q (q (ReplayFast.packedGroup 6 0x420c7634ec59da23b1476350739da241cc76350899da242247634dff9bfe381a6fecdfd1c0d36e66dc8e06a0ff3b4483f4fa99da23ea2728ced11ca13cd67688f34a32b3a443668ebca1eb1e4c87a919521ed3b263ba918aa34f469c3bf52319b3640340c192311d913ace3cc8e911caa415c7598f411aea1dfc77093a121a934366868d0923fe461c3c3517da2fa28b283cc6ef230d45f60a88a2a9cef3b4473b52099e4e4822943c0c5250d41de36592e09d07439484c8e82a14330047938c02a00b366c5099211142148ee8da847708e248ea8c3c7890a9a461a903c0cd240d42666cd879905d64262768c4c71515366e263878aa2b31e2452a91cd22b14bd6566905115f63b747608d8f15e24bd46cd8af71da240145c68bdd214241dc5c7917d20f23d747134f4f8d96384a6c8c7691f8d41fe83f8d90a10b38347ef8a2320e242145168a1f1f5e3ff44c78f4e9db336e47038c811b9e3e6c76c53718f163d0424b90e9201a444a793cf2709363c9c8da84bf0f064dc4263878b251e1dfc73792170ee6341c66c92e705a21e148258ec325b632843be91f50f223c0c68693910d3e3c82973c77f1cde3b8476b92f71b524b9c80c4d9fa24a3bd49068793058a3342973ce6f0ee60674973935d1b3e1d4a793c4bf0f064dc4263878b251e1dfc737867f242e1dcc7938f7b093e43a49458cd919164d7416887531dc2367e8f18d9f224933663bf8e910e0a3b8486a4f27897e1e0c9b884c70f164a3c3bf8e6f242e1dcc1b683750efa1e447818f271d221b3438287350d963b843c290c91dea33647329019201a40bc9ba4f27897e1e0c9b884c70f164a3c3bf836d0efa0dd43c88f031d523c9c6ba809f1cde485c3b98c8b20660b4490880bb1dc2355c7018e6d1f0e4064806819d216a4bbc68982a9246e3192947c4c70f16485c9b753719e8212fc3c184c70f16485c8bf86cd0f0a1dcc36587051d224dc4874877f1cde4c84770877d219202ec7c38cd91a063d7c876934b251e058c952938c9aaf1e14263878b242e0b446ab92d2a29b47fc3c3528f8efe43249c48e6326a64d5285bcd6b23f642da920c7750d861dac5c48bdd17a249047e750b78daa158c85b4dd5845a4ad2863d0c70f093d1e7a38784a18f17ac863501b8ee6406c3bf878525b61b346ea4f538bd61b7c33f8712a0371dfc80d8f411ea61e6c38c928f0efa49c4690930f1ae6453492f93a10d96479c68d85eb21914a3e9088f4101761e6c38c8d73229a403492f8e910d921b2c66c928f1ebd497e350925e9ea71dfc80d84c71e823e9c6b9914d0f0e3d4c9d091b30efa02ec76d8db7209a4a447694edb9e821dfc2638fa70f0e45349d091b30efa02ec6b98f531db61a847c393930f264bc4748917f1e060b4495852f18efe3d048a693a10f0e4bc48ef913b058a462c7498e3d255544ee7a08101094e446c89d8ffb196e3a4c7298336a3671dfc69092f123654a3e0b3928f1a8e4afa863d2db0be6431a7eacf41098e061c90b90e8a3ff47fc263878b02be3f547378f4122853f567ea8fc90f121dfc96d93449f9347fc263878b02be3d049794f7f9efe1e0a8ffd1ff098e1e2a8ffc7991faa47fc25f87831f921e4c16282530d9a48446a1877f25fe1e44810904b0ef9350e6a187730f31350e408878b1a86061c3b5879a9a8720443c5815f203134466408dcf1b4d47fe8ff84c70f1547fe8ff87991a221e240bf815f203147fe7ea87731f8d34467ea8d110f321dcc7e34d11a7223f547e487931a1234448ff918b098e1e2c6a1815f24a648d49da879b02fe40349a393351caa376c8b79398a3ff131c8ff8e6f0f16057c929876b0f3547fe7ea938b25b61dfa755ceab23fe483a9a2cd091a1a4e4497051dda7221da438b874c9fab3f5425f8782a627056c9894fd59faa131c3c54fd59faa1e147a091dd268949e63c28d091a1a321c9708f0124f14d160ad8d091a1a4e443bf84c71dc2410c9a251dd9cde131c8e54fd59d223f543cc87851f92342468691dd0f361dfc263878b02b6061c91a8e6f22fe4e44194877325063bfc970517f8ee6462a8eecfd50f0a1e647488e13098e1e2c0ad8d091a1a4e4438b83292506321c8ee917f23de3d649285283a7221e2c0ad878902fe04349418f0b1cde1dfc8fb8ebb224945fe9c887170f321da43a986950d36131c3c5815b1a12343464391dd23de45fc9418f599cde1dfc75d92e0a3bb1e6470993910ed2131c3c5815b1f923424686937325c23bfc3bf4e138ed2462a7eac7851faa1e6c7098e9105a235f2709c4c70f16384c8ee8e6f1e82472a8eed3910f0a131c3c5815d1a12343497091250f1247740bf90431eb204346c94e138f0a0574770877e9fab1e142638f411f4d4bce263817f21d13f267e492f31faa1e24709877e9fab1dfc96d8fd50f094bce263878b1f924bcc6868d11270a4c3c7378789242e45027e4cfc9098e1e2a7e4c4c71f9239bc7a091ca9f933d047e4878502b63fdc3c184c71a1a34447438d0920863ffc7d38789201a1dfc88582d11dc24b82885c7890f361c9c3cc876f0f12321c6868d111d0e1a7c3a9910b201d3f267e4878902fe3d0490b8ffe9f93131c6868d111d0e350c7a091ca9a8734246868e6f1a853fde3c18d0d1a223a1c2638ff702be3f2497291770efe48d492792db1cde45427fbc799098e) (ReplayFast.packedGroup 6 0x389c7de912b016a3b2c7ae8ee11ebe3af46268c6318be48543ba912398de0cc477082c50f260af4124922d2682466c0ec81d701de448a90acd890f0e0b143c992151ad21df46c0836d26ce474c7e04ecba1ca3d74737931d21be0d149088f9f050a3d7c75e8ecb049e3e32942c3311b121e1c6db879b058a1e4c15e8d9b0d020dd42d492851f7a02d48ef92111ebe3af462691731cde4c749b9915b1e5631c46848f9f1ad24c0c8628d850ab63e0a795d0df20ae44ac7958ecb068a4a1c1278284a2b7451c1f7915aa2e70cc46cd82c50f263b841ba9173260a3bd28b9cee121a94a161ba93791c4e451c8729285218a1df42ad92110176451c75e93031f06361468492149b1336dc3cd8f411c7936de1988db70f0e4c4c90891891f7a36248b98791251e1dbc792528fa51e4392792cdb706621e1c98993371a8e3c942f986cb1e353c966db87871b364c4c65b8f251cde4dba792c331058a1e4c9898ee11de9351e2f586df2239362616287931d5236dc3c382c50f260cc498993370d463d0471e8d9b1d164bc425f936f1cde48448c48fbd1b12351c77082c126ce436c3be8da91e4a02ec8768f5f1d460534954876f1de23efa954ce6f266e3b849bc90e5228e1e4438c8375218a343c2ad855d196e4aa2778c6b70f0e4c4c9788f411d16132c25d91ff1de217ac2f98cb724313bc67378ed72192447478d836b20aa1b7c3aa8ef107ae44d46b586d1236d36de16287931b6e16b47f94db7a276366c2a68331242236dc7f98f17058a1e4c2d191730f2248f433f86e10ede44749048d171c0632dc9b78e6f1de948f690882c50f260af46cd83311f563e7c87293791caa3ef491e80b52312477c80e8fe322260f841ef83dd09123a1c8a48e6d1cde4e8486f82811db631fa7f9c3311b3615349088ff31b6f36dc7708d211f563e74989877d0ede1b8405d911d232243c27f9cd9b06623fcc1ba836d0f221df405d8d9f25ee19fc65052f7a4223eac7cf92f69b3f3fcc1b6877d017648446cd8331228e367c7d592f7a6f2415c8ef8f5f1f7a395408793709fe7484416083311fe6451c6cf8fab26de4de47378fbd1e8212fc97b80b51b524da69778f5e9b3f366c2a682c50f260cc4351876f24121b842fc85f30bd63dec7df8791196e12ec26586b70d5e1a9c6cf8e6f26d2472c80e8fad25123a1c6a78cc89fe73b5c9b78fab1f3a32863b78ca09b370cc43c48d9b1fe63eac9ba8ee1246e40547de9379228e3e7c3c883751dae4dba91bd2111fe54dd625f87829fe73fcc25f87829fe71e146cd878906623fcc9da913b26f1366e6cd879b0d4619fc3b793750f0a48dc96d86cd0f063c6c7a982c50be61e4c754913b1d0a49ac79053758f12366c3cd876f0cfe0cc490884bf0f06351c3c38e030dc239949ba87911e8244ec2f9879b0f0e1b8487493a11dc240347c48d9e9a8f368407692b09b371e248268f41227643a281dc78714563ebc81d52f59d8e4bc2863ce29229a431a9b3d3671a4239b28b1d00d21d140ee856903aa4d73d049d04ff39f7a3fcc16287930582392415e913b1e82466e75493a12682466c3be926b1a253fce6db92db1fe5327e64f9162a41319fc3b79208a323430c1f59190a143428497a5371898e4dc26cfcd9f1b3534466cd84c70349472e6cd84c723953b467688d109d5b3ab46cd52e5a5ca366a91ac4c7246946b676891aca4834284920538da71a366a90bd2171b354a2e9458d9aa1af435c6cd4c95898e3252979d2f31b353f567ea8d9aa3cb131c8f28d9aa42348446cd4f299e52366a777c4c71ddd44fe89f8d9a9fbb131c7ee4cd199a2366a6f0ced11bc1410e26390429b4f3b446d34fa7898e3e9a6accd591b354aae2639042a6434c846cd4ed39da6366a7daced11f694d769ae8d9aa53b4a746cd4e3d898e3e9a745ce8b1b35406680c8d9aa277485c6cd4f3b9e76366a9a5d34b1b3540ee768903aa7374e6c6cd4cf59da233d28f1d1e31b354e669cc8d9a9fc3131c7f05373a6e6366a776c4c71dd941268248d9a9b4336846cd500da01a366a90cd2191b3542d685a8d9a9c2b428470a50039da2400a84eced1213942ce8598d9aa563131c82152f1a032366a7f3c4c71fcd3e767ce8d9a9df33be46cd4e8d898e3a32948c18b1b3541360c18d9a9db7041c6cd51b38342366a68dc0a51b35479e04f8d9a9ba337446cd525f82fe366a969c19d1b354a960c38d9aa1d3131c87450e1898e438286fc4c721bd3db612782df1ed948de3c286cd2161380e2f586e7223937c66cd92111be1355e2f586e721c54dd633e85f922393e267c4879aa05f474c68e4e658dc24472753cdb91bfe3a9c8874ca18dc244727c4cce11f113b0e6cd8e6f241a39b46d492111ebe09e479582f520363d049774f2b9eba415a943cd69250e1df41b88f2b1b6e43543bf8f4127413cae3c28e391d7a046c64b52878f0a485493a92871ad93c9e7938f2aa23b3c9c88e4f1b9e4e3c6a871cf2721c5412e16a8798a5cf0b643cc4cd985ae1e62947c2ef0f31389e17387989ebb0ba43cc4d0984521e626bac2eb0f3143de15587989c0f0aa43cc4ec79b36057c3cc4fab9f56366a6c5c2cd0f31488691087849fb347fc7ec519fa33e1e6a68ecd1d1b154bde97b90d49a6f34dc3bf5383a7061dfa683cd070efd3d9e7b38c58a11f36e484750839da2)) (q (ReplayFast.packedGroup 6 0x43547919147239e4de49c0831d02ca38e47af87b9192e1df480a878324e23e3a9c0c3372702394c85e4f0f9e4e3eac9b08ee1097e1e0a793c4bf1e4e3c3c78d87891b3619fc958878724fe17e4815879b0ed23992815ce91209a0c5c815873d223a3fb47a082731fb949fe93f913b217e39bc9b750bf8f063c9c7488d9b22763b8419b82530f263c3c3a291b127021df47a090bea4ff1e4478d87891e1e3c9c33f92b10f0e366c18b879b0dc20cbc7488cd10e7a4472958cf4125613c9e78d867f0f121dcc89d8f271e524062787c7850d9a19fc78787731e4d3c3e78d87891e5244ec9784f1b9e3639bc89d936e9e3744ec25f87831e361e44787927f1dc23cda78dcf1b097e1e0a78dd13b24fe3b84787867f1b361dcc78d8d2f1cde4dba78dd20d0e8a334478d4d2fa24a3a2488e8f1b219234bc83b4f0fa2763c3c7a093a09e1f49fc25f87831e1e366c7a08de521d6411c06a80df192e451c79c8785217e4b2c3be4f39a76a325e8959379192d4dce3c284791bd93c3e93f8f0f0f063b849b98f871e824e829b9cde524fe36a478787831dc24dcc79c8f4127414dce93f8f0f0f063b843be937327023d049d053738a4e14ac2968da924fe3c3c3c18ee126e6436c7a093a0a1b7366c93f8da9066e321c1b68f0f0f063b8486d915723d61d146c1910d2422434c0758ebd1f82343c3c383151d41434e93f8d9b0e7e321c874938d21a53c3e6d4927f1b3637947878ee101e24c3c6d893a11ae614b429590db27023e1c8fd873f0efa4e341b690d3a1a634dc66887909b633ce47a093a09e1f12fc3c14ea19d424a946ba8f0ea4ff49fc25f8782a00723ec801522ba34a407c50d90ab252633d456b8791245636c4563906915b635fc8f68af71ce632046e78de09a4334847dd527f9d2249fc9b0867f1e8244ec3b993a11e3617e42f585f31d121e44819918325c21d1c9ae50338e424e448198f011c2d49fe748927f218e19fc3b98f1aa4ff1e147488e290f0e47fc96d927f221a38c43be8ec71faa4a347a487911e0642c47378ef50a4e3792858ce911c521e1c763936ea51b1e6c748928d0f0a38a43c38ec725b642c476b52c3a0a644ba946c76f218e19fc78d4f2d9b523cb26f2c4bf0f0637946a28f4121d240349d08d9b251a4b0c9088d071d2238a43c392a525e61e6c38c911b1a4e4e3c691904522ba37b2693d3a11a4e41148ae8dec9a0f4b0c90884bf0f0637946a2928d1e8243a480693a121c2366c683920d235e094c86d912521d647e48ae8cb7260a316469187910f0e42d47414d07a01a366c68352c3897e1e0c6f28d45251a3d04874900d2742366c3c2936125861df49a0879304a6341e66883370f223fec0b793052261351696d8ee126c21e127ddcfbb21b54a366cd8f41097e4e8494692c325961df2946c4bf1daf1e147a090e9201a4e843c18d9b1dae1cd43a290db22ba4a347e88787254a4ed46a24ed79e82438476b849b1bd937967a090e11bca3a446838785218e4b6c85d849b1dad341e25f87831e82366c9d08de50cfe3a448748d070efa42fc6d4912921b634a47568f1a9a531e0c2f5918323fe34a47c98786a2533d0425f87831a0e1df48948ea90f25341e69084bf06da3d0487493a121c2366c9908d071e4617ac74492e10e6e3e148068da9208e05b48984de5897e1e0c7a093a11b363b8479b87911bca4b0c3be903f19a248341298e1921b54b0e3c18f87217d37963c286cd1dca37b46f2877c9d1317ac7444db79d8e3a826cdc4bf0f060b1425d8d9b1b6e1e1496d83310d464b0c92687850f264b6c77a919d190e4adc3c892811f463d9c7e88ded0f0e14a429086cd24de3b1c82a8e830b4634046678d1f21e949363c284bf0f060b143c98ef5233a321c95b8791276a493423c849b1e7a49bc975910d1e8e4bb429087871d8e42648cf9056a5873d0489d93a09b6f36dc25f8782a6e74dcc2918f389b6f44ec6db4de19bc24b0a6dbc3311dc236dc3cd82c50f260af49088d81250a1e448728e271f7a02d47af8c5f1e82466a6c0cd811d960cc47708d890f0e0b143c986a322ea16b466d85f70c9e3efc86d84bb2192341473d51759b36406c19882c50f264cdc9088d811d963b846c487871e6e45d48e993671eda1df402b9254a3a70cc47708d811e6e1e447658d890f0e0b143c993371c06366c8e9933b1a3a0db43be80bb1f1a43a4806849723753db63c8936f066248446c08ee11b121e1c6db879b0582366c9b390db0efa36a405d8f6d23be3d7c7c692151ad24bbc874827b03920bd48068ea507c64dac79151759c06361475490771a1645d478d52158662484475e8f5f189a0b143c993371b023b2c7708d890f0e36dc3cd8d9b242a31bc124922d1f3e380c6315215897e3e3419892111d7a3d7c626936f058a1e4c6c08ee11b6e1e6c1608d9b242a31b41328227256a48341958ec326ce436c87c877d1b52344c9778c5f196a4eaa631cc6f049248b47549077228e3c6a7c6c33124223af47af8c4d1b023b846db879b01ce3e348728f9f227e389c7ae8fbd242a318c8914f8d9b0236243c382c50f263e341b6902f26cd3e367658d890f0e0cc41628793266e380c6cd936f25a6484475e8db70f363604770877d1eca3aa419690771fda3c9a6c0ce6f26dd3b2e3b992850f2248447cf8db70f360cc4942879121ca) (ReplayFast.packedGroup 6 0x26fc7fe8a1f1d9e3cd484a90891fbe288c8388fa920fa43a494891e71a3639bc60b8ec12316320405a89b9203e286c85590a519ea41447a28fb318be034c75d8f9127164dfc56b92409e8b44ac6888e911afa1e6c89d8eef14a61e0c71e8a2b1d9240144e487870f12492c6dc91a31fbe288c8388fa911f63edc6b88e05214626fc7fe8a1f1d9e3cd47e68c811372407c50d90ab214a33d48288afb159a3a7484a908920fa419c874921122fe33649738bdd1cde305c7e78e151d823e7c5c4918b10421e4c5808ea91a424a5476e8d0b0efa373c7fc8f55214e42748af9069179e0d247a2899b24ea48ac6c190109a233d04688903f225644ec82b8e55227e1e1496d8c9b1fa242643c390e9201a48c46e3879b1ec2139c6be50999a2240fc89d9057227e1e1496d8c9b213233c48744fd19a2240fc89d9057227e1e1496d8c9b1fa242648748cf1a01a42d492f8cf1233d3f463c28ded0db24b6c7e88e552276326c3c384d118b21e2474690e90f3640343b590391b8e399c8cf513f9a2240fc8958fab242244fc82b937921ee3d046428ee121c243a49d091e722fa1e6c6be84bf26824da475e8e390efa46d40a692cb0f0d4d06895879b1afa1dac7708e55242212fc9b4877d06da4d043c98c4d236a02d46b692cb0f0e410c9cc8ef90f1234c43608dbb2116483479652cb86da44ac965926320de3c8c68b91d726963e0a626d00d1ebe3ecc0a68c4d18c94da605d8f8726d145f6688903f1f56415c7a08c8521d245f48708d1b23ce23ec9d08ee117ba3954908899b200a42548958c171b6e3b04777834706861e1c3c48a531f9e2f3c7db8faf24964e2c84484bf1c2a41a46b88dff1cae46944c790ad26fe27248519085203e2b5c4df8e1b1f52286c50f907d2156421c9498e5119ea3f345668fb5171237141b6930126e1321625f87829e8b2e241438f4522be32127a2c2051e8934467a08d110f0644ac8ca916d1f8e484489d8e8d1a0647743cd4fc7a2561e143b98fc6a2db47fc3c393910f1245b4908921724f23dec9d05195a32a17cc2f5912b230635ac7a08e850f123a24989921721d24e8480691251d6a1cbc399918aa627137c26c87870f0a4c4c8e593a1197a41648fa4e859e823a1492f913b21d13a167428f41232a17ac2f98d6b230644ac89d917f21c243a49d086f9201a47d424b91d49d0b3d048ca85eb230617cc742913b1fc1340e3b98d110f0a1a8c8ca912b23161b24381874122761a5468190e92742484c824877d06da42e2688c6a11e8244ac89d8d1127224d548f190e89a2344ac8bf86cd0f0a465437c913b1e82344473785f30bd635ac80d878920863bbc87487870f3640347c18ce11fc6374c980ccbd0ef9406e80d93009a2344ec6885353a7224d4c3a65195a60246543c3913b1dc23ca43c4903f225645fc3b9933720da1b348c4936f1cde4c8463d8f371a5e335c3be920d1d5236a47828793058606d41028eaaa32b44ec7708f290f1244ac3b9918b0d964654737938b2711465626690e09e5344ec81f877320da3ca4978506da27641b488e503fa27640fc9da8784a07f3e7c81f84bf0f0540fe81f877d225602ec8bf919500c2451c737936ea28f451c89587730cfe447472a877d22fe1b2c3668ee11ab21e2480d938b1f0e34bc86a8f3721923df43f1920d0e663aa48d38787205a3cfc9c6879323123f646b681b5194632aa81fd147207e39bc9b74d599ab2451c81f8f41274135666ac912b1f3e1b348bf4d598efa1e146ac878724421e0c77080bb1f323e7c3b9867f2256462c3659147223a3994794879b21be39bc9c48d8504fa1f8c13c8dd4a44335643c28cbd228e089c9108d8527261a8c7cf8eed1cde1dcc3c3912b1d263df4996849922394e4e1139393244308b491053939ab21e1c3c28cbd228e36147cf9393263a4ba47c193891efa44448c184991c0620946ab52e9a2561b2c8bf4eed8f0e44ac77690df0f3640347a792e8a63b1e4c737931d040a3daa9c9cd590f0a32f49c98e6f21ad4e4e9c9918d1e82458a895d12b097e1e0a895c4bf2256356c3c98d4522764d047a093a0a25744ac7938d8b1d224d849088f0f0f223e7c6ad87931a8a3c6c6cd8c9b22760ccc754869f1f0239647eb8dd90f361dac779903525e63d049214dd98f1241346ec512b8efa3c3c3c88f271e361e246cd912b1c0e43dc7248f411ed144ae7938f0f0f223e7c89d912aa6c33c9c3c28fab1e361e249b090151e1e1e447cf8f3b26f243dc6b6831d270239bc9b753819e361e247938f0f0f223e7c9b08f3b1f564de46a28d9b1e824e026adcd5b1a8b3c9c96d8d451f561e126adcf271e1e1e447cf820504a64bcc78d87891b36356c86a911919a24d846c58785191646d423b923b0efa46cc01f8e9b1c0e327c7884c8b9e4e3c3c3c88d9b04a63e7c10292f321aa33449b08e911915356e1298f271e1e1e447cf8f1b0f12366c1b68d5b0efa381c87b803f1efe392474d8dbd1fd246d47488c8aa2333c3c3c8820504a63c9c7cf827f25e6366c86a85e719a24d843c291191e8248ea88cd11920de453480552f39cde4c7413f4f0fa2763c6c3c48f0f06ea3d049798787213e4e848e4938321d2325490892db1b36478c7318f8f224a36a469e91a920793c3e7a087851e1e3c9c7d593611e361e241ba8d9b255643a49d08787213e))) (q (q (ReplayFast.packedGroup 6 0x384e70984bf0f05384e89d877f0f363eac8958e13104a19fc6a38e910d923d3c9088ee1197a39943c487191d164afc6b58d4b247e1e1a745c79b1cca1e247a08e8a9ad73eac3cd877f22563d3c70988250cfe351c8ff8d6b0f1232dc38c877d06da3a448f793250f361dfc89587890e32384c36488251e9e4afc66f8db30d2a4e5c86c8f791e45399673287871e82410a732c77f1f5619fc3cd912b1c26209473285f923ca1e4265ec79b1f561dfc8958e131d22484405d8cbd1ebe39f42fc91e50f2139f67d5912b1c26209433f8d470d923d3c88e8e650dba1e1c8ff810d1ad61e2473e919d0e3247c49a691b70f263d047d94fab9f561dfa81bc477206e3f127d5cfab097e1e0a7d5cfab21663b4c3c39019225620848c58eb30d823be2859d1e50f220dd49088ed30f0e47fc8958fab216646d497a8da11ebe1e247d3876b1b761c648fd92dd271a34dc90c52dd9f5640627d3ced30f0e1e6c7a08fa6a5eb3b4c3c3912b1d2235f43cd92a525e942ce7698787225642cc7488d7d0f363d047d350b39da61e1c859876b0f363d047d350b39f563b848f2879106ea4844769878723fe44ac8c590b323f61ccc96e900d24be4a949c687890f363acc69b8ef91d6a44c465e8cf91de63e946a78f792026343c6719182a5bb3eac80c50b39f563b4c3c3912b21664062769ced323ca1e42769c3751da644ac7d592dd244640649458cef27224d2c74890c325fa41ba96ecfab203246d434083751da63eac96e93291e8238f29c8d12b23c633bc9c8933c9c7b44ac90891e319de38f49c8879b267a1dac748874d0d46484a96ed1b522563b4c7d58f4119de38f49c892dd1dd53b4e7d58f41274138f63bf91e50f223bbc71e87890f0e33bc9c58ed3218636b28f1c77f23c642d46778786a307460c7a490b6a3cb12fc688cd111e824792688c9c90f0644ac89d8d111d2235f43cd917f1d923e7c9329005212a305c7e78e151d822e247378d1b23ce23ec5ee8cd90f0a4b6c6e88ded1f6e38a47f292e321a237fc3c48a551fae13448da91a3239a3a347ef89bd1db6266c5118ffd1f5e4dcc77290851d8a287c4c791a523561df47d489a3203e41a47c3907d1436421c79a8fcd1b9e4c3464c904b21ee3c4c89793091aea481c98b8a2b159635c48ac903b19ea457a6e7c8fb1bfe27244cd90851f521e0c6e78ed124ae391464790a5256e3e4467a8ad71bdd37b66888e91225635f43cd8cd91ba21e1496d8e6f0f0645fc7cf913b0f0e35d47898ded221a46d423b8dd71e3a1df47c38ea718ba377463b8c491bce37dc6654ea7945a44ac6888e911d9240144e488fb0f0e47fc753913b22fe35f43cd8d75133638343c18f9f1e2633649b99247137a3ff450f8ecf1b86263c4d189b9203e286c8558e51212a4214839907f20fa1e1496d910d1fae37445ee8e6f24ca305c7e78e151d822e246b68cb304c2443c9498cf519223aa477a933d0a524c326e8c78525b6374266ccbdd225634447488ec911f6479c68d8e6f139244ec6be879b22fe3e7c9328c171f9e38547609005171233647a2820504061e4c5808ea923624cf47fd904d25ca4a448f1878914a61e1c5158df31d4e492c7db8f9b2346423c7ef90a3144626fc8388ffd1f52287c7678f35211247b46b68db920d142268029095209a294c844907d1f9a419c3c4924b04064a446f98205160227243c18ec11f3e2e2474e8c811daa3fe480f8f55143642a485390a5213a33d46c79051159a2bec9938af71dba41a45e783432136076c4cd8ad723593fee8958d111d223b247a282050f263aa499e8ffb1cde46c43be8b0104ee080c3c1921122fe4b9c47d91e71a3627248029095182e35f47e78e150f363b045c4913b21d238d44cd8edb25a635d47ae8df31d3a32048ed878714564c5c93a8dfd1f36395c6d28d0b0e423edc76c9085131e42b44de8a2320064a4c84189a31d2a3ff467a8a1b143e363c843907f1ca241f47e69051159a457c8338afb15ee428476e8aed15d607bc7c88e0f1c462b5c1ba909f20213d167a08f44a5a744ac89d8d111d2235f43cd917f1f3e499466c8d6d25a61e0c90892e71cde1e4c75491b1267a1df47fd80bb252a03bc65690fd1ec63d946298de2a52b1e0c89587931d5239bc8d8877d01763444748933d1ff64b4c8bf8cd925ce44ec6be879b1f3e499494a87891c9244bc7ad913d20a63d747a152958f0644ac3c98ea91cde46c43be80bb1a223a4499e8b0117ba305c6be8fcf1c2a45fc66c879b23da41a489d8ec91f3e49946b692d31db623ec8f38d1b13923b048028b892316208492592952586294c6dc8fb7221e1e1c1308d75196536e66dc920b133635c49668e04a5871e0c724852f258538169058da5144642546dc9085210635c47028e0d137a3ff450f8e6120fe41f46d38e771be62bb40f68aea9e8b3444748912b22fe33645ee8ec911f639bc4e4913b1afa1e6c7cf9265200a425460b8fcf1c2a3b045c48eef1c7a1e2452987871456492c7db90891b7235c48d18e0521463f7c4df8a231ffa41c450f8fa91d9e41f479a8f4523da35b4834920b1372407c50d90ab214a33d46488ea91a421df49398b011cee2bac6578cbb1ed149ce3c182bf24e53d168958d111d2235f43cd913b1dde294c3c18e3d145640144e487870f12492c6dc91a311f63edc6b88e052146) (ReplayFast.packedGroup 4 0x4c6c90b92f09b233d04737879b0efe44ac6c893830f0e497c76390e8a7074e0c8ff877f097e40dc677877d1fce05b47b453838d461dfc895913b1e824bc49d09382a3ff39bc3bf84bf0f064b6c3cd871923fe321c9878d0d0f0e36a483c854d18b214f48da80db1e8243b2686ce6f0f361c9c6864e6f9cde42048578e911b6e4e2c3bf91e50f224ed49bf918a9b6f4b6c3bf4e6fa1023a448578e6f22764ed46db878720ae48d472a92310efd420684087871c521dfa840d08123fe4a946f8877f1a221e4495b8e6f227648d281bd0371f55485e90b8cf0a56f4adc7d552319f56485c91850af8d9a3eaa6c8cd911f5534366868faa9be337c47d553b5a76a3eaa62cd21718b1326e90b8c9a9c53485c7145347a68e3eaa83cc4cf1f5538ce7198faaa30f1b5c7d552dba5b63eaa8c5cdb70f0d4c6e7d58787099e1e6c98d854d0e32462c36c86d7230e41e48578f971a56445a840cfab242e42047e553839f561dfc96d904d24be1e6c3c38d7d0ed64e0c36c93531f053eae3c29217a42e44ac3bf5217a42e3eac957877ea42f3eac90b8eef22fe1dfc8f287910d0a0dd4981911d23723d0470951b9a3fe46e43c34e138efe384c8f2879106ea4c0c7c18f1f1e961e1a88ed11d104a438a8bfcfab0d9645fa777ce131e823bba957d1e5255d)) (q (ReplayFast.packedGroup 2 0x41349784d7da27635f4895877ea27744ec6c88e550ed6461c9da90af1d22415c3bf91e50f22497c7a092f11d1a4e848f1900ca4bf364492f92f09cab364489d879b209a4bc2806c7871b22403472a939b1c6648e26c8c7891b221e448f2877e9b233644737877f25b644ac64d93b50f3635f489d876b268e) (ReplayFast.packedGroup 0 0x22764a746c88d7d0f36))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2002000000000000110202000000000100010002000000001000010001000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2002000000000000110202000000000100010002000000001000010001000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2002000000000000110202000000000100010002000000001000010001000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [24, 40, 60, 97, 112, 128, 169, 177, 184, 188, 241, 253] 0x2002000000000000110202000000000100010002000000001000010001000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 11 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 20 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 19 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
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
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 64 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 84 ≠ false
    have hv : Q7.OrbitH7.ext p d 84 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 88 ≠ false
    have hv : Q7.OrbitH7.ext p d 88 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 23) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 120 ≠ false
    have hv : Q7.OrbitH7.ext p d 120 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
