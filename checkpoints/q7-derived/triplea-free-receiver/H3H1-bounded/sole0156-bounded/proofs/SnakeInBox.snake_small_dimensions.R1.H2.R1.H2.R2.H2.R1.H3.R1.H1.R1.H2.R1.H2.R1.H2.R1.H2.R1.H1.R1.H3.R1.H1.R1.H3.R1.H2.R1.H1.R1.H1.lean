import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x12c651278)) (leaf 0x3b05e0b015a2a85202c)) (.fork (leaf 0xba16c2984b) (leaf 0x1fe3dc778df))) (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1c234466891)) (.fork (leaf 0x13623c4688b) (leaf 0xd85a9350)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x188f0a2ac)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1e220438869) (leaf 0x1f23d45c8b5))) (.fork (.fork (leaf 0x1822042083f) (leaf 0x1ee39c718a7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x130830))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x14d69328a)) (leaf 0x3d05c0b51642904a034)) (.fork (leaf 0xe21a432829) (leaf 0x13e23c0f80f))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1c23746d89d)) (.fork (leaf 0x16e2644b887) (leaf 0xecdd23a2)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1131c5)) (.fork (leaf 0x1021fc3c871) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x1e23bc748b1)) (.fork (leaf 0x16e29c51827) (leaf 0x114e22442)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x13766727e)) (leaf 0x1762d459893)) (.fork (leaf 0x1c220430859) (leaf 0x60040))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1a62cc4b893) (leaf 0xe0dba372)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1822fc5c8a1)) (.fork (leaf 0x1f22043c859) (leaf 0xb65652c8))) (.fork (.fork (leaf 0xd212423845) (leaf 0x1e23b4728cd)) (.fork (leaf 0x16a2a4528a3) (leaf 0x10ae0e264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x1656c3298)) (leaf 0x1822e45a899)) (.fork (leaf 0x1da1f43886d) (leaf 0x1d638c35863))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1c2364688a1)) (.fork (leaf 0x13a26c4981b) (leaf 0xf6de625a)))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x1d63346584b)) (.fork (leaf 0x2904a08c11021441004) (leaf 0xced96242))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x15a2ac4582b) (leaf 0x12163b272)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(inc h 35 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨(up h 45 [46, 41, 37] (by decide)),(up h 127 [123, 119, 111] (by decide))⟩⟩,⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(prev h 11 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(inc h 61 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 56 [52, 64, 120] (by decide)),(cycle h [90, 92, 122, 124] (by decide))⟩⟩,⟨⟨(up h 32 [31, 64, 96] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(inc h 44 7 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(prev h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(bitC h 33 1 3 (by decide))⟩,⟨(up h 64 [63, 60, 56] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(up h 120 [119, 116, 88] (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(inc h 38 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 48 [44, 64, 112] (by decide)),(filled h 31 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(prev h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 96 [95, 92, 80] (by decide))⟩,⟨(up h 60 [64, 44, 124] (by decide)),(prev h 1 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 52] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(inc h 51 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 54 [56, 62, 118] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 112 [108, 104, 80] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(inc h 20 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(up h 85 [86, 69, 21] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x130e5a4b2)) (leaf 0x1822c456891)) (.fork (leaf 0xfa1842e81d) (leaf 0x2023fc708c1))) (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1b235469895)) (.fork (leaf 0x15a2744888d) (leaf 0xdcdb224a)))) (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1822fc5b8af)) (.fork (leaf 0xfe1e43b837) (leaf 0x119882))) (.fork (.fork (leaf 0xca13422805) (leaf 0x3d03c0748e61c832054068)) (.fork (leaf 0x1c230450899) (leaf 0x106605408))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1576a7290)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xde1ac3182b) (leaf 0xe21a418829))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1c237c6785f)) (.fork (leaf 0x1b22644a819) (leaf 0xf25dd3b8)))) (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0x1d234464889)) (.fork (leaf 0x14622c42883) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1d22a444829) (leaf 0x11be3026e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x14267d284)) (leaf 0x16a2cc4a835)) (.fork (leaf 0xca18c22825) (leaf 0x790ea1cc390610a2))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1c23644c859)) (.fork (leaf 0x13225442815) (leaf 0xe75c7250)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x400608be1782e0580a0)) (.fork (leaf 0x1021f43d875) (leaf 0xbb56f2dc))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1fe3c4778af)) (.fork (leaf 0x16a2b452825) (leaf 0x10f617268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1320640b809) (leaf 0x173ee02a0)) (leaf 0x17e2ec598ab)) (.fork (leaf 0x1de1c43784f) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1d2394718c5)) (.fork (leaf 0x13a26c4a81d) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x1520a413809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x19224444885) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x1da2c4568a5) (leaf 0x13b8c6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(prev h 36 6 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨(up h 46 [48, 62, 14] (by decide)),(up h 128 [127, 112, 96] (by decide))⟩⟩,⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(pinD h 0 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(low h 116 [115, 114, 120, 100, 84, 52] (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(prev h 24 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 47 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(cycle h [20, 24, 52, 56] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 111 [112, 103, 47] (by decide))⟩,⟨(up h 76 [74, 108, 12] (by decide)),(prev h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 84 [68, 116, 20] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 41 6 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 108 [112, 76, 44] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(inc h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 3 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 119 [120, 127, 87] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 27 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 76] (by decide)),(inc h 55 7 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 55 [56, 39, 119] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 84] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 68 [66, 72, 100] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2041081101201401802003) (leaf 0x13d84a)) (leaf 0x1de2bc5388f)) (.fork (leaf 0xfa1842e85b) (leaf 0x4007f8fa1ec3785f07e))) (.fork (.fork (leaf 0x10312b) (leaf 0x1151d1)) (.fork (leaf 0x3285509a11822c4100a) (leaf 0x12589a)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x2b7)) (leaf 0x1121bd)) (.fork (leaf 0x1ea1f43c875) (leaf 0x1f23a46c8c9))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1c22844f89d) (leaf 0x131832))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x15369f28e)) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0x1d21c434849) (leaf 0x16e25c1b817))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x16e25c43817) (leaf 0xf05d9256)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ce33c63847)) (.fork (leaf 0x2022043e871) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1e23b4688b1)) (.fork (leaf 0x1d22a453829) (leaf 0x11862926c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x13be70280)) (leaf 0x3643c85d0b416628849032)) (.fork (leaf 0x1c61ac31823) (leaf 0x7c078))) (.fork (.fork (leaf 0xe21041882d) (leaf 0x1c23646a899)) (.fork (leaf 0x16a2744a893) (leaf 0xe45c124e)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1822e4588a1)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xb8d6a2d2))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x10f1ed)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x10ce12422))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x16c6d129c)) (leaf 0x17e2f45d83b)) (.fork (leaf 0xe21bc3584f) (leaf 0x13a25446885))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1ce39471863)) (.fork (leaf 0x17626c4981b) (leaf 0xf8dea3d2)))) (.fork (.fork (.fork (leaf 0x10b127) (leaf 0x1a23346288d)) (.fork (leaf 0x14e25c47887) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x1f23d4748d9)) (.fork (leaf 0x1622b45588d) (leaf 0x124e42274)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 1 [2, 3, 5, 9, 17, 33] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩,⟨(up h 46 [45, 48, 62] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩,⟨⟨(bitC h 20 0 1 (by decide)),(bitC h 39 1 4 (by decide))⟩,⟨(low h 69 [70, 65, 77, 85, 101, 5] (by decide)),(pinD h 12 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(start h 3 (by decide))⟩,(bitC h 29 1 2 (by decide))⟩,⟨(up h 58 [60, 62, 122] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(inc h 46 5 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 52 [56, 36, 116] (by decide)),(cycle h [11, 27, 75, 91] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 64 [62, 56, 128] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 120 [118, 104, 88] (by decide))⟩,⟨(up h 84 [83, 116, 20] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(inc h 39 7 (by decide))⟩,(low h 89 [90, 93, 81, 73, 121, 25] (by decide))⟩,⟨(up h 49 [53, 17, 113] (by decide)),(filled h 59 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 56] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 96 [92, 88, 80] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 2 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(inc h 53 6 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(prev h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 5 (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(up h 124 [122, 116, 108] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x133e604be)) (leaf 0x3603c0588ae1582a048030)) (.fork (leaf 0x1be1842f85b) (leaf 0x42004))) (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x16224447889) (leaf 0xdedb636a)))) (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1fe2fc5d83f)) (.fork (leaf 0x2ec3d83f0780ee1c833056) (leaf 0x11a804))) (.fork (.fork (leaf 0xae12423807) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1c62ac538a3) (leaf 0x108e0a264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x15e6b5294)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xfa1b43584d) (leaf 0x19a32c2684b))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1c237c6c8d1)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x14a25444885) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1a21c428849) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x1762bc568ab) (leaf 0x11ee36270)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1448d8)) (leaf 0x17a2d44a835)) (.fork (leaf 0xee19c31827) (leaf 0x11e21c07807))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1be36c698cb)) (.fork (leaf 0x3283505a09c13025449014) (leaf 0xe9dcc252)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x19231442845)) (.fork (leaf 0x1021fc3783f) (leaf 0x11d80a))) (.fork (.fork (leaf 0x1961ac2d84b) (leaf 0x1fe3bc5786f)) (.fork (leaf 0x15e2a453827) (leaf 0x112e1e26a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x1538f6)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1021c437869) (leaf 0x1722dc548a7))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1ba2744a81d) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x1de33c6388f)) (.fork (leaf 0x15226444809) (leaf 0xd65a5246))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x110a1f)) (.fork (leaf 0x1da2b45282d) (leaf 0x129e4c276)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(prev h 37 5 (by decide))⟩,(low h 88 [87, 86, 84, 72, 120, 24] (by decide))⟩,⟨(up h 47 [48, 45, 111] (by decide)),(filled h 1 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 13 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 95 [93, 127, 31] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 43, 123] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 3] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 49 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 112 [111, 108, 104] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 66 [68, 74, 82] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 104] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(low h 74 [73, 76, 78, 90, 106, 10] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 98 [100, 66, 34] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 101] (by decide)),(up h 119 [127, 87, 55] (by decide))⟩,⟨(up h 83 [84, 87, 19] (by decide)),(inc h 28 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(pinD h 58 1 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(cycle h [83, 84, 91, 92] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 10 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x12d653278)) (leaf 0x1de2c45788f)) (.fork (leaf 0xb614c2581b) (leaf 0x1fe37c5f87f))) (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1e238468891)) (.fork (leaf 0x15623c45883) (leaf 0xd95ab354)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x158900)) (leaf 0x1822f45689d)) (.fork (leaf 0x1e21c428831) (leaf 0x1822fc5e8bb))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1be27c4d88f) (leaf 0x1025fd260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x15069928c)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xf21c434849) (leaf 0x420740c815))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1c23746689d)) (.fork (leaf 0x1ae2644b817) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x1ae32463887)) (.fork (leaf 0x1021f43c861) (leaf 0xc257d23c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x2023c4768e9)) (.fork (leaf 0x1622a453889) (leaf 0x11662526c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1408d0)) (leaf 0x1762dc59893)) (.fork (leaf 0x1c61ac32863) (leaf 0x6604c))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1f23646b8c9)) (.fork (leaf 0x13a2644a893) (leaf 0xe25bd24e)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1822f45c8a1)) (.fork (leaf 0xfe1f43d83b) (leaf 0xb7567236))) (.fork (.fork (leaf 0x19216424845) (leaf 0x1da394668ad)) (.fork (leaf 0x15a29451825) (leaf 0x10be10266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x168eca29a)) (leaf 0x1822e454899)) (.fork (leaf 0xda1942682d) (leaf 0x1021fc3e87b))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x400708de1b834050060)) (.fork (leaf 0x1762744d81b) (leaf 0xf7de83ce)))) (.fork (.fork (.fork (leaf 0xce0dc13807) (leaf 0x19a32c6284d)) (.fork (leaf 0x18e23c44887) (leaf 0xd0599244))) (.fork (.fork (leaf 0xea15429845) (leaf 0x1f23dc7a8b9)) (.fork (leaf 0x1762ac5182b) (leaf 0x12363f272)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(inc h 35 6 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(up h 127 [111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 104 [112, 120, 72] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(pinD h 63 1 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 56 [40, 24, 120] (by decide)),(cycle h [93, 94, 95, 96] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(inc h 45 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 52 [56, 60, 36] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(up h 99 [100, 107, 67] (by decide))⟩,⟨(up h 64 [62, 60, 48] (by decide)),(inc h 5 2 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 29 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(filled h 37 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 14 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 96 [94, 92, 80] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(inc h 2 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 100] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 82 [81, 86, 18] (by decide)),(inc h 26 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(inc h 52 6 (by decide))⟩,(up h 92 [96, 84, 76] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(cycle h [61, 62, 63, 64] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 3, 51] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 67 [68, 71, 99] (by decide)),(inc h 9 2 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(up h 124 [123, 122, 92] (by decide))⟩,⟨(up h 85 [81, 93, 21] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003802) (leaf 0x13e8cc)) (leaf 0x1e2304588a9)) (.fork (leaf 0xfa1742681d) (leaf 0x2023e4708c1))) (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1aa34c62895)) (.fork (leaf 0x19a2b446885) (leaf 0x12681c)))) (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1fe3045f8af)) (.fork (leaf 0x1ee1e43b837) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1c629c528a3) (leaf 0x10760740c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x15aeae55a)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1fe37c6b85f)) (.fork (leaf 0x1b226444819) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0x14621441803) (leaf 0xc958b240))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1111f5)) (.fork (leaf 0x3a0580a914c29044028) (leaf 0x11de34270)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x145683286)) (leaf 0x17a2d452895)) (.fork (leaf 0xee1bc33863) (leaf 0x11221404805))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1be3746d8d3)) (.fork (leaf 0x13a25442815) (leaf 0x129822)))) (.fork (.fork (.fork (leaf 0x108121) (leaf 0x19a32462845)) (.fork (leaf 0x1021f43a86d) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1961342580b) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x16e2a4538a3) (leaf 0x11161b268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1321640c815) (leaf 0x152874)) (leaf 0x1762cc5583b)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0x1f23645c899))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x1da394718a5)) (.fork (leaf 0x1422744a81d) (leaf 0xfc5f125c)))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1922a444885) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1622b44682d) (leaf 0x128e4a276)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 3 [4, 1, 11, 19, 35, 67] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(up h 128 [124, 112, 96] (by decide))⟩⟩,⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(pinD h 13 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 95 [96, 87, 127] (by decide))⟩,⟨(up h 59 [60, 27, 123] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(prev h 48 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 111 [107, 127, 47] (by decide))⟩,⟨(up h 76 [68, 108, 12] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(inc h 7 2 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(bitC h 57 1 2 (by decide))⟩,⟨(low h 84 [83, 82, 88, 68, 116, 20] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(inc h 42 5 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 3 (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 44, 76] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(cycle h [76, 92, 108, 124] (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a05406805) (leaf 0x12fe584ae)) (leaf 0x1822c4578a9)) (.fork (leaf 0xfa1742d81d) (leaf 0x2023fc7c8e1))) (.fork (.fork (leaf 0x620b41580d) (leaf 0x1ae34c49853)) (.fork (leaf 0x15a2744688b) (leaf 0xdbdb024a)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x2bf)) (leaf 0x1822fc5d8af)) (.fork (leaf 0xfa1d42a835) (leaf 0x2023fc708df))) (.fork (.fork (leaf 0xca12422805) (leaf 0x1f23c474869)) (.fork (leaf 0x1422744c821) (leaf 0x105603404))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x1546a1540)) (leaf 0x1ee2dc53837)) (.fork (leaf 0xf61b435863) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1fe3846f8d7)) (.fork (leaf 0x1b22644b889) (leaf 0xf15db256)))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x1131c7)) (.fork (leaf 0x12621c42883) (leaf 0xc5d84306))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1e23a458871)) (.fork (leaf 0x1d22e4588a9) (leaf 0x119e2c26e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x13f6774ec)) (leaf 0x1ea2f45a8b3)) (.fork (leaf 0xd219431825) (leaf 0x670ae13c24045086))) (.fork (.fork (leaf 0xe210418829) (leaf 0x1c236464899)) (.fork (leaf 0x1aa2744c895) (leaf 0xe5dc4250)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x400608be1782c050040)) (.fork (leaf 0x104a07) (leaf 0x11c808))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1181ed)) (.fork (leaf 0x16a2a452825) (leaf 0x10de14426))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x16fed829e)) (leaf 0x17a2ec5589b)) (.fork (leaf 0xe21bc3384f) (leaf 0x1d232454889))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ce38c51863)) (.fork (leaf 0x1422744d895) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0x1520a413825) (leaf 0x1da3746684d)) (.fork (leaf 0x19222443885) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x15a2ac5282d) (leaf 0x126645274)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [6, 10, 34] (by decide)),(prev h 36 4 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(up h 128 [127, 124, 112] (by decide))⟩⟩,⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 105 [107, 73, 41] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(start h 7 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(cycle h [111, 112, 127, 128] (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(up h 116 [120, 124, 52] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 24 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(prev h 46 7 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(bitC h 34 1 3 (by decide))⟩,⟨(up h 65 [66, 67, 73] (by decide)),(prev h 6 2 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 120 [116, 88, 56] (by decide))⟩,⟨(up h 84 [88, 92, 116] (by decide)),(inc h 30 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(prev h 40 7 (by decide))⟩,(up h 90 [89, 94, 122] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨(up h 24 [20, 32, 56] (by decide)),(up h 108 [112, 100, 76] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 15 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 3 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 82 [84, 90, 18] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 54 6 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 84] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 68 [67, 66, 100] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0x134e624c2)) (leaf 0x16e2d4598a3)) (.fork (leaf 0x1be1fc2f85b) (leaf 0x5602c))) (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1be35c69897)) (.fork (leaf 0x1a625449883) (leaf 0xdfdb836e)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1822fc5e8b1)) (.fork (leaf 0x1f22043c875) (leaf 0xb45612c0))) (.fork (.fork (leaf 0x18e12423807) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1c62ac51883) (leaf 0x109e0c264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x161ebc296)) (leaf 0x1722dc54899)) (.fork (leaf 0xe21b43284d) (leaf 0x1b634c2d853))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1c23746c8d1)) (.fork (leaf 0x17627c4e89b) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1d636c668cb)) (.fork (leaf 0x3105209411821441004) (leaf 0xccd92242))) (.fork (.fork (leaf 0x1a615429813) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1762b45588b) (leaf 0x11fe38270)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x14585a)) (leaf 0x1ea2d452835)) (.fork (leaf 0xe21a433829) (leaf 0x11e22c0780b))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1b634c6589b)) (.fork (leaf 0x117195) (leaf 0x12a824)))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x19a31442845)) (.fork (leaf 0x1021fc3e879) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1e23bc768e9)) (.fork (leaf 0x1ce2a453887) (leaf 0x113e2043e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0x15587a)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1021c436869) (leaf 0x1e23b4588ad))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0x1e2384688cf)) (.fork (leaf 0x3103204c09011221842008) (leaf 0xd75a7248))) (.fork (.fork (leaf 0x1b21842c819) (leaf 0x1fe3ec7b8df)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x13c848)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(prev h 37 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 47 [45, 63, 111] (by decide)),(filled h 21 (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 96 [95, 94, 88] (by decide))⟩,⟨(up h 60 [58, 64, 124] (by decide)),(prev h 1 2 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 50 6 (by decide))⟩,(up h 92 [91, 84, 76] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 112 [110, 108, 104] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 8 2 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(up h 98 [102, 66, 34] (by decide))⟩,⟨(up h 64 [63, 62, 60] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(up h 120 [119, 118, 116] (by decide))⟩,⟨(up h 83 [84, 67, 115] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(pinD h 60 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(cycle h [86, 88, 118, 120] (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(up h 104 [103, 112, 120] (by decide))⟩,⟨(low h 68 [67, 66, 72, 76, 100, 4] (by decide)),(inc h 11 2 (by decide))⟩⟩,⟨⟨(up h 44 [48, 12, 108] (by decide)),(up h 127 [125, 123, 111] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x12ce52278)) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0xba16c2981b) (leaf 0x1fe3dc6f8bf))) (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1c234464891)) (.fork (leaf 0x19623c4688b) (leaf 0xd8daa352)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x1578fe)) (leaf 0x1822f45a8ad)) (.fork (leaf 0x1e220438851) (leaf 0x1f23dc5c8b7))) (.fork (.fork (leaf 0x18220420831) (leaf 0x1f23c4748e7)) (.fork (leaf 0x17e2844f88f) (leaf 0x1015fb260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x1468dc)) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0xf21a432829) (leaf 0x19e23c2780f))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xeddd4254)))) (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1021fc38841) (leaf 0x11e88c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1e23bc68871)) (.fork (leaf 0x34c3985b0ae14e28843026) (leaf 0x115623444)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x13866927e)) (leaf 0x16a2cc51893)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xc3))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1f23846c8d7)) (.fork (leaf 0x1a62cc4d893) (leaf 0x12789e)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1822fc50841)) (.fork (leaf 0xfe1f43d86b) (leaf 0x11b806))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1e23b4668ad)) (.fork (leaf 0x16a2b4528a3) (leaf 0x133836))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e05c09807) (leaf 0x14d86a)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xfa1b43284d) (leaf 0x1021fc3886f))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x400708dc1b034050060)) (.fork (leaf 0x1b62744d88b) (leaf 0xf75e73cc)))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x1a23346588d)) (.fork (leaf 0x12e23c44887) (leaf 0x122814))) (.fork (.fork (leaf 0xba15429845) (leaf 0x1f23dc7a8e9)) (.fork (leaf 0x1762bc558a3) (leaf 0x12263d272)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(inc h 35 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(up h 45 [46, 41, 13] (by decide)),(up h 127 [123, 111, 95] (by decide))⟩⟩,⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 104 [100, 112, 72] (by decide))⟩,⟨(up h 69 [70, 71, 101] (by decide)),(prev h 11 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 56 [64, 40, 120] (by decide)),(cycle h [91, 92, 123, 124] (by decide))⟩⟩,⟨⟨(up h 32 [24, 64, 96] (by decide)),(up h 116 [115, 120, 124] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 23 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(pinD h 45 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 64 [63, 56, 32] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 120 [119, 104, 56] (by decide))⟩,⟨(low h 83 [81, 87, 91, 67, 115, 19] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 38 7 (by decide))⟩,(up h 89 [90, 81, 73] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(forced h 32 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 108 [107, 112, 124] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(pinD h 14 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 96 [95, 80, 32] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 3, 27] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(cycle h [55, 56, 63, 64] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(up h 124 [123, 122, 116] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x13165b4b4)) (leaf 0x1822c456831)) (.fork (leaf 0xba1542681d) (leaf 0x2023e4788c1))) (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ba35469895)) (.fork (leaf 0x19a27446885) (leaf 0xdd5b324a)))) (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1fe3045f8b7)) (.fork (leaf 0xf21dc33837) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1de3b4758e3)) (.fork (leaf 0x1c230450891) (leaf 0x106e0640a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x157ea8290)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xf61ac3182b) (leaf 0xe21b41882d))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1fe3846f85f)) (.fork (leaf 0x14226444819) (leaf 0x12c8a8)))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x1d232444849)) (.fork (leaf 0x14624c42883) (leaf 0x120810))) (.fork (.fork (leaf 0xa213424811) (leaf 0x1f23d45a875)) (.fork (leaf 0x3a05c0b015229844028) (leaf 0x138840)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x143856)) (leaf 0x17a2e45a895)) (.fork (leaf 0xee1a433863) (leaf 0x5209404805))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1f236464859)) (.fork (leaf 0x16a2744a885) (leaf 0xe7dc8250)))) (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x1ca334648c5)) (.fork (leaf 0x1021f43d85d) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x15a29442825) (leaf 0x110619268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x151872)) (leaf 0x17e2ec5983b)) (.fork (leaf 0xfe1bc3584f) (leaf 0x1822e450899))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x17a2744d81d) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x19226444885) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x1fe3ec758db)) (.fork (leaf 0x17a2c45682d) (leaf 0x128649276)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(prev h 36 7 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩⟩,⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(inc h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 95 [96, 91, 127] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 80 [72, 96, 112] (by decide)),(prev h 24 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(inc h 47 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(cycle h [22, 24, 54, 56] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 76 [80, 68, 12] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(up h 100 [116, 68, 36] (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 8] (by decide)),(up h 122 [124, 90, 58] (by decide))⟩,⟨(low h 84 [83, 88, 92, 68, 116, 20] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(cycle h [2, 4, 18, 20] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 108 [100, 124, 44] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(cycle h [76, 80, 92, 96] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09402803) (leaf 0x12f65727a)) (leaf 0x1622bc568a9)) (.fork (leaf 0xfa1742d84d) (leaf 0x4007f8fa1ec3b86f07e))) (.fork (.fork (leaf 0x10b12b) (leaf 0x1aa34c49853)) (.fork (leaf 0x15a23445885) (leaf 0xdb5af24a)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x2bb)) (leaf 0x1171bd)) (.fork (leaf 0xfa1d432855) (leaf 0x1e23b4688cd))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x1f23c4748c9)) (.fork (leaf 0x1822844e899) (leaf 0x104e02262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x153ea053e)) (leaf 0x1ee2fc5b837)) (.fork (leaf 0xf21a424829) (leaf 0x14226410819))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1c237c6d85f)) (.fork (leaf 0x1422644b895) (leaf 0xf0dda256)))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x1ce31c43847)) (.fork (leaf 0x1021e438861) (leaf 0xc4581300))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1e23a4688b1)) (.fork (leaf 0x1d22c4548a5) (leaf 0x13783e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x13e6754e8)) (leaf 0x17a2d4598a5)) (.fork (leaf 0xea1a432863) (leaf 0x7f07e))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f23646a899)) (.fork (leaf 0x13a2644a885) (leaf 0x1288a0)))) (.fork (.fork (.fork (leaf 0x420740c811) (leaf 0x400608bc1702c050040)) (.fork (leaf 0x1f61fc3d83b) (leaf 0xb9d6c2d6))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x1131ed)) (.fork (leaf 0x16a2a452885) (leaf 0x10d613424))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b815) (leaf 0x14f86e)) (leaf 0x1f62f45d8b3)) (.fork (leaf 0x1de1c43786b) (leaf 0x19a31446885))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ca38c51863)) (.fork (leaf 0x17626c4581b) (leaf 0xf95eb3d4)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1da3446684d)) (.fork (leaf 0x13222443885) (leaf 0xd259d338))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x1f23d46c8b9)) (.fork (leaf 0x1622b45582d) (leaf 0x125643274)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [1, 18, 34] (by decide)),(inc h 36 3 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩⟩,⟨⟨(bitC h 20 0 5 (by decide)),(up h 105 [106, 73, 41] (by decide))⟩,⟨(up h 70 [69, 66, 86] (by decide)),(inc h 12 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(start h 5 (by decide))⟩,(bitC h 29 1 5 (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 24 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(prev h 46 6 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 52 [60, 36, 20] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 111 [112, 109, 47] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(up h 99 [115, 67, 35] (by decide))⟩,⟨(up h 64 [60, 56, 48] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 120 [116, 104, 88] (by decide))⟩,⟨(up h 84 [82, 88, 116] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(prev h 40 5 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(filled h 62 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 8] (by decide)),(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(prev h 2 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 44] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩,⟨(up h 55 [56, 53, 119] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(prev h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 68 [67, 66, 76] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(up h 124 [122, 108, 92] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x1346614c0)) (leaf 0x1131b1)) (.fork (leaf 0x1be1fc3085f) (leaf 0x4e01c))) (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1be35c698c7)) (.fork (leaf 0x1a625c4a893) (leaf 0xdf5b736c)))) (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x118a2f)) (.fork (leaf 0x1f22043c877) (leaf 0xb3d60234))) (.fork (.fork (leaf 0xce12423807) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1c629c51883) (leaf 0x10960b264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x14b866)) (leaf 0x1822e45b899)) (.fork (leaf 0xda1ac2682d) (leaf 0x1aa34c2a853))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1c237c688a1)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x1d633c668cb)) (.fork (leaf 0x18a2944a885) (leaf 0x121812))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x15a2ac5188b) (leaf 0x11f637270)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x14968b288)) (leaf 0x1ea2d452895)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1be36c6989b)) (.fork (leaf 0x114195) (leaf 0xeadce252)))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x1ca33462885)) (.fork (leaf 0x1fe1fc3d877) (leaf 0xbe57523a))) (.fork (.fork (leaf 0x10914b) (leaf 0x1131ef)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x11361f43c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x154878)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1021c437831) (leaf 0x1f23a45c8a9))) (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0x1d239c718c7)) (.fork (leaf 0x1ba2744681d) (leaf 0xfddf425e)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c2344678cd)) (.fork (leaf 0x1922a444809) (leaf 0x124818))) (.fork (.fork (leaf 0xc216424819) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x17a2b44682d) (leaf 0x12a64d276)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(prev h 37 6 (by decide))⟩,(bitC h 23 1 3 (by decide))⟩,⟨(up h 47 [48, 63, 111] (by decide)),(filled h 13 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(prev h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 60 [59, 64, 124] (by decide)),(inc h 1 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 112 [111, 104, 80] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 66 [74, 82, 98] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 85 [86, 81, 69] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(inc h 43 6 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(inc h 16 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(up h 98 [102, 114, 66] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(inc h 4 1 (by decide))⟩⟩,⟨⟨(bitC h 36 0 4 (by decide)),(bitC h 54 1 3 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 28 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(pinD h 59 0 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(cycle h [84, 92, 116, 124] (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 22 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x12de54278)) (leaf 0x17e2bc5588f)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x4007f8f61dc3785f07e))) (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x3a03c0688ce19832048050)) (.fork (leaf 0x15626c4788b) (leaf 0xd9dac356)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x2b3)) (leaf 0x3783f05e8ba1682b04e03c)) (.fork (leaf 0xfa1e43a865) (leaf 0x1a2334648c5))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1be27c4b88f) (leaf 0x1035ff260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x14785e)) (leaf 0x17e2dc59837)) (.fork (leaf 0x1d21e438869) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ba3546689d)) (.fork (leaf 0x16e25c49817) (leaf 0x12b8a6)))) (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0x1ce32463847)) (.fork (leaf 0x1021f438861) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1e23b4748b1)) (.fork (leaf 0x1622a453829) (leaf 0x11762726c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x13ae6e280)) (leaf 0x16e2cc51893)) (.fork (leaf 0x1c61ac33863) (leaf 0x73))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1c23646a8c9)) (.fork (leaf 0x16a2644a893) (leaf 0xe35bf24e)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1822f4588a1)) (.fork (leaf 0xfa1ec3585b) (leaf 0xb8569236))) (.fork (.fork (leaf 0xd216428849) (leaf 0x3d83f0780ed1d43905606c)) (.fork (leaf 0x16a2b4548a5) (leaf 0x10c611420))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b807) (leaf 0x14e86c)) (leaf 0x1f23045c899)) (.fork (leaf 0x1da1f43682d) (leaf 0x15229444885))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x17627c4d81b) (leaf 0xf85e93d0)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1da3346588d)) (.fork (leaf 0x14e23c43883) (leaf 0xd159b244))) (.fork (.fork (leaf 0xea15429815) (leaf 0x1f23dc748b9)) (.fork (leaf 0x1d62ec5582b) (leaf 0x13a8c4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(inc h 35 7 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 21 [29, 53, 85] (by decide)),(low h 104 [103, 102, 100, 120, 72, 40] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(prev h 11 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(start h 1 (by decide))⟩,(low h 94 [93, 90, 86, 78, 126, 30] (by decide))⟩,⟨(up h 58 [60, 62, 50] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 52 [56, 60, 116] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(up h 99 [100, 115, 35] (by decide))⟩,⟨(up h 64 [62, 56, 48] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(up h 120 [118, 116, 88] (by decide))⟩,⟨(up h 84 [83, 88, 20] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(inc h 39 5 (by decide))⟩,(up h 89 [91, 81, 73] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(forced h 56 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 96 [94, 88, 80] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 52] (by decide)),(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 26 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [3, 27, 75] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 92 [96, 76, 124] (by decide))⟩,⟨(up h 54 [62, 22, 118] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(up h 124 [123, 116, 92] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x13365f4bc)) (leaf 0x1e230458891)) (.fork (leaf 0x1ba1f42e81d) (leaf 0x2023c4708c1))) (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x19a2b44e88d) (leaf 0xde5b524c)))) (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1fe3045f83f)) (.fork (leaf 0x1ee1fc3b837) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1c62cc528a3) (leaf 0x1328b4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x14a864)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xe21b43584d) (leaf 0x19231c24847))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1c237c6e8d9)) (.fork (leaf 0x3605c0a013225844018) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x3a0680c918c31044048)) (.fork (leaf 0x18a25442883) (leaf 0xca58d240))) (.fork (.fork (leaf 0xe218428849) (leaf 0x1161f5)) (.fork (leaf 0x2e0580a914c29044028) (leaf 0x11e635270)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x146685286)) (leaf 0x17a2d452835)) (.fork (leaf 0xde19c31827) (leaf 0x9a11406805))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1f63746d8d3)) (.fork (leaf 0x1aa2d44a885) (leaf 0xe8dca252)))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x1aa32462885)) (.fork (leaf 0x1021f43685d) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x15229c51827) (leaf 0x13583a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1320840c809) (leaf 0x17aeee2a4)) (leaf 0x1f62ec5983b)) (.fork (leaf 0x10a16f) (leaf 0x1822f45089d))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ea394718a5)) (.fork (leaf 0x13a2544681d) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1de3446788f)) (.fork (leaf 0x15226448889) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x3f43f07d8f21d43685d07a)) (.fork (leaf 0x1da2f4568a5) (leaf 0x12964b276)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(prev h 37 4 (by decide))⟩,(up h 88 [96, 72, 120] (by decide))⟩,⟨(up h 46 [62, 14, 110] (by decide)),(up h 128 [120, 112, 96] (by decide))⟩⟩,⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 13 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 95 [96, 127, 31] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 112 [111, 110, 108] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(up h 66 [65, 74, 98] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(bitC h 57 1 4 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 20] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(inc h 42 7 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(inc h 16 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(up h 98 [100, 106, 66] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 76] (by decide)),(inc h 57 7 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(cycle h [78, 80, 94, 96] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(low h 125 [126, 121, 117, 109, 93, 61] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x1306594b0)) (leaf 0x1822c4568a9)) (.fork (leaf 0xfa1842e84d) (leaf 0x2023fc788e1))) (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x19a2b44688b) (leaf 0xdc5b124a)))) (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1fe3045f8bb)) (.fork (leaf 0x2e83d03c0750e41902a034) (leaf 0x2023fc7c8f7))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1f23a4648a9)) (.fork (leaf 0x1822844e821) (leaf 0x105e04406))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x1488e0)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xf61bc35863) (leaf 0x620b414825))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1c237c6b85f)) (.fork (leaf 0x1b22644a889) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1d2344648c5)) (.fork (leaf 0x10e21441803) (leaf 0xc6d8630a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x1622a444829) (leaf 0x11ae2e26e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0x1428d4)) (leaf 0x1ea2d4598a5)) (.fork (leaf 0xea19431845) (leaf 0x790da1ac35061092))) (.fork (.fork (leaf 0x1621c418829) (leaf 0x1f23846c899)) (.fork (leaf 0x16a2644a885) (leaf 0xe65c5250)))) (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x400608be1782e058040)) (.fork (leaf 0x10a17b) (leaf 0xbad6e238))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x16a2b452885) (leaf 0x10e615428))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1320840c817) (leaf 0x1706d95b0)) (leaf 0x1f62f45d89b)) (.fork (leaf 0x1de1c437867) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1da3a4728e3)) (.fork (leaf 0x13a26c4a88d) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0xd20c414827) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x13224444885) (leaf 0x123896))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x1da2f4568ab) (leaf 0x126e4648a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(prev h 36 5 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨(up h 46 [48, 38, 62] (by decide)),(up h 128 [127, 120, 112] (by decide))⟩⟩,⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 95 [96, 93, 127] (by decide))⟩,⟨(low h 58 [57, 60, 50, 42, 26, 122] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 116 [124, 100, 84] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(pinD h 47 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(cycle h [18, 20, 22, 24] (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 111 [112, 107, 47] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 100 [98, 104, 116] (by decide))⟩,⟨(up h 65 [66, 67, 1] (by decide)),(prev h 6 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 84 [88, 68, 20] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨(up h 24 [20, 56, 88] (by decide)),(up h 108 [112, 124, 76] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(inc h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(inc h 3 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 76] (by decide)),(prev h 54 7 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩,⟨(up h 55 [56, 51, 119] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 52] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 68 [66, 72, 76] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0x13f8ce)) (leaf 0x16e2d459833)) (.fork (leaf 0x10aa13) (leaf 0x5b036))) (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1ae34c63897)) (.fork (leaf 0x1a626c4b893) (leaf 0xe05b9370)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1822fc5e841)) (.fork (leaf 0x1f21e43a859) (leaf 0xb55632c4))) (.fork (.fork (leaf 0x28c3183305609c11c21006) (leaf 0x1e23b4758ad)) (.fork (leaf 0x2c8550a614828c41022) (leaf 0x10a60d264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0x14c868)) (leaf 0x1f22e45b899)) (.fork (leaf 0xfa1c43684d) (leaf 0x1ca38c32863))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1c23746c861)) (.fork (leaf 0x13a26c4988b) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1b63346584b)) (.fork (leaf 0x3105208c11021441004) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x1f23dc5b877)) (.fork (leaf 0x1762b45582b) (leaf 0x139842)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x14c69128a)) (leaf 0x3d05e0b816a2904a034)) (.fork (leaf 0xd219c24829) (leaf 0xda1341680d))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x16e2644b893) (leaf 0xec5d1254)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ca31442845)) (.fork (leaf 0x1021fc3e861) (leaf 0xc057923a))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1e23bc76871)) (.fork (leaf 0x1ce2a453827) (leaf 0x114621440))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0x1857032aa)) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1021c434851) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x1821041f831) (leaf 0x1de39c718a7)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1e2344668c9)) (.fork (leaf 0x115189) (leaf 0xd7da834e))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x1fe3ec778df)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x12be50278)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨(conC h 4 (by decide)),(filled h 26 (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(prev h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 96 [95, 94, 32] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(prev h 1 4 (by decide))⟩⟩,⟨⟨(low h 35 [33, 39, 43, 51, 3, 99] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 65, 17] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 54 [56, 62, 38] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 112 [110, 108, 48] (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 101 [102, 109, 37] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 44 5 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 52 [51, 36, 20] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 17 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 98 [114, 66, 34] (by decide))⟩,⟨(up h 64 [63, 62, 48] (by decide)),(inc h 4 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 120 [119, 118, 56] (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(inc h 60 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(bitC h 3 1 4 (by decide)),(prev h 11 3 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(up h 127 [125, 119, 111] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x12c6514a0)) (leaf 0x2f0580ad1542904602c)) (.fork (leaf 0xf61742d853) (leaf 0x1fe3dc778bf))) (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1e2384688c9)) (.fork (leaf 0x15623c4688b) (leaf 0xd8daa248)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x15787e)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1021c428831) (leaf 0x1822fc5c8b7))) (.fork (.fork (leaf 0x18210418821) (leaf 0x1ce38c638a7)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1308b0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x14685c)) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0xf21a432849) (leaf 0x15e23c1780f))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1ae2644b887) (leaf 0xed5d3254)))) (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x1151c5)) (.fork (leaf 0x1021fc38861) (leaf 0x11e80c))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1e23bc74871)) (.fork (leaf 0x1ce2dc53827) (leaf 0x11562326a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x137e6827e)) (leaf 0x1762d459833)) (.fork (leaf 0x1c220430821) (leaf 0x43))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1a626c49883) (leaf 0x12781e)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1822fc588a1)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xb6d662ca))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1e23b4728ad)) (.fork (leaf 0x15229451885) (leaf 0x10ae0e41a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x165ec4298)) (leaf 0x1f23045c8b5)) (.fork (leaf 0xe21b42682d) (leaf 0x1021f43886d))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1c236450861)) (.fork (leaf 0x1762744d88b) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x19a32c4584b)) (.fork (leaf 0x11e22443883) (leaf 0xcf597242))) (.fork (.fork (leaf 0xb215429845) (leaf 0x112a23)) (.fork (leaf 0x1d62b45582b) (leaf 0x121e3c272)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(prev h 35 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(up h 127 [123, 119, 95] (by decide))⟩⟩,⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 104 [100, 112, 120] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(inc h 11 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(cycle h [91, 92, 95, 96] (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(pinD h 45 0 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(up h 64 [63, 56, 48] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 120 [119, 116, 56] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 38 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 48 [64, 16, 112] (by decide)),(forced h 32 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 14 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 96 [95, 88, 80] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 1 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 82 [81, 84, 66] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(inc h 51 7 (by decide))⟩,(up h 92 [90, 96, 124] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(cycle h [54, 56, 62, 64] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 112 [108, 80, 48] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(up h 101 [102, 69, 37] (by decide))⟩,⟨(up h 67 [68, 65, 71] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 85 [86, 117, 21] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0x13165b27a)) (leaf 0x1e2304588ad)) (.fork (leaf 0xfa1742a84d) (leaf 0x2023e4788e1))) (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x15a27446885) (leaf 0xdcdb2362)))) (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1ee1fc3c877) (leaf 0xb0559232))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x1161e9)) (.fork (leaf 0x1822844c821) (leaf 0x106e06262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x1576a754c)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xf61ac3184b) (leaf 0x15a2ac1682b))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1fe3846f89f)) (.fork (leaf 0x1b22844c889) (leaf 0x12c828)))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x1d234464849)) (.fork (leaf 0x11621441803) (leaf 0xc8589310))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x3a05c0b015229044028) (leaf 0x11c63126e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x142e7e284)) (leaf 0x1ea2d459835)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x10a20c02803))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1f236464899)) (.fork (leaf 0x1aa2d44c895) (leaf 0xe75c738c)))) (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0x1aa334648c5)) (.fork (leaf 0x1021f43d86d) (leaf 0xbbd70238))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1fe3c47786f)) (.fork (leaf 0x1ca2b452885) (leaf 0x10fe18268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1321640c817) (leaf 0x173ee05be)) (leaf 0x17e2ec5989b)) (.fork (leaf 0x1de1c43782f) (leaf 0x1722dc4c897))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x1d2394718a5)) (.fork (leaf 0x1ba2744d88d) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x1521a414827) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x15226444885) (leaf 0xd45a1340))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x1622b45282d) (leaf 0x127e48276)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(inc h 36 7 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(up h 128 [124, 120, 112] (by decide))⟩⟩,⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(prev h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 59 [60, 63, 123] (by decide)),(inc h 0 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(bitC h 51 1 4 (by decide))⟩,⟨(up h 80 [76, 96, 16] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(prev h 47 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 111 [112, 127, 79] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(up h 100 [104, 116, 36] (by decide))⟩,⟨(up h 65 [66, 69, 1] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 84 [82, 88, 92, 68, 116, 20] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 41 7 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 108 [100, 124, 76] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 3 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 119 [120, 127, 55] (by decide))⟩,⟨(up h 82 [86, 66, 114] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 44, 76] (by decide)),(prev h 55 7 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 55 [56, 23, 119] (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 52, 84] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(prev h 10 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 34 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x107103) (leaf 0x13d8ca)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0xc21742d81d) (leaf 0x4007f8fa1ec3b85f07e))) (.fork (.fork (leaf 0x10712b) (leaf 0x1b635469853)) (.fork (leaf 0x13a23445885) (leaf 0xdadae24a)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x2b9)) (leaf 0x1141bd)) (.fork (leaf 0xf21d432835) (leaf 0x1c2374688cd))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1c23045089f) (leaf 0x1318b2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x153ea028e)) (leaf 0x1ee2fc5b897)) (.fork (leaf 0x1d21c434829) (leaf 0xc216410819))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1fe3846f8db)) (.fork (leaf 0x1ae2dc4b817) (leaf 0xf05d93b0)))) (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0x1ae31c43847)) (.fork (leaf 0x1021f430841) (leaf 0xc458123c))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x1e23b458871)) (.fork (leaf 0x1622a452889) (leaf 0x118e2a26c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x13be704de)) (leaf 0x10d1b3)) (.fork (leaf 0xda1a432863) (leaf 0x7e07c))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1f23646a8c9)) (.fork (leaf 0x16a25449885) (leaf 0x128820)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x202304588a1)) (.fork (leaf 0x1f61f43d83b) (leaf 0xb956b2d4))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x1121ed)) (.fork (leaf 0x15a2a452825) (leaf 0x10d613266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x16ced229c)) (leaf 0x17a2ec5989b)) (.fork (leaf 0xe21bc3582f) (leaf 0x15a29446885))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1d639471863)) (.fork (leaf 0x1b62ec4d88b) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x620a413825) (leaf 0x1da3446688d)) (.fork (leaf 0x18e29c47887) (leaf 0xd259d244))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x1f23d474879)) (.fork (leaf 0x1da2c4568ab) (leaf 0x124e42482)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(bitC h 0 0 3 (by decide)),(pinD h 36 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩,⟨⟨(bitC h 20 0 3 (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 70 [69, 66, 78] (by decide)),(inc h 12 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(start h 4 (by decide))⟩,(bitC h 29 1 3 (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(cycle h [102, 104, 110, 112] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 80 [79, 96, 112] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 46 6 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 52 [56, 20, 116] (by decide)),(cycle h [12, 16, 44, 48] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(up h 99 [107, 67, 35] (by decide))⟩,⟨(up h 64 [62, 48, 32] (by decide)),(inc h 5 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(up h 120 [118, 88, 56] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(prev h 39 7 (by decide))⟩,(bitC h 24 1 0 (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(filled h 61 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 61 [62, 29, 125] (by decide)),(prev h 2 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(bitC h 53 1 2 (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 53 7 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(cycle h [66, 70, 82, 86] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 24] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 67 [71, 83, 99] (by decide)),(inc h 9 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(prev h 33 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x13466127c)) (leaf 0x1101b1)) (.fork (leaf 0x1be1842f857) (leaf 0x4c018))) (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1b235c69897)) (.fork (leaf 0x340580a012223044010) (leaf 0xdf5b724c)))) (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1fe2fc5b83f)) (.fork (leaf 0x108177) (leaf 0x11a884))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1c62cc538a3) (leaf 0x108e0a412))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x15eeb6294)) (leaf 0x1822e45b8a9)) (.fork (leaf 0xfa1b43582d) (leaf 0x1021c430851))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1c237c6c8a1)) (.fork (leaf 0x2e05009912c25044018) (leaf 0xf4de23c2)))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x1b633c668cb)) (.fork (leaf 0x18a25444885) (leaf 0xcbd90240))) (.fork (.fork (leaf 0x1a21c430851) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x1762b4558a3) (leaf 0x11ee3646a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e03c05807) (leaf 0x148e8a288)) (leaf 0x1ea2f45a835)) (.fork (leaf 0xce18c23827) (leaf 0xb21240c809))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x111195) (leaf 0xea5cd252)))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1aa33462885)) (.fork (leaf 0x1021fc2f83f) (leaf 0x11d88a))) (.fork (.fork (leaf 0x2943283505a09c12c2100a) (leaf 0x3dc3c0778ea1cc3385706e)) (.fork (leaf 0x16e2a453887) (leaf 0x11361f26a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x17e6f52a6)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1021c437851) (leaf 0x1822e4588a9))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x17a2744681d) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1de37c6788f)) (.fork (leaf 0x19226444809) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xf21842c849) (leaf 0x1141fb)) (.fork (leaf 0x1da2f45688d) (leaf 0x129e4c496)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(inc h 37 6 (by decide))⟩,(bitC h 23 1 1 (by decide))⟩,⟨(up h 47 [48, 43, 111] (by decide)),(filled h 11 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(inc h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 95 [91, 127, 31] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(pinD h 1 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(prev h 25 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(inc h 49 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(cycle h [40, 48, 56, 64] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 112 [111, 108, 80] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(prev h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 66 [68, 74, 98] (by decide)),(inc h 7 7 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 104] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 31 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 3, 71] (by decide)),(inc h 43 5 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(inc h 16 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(up h 98 [102, 106, 66] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 37 [39, 33, 45, 53, 5, 101] (by decide)),(low h 119 [120, 117, 115, 103, 87, 55] (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(inc h 58 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(cycle h [84, 88, 92, 96] (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(prev h 34 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x12d6534a4)) (leaf 0x15e2ac5388f)) (.fork (leaf 0xf616c2981b) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (leaf 0x1560ec1580b) (leaf 0x1e238468851)) (.fork (leaf 0x19623c45883) (leaf 0xd9dac248)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d80b) (leaf 0x18ff182b0)) (leaf 0x17a2d45689d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x2023fc608bf))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f23c4748e5)) (.fork (leaf 0x17e27c4b88f) (leaf 0x102dfe260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x150e9a28c)) (leaf 0x1ee2fc5b8b3)) (.fork (leaf 0xf21c434829) (leaf 0x1322540c815))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1c23744e85d)) (.fork (leaf 0x16e25c49887) (leaf 0x12b826)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ae32463847)) (.fork (leaf 0x1021f43c841) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1e23b4748d1)) (.fork (leaf 0x1d22c4548a7) (leaf 0x116e2626c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x13a66d280)) (leaf 0x1762dc59833)) (.fork (leaf 0x1c619431823) (leaf 0x70060))) (.fork (.fork (leaf 0x620b414811) (leaf 0x1f23646b899)) (.fork (leaf 0x13225449885) (leaf 0xe2dbe24e)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1822f45c841)) (.fork (leaf 0x1f61fc3e87b) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x19212422809) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x16a29451885) (leaf 0x10c611266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0x1696cb29a)) (leaf 0x1f23045c8a9)) (.fork (leaf 0xfa1b42682d) (leaf 0x13225444885))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x400708de1b836050060)) (.fork (leaf 0x1b62744d81b) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x14e0dc13807) (leaf 0x1ba3346588d)) (.fork (leaf 0x12e23c43883) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x1f23dc748d9)) (.fork (leaf 0x1762ac4582b) (leaf 0x13a844)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(prev h 35 6 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨(up h 45 [41, 61, 13] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 21 [29, 5, 85] (by decide)),(up h 104 [112, 120, 40] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 11 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 77] (by decide)),(inc h 63 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 116 [114, 120, 124] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(inc h 45 7 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩,⟨(up h 52 [56, 60, 20] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 110 [112, 78, 46] (by decide))⟩,⟨(up h 75 [73, 67, 91] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 99 [100, 107, 35] (by decide))⟩,⟨(up h 64 [62, 60, 32] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 120 [118, 116, 104] (by decide))⟩,⟨(up h 84 [83, 88, 116] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(inc h 39 4 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨(up h 49 [50, 17, 113] (by decide)),(filled h 47 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 8] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(inc h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 96 [94, 92, 32] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 36 [34, 4, 100] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(inc h 52 7 (by decide))⟩,(up h 92 [96, 84, 124] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(cycle h [66, 68, 74, 76] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 3, 83] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(up h 124 [123, 116, 108] (by decide))⟩,⟨(up h 85 [93, 69, 21] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x13365f27c)) (leaf 0x1822c454831)) (.fork (leaf 0x1ba1f42e84d) (leaf 0x2023e460881))) (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ea35469895)) (.fork (leaf 0x15a2344280d) (leaf 0x12689c)))) (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1fe3045f89f)) (.fork (leaf 0xfe1dc2b837) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1c62ac528a3) (leaf 0x132834))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x15b6af55c)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xfa1c43686b) (leaf 0xa213424845))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x116a2b)) (.fork (leaf 0x3605c0a013225044018) (leaf 0xf3de03be)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x3a06c0c918c31044048)) (.fork (leaf 0x12a22442883) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1141f5)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x11de34466)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x145e84286)) (leaf 0x1ea2f45a8a5)) (.fork (leaf 0xde19c31847) (leaf 0x5a09406805))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1ba36c698cb)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1298a2)))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x1ca354648c5)) (.fork (leaf 0x1021f43a85d) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1fe3bc738af)) (.fork (leaf 0x15229c51887) (leaf 0x111e1c268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1528f4)) (leaf 0x1762cc4d83b)) (.fork (leaf 0x108a0f) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ea394718c5)) (.fork (leaf 0x1422744681d) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0x1a233c6388f)) (.fork (leaf 0x15222442809) (leaf 0xd55a3344))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x1da2c45682d) (leaf 0x128e4a492)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(inc h 37 4 (by decide))⟩,(up h 88 [84, 96, 24] (by decide))⟩,⟨(up h 46 [38, 62, 110] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩⟩,⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(pinD h 13 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 95 [96, 79, 127] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(prev h 48 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 54 [53, 56, 62] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(prev h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(up h 66 [65, 68, 74] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 31 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(inc h 42 6 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 83 [84, 81, 67] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(conC h 3 (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(prev h 34 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x13065927a)) (leaf 0x1e2304588af)) (.fork (leaf 0xc21742a81d) (leaf 0x2023fc7c8c1))) (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1b634c49853)) (.fork (leaf 0x19a2744688b) (leaf 0xdbdb035e)))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x63e)) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1ea1f43a835) (leaf 0x2023e4788e9))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x1e23a4648a9)) (.fork (leaf 0x1c23045089d) (leaf 0x105e04262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x148860)) (leaf 0x1ee2dc4b837)) (.fork (leaf 0xda1ac3182b) (leaf 0x1c628c31823))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1422644a819) (leaf 0xf15db3b4)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1d2344648c7)) (.fork (leaf 0x14621c42883) (leaf 0xc6585308))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1e234458871)) (.fork (leaf 0x1d22c454889) (leaf 0x11a62d26e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x142854)) (leaf 0x17a2d459835)) (.fork (leaf 0xda19431825) (leaf 0x3905a0ac15021012))) (.fork (.fork (leaf 0xe20c414811) (leaf 0x1c236464859)) (.fork (leaf 0x13a2644a815) (leaf 0xe5dc4386)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x400608be1782e050040)) (.fork (leaf 0x10817b) (leaf 0x11c888))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x1ca2a452885) (leaf 0x10e615266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c817) (leaf 0x1706d929e)) (leaf 0x1f62f45d8ab)) (.fork (leaf 0xe21bc3382f) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1d638c51863)) (.fork (leaf 0x1422744d88d) (leaf 0xfa5ed25c)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1da3344684d)) (.fork (leaf 0x15226444887) (leaf 0x123816))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x17a2b45588d) (leaf 0x126e46274)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(inc h 36 5 (by decide))⟩,(up h 88 [87, 96, 120] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩⟩,⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 105 [109, 73, 41] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(finish h)⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 58 [62, 26, 122] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 76 [74, 80, 12] (by decide)),(prev h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 100 [99, 104, 116] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(prev h 6 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 120 [104, 88, 56] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨(up h 24 [20, 8, 56] (by decide)),(up h 108 [112, 100, 44] (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(prev h 15 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(pinD h 3 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 82 [84, 66, 114] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 44] (by decide)),(inc h 54 7 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 21 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x13f84e)) (leaf 0x16e2d459893)) (.fork (leaf 0x1be1fc2f857) (leaf 0x5a034))) (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1ee35c698c7)) (.fork (leaf 0x1a62cc4a893) (leaf 0xe05b924c)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1822fc5e8a1)) (.fork (leaf 0x1f21e43a869) (leaf 0xb4d622c2))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1c62cc51883) (leaf 0x109e0c416))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x1626bd296)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xe21b43282d) (leaf 0x1021f43085d))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1c23746c8a1)) (.fork (leaf 0x1b627c4e89b) (leaf 0xf5de43c6)))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x1b63346588b)) (.fork (leaf 0x3105209411021441004) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1d62ec568ab) (leaf 0x11fe3846e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x420440780d) (leaf 0x1458da)) (leaf 0x1ea2d44a835)) (.fork (leaf 0xf21a433829) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x1f636c6989b)) (.fork (leaf 0x13225c49887) (leaf 0x12a8a4)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1aa31442845)) (.fork (leaf 0x1021fc3e871) (leaf 0xbfd7823a))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x1e23bc768b1)) (.fork (leaf 0x15229c43827) (leaf 0x11462126a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0x1558fa)) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1021c436851) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1de39c718c7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1c2344668c9)) (.fork (leaf 0x113189) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xf216424819) (leaf 0x1fe3ec7b8bf)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x13c8c8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 47 [43, 63, 111] (by decide)),(filled h 25 (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(inc h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 96 [95, 94, 80] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(prev h 1 3 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(inc h 50 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(cycle h [46, 48, 62, 64] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 112 [110, 108, 80] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 31 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 16] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 98 [106, 66, 34] (by decide))⟩,⟨(up h 64 [63, 62, 56] (by decide)),(inc h 4 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(up h 120 [119, 118, 88] (by decide))⟩,⟨(up h 83 [84, 67, 19] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(bitC h 3 1 3 (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(up h 127 [125, 123, 95] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x12ce524a2)) (leaf 0x1622bc5388f)) (.fork (leaf 0xbe16c2981b) (leaf 0x1fe3bc6f8bf))) (.fork (.fork (leaf 0x1560ec15823) (leaf 0x1c234464851)) (.fork (leaf 0x13623c45883) (leaf 0xd95ab248)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x18c7112ae)) (leaf 0x1822f45a89d)) (.fork (leaf 0x1e220438831) (leaf 0x2023e4608b9))) (.fork (.fork (leaf 0x18220420821) (leaf 0x1f23a4738c9)) (.fork (leaf 0x13e26c4b88f) (leaf 0x101dfc260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x14fe9828c)) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0xd219424829) (leaf 0x1a624c29813))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1c23746a89d)) (.fork (leaf 0x16e2644b817) (leaf 0xee5d5254)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x19e32463847)) (.fork (leaf 0x1021f43c871) (leaf 0xc1d7c23c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1e23bc58871)) (.fork (leaf 0x1131a7) (leaf 0x13683c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x140850)) (leaf 0x1762dc598a3)) (.fork (leaf 0x1c619c32863) (leaf 0x64048))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1c23646b899)) (.fork (leaf 0x1a62cc49883) (leaf 0xe1dbc24e)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1822f45c8b1)) (.fork (leaf 0xfe1f43d85b) (leaf 0x11b886))) (.fork (.fork (leaf 0xd216424845) (leaf 0x1e23b45686d)) (.fork (leaf 0x15a29451885) (leaf 0x1338b6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x14d8ea)) (leaf 0x1f22e45a899)) (.fork (leaf 0xfa1b43282d) (leaf 0x1021f43c875))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x400708de1b034050060)) (.fork (leaf 0x1b62ec4e89b) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1da334658c5)) (.fork (leaf 0x14e23c44887) (leaf 0x122894))) (.fork (.fork (leaf 0xba15429815) (leaf 0x1f23dc7a8d9)) (.fork (leaf 0x1762ac5188b) (leaf 0x122e3e272)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(prev h 35 5 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(up h 127 [119, 111, 95] (by decide))⟩⟩,⟨⟨(up h 21 [17, 29, 85] (by decide)),(up h 104 [100, 112, 40] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(inc h 62 7 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 56 [64, 24, 120] (by decide)),(cycle h [92, 96, 124, 128] (by decide))⟩⟩,⟨⟨(up h 32 [16, 64, 96] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(inc h 45 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 52 [50, 36, 20] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 99 [100, 103, 35] (by decide))⟩,⟨(up h 64 [62, 60, 56] (by decide)),(inc h 5 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 120 [119, 88, 56] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(filled h 35 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 14 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 96 [94, 92, 88] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(pinD h 2 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 52] (by decide)),(up h 118 [120, 86, 54] (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(pinD h 52 1 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(cycle h [58, 60, 62, 64] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(up h 124 [123, 122, 108] (by decide))⟩,⟨(up h 85 [81, 93, 69] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x13e84c)) (leaf 0x1822c454891)) (.fork (leaf 0xfa1742a81d) (leaf 0x2023e478881))) (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1ea354698c5)) (.fork (leaf 0x13a2344280d) (leaf 0xdd5b3364)))) (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1822fc5b83f)) (.fork (leaf 0xf21dc2b837) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x10c145) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1c230450821) (leaf 0x107607262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x157ea854e)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xd618c2582b) (leaf 0x1021c420831))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1fe37c6d85f)) (.fork (leaf 0x1b22844c819) (leaf 0xf35df258)))) (.fork (.fork (.fork (leaf 0x2482903203405809411004) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0x12621441803) (leaf 0x120890))) (.fork (.fork (leaf 0xe21842884d) (leaf 0x3e83f07a8f21c83505a074)) (.fork (leaf 0x3a05c0a914c29044028) (leaf 0x11d633270)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x1438d6)) (leaf 0x1ea2e45a835)) (.fork (leaf 0xd219c31827) (leaf 0x9211404805))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1b23244c859)) (.fork (leaf 0x1aa2744a885) (leaf 0xe7dc838e)))) (.fork (.fork (.fork (leaf 0x240280300400420780e010) (leaf 0x19a32462885)) (.fork (leaf 0xfa1ec3a86d) (leaf 0xbc571238))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1ca2d452885) (leaf 0x110e1a268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1320640a809) (leaf 0x1776e72a2)) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xfe1bc3384f) (leaf 0x1c236450899))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x1da394718c5)) (.fork (leaf 0x1ba2744d81d) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x13222442809) (leaf 0xd4da2342))) (.fork (.fork (leaf 0xb215c24819) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1da2c45688d) (leaf 0x128649490)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 88 [84, 96, 72] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩⟩,⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(prev h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 95 [96, 91, 31] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 80 [96, 112, 16] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(prev h 47 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(cycle h [24, 32, 56, 64] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 111 [109, 127, 47] (by decide))⟩,⟨(up h 76 [80, 108, 12] (by decide)),(inc h 19 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 22, 26, 2, 50, 82] (by decide)),(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(low h 122 [121, 126, 114, 106, 90, 58] (by decide))⟩,⟨(low h 84 [83, 82, 92, 68, 116, 20] (by decide)),(inc h 31 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 108 [100, 76, 44] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 14, 8, 32, 48, 80] (by decide)),(up h 98 [100, 102, 66] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(inc h 3 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 82 [90, 66, 114] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 76] (by decide)),(inc h 56 7 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(cycle h [76, 80, 108, 112] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(prev h 34 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x12fe5827a)) (leaf 0x1822c4578ad)) (.fork (leaf 0xba16c2681d) (leaf 0x2023fc7c8f1))) (.fork (.fork (leaf 0x620b415825) (leaf 0x1b635c69853)) (.fork (leaf 0x19a23445885) (leaf 0xdb5af35c)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x2bd)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xfa1d432835) (leaf 0x1c237c6e8db))) (.fork (.fork (leaf 0x18a15424845) (leaf 0x1f23c4748a9)) (.fork (leaf 0x1c22844e899) (leaf 0x105603262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1546a128e)) (leaf 0x1ee2dc53897)) (.fork (leaf 0xde1b435863) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x13225c4a889) (leaf 0xf0dda3b2)))) (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0x38c3986b0ce19031c61086)) (.fork (leaf 0x1021c430841) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1e23a468871)) (.fork (leaf 0x1622a452829) (leaf 0x1378be)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x13ee764ea)) (leaf 0x17a2d459895)) (.fork (leaf 0xd219431845) (leaf 0x2702e03c04005006))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1f23846c8c9)) (.fork (leaf 0x16a2744c895) (leaf 0xe55c3250)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x400608be1702c050040)) (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0xba56d2d8))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x1161ed)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x10de14266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1320640b815) (leaf 0x14f8ee)) (leaf 0x17a2ec5983b)) (.fork (leaf 0xfe1c437867) (leaf 0x16a2944a885))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1d639c71863)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0xd20a413825) (leaf 0x1da3346284d)) (.fork (leaf 0x15222443885) (leaf 0xd2d9e244))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x17a2b4558a5) (leaf 0x125e44274)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(inc h 36 4 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩⟩,⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 70 [69, 66, 102] (by decide)),(prev h 12 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(start h 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(cycle h [109, 110, 111, 112] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 98] (by decide)),(up h 116 [120, 124, 84] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(inc h 46 7 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(low h 99 [100, 97, 103, 107, 115, 67] (by decide))⟩,⟨(up h 64 [56, 48, 32] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 120 [116, 104, 56] (by decide))⟩,⟨(up h 84 [82, 88, 20] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(prev h 40 6 (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 108 [112, 100, 124] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 15 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(prev h 2 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 76] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 55 [56, 51, 63] (by decide)),(cycle h [66, 74, 82, 90] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 52] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 68 [67, 66, 84] (by decide)),(inc h 9 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x134e6227c)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xfe17c2d84f) (leaf 0x54028))) (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x1a626c4a893) (leaf 0xdfdb824c)))) (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1822fc5e8b9)) (.fork (leaf 0x1f21e43b859) (leaf 0xb4561234))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0x1d638c658ab)) (.fork (leaf 0x1c62cc558a3) (leaf 0x10960b414))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x14b8e6)) (leaf 0x1f23045c8b7)) (.fork (leaf 0xfa1c436865) (leaf 0x1ae34c2b853))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1c237c50861)) (.fork (leaf 0x13e2744d893) (leaf 0xf55e33c4)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x19e3346584b)) (.fork (leaf 0x3105209411822042804) (leaf 0x121892))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1fe3e47b877)) (.fork (leaf 0x15a2ac5182b) (leaf 0x11f63746c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x149e8c288)) (leaf 0x16a2944a835)) (.fork (leaf 0xe21a433849) (leaf 0xd212414809))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1f636c698cb)) (.fork (leaf 0x115195) (leaf 0xeb5cf252)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ca33462845)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xbed7623a))) (.fork (.fork (leaf 0x10c14b) (leaf 0x114a27)) (.fork (leaf 0x16e2a453827) (leaf 0x113e2026a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x181efc2a8)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1e22043886f) (leaf 0x1822f4588ad))) (.fork (.fork (leaf 0x10413f) (leaf 0x1d239c718a7)) (.fork (leaf 0x1ba2f44e81d) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1c2344678c9)) (.fork (leaf 0x3103205409812022443008) (leaf 0x124898))) (.fork (.fork (leaf 0x1b21842c849) (leaf 0x1fe3ec7b8ef)) (.fork (leaf 0x1da2f45682d) (leaf 0x12a64d498)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(inc h 37 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(filled h 19 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(inc h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 96 [95, 94, 92] (by decide))⟩,⟨(up h 60 [59, 44, 124] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 92 [91, 96, 124] (by decide))⟩,⟨(up h 54 [56, 50, 62] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 112 [111, 80, 48] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 85 [86, 81, 21] (by decide)),(prev h 31 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(inc h 43 7 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(cycle h [4, 20, 36, 52] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 16 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 4 2 (by decide))⟩⟩,⟨⟨(bitC h 36 0 5 (by decide)),(conC h 9 (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 59 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 56 [55, 64, 120] (by decide)),(cycle h [86, 88, 94, 96] (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(low h 68 [67, 72, 76, 84, 100, 4] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(up h 127 [125, 123, 119] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(prev h 34 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x12de544a6)) (leaf 0x1de2bc5588f)) (.fork (leaf 0xc21742d84d) (leaf 0x4007f8fa1dc3785f07e))) (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x1131d1)) (.fork (leaf 0x1962ac4788b) (leaf 0x12581a)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x2b5)) (leaf 0x10e1bd)) (.fork (leaf 0xfa1e43a835) (leaf 0x1c2364688c9))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x1e23a4728a9)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x103e00260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1478de)) (leaf 0x1ee2dc59837)) (.fork (leaf 0xe21a424829) (leaf 0x13225c0c817))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ba3344e85d)) (.fork (leaf 0x16e27c4b817) (leaf 0xefdd8256)))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x19231c43847)) (.fork (leaf 0x1021f438841) (leaf 0xc3d8023c))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1e23b474871)) (.fork (leaf 0x1d22a453889) (leaf 0x117e2826c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c0680b) (leaf 0x13b66f280)) (leaf 0x1762cc51893)) (.fork (leaf 0x1c619c31823) (leaf 0xf3))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f23846c8d5)) (.fork (leaf 0x13a25449885) (leaf 0xe3dc024e)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1822f458841)) (.fork (leaf 0xfa1ec3583b) (leaf 0xb85692d0))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x3d83f0780ed1d43906606c)) (.fork (leaf 0x15a2a452885) (leaf 0x10ce12266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x14e8ec)) (leaf 0x1f22e454899)) (.fork (leaf 0xfe1c43786b) (leaf 0x19231444885))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x400708de1b836068060)) (.fork (leaf 0x17626c4988b) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1da344668c5)) (.fork (leaf 0x18e23c43883) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1f23dc6c8b9)) (.fork (leaf 0x1622b4558a5) (leaf 0x124641274)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(prev h 35 7 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(bitC h 39 1 3 (by decide))⟩,⟨(up h 69 [71, 85, 101] (by decide)),(pinD h 12 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(start h 2 (by decide))⟩,(bitC h 29 1 0 (by decide))⟩,⟨(up h 58 [60, 62, 26] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩,⟨(up h 52 [56, 36, 20] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 18 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(up h 99 [100, 67, 35] (by decide))⟩,⟨(up h 64 [62, 56, 32] (by decide)),(inc h 5 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 120 [118, 116, 56] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 37] (by decide)),(inc h 39 6 (by decide))⟩,(up h 89 [93, 81, 73] (by decide))⟩,⟨(up h 49 [51, 17, 113] (by decide)),(forced h 56 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 108 [106, 112, 124] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(inc h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 96 [94, 88, 32] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 2 3 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(low h 118 [117, 120, 114, 126, 102, 54] (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 92 [84, 76, 124] (by decide))⟩,⟨(up h 55 [56, 53, 63] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩,⟨(up h 77 [73, 69, 93] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 67 [65, 71, 99] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 124 [123, 108, 92] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(inc h 33 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9204404805) (leaf 0x133e6027c)) (leaf 0x1e230458831)) (.fork (leaf 0xc217c2d84f) (leaf 0x20238460881))) (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1be3646b8d3)) (.fork (leaf 0x15a2744680d) (leaf 0xdedb624c)))) (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xee19c2b837) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1c629451883) (leaf 0x108609264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x14a8e4)) (leaf 0x1722dc5a899)) (.fork (leaf 0xe21b43582d) (leaf 0xe21a428849))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1c237c6e8a1)) (.fork (leaf 0x3605c09912c25044018) (leaf 0xf45e13c0)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x360680c918c31044048)) (.fork (leaf 0x12a23444885) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xe214424811) (leaf 0x1181f5)) (.fork (leaf 0x3a05c0b015229852088) (leaf 0x11e635468)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x144858)) (leaf 0x1ea2f45a895)) (.fork (leaf 0xee19c31847) (leaf 0x6a0940a805))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ba36c6989b)) (.fork (leaf 0x3283505a09c13025442014) (leaf 0xe95cb252)))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x1ca32462885)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1fe3bc6786f)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1358ba))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13216410819) (leaf 0x153876)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x1021c43786d) (leaf 0x1622b4548a5))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x17a2744a81d) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0x1be33c6588f)) (.fork (leaf 0x1922a44c889) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xb215424819) (leaf 0x10ea1b)) (.fork (leaf 0x15a2944682d) (leaf 0x12964b494)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 36] (by decide)),(inc h 37 5 (by decide))⟩,(up h 88 [96, 120, 24] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩⟩,⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 13 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 25 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 112 [111, 110, 80] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(prev h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(up h 66 [68, 70, 74] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 8] (by decide)),(bitC h 57 1 5 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 116] (by decide)),(prev h 31 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(cycle h [2, 10, 18, 26] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(low h 74 [76, 78, 66, 90, 106, 10] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(up h 98 [100, 114, 66] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 119 [127, 103, 55] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 44, 76] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 34 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x130e5a27a)) (leaf 0x1622b454831)) (.fork (leaf 0xc21742681d) (leaf 0x2023fc788c1))) (.fork (.fork (leaf 0xda0b415825) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x19a24446885) (leaf 0xdc5b1360)))) (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1822fc5d83f)) (.fork (leaf 0x10c175) (leaf 0x119802))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x1f23a464869)) (.fork (leaf 0x1c22844c891) (leaf 0x106605262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x156ea6290)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xde1ac3184b) (leaf 0x15229c14827))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1fe3846f8cf)) (.fork (leaf 0x13225444819) (leaf 0xf1ddc3b6)))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x1d232462849)) (.fork (leaf 0x12622c42883) (leaf 0xc758730c))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1d22c454829) (leaf 0x11b62f26e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x141e7c284)) (leaf 0x1ea2d459895)) (.fork (leaf 0xea19431825) (leaf 0x3906a0cc19021022))) (.fork (.fork (leaf 0x1621c420831) (leaf 0x1f23846c859)) (.fork (leaf 0x1aa2644a885) (leaf 0xe6dc6250)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x10c17b) (leaf 0xbb56f238))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x1fe3c4778cf)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x134838))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1508f0)) (leaf 0x1f62f45d83b)) (.fork (leaf 0x1de1fc3886f) (leaf 0x1722d44c895))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x1ba2744d895) (leaf 0xfadee3da)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x15224444885) (leaf 0xd3da0246))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x1622b45288d) (leaf 0x13b846)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(inc h 36 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(up h 128 [127, 120, 96] (by decide))⟩⟩,⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 70 [72, 66, 102] (by decide)),(prev h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 95 [96, 93, 31] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(pinD h 0 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(up h 116 [124, 100, 52] (by decide))⟩,⟨(up h 80 [76, 72, 112] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(inc h 47 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 111 [112, 103, 127] (by decide))⟩,⟨(up h 76 [74, 68, 12] (by decide)),(prev h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(up h 100 [98, 116, 36] (by decide))⟩,⟨(up h 65 [66, 69, 73] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 84 [88, 116, 20] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 41 5 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨(up h 24 [32, 56, 88] (by decide)),(up h 108 [112, 124, 44] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(bitC h 60 0 5 (by decide)),(inc h 3 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(up h 119 [120, 127, 103] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 55 [56, 63, 119] (by decide)),(cycle h [74, 76, 90, 92] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 68 [66, 72, 84] (by decide)),(inc h 10 2 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0x136e6627e)) (leaf 0x1762d4598a3)) (.fork (leaf 0x1021842c821) (leaf 0x5d03a))) (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1ee35c69897)) (.fork (leaf 0x1a625c49883) (leaf 0xe0dba24c)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1822fc5c8b1)) (.fork (leaf 0x1f22043c869) (leaf 0xb5d642c6))) (.fork (.fork (leaf 0x107147) (leaf 0x1da3ac668ad)) (.fork (leaf 0x15a2a4528a3) (leaf 0x10a60d418))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x14c8e8)) (leaf 0x1822e45a8a9)) (.fork (leaf 0xfa1c43682d) (leaf 0x1ce38c33863))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1c2374688a1)) (.fork (leaf 0x1762744d893) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x1d63346588b)) (.fork (leaf 0x3104a08c11021441004) (leaf 0xce595242))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1d62b45588b) (leaf 0x120e3a272)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20840880f) (leaf 0x14ce9228a)) (leaf 0x3d05e0b51642904a034)) (.fork (leaf 0xe21a432849) (leaf 0x12223c0880f))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1c23746d8cd)) (.fork (leaf 0x13225c49817) (leaf 0xecdd2254)))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x3883906a0cc19031461044)) (.fork (leaf 0x1021fc3e841) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1e23bc748d1)) (.fork (leaf 0x16e29c51887) (leaf 0x114e2226a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1568fc)) (leaf 0x1822f45d89d)) (.fork (leaf 0x1021c434831) (leaf 0x1822f45c8b5))) (.fork (.fork (leaf 0x1821041f821) (leaf 0x1ee39c718c7)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1005f925e)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1e2384688cd)) (.fork (leaf 0x11e23445883) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1b216424819) (leaf 0x1fe3ec6f8bf)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x12be5049e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(inc h 38 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(filled h 28 (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 96 [95, 92, 88] (by decide))⟩,⟨(up h 60 [64, 52, 124] (by decide)),(prev h 1 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 54 [56, 62, 22] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 112 [110, 104, 80] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 32 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 16, 40] (by decide)),(inc h 44 6 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(low h 98 [97, 100, 102, 106, 114, 34] (by decide))⟩,⟨(up h 64 [63, 62, 32] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 120 [119, 116, 104] (by decide))⟩,⟨(up h 83 [81, 91, 67] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(cycle h [90, 92, 94, 96] (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 104 [102, 112, 120] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(up h 127 [125, 111, 95] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 35 3 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x30c4036c06d187101a6034807180e2042e618810b8c5630e2007c105001f003c73b41059cd204160748e6a801f003c082c013020b0404082ce65020b3954082cdf5020b0414085ce07021737b4085cdef02173774085cdcf0217371c085c695186504160728105801e041606f810581fe041607181058202041600181059cca04166fa81059cce041672781058222041671d81059c420416082810b9b16042e6ce810b8216044e6d681139b7a3742088ce550223394c088ce2902233264715410b81be042e07f810b81c6042e001810b9caa042e729810b9c42042e711810b9c1e042e708810b9c06042e6f5810b820a042e6c5810b9b3a042e6d6810b9b7a042e6e6810b9b8a042e6e3810b823a042e36c8c34820b3844082ce0f020b3954082ce53020b360c082cd85020b047c082c6db1869003e072800f801e3942072ce4301cb0394722400f801e041608081058026041671f81059c82041671481059c560416082810b9b9e042e6f7810b820e042e71081099c1e042664b8e10820f37d470341059c56041671481059b8a04166468dc680270404009c0131ba904060808105800636fa080c101020b038c6d7410181fe04060808d9e801f037c00740ff81be03fe07f8d8c81bf037c082c0e11af1037e06f8105802e041607e81059ac604166b281059ab204166ad81059a96041669b81059a6204166348d32801f003c082c0ff020b0404082c013020b000c082c0e3020b389c082cdf5020b381c082ce25020b3844082ce0f020b3634082cd9f020b36bc082cdbf020b3754082cdef020b373c082cdd1020b3714082cdc7020b36f4082cdad020b3674082cd8b020b360c082cd85020b0494082c6dd1869004e009810580063702009c013020b038c6d840138202004e0098da0820303fc080c1051b2103fe07f810181c235ea07fc0df01ff041c6b440df802e037e0808d4c802f351400bc0df1a8d003e00780179c1637d2007c017001f0414007c013001f000c007c0e3001f0384007c101001f37c4007cdf3001f376c007cddd001f03fc007cd7b001f3644007cda1001f36c4007cdc1001f374c007cdd5001f371c007cdbf001f36bc007cd9f001f3634007cd79001f003c084cd4d0213358c084cd5b02131a5c619400f9a8a003e0078d4681ff041c07fc10101ff359c07fcd6901ff356c07fcd4d01ff01ec6a3401781fe005e001801781c6005e0098017820a005e0708017820e005e080801781fa005e6eb80179bb2005e6e280179b82005e6d880179b42005e6c780179b22005e6c180179af6005e6b380179ad2005e6ac80179a9e005e00b81099a6234da082c0e1020b042c6be40e19ae203860708d7281ff000c07fc0ff1b85000e6da8003800636da07fc0e301ff03fc6d940e39b4a038e0718da681ff004c07fc0ff1b45004e08980138216004e6c980139b2a004e6c180139afa004e6b88013802635ca07fc0ff020b044c6cb40ff820a03fe07f8d80820b0424082c1051add042608881098212355a088c115022304446a14115a232045688b8d2e822703fc089c10b1afd03fe08280ff81fe35b2082c109020b04146aa4109822204260848d408223445c088d1151a59042e07f810b820e35aa07fc10501ff03fc6a94105821204160828d3e82134454084d1131a55041e07f81078202354207fc10501ff03fc69e4105a22604168888d28820303fc080c0fd1a7503fe88880ffa21e349a07ed10f01fb443469240fba1ce03ee62690e48017002c7e440f980163f1a07bc00b1f8903d60058fc281e7002c7e040f19f7e002e6218fbc80130024005ccc1001503be00480ef997e002a003c009000f32f40054005800a001e65c800681db0014076ccb7000d03ae00280eb996a001a074c00901d3326c0054003800a000e643800680030004001cc850005039e00080e79906000a072c00101cb320400140e38002038e63f800281c30004070cc790005037e00080df98e2000a06ecc4f01bb311463040db989a036e6218c5e81b3311406ccc4f18b9035e62180d7989a316a06acb330015034e597800a81a32cac00540cb964e002a062cb250015030e579800a81832bc400540bf95c6002a05ecae1001502ee56e800a8173002c05ccadb001102de00580b795aa002205aca75000d02ce5398006815b29bc00340a994d6001a053ca3f000d029651e8006814728e400340a1946e001a04fca33000d02765178006813328ac0034097944e001a04aca25000d024e51180068123001c048ca190009023e4f68002811b2024001408b8e76002a044c70d0005021e3228006810b190400340838c7e001a040c63d000d01fe31d800680fb18d4003407b8b8a000a03cc4a5001101de250800880eb127c004407389360022031c4990011017624b800880b711c4004405588da0022029c46b001101462348008809f119c004404d88c20022025c459001101262298008808b0024022c4510015010e0048043889a002a020c0090083112c005403f801200fe224800a807b002401ec447001500d6203800480670f84002403187b60012017c005005f0eec003402d872a0002015c239000100a60ba8008804f05cc004402582d60022011c14d000100860a48000803f0224002401d8106001200ac07b0001004e028800080230134000400f804a0002006c0210001) (ReplayFast.packedGroup 6 0xb9e1398c3c85bf43bc16fc52321e10b764438c3a83f720dc0fd42dba1de0b6e0d190f085ab43a416ac16b21d50b4e16d8c3e85a3061c168c517059f0a5c0f642cd98720b3612682cd830e08ca165c4bf04650aee15d8c54858b376c162c6871bb90b0e74582c38eee3a32160c48d05831244160cc5105832c7c62342bd8b6e30c215dcbb5056d0ae6070806c855f30d4157c065055d0ade6098c54856b30ec15ac187051d0ace7e582b392f23f32158c67d05631a1406c422f845e0ac66528234855f02ac11442ab982a3152154cbb303990a9e11482a7815630c2145c6ad186509ee145827a854b1c5461a42a394062b12150cc4905430e1c150cc6d07110a7e48e829f924a0a7e61f829f84c230f214ecc3d11490a3e1478c3a8207040c14ec10d01ad0a6e628829b94ba0a6e0d18bdc852f06f414bc1b101b50a56130829584e6221a148cc3b05230984147428b85e20a2e48f8c3e85131aac144c047051317cc62342818e2a0a06390828184520a062108c4a84ff0ba413fc2f304ff310413dc927187904ee037813a84f323ec13cc91d12b5095e12b8279978230f209ecc35027b019c09e427587063122138c701186909ae619826b8bde09ae53186aa842301a4108c065042301ac108c211189109a6134826b8aaa3152134cbeb04d3314c134c553187d09966288265962e09960d18bde84b72f7c62842578346095e2948c5084ab1acc619425397ae3142128c2b31879092e492824b923a092e61e824b987e092e13982b2848f1d343fc424585b230fa121c823048720bc121cc3904830624116423f989208fe18f8382847b10b411ec421047b10a411ecc4b047b2b1411ec9ff189108ee62a823b983608ee5da823b924a304a0b5c51102d705ac6284239861e0e0a039cc3900e708b4039c23500e7009c039c07301b508ae628822b962a2f5a114c13b1869089661c8225898608b2111cc3504471bf4111ccdb0e0108866258221958a08865638221950e088654c80d8843f2da410fcb6d01b9087630c821d8c42316210dcc41043730b410bc82312a9085640e8215904a085624981e68097079c025c04b042b11e406d42138506084e5d2887c820f3144083cc19020d084661a82119512084638d86f88417082c834420f841641aa106c20b20d903be07790ba84174194105c0ed20cd03be85a80ef81de42da0f4c1ef03d332840f441cf839e41f2104c1cf20fd081e0e79080840b0a1c61d4203800e118a100c57d18a907ee47a8c3e83f30adc61e41c5951e071662981c588563122068cc3901a31fe4068c80301a303440e241f5987607d6287828683e731040f9c71512a907c640e81f1904a07ba0f1cc4103c71c6c0f1cc2912a907861aa8c4683bf312c0efc71b03bf30a40efca8903bf27ec56241d5974a07462b78c52839f41e40e7c00520f501e6390895480bb30e402ec05d00f301dc11940639872018e031807980f208ca0e6cbdd18a1072e54e80d883932a0c0e4ca8d01b105fe0bf81c9836207ba0e3cc1118a907163d980dc83872f6c0e1cd1d17ad070660c81c194ba2f72059cc5501673034059c0b3182500960f2802583ce0096012805580aa036a0afc15f03831c6461a41b9814603620daca9301b106ce61e81b394aa06ce52581b381b206ce41d81b38cfa228a0d7c2e1035f0bc408b41ad989606b654981ad95022b2a0d4ca0703530ecc62541a3977a068e5db81a3987a068e2968c54834310b40d0c42903432b140d0c9fb18910676210819d883a067661a819d8c5a31220cdc75f03371d1406e4193958e312a0c2cc39030b068411641838a96060e5f58c5482f330e40bcc23302ef07dc0bbc1fd01b505d661981758cfa05d632686b082e70a3461d40479866011e01b8047808e05ce61881718cba1aaa08ccc41023304644aa416182ba05860b0816f92aa31020b6cc5102db2f740b6cd1b17b505ae5d2816b8a3630ea0b4d10b22350006000904482cf00048214165800241020b1c001207d039e0738efe82b7039c77e415981ce3bea0abc0e71df105560738ef682a7039c77a400f801e3a22082c1051ce905460828e72829f0414738414d820a39ba0a5c1051cd903960728e4e82930394726414781ca392a0a2c0e51c91050e0728e468027004c71e413f802638ea07fc0ff1c3d04e607f8e1c81bf037c6f3413381be3792085c10b1b9504c60858dc88007000c6dd412f800636e2071c0e31b5504b60718da880e301c46cd406d80da3622095c06d1b0d03860708d76825303846ba4017802e352a092c0171a9103f607e8d38824703f469b4121a21a348a08fcc4d0a610476621833c812b312c04acac5012b2b1c04ac095023b345c06c411b852230ea08cc7231865045e4ae8c40822b0ad461e4113815e044e05581138d56044e2f28c30820f2ed45ec410189aa040626e80da800340ec000c0012079039e77880e781ce3bca009c0ff0027388c009c013020d03fe06f80ff820203fa009c1010027004c6f740df8216037e06f8dcc8203037c080c1011ba1042e6e2810b9b8e02be057810b986a042e32d8c32815f02bc085cc310217198461940ff9bd603fe7018df481bf037c07fc0031b79037e06f80ff81c636b206fc07101bf03fc6ce407180da01c606f8d8a80db360c036cd8500d301a4036cc3500db189c036c62f00db)) (q (ReplayFast.packedGroup 6 0x58e8168162868f40ac0b14345868a3f9a038c0711fa50d160388fce80173ee400540f99f6a03e207bcfb101ed03d67d680f481e70d1407940f19f5203ca038c07101e10d160388faa82b33e0c0ac41579efe055a0aacf7d02a90d0e7bd815482a73ddc0a9414b8686052a0a1cf73029501c60388142868701c47ba43419eba0d3a19ecf5b069d0cee7ac835086733d5c1a843359eaa0d4a184cf5306a50bee7a7836685f30be41b441319e960da2038c07102610be67a6807180e23cba17bcf3300e301c478a42e380e23c62073ceed01cd0b6e77780e6825f3bac09742d59dd204ba096cee702590ae6772812c82573b840954129857204a2092cedd025101c6038812485733b7c038c0711d810976762807180e23a9a107ceab00e301c4747420d9d2601c60388e7c841701c474041519cbe05420a7ce5d029d0536105814c821739640a6407180e2042a105c0711cb5052671c8148841338dc0a441479c66051a0a2c2090289038e717814480e301c407142099c6201c60388e1281bf01c470b406d81be01b2099c13300d901c66fc807180e2377a00bc017057105a688481688243347c09040fb9a420482077c2db01df03ec16a400785ee001e17c800781de001e8558006840f081c19d41cf839e0cf20adc15b05f5081e1068206839f082c104415b82b6073a106c20d20ed082e105907482b7056c839420d85c60832105c25d041d056e0ad820a85c741641a0425da0ae0d0a0add055061103c67d380f082b30d2419a415786960d120aac34d068d054e1af835a82970d84171414386b2050e7b8835c82633d241b140e781ce0ce2097c15b06a904b60ac83568257055c1b5412982aa0db2092c25d024b3b6c0a9410b9cae052a071ce2d0285000e001810a80e3038c098400380e2000a071c125025d01c603880e2824b04b4092cd99024b04ac092cd5d025104860928121824234d21ccc3f707330c74623439782d6314a140c72305010a261448c32844306b4110404b809607ba0d0c42103410a9e31682a685eb0bd461d427984f23102125c27b049501e603c8c4083830704628439585822c82146c28d187508be1178c3885af0b5c61f42ad855a30f21c9c95b18810e464ab8c40871f1bf461a438d97b231421c5c8a518790e265658c4a870f277c62443858aee315208fc1a3023d08ce1198c38846b08d461c422d845a30e20e1c1c318a10e0e4018c3887031be461a437f8b8230c21bec6ab18650dee43f8c3a86f321f461d4141828230d21bbc38918910dd65628c4a86e71ac4619401b803630c2133c26706e7212c61e437198820dc648383718e36256a134c5e71865060e1348183830630fa12bc0eb1459068e0d1825686df122c0f24017802e357a12ec25d1e090db612e8f0686d7097478443699ebe3d8a1b3cf5f1ec90d8e7af8f6086c33e1c7c5435f9f0e3e321aecf871f110b8e1718f9a86b70b8c7ce435985c63e62184c30920bd0bee17d908686af0974785435584ba3c321a9cf5f1ecd0d467af8f68869f3d7c7b5434d9f0e3e3a1a5cf871f210d267c38f92868f0b8c7cf434585c63e821a1c30920c10d061849062867b0bec844433b85f6422a003c00721650be617c90c285ef0bdc865433984ba3c3a19ac2e31f450b7e16f90fc8027004c74342d585aa43b216dc2db21e5003e0078ea086671f0c199c7b701b90cc60be83318322036a0d1c5230347068c628432f8af6314a196cc51065b29745ee432b98720cae037832b899608b216cc10305b10ca60b583298a1e2f5a193cc35064f1064193c10d02810a1e61d8287850e0c9e0fa832782d62f5a0c2c755030b1d340c2cc31030b30e40c2c06503090c9661d8325816205ca18fc767063f1d2c06e431d94ce30ca153cc35054f01a4153c629054d0c5e0c78c30862b178c6184231846230e2189c06518710c2e62a830b8a9230fa09fc09b01ad048e1878c4882231afc088c6c701b104160cc8c3081fb16ec61840e59876221a070c7f9187101b66fa8dfe801f003c009c1050027004c036c0df00db042c036c00300db038c036c07100db01b4070c0e101cb005c072cd5f01cb356c072c0e501fb30c407ec0391ab1039600980e581be039608580e58006039607180e580e2039603680e581c2039600b80e59abe03966ad80e5986603962f38d588027004c072c0ff01cb37d46ff40138026039673180e58292039673080e5822238da00bc01701cb03f4072c12101cb3484072cd1f01cb048c072cd3101cb318c699401381ca004e009813f827204fe708813f9c1e04fe09f830b9c520c2e64b8e2a84bb3c0412ec25d1e050b8e18582e3987e0b8e18982e398820b8e7cb82e385c63e52185c30b062b315418acf97062b24c47ca43139f2e0c4e13d8f9486173e5c185c27f1f290c2682d830981d6417217dcc5305f70bec184cc350613420c184c42d21090bee84282fb838a420a003d0ad000f001c85742f9a17e0be616090bc85ef431417bc009218d0b7e16f82f7987e0bde62982f7a1f60bde0c190f885bf43ec16fc26921f10b5616a8c5285b743bc16dd0f105b70b6c12bc25718a90b6e16d82df85be314217ac26105190bce32580d885df3f2c177c9691f990bb6240829685d70a5c0f342e9914630f2123cc39048f207412341fb987e07ee48b81fa800b001406c42e7907a) (ReplayFast.packedGroup 6 0xe961c190cc8027004c0cbc3a5032f30c40cbce7b032f065c73c43a5874a0f7e61c83df9cf60f7e3b28e78874b39e41d2c18d1cf5003e74e800e82730d4409c431186220e961d28c4687bb1d241eec74502350f6e0f683db98ee07ba1eccbb307190cb65da832c87af376c1ebc0c71bb90cce1d1833287071304629433387ae312218dcfcb06370c6c7e642d985b230fa068cc3901a30344199c33307050f5e033823887ab02ac102410580de04162f18105820a0f562f783d5988e0f562f183d598620f5605583d58be20f562f183d598620f56187801a87a7312c1e9c72106e90f4609a81d0879f0d941c543cd84b60f3668881cc879701dc28543c998720f260c3832a878f0cc4028c05102290ef62148c4886af163c62942e38342311a09dc4290275098e61c8263896a08c60fe82308303060413141f1987e07c613783bc81d3435c074c0e921a904067f98101a012040680f8101869604061a68101a09e04061ab810185c6040600381019faa0406850810181ea04061a7810182a60406826810185f604061a481019e6a040680d81019e3604068028101825604067f681019d8e04067f081019fbe04064c681f081d303a408043c583fa0b4a191cfcb06470c8c7e64121a0260486658901081f703ec090c5a702410f0e61d83c3831e08121d2cfcb074b25c47e6439d98760e760c382048117022c06e4061891e0e9202cc05900c3018462b4377a11a0dde552908e86670ccc1bbcc3f06ef0984169422780d2089e11380e086cb1e0c1e1402d989200b61ce802d8a1600b601683768373404c0dcc365202102d605a81b887871e0406e43c198960f064fd83c194ae0dd2151cc4b0547295c151438f89b20e3e26880da810f021c1c743bf8d960efe36080d8877b07dc16943bb898631221dbcc49076f40a41dbc3b706233f2c188c3111f9907fe75f81ff83fe3af21dccb1d068901fe03f83b980fa0ba21dbcfd5076f0d2c1dbcfef076f413c1dbd005076f0d5c1dbd01b076f001c1dbc349076f42841dbd04d069d093e412824f849e30e21dac91d076b0a7c1dacc3f076b0bc408a43b3815e0df2011c02318ad0ebe21083af847a0eae52e8c4a875331241d4c3a306bd0e961d1850a84af2e8c12bca8504af25cc12b439b98960e6e0da835c86db30d41b6c62306db19541c042ed98960bb60da838885d7312c175c35d05d727ec04ac0a3012907e613f8c5483e33afc0f8c3331d7906566328195832a0baa019c82500672074019c1f100670bb40f2401d9876007661e801d8aa20076130801d8522007608d801d8a2e007628c801d852e00760fc801d822a007600e80338066035a1b5c48f188d0da601c836982fa0da60c7836983220da66188369852e0da62f1804a86070c0c0b74111986a044647f8111822209c21b3cd5906cf00e46ad42e79e220b9e1738f1286c7435c1b1c10121a90d761ae8c4a837f3a340dfc1bf1d150d8632e83618bca0df20daca990369033e1b980c7819e031e06380d681d303a410f435f98920d7e0358238862b02bc18ac0ab062b0c541be410f9c22043e0878e0e866f3f8419bc3371fbd016e128805b80b607e21aec38906bb344c0c94239847231220dcc081037103f661880fd81fa0d7666a837e86b71c841adc58d18950836034820c84c7098c14742f38cbe0bca1aac02506ab31940f642f7a11a0bde17b908e8187094c061c0c303990d161d68c4685ef2aa417b4319806607e2185c487061711f406d42f98afa0be62c982f985f23152101c31904050be648e82f99836045a17bcaa701b10b8e7f982e39fde0b8e1aa82e3a0120b8e80282e3a03e0b8e80d82e386960b8e1a482e3a09e0b8e82682e386ae0b8e1a782e3a142001a134c91704d32494185425d8a8a09762a7820f98aa083e48e8c3e841b1fbc1164039807208361348c308417123c0f2414d8b1e3102050c1930143028404a414b87fa052e52f8c50828b0ec462341439ffa4062098cffd2029005e00b8fea82533f447f540f1828603c2092cf310261042e0928f1681e73aa476140e39cfe3a4206fc0e3021501c61a2801780e2005e07980178296005e17c801785ee005e17180178252005e12e8017841e005e10680178416005e0a6801781be0512001c017000504ce00b813280db005c0364351802e0d421a2c017068901c600b807081e7005c079414b802e052a17cc01705f10bde00b82f685c7005c1714129802e04a212ec01704b9083e00b820e841b005c106420b802e082a0a6c0170299051600b814481bf005c06f43599556284219fcb77106906ae275833e81ff13ac0d5406d80da03fa1a8c06d1c3104ce09983508007000c70a43518006386a06fc00301bd0b7e16f910081df436c0774007800e434a103c20706a10d5e103909680034094000434da04a0d321aad02306990d067fb900c8017002c7ed41598682056219ec33d02b10d4e7938f4085b73c9c7a140e79daa039a104ced505b5003e0078eba8293003c75c41398272052207fc0ff0411000e0018dfa839f440c88341219a62048207dcd3101f5056e0e7815a86a3073c84c434f839e424a0adc15b2129000e0018de080db000c03642dfa1ee0b7a077d0e101dd001e8528006840f414c1034001a07200021a6d0370001059e81a8166869740cc0b34165a06205921a4d02f02c9))) (q (q (ReplayFast.packedGroup 6 0xfce52e83f38b1a312a1e6c3cd18a100d601a83f3880a30ca1abcc3906af0d5c1f944058e4210162c68c4a87ef082c61842cb849e0b2e40e82cb859630e2189cb1704b500d62c7803585a20fda018c3610625007e01a801f8062007a1fbc39307ef24941fbc57b18a90c0e0af8303849e0c0a17fc3f705ff0bfc0fc43eb852e0f6a189c04703c90b462b082d085e70734179c1a308090926127824984920e42168c90505a330e4168c4bf05a323ec168cc3f05a3241c168cc3505a321c4168c86d05a3143c168cc5105a309f4168c28305a31464168c16b05a3163c168c57b05a31634168cc5505a3312c168c3eb05a309fc168c40705a30d84168c2f105a330f4168cc3305a31c84168c39105a3093c168c32b05a308b4168c23305a33124168c06905a30c4c168c1fd05a30d74168cc3105a30b44179c5e305e5101e52e8c3287d730fc1f5cc5107d709141f5c10d07d70fac203ca5d18650fae0e683eb85e20fae0d183eb87d61012178cc5105e32ed4178cc1b039909fe178827f84fe101e61e840792663152202cc3d080b033c128440184fa100628c840198a210060b58401839a10060d1840188021016483840591f610164388405986a101661f8405880610165da8405987a101612884058b1e10161c88405819e10161078405821a0912201c57b18a910062c7816e87ff30141ae43e9806e0fa21fec1a507fb1d3408d43fb98660fee531828885ff0bfc1fdc15f07f7306c1fdc27907f70fdc1fdcc3f07f724cc1fdc2f118790bf617e83fb849e0fee0d7811687f3195c61943f782be0fde17f839280a3009c02843678b1e0d9e0f1836687bf30cc1efca5d07bd0fd62f383f58be60fd661883f5806e311a1f9c81d022d06a63168380828b06a40a24225987208960378224876b314c1dac35b186504fe192813e838b07141dac3b518690fc661983f185620dca1f7c00504a10e561ca8c48879f0f3c61e43ed849e0fb6124816e87d71c8461943e9892a07920afc15f1865083e2a3820f8aa2083a1f3c25d066108066148201983608061008c4a863b188c18e43d589963122080c2ef0201004e0098eb686f7004c75a406d80da0f52139c27306f709841bd41a58eca069661881a5834a0f9e3b08c3a876b10b4629415f8e46057e0af8c40803b153c00e431d863a30d2175c925076901f603e82ea87730ee461a429d853a314210bc21718810dbe1b78c32868f0d1c61a4181830230ea12bca4f04ad0d861cb8360844f093c113420d831a08321f2c3e51881072e54a81ca87cb20a40b742ef86220bbe1778c4887731c541dcc65707010ec658e83b1988e0ec61dc83b187460ec61d883e598960f96624825f8e36097e5448374849f093c12fc25f18810f8e62883e3963a094a1f0cc4107c31c840b743df8e420df21e3cc41078f24941c9432d865a314212cc24f04b309640b743bd9e220ef60848f12870b31541c2ccc507090d9616083658916094a173c5ef05cd0d26160834989160e32003c167000f001c1a4d04d02cb0d240b2c16506cb048480b429d97660a7652581cc817302e414ec0b7053b30f414ecbb5053b0d9414e439598620e560c7839580ce0e5601b8395861e0e56055801a842f309410b436f8e2a0dbe32a837c86db30d41b6c71506d904e61cb8138803f007c06b434f94ba30ca0a7c14f07bd081e75f82078f7a3af2003d04f000f081c003c34f000d0476016811c86b30e541acca0d06b30d645914323948a0c8e52780d880ab05f402ac19100ab01dc02ac055078d0c461918311862230c2073c20701cf039c003d0a1000d0c5e0da8c54812b0df404ac09505150b9e01c82e78bca0b9e18b836e854f3c44153cf13054f0b9c153c843187d001633f8004833b049c12240c7833a0a9a002c689000b001406343b78c5a30e21d2c381074b0eec138409580fa025604a8192804f009c02a43678b1a312a189c90706272414189c31318690d8616083618a76094a172c27f05cb0b941c942099882082647f8392832f0d84619414b9876052e0cc83bc8203052c080c3a50201056e1d2815b82960eda073c14b02b501c60cb807186ce01c2007c00f01cd0546007820880070d9c001413386ce04ca036c06d02a10d461b38350802f065c00bc367002d081e0a5820681c7065c0714007874a001a1a7c14b069d0f7e0cb8e8287ab065c742401380263a7a1dec3d518750eee04083bb815a03621d4c109075309841d4c29f075330f41d4cbb507530ac4174439983460e6629a838c835f09fc0d7cc55035f24940d7c91d035f30f40d7c1af187d082e01b820a868f019c1a3c42904510c76034831d8c520c761de822885e730c4179ca9305e72a64179c2f3063b0dfc18ec2bd063b1ad418ec973063b020c0da405580ee0152136cc2904db3064136cc4104db161462a42679866099e0c382678312099e61d826786c230c2101c47f040505c661981718bc605c20b1c17b02c7062c06d4131868e04c60b18131824204c20a4c3bb075104e6057813990f60e72084c26d0213099c61f400f8026003e0a4800f9d4a003e00781099d16042664f8e8c80db0d9c036c06d021338ac084ce290213042409c4121a04e04860909028829741bc0a5c31d0297311c0a5d07102970e640a5c14b18950e668378399873241c218ed06f063b0c7483843a5a19e) (ReplayFast.packedGroup 6 0x30cc069c0d901a70ac4069ca470515034615980d1863630c2063c0d5018f034c15b40c3a11a030e0e5908e817f0ae405fc12d017f3b5c05fc1ff1d8d02f6264817681771c8405dca59022502de2f2836e811730ec045c2610569020e8248083828a411a03ec62500fb0f5461c4079831a01e60d28c3880e73424039c26900e730fc039c27f003901261c0804981260e9201ac04f006b08b401ac04900e500c66258031986600c61fa803194ba0252015cc3500572a240d440278a9e0b4a006c00d0299008e1058c46803f312c00fcc190735006e05383ba802b314400ac26d002b2974129400d8a1e0036628800d84020032008c383002312f4008c4bf0023091c008c3b718910036287800d98a20036141800d8a2e00360b5800d85a2003601a800d987a00361f9800d84a600361b0800d839a00360d1800d802a0036006801187620046008801b9872006e40e801b8b1a006e625801b8b1e078a008cb17002312fc008c58f00230d9c008c24f00230b2c008c58d0023142c008cc4b002315ec008c02700230dc4008c2eb18a90036287800d87e600360b5800d802a00361f1800d988e0036628800d84a60036008800d839a00360d1800d86c2003601a800d987a00362b0800d85a2003613e800d8506003628c800d850a003628b800d986a003600d800d8062003608a800d84a200362c7800d801a007e127801f822e007e00f80238842008e625802380f230ca00fc229003f050400fc219003f007c011c2d3004724741c2400d962e00362c6800d98960036006802380f230ca006c00d004712fc011cc3500470b2c011c81d004700ac011c027004708b4011c50b0047015c011c05f004715ac011c39f0047008c0a04031986a00c609d8031989200c625f803185fa00c60c28031806201f640e807d8f3601f6116807d80ca01f62c6807d986601f6625807d986201f632e807d8e4201f635a807d84ae01f607e807d85ca01f61ae807d81060c5a018c1af0063163c08b401b802a006e168801b9872006e40e801b803600c60d7835680370a1400dc015003709f400dcc3900370ff400dc81d003730d400dc16b0037143c00dcc5100370fcc00dc25300372c4c00dc0c3003700d400dcc3d0037158400dc2d10037100400dc0d1003701a400dc281186500560b580158a1e0056628801587e600560e6801583460056061801584a6005601a8015987a00562b0801585a2005613e8015850a005628b8015802a006e127801b85fa006e08a801b852e006e004801b803600c66238031962200c612c8031849a00c661c8031833600c6068803180d200c6018807d986a01f61408c3280631c6c018c58d1895006e01a801b987a006e28b801b84fa006e0b5801b8a1e006e1f9801b839a006e0d1801b85a2006e00a801b85fa006e08a801b852e006e004801b83b6006e127801b8022006e061801b8ac2006e141801b850a006e018801b816e006e03e801b8116006e1f6801b9872006e0cd801b80360342045c7151865006e034801b863a006e316801b9862006e091801a80fb05ac03ec50f00fb0a1403ec28300fb0b4403ec3f300fb004403ec01500fb09f403ec03500fb073403ec1a300fb0bf403ec11500fb076c03ecc3d00fb145c03ec29700fb002403ec03100fb02dc03ec24f00fb030c03ec56100fb01f4045c31f0117022c05dcc3901770c74068408b87da0ed203ecc3500fb05ac03ec50f00fb0a1403ec28300fb0b4403ec3f300fb004403ec01500fb09f403ec03500fb073403ec1a300fb0bf403ec11500fb076c03ecc3d00fb145c03ec29700fb002403ec03100fb02dc03ec24f00fb030c03ec56100fb30c403ec07d011701a4045c06501170344045c3dd187101f6008807d850a01f62b582288063093c018c0c30063094c018c0dd006302fc018c0bb00630964018c24d006330e4018c0e10063089c018c31d0063006c018cc3100630c3c018cc490063031c018cc4b00631c8461940158a1e0056628801582d600561f98015818600561b0801584a6005601a8015987a005616880158506005614280158a2e00560f2801583da005614b80158012005600a8031988e00c6018807d806e01f6619807d986201f61fa807d8cba01f638a807d863e01f6444807d986a01f6140807d80d201f615e807d86fe01f605e808a802b143c00acc51002b0fcc00ac361002b0a0c00ac1e5002b004400ac2850029008628580218b1a00860a280a0802b30cc00ac3f5002b0054010c19700430fec010c28b004330c4010c3f900430d1c010cc490043163403e40158e4200562c68c4a802305ac008c50f00233144008c3f300230734008c1a300230d84008c035002330f4008c2d1002309f4008c28300231464008c15f00230bfc008c30300230944008c011002b00c400ac1e5002b311c002cc33000b0fec002c3f5000b198c002c0050515004613e801182d60046287801198a200461f98011839a00460d18011806a0046168801185fe004608a801184a20046006801180420046181801186c2004612980118506004628b8011962e00461f18011988e004620280119872004625f8011846600461168011804e004600880158056005600a84078a16101e1cf8c56880b143c202cc51080b0b44202c2ff080b057c202c3f3080b207420043f38a1e0fce62883f39866)) (q (ReplayFast.packedGroup 6 0x3a60748c30824b30f4092c2f1024b15ec62a40e9989603a208cc24f02330d840f241039896040e03a81039876040e62881038402040e0578103820604660af8119860e0466619811994ba04661f081198606046610b8119987204661e48119830e0466624811993fe046604a811999960466618811980ca04662b482048207312c081c075020730ec081cc5102070804081c34f020730cc081c7210207040c08cc0f3023330e408cc58f03ad040e62581038de2040e32a810386ea040e151810393fe040e1ca8c4681e708f4079cc3301e7312c079c0af01e704ec079c2af01e73124079cc3101e727fc079cccb012903a632580e98e4203a605081cc80cb208c032cc3900cb019412140bf8a9e0f12054c1e701530794054c18b052d016602c8274810704946284075800a30ca025cbb507990016002804b9882012e2c78c52800b0014025c65d009730c4025c04b00eb312403ac90500eb314c03acc3900eb132c0ed4005800a01d62c78c52800b086c002cc51000b1974002cc31000b012c002cc49000b019c002c657000b02bc002cc41000b089c002cc55000b306c002cc53000b10a4002c00500eb01d4041cc390107132c041c119027501d60eb807582a2312a002c04b000b3124002c0af000b1974002c64d000b198c002c657000b086c002c227000b3154002cc51000b3104002cc1b000b05a4002c1cf000b314c002c429000b3e94002d0f5000b30c4002c067000b40a4002c4bd000b081c002cc47000b3fe4002ca63000b03cc002c229000b04f4002c16f000b09e4002c3c7000b0bfc002c303000b30fc002cf6f000b043c002c58d000b312c002d09b000b0bb4002c1b5000b05fc002c23f000b09d4002c2a1000b040c002c321000b03b4002c0d9000b02a4002d0ff000b404c002c2df000b0654002c663000b30f4002c657000b38ac002c351000b051c002c0d5000b01b4002cf47000b3144002ca63000b1934002c2f7000b1974002cc31000b2074002c1bf000b3a94002ce95000b3ac4002cead000b3b34002c0bf000b0634002c075000b3b5c002c189000b08dc002c1fd000b0b1c002c177000b0a5c002c479000b14bc002c1eb000b0014156407586a201d60a3807581aa01d60368075903a01d675280759d6201d60cd8075837e01d674a80759d5a01d67668075825e01d60c28075839601d679f807582b201d60058075867201d60ab807581f201d60b58075868201d686f807598a201d603a808390f6020e5d080839e56020e07480839e72020e04180ee80eb207403acc5100eb306c03acc3100eb0f3403ac36500eb008403ac07504570a5c1aa42278af6314a079c15f01e71c84079c0f30451089662082258e42089661083c683af075c620421b8b0e314a103c3331891020e184808283af1c8410d41519882054660f815182a208a20cacc39032b06241954119848604620bfcc4b02ff05140bfc3a302ff064c0bfca59188d012e629804b8b1e081a019c17f006700cc025c04b032b075c0ca421986920792029c05303c1007e625801f94ba007a103cc53040f198c103c64d040f31040fdc58d03c7312c0f1c72103c7161c0f1c57b03c730bc0f1cc5103c731540f1ca5d0735076e61c81db80ca076e61c81db849a0902041c3430107020c0adc0f702e5053e09581ae825b03d40d4410180ca08b206ac0d5029d020e096808381060402068c08302b501c6096807181aa01c60688070802f04b400bc0d5002d002e068800a801f003c0edc12d06a5072e09681cb801e0b6a0d7c12d1e3506a60688fd4834b020c825401380263b3a036c06d1d35066e0098ed0831b04b478f4185825a3c8a0b9c0d11fad05ae0688fd882c3020c826415d8106413a0aac06d1d3105460ae8151988205464828151904605820a1c549028730fc0a1c8fb03f504fe61c813f830e05e2086cc3f021b0c9c086c10d027f057c09fc131048903c639080f1853603c2085cc3b0217050c085cc51021730ac085c13f02173154085cc5302170744085c58f02171634085c54f02171544085cc4b0217042c0a8c39102a309ec0a8c26902a30a7c0a8cc3d02a304cc0a6c2970251050e2c38c5282830f8c0a0ca5718a104fe2bd8c52826704fc0b9413184f60e42094c3190229049652b822a82171c8461940f3883e312a078c2eb0721001e6258007a136001e1bb80078106001a071cc3901c7061c11240df828604c2001c06d00070354001c12d00070344001c08300073a64001ceb100073b2c001c2b900073c7c001cf3900070c24001c1330007051c001c14f00073a54001cead00073b1c001c12b00073c6c001cf3500070bec001c155000703dc001cfd7000730fc001cf6f0007043c001c1530007000c06fc0f501bf037c071cfd501c7038c078cfef01e303cc078d00501e3042c078d02101e30494078c00101e303c4094c12902834004003d01d000d048e162812387ae30f2007c013001f048c007c141001f30fc007c00f029b081c76c4141802605060918141801e05060ff8ed6802701b4009c01302833a640a0c141029b30f40df414180da050600981419d3205061bd814185863a92096c2a7025b0ef461d40d185de034662380d1862203460688c4882473b3c0a840fd8ebe03f65d0837881c31e74070c03903c901b603680d59caa03560af8e5281a7) (ReplayFast.packedGroup 6 0x261cc8009988e00265d88009989200260d0800981ba0026033800983aa002600480b1847e02c610780b181b602c614b80b1819e02c613782ac8133315404cc57b18a500be01780998b0e314a017cc39005f3104017cc51005f040c017cc53005f23f4017cc3f005f2414017c099005f30cc017c101005f0084017ccc3005f1634017cc4b005f1c84017ca5d005f0e44017c0d3005f2494017c29f005f30f4017c107005f02c4017c09b005f02ec017c315005f035c017c3df005f311c017c02f021700e4085c48f02170344085c2f302170794085c36902170e5c085c1910217153c085c19d0215041e04c81079882041e619810798a2041e61c81078206041e62981078b1a041e62581078e42041e1c88107924a041e0808107853e041e069810794ba041e47e8107920a041e48481078042041e1468107872e041e28c81078ac2041e08682f2820730cc081c3e10207314c081c58d1895040662081019866040661c810198760406482810187c2040662981018b1a312a079cc3d01e730ec079c27b01e70a7c079c20f01e70974079c28f01e704cc079c1910299038e2c68c4a81a330fc068c26101a30344071c39701c71464071c2f301c700bc06b40d1987e034614880d1864a03460e980d18252035a065cf6f0197003c065c01301970b54065c18501973cf4065c1590197002c065cc3f0197043c065c3510197051c065c0d5019701b4065ce9501973acc065cecb01970ae4065c18d01973ce4065c33b0197055c065c0f9019705ac065c341019740a4065cead01973b1c065c12b019706bc065cf3501970cd4065c343019703dc065c17301973fcc065d00901970d34065cc4901970bec065c0030197054c065c3d7019703d4065c1b90197407c06840c5818a032e065823a81af09ec06bc0d701c7083c16c409998aa02662bd8c5280e33144038ca4b07b1008601080718b1e314a010c02100e3161c6294021986600860028021988200860108071813201c640e8071849e01c661d807181e601c66298071998601c603880e39862038e32f80e38b1a038e62580e38e42038e62880e38c96038e00f80e39892038a04ccc330133314c04cc58d0133312c04ccc4101331c8404cc0f30133037c04cc005013330ec04cc021013302bc04cc0d301330e4404cc29f0133046c04ccc410133312c04cc72101330e4404cc005013330ec04cc29f0133249404ccc3d01330264080c1d902030a6c08a40f398aa03ce2bd8c5281e30ffc1c640e998a203a606c80e986460aa2073c19f0405037e2c88c5280ff0d2c03fc16700ff048480d4071987201c61278071831e040200bc15d002f01c400bc01700ff400c03fd01d00ff059403fc0df00ff058403fc1a501cd0086010807f988201fe2c78c528043008403fc58718a500860108c5280eb051c06a4065828a142a025cc510095017614f8c5480433144010c075004330ec010c0af00430804010c0650043163c010c58d004315ec010ccc30043312c010cc55004301fc010cc3300431c84010ca5d0043008402ec3e100bb026402ec39100bb034c02ec1c100bb03c402ec1c300bb342402ec29f00bb301402ec1bd00bb0b0402ec28d00bb046c02ec19300bb0cc402ec56100bb074c02ec14500bb0f2c169402198a2008603280218b1a008662580219866008652e80218e42008603a80219876008603f80218af6008662a8021998600862c78021840200860578021849e00860748021872e008628b80218ac200861b08021865a00860e0802181e6008614f802184ee00861c9802183da008667b8021852e00860ed802180ba008661880218c960082079c24f01e730ec079c0af01e7046c079c18f01e7061c079cc3101e730e4079c64b01e733dc079c02101e70e4c079c27b01e72474079c05505a503a661d80e9851a03a61ce80e9853e03a661c80e999ee0e4a04ccc3b013302bc04cc397013304e404cc28d01330bd404ccc3901330a7c04ccc3f013323f408b407f8af601fe62a807f8b1a01fe625807f8b1e01fe628807f840201fe03a807f987601fe61e807f976a01fe492807f80fe026661980998e4202661968099844a02661c88099813203a667b80e9849e03a60f180e987923122032c58d00c902ce47e82f880cb3144032cc4b00cb30cc032ca5d00cb040c032c07500cb30ec032c065016723f4059cc3f016702cc074c39701d303a4079c261024903a662880e9840203a661980e9989603a639080e9820603a603280e999ee03a606980e994ba03a605980e9872e03a60e680e9853603a603a80e9987603a628c80e9815e03a608d80e9831e03a661880e9824a03a666580e98cbe03a614580e991360fba069c27b01a70c041c840b3820602ce03280b391fa02ce61f80b398a202ce10080b3989602ce61980b38e4202ce52e80b380ea02ce61d80b3815e02ce17a80b3878602ce14680b3987a02ce61880b3999602ce32580b38cbe02ce04a80b381a602ce2bd80b398a202ce62a80b3853e02ce08380b3976a02ce5bf80b280cb3144032cc4b00cb30cc032ca5d00cb1c84032c10300cb1bbc032c20100cb01d4032cc3b00cb02bc032cc3900cb061c032c39d00cb04e4032c0f300cb046c032c28700cb15a4032c30700cb0194074c39101d30a7c201406598a20196625806594ba019603280e9972a)))) (q (q (q (ReplayFast.packedGroup 6 0xce2c78c52805f03e40b5402d98a600b62c6802d98a600b6016802f8b0e3142016c01f005b0934016c08f005b007c016cc3b005b0e5c016c187005b30cc016c021005b00cc016cc41005b312c016c721005b2974016c373005b19f4016c3df005b00e4016c099005b314c016c02d005f037c017c3c9005f3124017c0b1005f0f04017c375005f311c017c145005f27fc017ca01005f15ec017ccc3005f078c017c48f005f3154017c22d005f2e7c017c097005f07ac017c50b005f2494017cbb5005f0894017c069005f0e44017c02f009b0134046c3cf011b0424046c28d011b04dc046c135011b2434046c1d1011b244c046c183011b0cfc046c23b011b0234418404d98aa01365da804d924a0136062804d818e0e1a017cc55005f0134017c847005f2354017c21f005d013662a804d976a013605c804d879e013610f804c8163024c058ca7f07e1026600f8099987602660c3809998660266390809981be02661488099856a026610280998532026661f80998176026648b8099988e026612483da811f314c047c587011f023c04cc57b18a9023e00f808f849a023e1cb808f803e023e61d808f856a023e019808f9882023e14f808f805a023e61d808f98a2023e00f808f830e023e61e808f840a023e0c0808f811e02662c68c4a811f3104047cc33011f007c047c187011f037c047c021011f02ec047c721011f0f7c047cc47011f0e44047c0e1011f0f6c047c30b011f00d4047c4b3011f018c1e840338b1e314a016c02d006700cc047c08f0133315404cc57b18a5023e00f808f9866023e06f808f811e026662580998b1a314a047cc41011f2494047c225011f1c84047c7e50721019e07d8c308067163c629402d803e00b661d802d830e00b61cb802d987a00b6148802d987e00b6102802d986600b6033802d8fca00b6047802d988200b601680338066026662880998b0e314a019cc410067093c019cc330067007c019c1870067037c019c021006700cc04cc3930133311c04cc91d0133123c04ccc550133038404cc58301330f7c625408f8b1e314a033c01f00cf0e5c033cc3b00cf30f4033c18700cf0a44033cc3f00cf30cc033c067011f3154047c08f01330264058c58118a10266620809991fa026606f809987c2026662980998166312a047c58518a9019e00f80679876019e0c38067872e019e61e80678522019e61f806781be019e033808f9882023e47e808f923a045a033c58f18a501960c783e880c30cb462540598cfe036202acc4b00ab0ddc02ad09b00ab064c02ac37500ab1bdc02ace2b00ab000c02acddb00ab377402ac67f00ab06d402ac0eb00ab2a14065404d98aa01365f3802f98aa00be49782ba803f314c00fc58f003f007c017c58718a5007e619801f803e00be04c802f987200be06f802f805e013662980279882009e62880279046009e67b8027849e009e06f80278042009e66180278b1a009e62580278e42009e52e8027844a009e0e080278726009e1b28027987a009e13d8027923a009e6028027987e009e0c98027828a009e2858027809a009e070802780f2009e1bc802784e6009e02a8027804e0da2026c58d009b312c1ef4001869a0006000804d8242407a023cc4b008f2a7c023c9f7032500ce5318112805b1c84016cc4b005b1634629401f9872007e06f801f805e007e04c801f986600261cb80099882002640e80099046002667b8009849e002606f800998a6002666180098b1a002662580098e42002611280098726002661e800984f6002648e8009987e0026004801f853e007e00f802d81e600b617a802d848a00b609381d0803f30f400fcc53003f30fc00fc27b003f161c00fcc51003f163400fcc4b003f297400fc721003f330c00fc397003f037c00fc01f005b311c016c48f005b011c016c1e5005b079c016c191005b0a5c016c54f005b0744016c2d3005b0714016c055005b01941e9401f987a007e2c3801f98a2007e2c6801f9896007e52e801f8e42007e661801f872e007e06f801f8042007e0d0801f8226007e0ea801f8526007e12e801f86d20f7a004cc5300133104004c0df001333dc004c8230013161c004cc5100131634004cc4b00131c84004c39300130894004cc3d00132974004ccc300132074004c8210013093c004c021001330ec004c0fd00132e8c004c009003f039400fc033003f311c00fc48f003f011c00fc373003f021400fc01f005b0bb4016c1b5005b3124016c1c5005b0e8c016c061005b0754016c25d005b019c016cc49005b0794016c1e7005b0094016c24b005b06ec016c1b7005b0134016c0c9005b00b402c40678b0e019e62880678b1a019e2bd80679986019e06f80678346019e1cc80678712019e1ae80678326019e0e28067828a019e0ea80678306019e15580678182019e0478358806730ec019cc3d00670084019c58700673144019c58d0067312c019c72100672974019ccc300672074019c24f0067037c019c1a100670754019c25d0067065c019c289006700cc61840099876002667b80098b0e002662880098042002607e8009923a002661f800984f6002661e80098b1a002662580099986002640e8009849e002606f800980f200263a280098eba00266188009851200260f280098582002624780098902002623c800989fa00261a4800981e2) (ReplayFast.packedGroup 6 0xce1c8803380de00ce0b780339f4a00ce0468033a1ea00ce0108033986600ce002803381aa00ce390803394ba00ce1b9803387be00ce01c8033920a00ce76c8033803e00ce47d8033987e00ce0ff8033802600ce0e58033920e00ce7158033821e00ce1a8803380ea00ce7b78033801200ce629803381be00ce6fa8033a1fe00ce2c68033998600ce2bd803381ba00ce84d803383b600ce62a8033818a00ce618803386ee00ce492803385be00ce0b880338bca00ce61e80339e8e00ce7528033988e00ce7fd803383e200ce0df803383ca00ce19e803380da00ce74a8033831600ce0c38033801600ce76580339d5a00ce1b180339e5600ce05880339d8e00ce79e80339e7200ce0a78033867200ce18480339e6a00ce0ab8033868600ce17d8033805e00ce0ad803382a600ce1a080339fe600ce0968033a01200ce7f78033800200ce8028033a04200ce0198057a1be015e077805780aa015e0018057800e015e0a280579bb6015e80080578a16015e0648057819a01367f4804d866e0136059804d80ae013602f804c80670084019c3af00670754019c253006705b4019cb97006502d62c38c5280df314c037c58718a1002662980098b1e002662980099992002662a80098ac6002606f80099866002606a80098e420026010800984f2002661f80098a9e00262c38009816a0026160800989fe002600a800980de002600480cb88f2032e24080d680df314c037c58700df0084037cc3300df037c037c0d500df3144037ca5d00df02d4037c2c100df0e34037c4ff00df3324037c72100df1634037cc5500df09e4037cc3f00df05bc037c39100df2414037cc0500df0d74037cc4900df11e403740b5804202d662980b581aa02d606f80b5999202d62c380b5986602d600280b58e4202d662880b594ba02d61b980b5816a032e61e80cb87be032e62a80cb84f2032e61f80cb8a9e032e00f80cb8196038612780e18f3a038601c80a8816b30cc05acc51016b297405acc55016b060c05ac721016b09a405acbb5016b05d405ac2f1016b071c05acba30169032e62980cb9992032e2c380cb81aa032e61980cb98a2032e52e80cb8042032e00280cb87be032e06f80cb98aa032e39080cb84f2032e61f80cb803e032e2a780cb8ac6032e0b780cb8196038648280e1987a038601c80e183b6038606e80e1986203860b880a88077178c01dc03b1861037612c80dd849a037205ac183016b06d405ac0b501c3050c62a40dd920a30e206bcc3901af058c0bc40d5989603562c68c5281a730cc069ca6301a7099c06a40cb86b6032a059c231016730e4059c1630165021604282dc80ff0df403fc0d700ff034c03f40d786e6035e04282ec81ab0a240f240bd98a202f661e80bd85e202f65da80bd924a06ca02ec05d072500d601a81e480df30e4037c06f017b098c05ec163017902ce61c80b3845a02ce25d80b281a701e4069c18705b902f661c80bd80de02f611a80bd817a08b201ac1ef006b077401a40cb84d20e42021cc390087010c065404b9836012a068c90903e5031e01c80c7806e031a067c2c9046503160e780c4819712bc0bc40c786de30c2062c0df02d1030e1cb80c38a1e0bc2060c721072502ee1708130809b0e3c026cc57009b136c02640b3987202ce0bb822e8027004c059406d80da3ac205cc1551d6102ce16a818481630ae40c640ab84be312a04bc097188101461d3817e807b00f4028409b80f2084a04cc079034d023e25d80e6811b037c069407f849e0382033c0df073100b633682568043008461940179ede005e009801785aa005e0c280179e7a005e61f8017821e005e1a88017828e005e06a801780da005e74a80179d66005e76580178572005e0c680179e72005e19d801782ae005e07c801782d6005e75680179d8e005e0958017835e005e79a8017866a005e1a1801781ee005e0b980179fe6005e804801785f6005e0a9801781ea005e0d480179fde005e8028017a042005e03f8017801e005e0ac80178016005e1a080178002005e0018017802e00b603380c280430084016cc3d005b00b4046cc53011b15ec046cc5500c3037c030c58700c31634030402198a600862c380218042314a026c4d301b50086010804d8af63152010c04d00433144010cc3b00430084046c08d011f02ac047cc31011f023c04cc5e301330f7c04cc58d1895023e04780998b1a312a047c01f011f30ec047c187011f0234047c0ab011f30c4047c09b011f0134047cc51011f00b4047c0df011f0084047c721011f0cb4047ca5d011f0054047c3df011f0b04047c5e7011f0794047c24f011f0924047c0d3011f2474068408d811a023e2c68c4a811b023c046c04d011b3144046c02d011b0084046c721011b2974046c015011b0704046c58d011b0f7c046c08d013330ec04cc01f0133037c04cc79b0133041404cc39101330ffc624408f811e02662c68c4a812f1c54104408f9876023e026808f803e023e0c3808f8236023e14f808f873a023e628808f811a023e06f808f8042023e390808f94ba023e1c8808f8232023e01c83de811b163c629404d98a601362c78c40806730140c9402d805a00ce62880338b0e314a016cc33005b314c016c02d006700cc026c397009b007c026c021009b052c026cc31009b178c026c3df009b163462540339882)) (q (ReplayFast.packedGroup 6 0x16e623805b8712016e0e28238806730fc019cc3d006701ac019cc33006730ec019c06f00672074019cc4b00672974019c28900670004019cc3500673154019c37300670f7c019c00b006701b4019c24f0067007c019c381006709c4019c1c500672a1c019c08100670eec019c221006703b4019c07100671a24019c0a500670b04019c9a100670794019c07900670a54019cc470067093c019c81d006730f4019c2c100670794019c823006712f4019c21500670944019c05b006706ec019c11f006714cc019c0ff006706ac019c07500670c34019c30f0067036c019c033013101d608e81e08047037c011c06f004730cc011c00b00470004011cc35004701ac011c81d0047205c011c24f0047007c011c0750047314c011c4bd00471634011c58f0047161c011c57b0047312c011c3930047015c011cc5500472974011c3df00470f1c011c92b00470dcc011c1ad004700e4011c07b0047008c03bc38100ef09c403bc1c500ef2a1c03bc08100ef0eec03bc0e900ef01c403bc68900ef0e5c03bc2c100ef016c03bc1d100ef0f9c0f240238c46008e10e80239862008e0238023831e008a03ac06b00eb007c03ac05d18a501be619806f800201be61a806f80d601be00f806f815e01be32b806f8caa01be61d806f986201be0c7806f98a601be08d805d81be01762c7805d8af60172036cc5300db0004036c06b00db007c036cc3500db30cc036c06d00df1964037c64903f501b6015806d989601b62c68c5280173124005c001001730d4005c00b00db2a24036cc4b00db1634629400b9892002e000800b986a002e127800b903a002e035800b801601b600f806d8c5a01b6619806d877201b661d806d86da01b6618806d831e01b6105806d988e01b6036806f98a201be531806f83be01be2c68c5280db30cc036c02d00db312c036ca5900db037c1ba400b8002002e61a800b9892002e316800b9866002e00f800b80da002e544800b93f6002e1b6800b8772002e623800b9862002e61d800b831e002a036cc4b00db1634629406b986601ae00082a480c30184035c62300f9018603480618c4608b202fcc510625015e620805784f6015e06f80579882015e00f80578726015e38d80e280ab11e409f4053803e0db2008c907002100be624802f874200ba026c91d012d006661c8019988e00660478019989600661168019842200660358019920e006647f8019989200661028019987e00660558019803201360bc804d828a013623b804d80a6142a01ec001007b031c61a4033817e30fa017cc49005f10741af402d8b12314a013c4bf18a5007e484801f920a005e0108c348027143c629400f813e0e92005c24f00170db4005c81d07ed002631180098caa09c2003c077000f00f406d4003813a000e05183728003314c000c58f0003314c000c01f000312fc000c0d5000330cc000c05700032974000c0090003314c000c0df00031c84000c00100070d84001c48f00070b8c0e8400198a6000603780018af6000662a80018b1a000602f800181aa0006619800180ae000652e800181be000639080018042000600280018002000e0e280038832000e2148003884e000e0d080038712000e62480038246000e7fd80039526000e0018007987a001e05e800797460fc2001cc53000715ec001cc5500070354001cc3300071c84001c05700072974001c58d0007037c001c38900072a4c001c01f00070084001c279000730fc001c1ff000743fc001c05f000743d4001c0c500070b7c001d09b0007437c001c00500070f7c001c03300071e74001cea5000700e4001cfa50007093c001cdf5000706fc001c1e5000705ec001c1890007062c001c187000730c4001c36300073cac001c02d000703bc001c3f1000701fc001cf4700072414001c90700073b64001ce2b002d000606f800180420006619800181aa0006390800198a6000603780018af6000662a800184f2000661f8001821e00061a88001803e00060ff80019ede000687f800180be000687a8001818a000616f800186ee00062c68001a136000686f8001800a000602b800187be000601980018f3a000675280018072000652e800186e600067d28001849e000600480019bea00060e8800183aa00060068001804e0006036800180c2000679580019db200064838001987a00067a38001801e000600980019c5600060df800183ca00060698001867a000679e800180ea000605c80019d2a00060bd80018316000662380019ff6000600580018672000676580019d5a00061b1800182ae000605880019d8e00060778001805e000679c8001829e00061a080018612000679a80018686000617d800182b600060a980019fe600060968001a01200067f780018002000e02a80038006001e8028007828a001e6ed8007a042001e28580078192001e0668007800e0136026900080df017c037c02100df30cc037c0d500df015c037c03300df2974037c00900df314c037c0df00df1c84037c3af00df0754037cb9904a501b6619806d94ba01b61b0806d8136079202fc58718a5015e62980578b0e3142019cc530067163c019c0090067314c019c01f0067037c019cc3300670354019c721006701bc019ca5d006700cc02bc36100af12fc02bc1d100af06841b54033816a00ce619803381aa00ce390803381be) (ReplayFast.packedGroup 6 0x104026c58718a10106026804180820156483805581be0156676805580ae0156197805598aa01565da8055924a015662980558b1e01561c88055830e01563c6805480af30f402bc261056901561488055851e0156084838a809b314c026c4bf009b007c026c24d009b0104026c907009b013402ac18700ab0e7402ac01d00ab02bc02ac1e500ab161c02ac03900ab31441ef404f94ba30ca026cc4b009b1634629404383ca010e02781ee808330d402540279872009e013822c803b120402a40018b0e000662880018046000661c8001897e000661980019876000600280018002007661a801d8b1e00762bd801d8b1a007662a801d989600761ef801d803a01065d18041950e01060268041841a0e0200ecc35003b30cc00ecc51003b312c00eca5d003b06b400ecc3b003b001400ec373003b010400ec091003b0a7400ec071003b088400ec2ed003b268400ec1c5003b311c00ec01d03a901061d2804181b201061068084803b30cc00ecc41003b000400ecc35003b0074020c0af00830014020c655008330ec020cc310083063c020c041008707d462840419866010600e8041800a010661d8041815e010662080418002010661a80418caa01066188041831e010608d80419992010662a8041853e010603580418086010602b80419836010600b8041987201061248041840a010661f80418ace010202bc0231881007600e80578b0e314200ecc41003b000400ecc35003b30cc00ec057003b010c00ec017003b007c00ec907003b30fc00ec549003b315400ecc39003b30ec00ec187003b163400ec4bf003b0b3400ecc4b003b0afc00ec2c9003b297400ec01d00b3030c1474043808601662c68c4a80af310402bc00100af30d402bcc3300af016402bc00300af30e402bc05700b7310402dcc3300b7016402dc00100b730d402dc00300b730e402dc58d00b7312c02dc3df00b700e402dc24d00b7123c02dc26900b730f402dc25d00b707cc02dc79d015101666208059985201662c68c4a80af241c02bcc3b00af061c0394051986a014662580518e36014604382ec809b30ec026c00506f1012e025804d98820002025c58f18a501260268c408007000c06840438092310201fc03f0085012661480c0808f012c6284045806e011661880458caa30ca002c657000b001461a404184ee033a019cc5100672ed402f403180d200c60538048802f23fc00bc8fb002d00ae01c802b858200ae3d081e48047000c011c01f0047037c011cc3300470004011cc35004707cc011c58f18a5002e00580238b1a314a005c0df0017000c005c01f0017312c005c721001705bc005c58f18a5000e0358003903a000e1278003803e000e61980038002000e61a80038016000e0018023804600ae628802b806200ae625802b94b200ae623802b874600ae624802b805600ce32b80338caa00ce61d803380ca30c2018cc330063002c018c0030063008c018c02d18a100961d2825480472974011ca6300470d1462540038016000e0a280038002000e61a80039866000e0358003903a000e12780038006008e61d80238046009632a8025986200960c78025841600966238025804a00c66288031805a00c6173803181be0252012c00b004b32cc012cc4b004b2074012c003004b30ec012c001004b30d4012cc33004b008c012c655004b30c4012c18f004b1924012c00b004b0514012c06b004b093c012cc29004b0284012c0310431008e40e802380d6008e1be80238072008e00180239876008e00580238002008e61a80239866008e1278023803e008e0118025989600960158025989200961d18025988e009605b8025986200960c7802589fa0792011c81d004701ac011c37d004700e4011c3730047000c011cc3b0047002c011c001004730d4011cc330047093c011c01f00470eb4011c3a70047311c011cc49004702dc011c62d0047088c011cc3100470e04011c0810047063c011c1c90047008c0f240038002000e61a80039866000e0358003803e000e32b800398a6000e00180259892009601580258b1a312a001c001000730d4001cc330007195c001cc53000701ac001c37d00070dcc001c07b0007002c001c8170007007c001c3a700070e8c001cc4b0007311c001c02500072a1c001c0df00070144001c00300670224019c3a500670874019c047006715ec62a4025801600960a2802580d6009606f83748017002c012cc51004b161c6294023814e008e06f8348801701bc005cc330017002c011c001004730d4011c06b00472074011c8230047093c011c01f0047037c011c023004b0104012c045004b314c012c4bd004b1634012c58f004b161c012c57b004b312c012c057004b3154012ca5d004b0f7c012c3c7004b0134012c373004b06b4012c039004b30f4012cc3f004b06c4012c26f004b00cc012cc3b004b0164012c0250a15016606f8059858201661b2805980ce016603880599746016602c82ac806705f40f4402398a6008e011803381be00ce037803380da00ce6198033801600ce0008033986a00ce0358033902e00ce00f8033897a00ce2c680338b1e00ce2c380338af600ce6258033872600ce02b803398aa00ce52e803387be00ce1e38033809a00ce495803386e600ce03d80338066016e034805b8c46016e10e805b9862016e023805b953e))) (q (q (ReplayFast.packedGroup 5 0x4002c0050017241c005c7150017163c005c57b0017161c005c58d00170044005c1f300173154005cc4b0017002c00ac015003b1e6c1be4001800200462c380118b1a00461d58c508003004c000c00500031c54000c023000330e4000c58f000315ec000cc5500030124000cc3f000312fc000c90700030064000c00100230a24008c187002300740f2400b8026002e483800b8032002e008800a8033004c00cc24f00330c140f9400b8032002e0058c3880330064010c58718a1006600980198e2a00661cb8019800a00665d180198042006600c802586fa009652e80258b1a312a010c00504d5006602580198026006662380198b1e006638a8019920e00661f2801983e600660018019800a00662f180198f26006601d8019986200662c680199896006652e8019803200860cc802181ca00860288021838a00865448148801b004c006c187001b01a4006c061001b30c4006c037001b0194006c035001b3144006c62d001b2974006c00d1895003e025800e802f004c00bc04b002f00e400bcc33002f008400bca55002f292c00bcc47002f01140124007802e001e61f80078026001e4838007800e30ea010cc330043298c010ca5900433144010c02d1895004e61a804a801b3124006c4cb005d00260048c348007000c620400798a6001e003800d8b1e3102003c187000f0104003c013000f3144003c007001b3094006cc53001b0034010c021006730d4019cced0067007c019c51700670e5c019c24d006700f4019c4bf006705e4019c03f006700cc201403d808e00f6625803d808200f6009803d98a200f6003803d984a00f61cb803d849a00f6041803d809e00f6623803d86c200f601e81e4808f1634629403f98a200fe612803f84ca00fe414803f987a00fe130803f817600fe08a81bc800f314c003c007007f1634625400798a6001e25f80078082001e00680078042001e61a800799da001e009800798a2001e28b8007872e001e1268007803e001e6148007830e001e01f80078b1e001e2bd800798aa001e0238007988e001e0268007800e01564928055976a01561c8805584b61e7a003c517000f12fc003c179000f0e5c003c013000f00fc003c57b000f3154003c047000f311c003c477000f08cc003cc51000f001c02aca5d1865001e61e800784c2001e0fb80078026001e62880079852001e25f8007801a001e0108007986a001e28b80078652001e1d880078a16001e0038055811a1e7a026c041009b004c026cc51009b314c026c517009b0934026c04f009b0fac026c0c31879011e62880479852011e0a08047808e013661e804d803a0b3a020cc530083) (ReplayFast.packedGroup 4 0x14c004c00900171ad4005c0930035001600980058046001612980058002001638a800598a6001661c8005800e00161cb80059876001602e828e8007004c001c005000730e4001c0030017163c6294005802600160038005803200160008005987600160c38005800a002e628800b8e2a002e011800b80160036531800d988e0036006800f802e003e0348026801b30ec006c187001b123c0f2400b8026002e005800d800e003600c800d8002003661d800d830e0036002800d8e2a0036129800d805600361d9800d8236003602e8c528017004c005c04b0017008c005c00700170064005c001001730ec005c18700170014005cc5100171c54005c1390017002c006c37d001b0dcc006c039001b00ac006c035001b00c41c6400b8026002e61d800b8272002e003800b8e2a002e531800b94aa002e623800b80160036007800d801a314a005c04b0017004c005cc3b0017061c005c39700170a3c005ca630017311c005c3db001700a4005cbc700172954005ca4b00170424005c1390017001c005c71500170954005c03900170794005c043001700d4005c48700170c2c005c0690017018c005c381001709c4005c111001702b4005c3bf001730fc005c1770017022c005c3a900170b5c005c1f905d100162c38c528003314c000c0130003)) (q (ReplayFast.packedGroup 2 0x30cc000c0010007004462940018002000e2c38c528003000c000c001000b1e7c002c005000f008c61c400580260016003800583e600162c78c528003004c000c04b0003000c000c001000b30ec002c715000b094c002c38d000b0014004c1870013063c004cc39001330c4004c01f00131954004c5e30013) (ReplayFast.packedGroup 0 0x18a6000600080038b1e3102000c0df0003)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x1000000000000000010000000000000200020000000000001100020001000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1000000000000000010000000000000200020000000000001100020001000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x1000000000000000010000000000000200020000000000001100020001000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [24, 41, 56, 60, 113, 129, 184, 252] 0x1000000000000000010000000000000200020000000000001100020001000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 11 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 20 ≠ false
    have hv : Q7.OrbitH7.ext p d 20 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 64 ≠ false
    have hv : Q7.OrbitH7.ext p d 64 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j6.mp hpred)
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
    exact (j2.mp hpred)
