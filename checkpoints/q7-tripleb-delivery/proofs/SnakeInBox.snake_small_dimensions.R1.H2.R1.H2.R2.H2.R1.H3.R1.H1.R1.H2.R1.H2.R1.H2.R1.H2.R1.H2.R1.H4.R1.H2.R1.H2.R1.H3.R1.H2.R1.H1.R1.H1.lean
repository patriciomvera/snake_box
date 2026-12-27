import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e234466891)) (.fork (leaf 0xee1d439833) (leaf 0x10d613424))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xbe16c2784b)) (.fork (leaf 0x1762bc558a3) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1d632c5586b)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xdcdb224a)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1c23746a8cd)) (.fork (leaf 0x19a2444688b) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x11d88a)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x12d82a)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1be35c69897)) (.fork (leaf 0x1021e43a869) (leaf 0x117e2844e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1be35c678c7)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x17a2844e81d) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0xe75c738c)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1a224447889) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xcdd94242)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x12222408809)) (.fork (leaf 0x16a2a452825) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x1025fd3f8)) (leaf 0x1de344678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 12 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(prev h 15 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 82 [84, 90, 18] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(prev h 23 4 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1b235462895)) (.fork (leaf 0x1ea1d432855) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1de33c5788f)) (.fork (leaf 0x1da2f45682d) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1da3ac6686d)) (.fork (leaf 0x17627c4e89b) (leaf 0x145e84506))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xe25bd24e)) (leaf 0x17a2d44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x13e2444788b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xc658523e)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x5a034)) (.fork (leaf 0x14227448821) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0xfcdf23e2)) (leaf 0x1ba3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1b235c6a899)) (.fork (leaf 0x18624c41803) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xb5d64234)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x2023e4748b9)) (.fork (leaf 0x1be2844f89b) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xee5d53a8)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1101e9)) (.fork (leaf 0x16a2744a893) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xd5da4246)) (leaf 0x1f62f45d89b))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x15a29416825)) (.fork (leaf 0x1d22a453889) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x132834)) (leaf 0x378680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 6 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(prev h 21 7 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 17 6 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 10 6 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 25 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1b235469895)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x110619268))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xee1cc33863)) (.fork (leaf 0x3542e8570ac1562884502a) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1722644a889) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xdfdb824c)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1c237c6b89f)) (.fork (leaf 0x19a2744680d) (leaf 0x13c848))) (.fork (.fork (leaf 0xea1742a815) (leaf 0xc2d7e23c)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x5)) (.fork (leaf 0x14227c4c821) (leaf 0x14b866))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x12e8ac)) (leaf 0x1d63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1be35c4b857)) (.fork (leaf 0x1021fc3785f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xd613425843) (leaf 0xb1d5c2b6)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1101f7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0xeadce252)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1e23a4728a9)) (.fork (leaf 0x12e25449883) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xd1d9c244)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xba1540e815)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x1318b2)) (leaf 0x1de33c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 85 [86, 87, 81, 93, 69, 21] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 13 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(inc h 5 3 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 0 4 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(inc h 16 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 9 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xee1cc33857) (leaf 0x11562326a))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ea3945a8a5)) (leaf 0x1622bc558a7))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1de33c5786f)) (.fork (leaf 0x13a26c4a81d) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xce19431823) (leaf 0x128820)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1131e3)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xc9d8c240)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x2402803004003004)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xffdf825e)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1c23646a859)) (.fork (leaf 0x11e23445883) (leaf 0x13a844))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xb9d6c236)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x110a1f)) (.fork (leaf 0x17e27c4b81f) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xee1bc33863) (leaf 0xf25dd256)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1f63bc7586b)) (.fork (leaf 0x16a2744a815) (leaf 0x13de74282))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xd95ab248)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1762bc568ab) (leaf 0x1538f6))) (.fork (.fork (leaf 0x10a16f) (leaf 0x10a60d418)) (leaf 0x1c2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(bitC h 48 1 3 (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(inc h 7 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 22 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(inc h 18 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 11 6 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(bitC h 54 0 4 (by decide)),(prev h 25 6 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3a43c86d0d61a630849052)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10e615428))) (.fork (.fork (leaf 0x10813f) (leaf 0x1ee35c3b857)) (.fork (leaf 0x1d62bc5588b) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1422644b889) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x12689c)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1ba3546685d)) (.fork (leaf 0x19a2744888d) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xc0d7a2f2)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x2023f47c881)) (.fork (leaf 0x1c22844f89d) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xf85e925a)) (leaf 0x1d633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ae34c63857)) (.fork (leaf 0x1021f43a86d) (leaf 0x1378be))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1b235c6a8d3)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x17a2744681d) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x1298a2)) (leaf 0x1c631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x16228448889) (leaf 0x13766727e))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x122814)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x7a0b40e80d)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x14f86e))) (.fork (.fork (leaf 0x10216d) (leaf 0x1035ff3fc)) (leaf 0x1de3446784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 105 [107, 109, 97, 121, 73, 41] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(cycle h [43, 59, 107, 123] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 128 [126, 124, 64] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 20 5 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(bitC h 53 0 0 (by decide)),(prev h 23 6 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xf21dc39857) (leaf 0x11462126a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e23bc758cf)) (.fork (leaf 0x17627c4d88b) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xe35bf37c)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3c43c8730e41c630851062)) (.fork (leaf 0x19e2bc4888f) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xc7d8830e)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x73066)) (.fork (leaf 0x1c629451883) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0xfedf625e)) (leaf 0x19a3144684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1f23646b859)) (.fork (leaf 0x19224444809) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0xb7d68236)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1488e0))) (.fork (.fork (leaf 0xd219c31847) (leaf 0xf05d9256)) (leaf 0x38c3986b0c818e30843046)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1f63bc758e3)) (.fork (leaf 0x16a2744c895) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x124898)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1722c454889) (leaf 0x1528f4))) (.fork (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x10960b414)) (leaf 0x1c2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(prev h 14 5 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 113 [114, 115, 121, 97, 81, 49] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 6 6 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 22 4 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 18 3 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(prev h 25 4 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ea354698c5)) (.fork (leaf 0xfa1d439855) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023fc4087f)) (.fork (leaf 0x1622b45288d) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1b22e44c889) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xe0dba24c)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1fe37c6789f)) (.fork (leaf 0x10f18d) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xc4581300)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x4e01c)) (.fork (leaf 0x1822844f821) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0xfbdf025c)) (leaf 0x1ba344668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x12622c41803) (leaf 0x11de34270))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x11a804)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x2023e47b8f5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xecdd2254)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1f23a472869)) (.fork (leaf 0x1a626c49883) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x123896)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x13e25c0f817)) (.fork (leaf 0x1161a7) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x106605262)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 13 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 5 6 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 21 5 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 17 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 24 5 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1b235c63857)) (.fork (leaf 0xfe1dc33837) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1f63ac5d8ab)) (leaf 0x15e2ac5388f))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ba2744d81d) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xe65c5388)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1ca38c628a5)) (.fork (leaf 0x11018f) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xcbd9031e)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x11620c05803)) (.fork (leaf 0x16a2b4528a3) (leaf 0x168eca592))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x130830)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x1b23544c859)) (.fork (leaf 0x15623c45883) (leaf 0x125643484))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xbcd722e2)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x2023f46e8bd)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xf45e1258)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13f677282))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xdbdb024a)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xea1942a845)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1021c437831) (leaf 0x10c611266)) (leaf 0x1c2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 15 4 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 7 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(prev h 3 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 19 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 12 4 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(inc h 26 3 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ae354698c3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10de14426))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1b23542c855)) (.fork (leaf 0x1762bc5588b) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x16e27c4b817) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xdd5b324a)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x19a2744688b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xbfd782ee)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x2023fc70881)) (.fork (leaf 0x14227c4e891) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xf75e725a)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ee35c698c7)) (.fork (leaf 0x1021e43a839) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1da3ac668cb)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1ea3545a875)) (.fork (leaf 0x13a2544681d) (leaf 0x14c691520))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xe7dc838e)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x16224446889) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xced96242)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x15222414809)) (.fork (leaf 0x16a2b452825) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x102dfe3fa)) (leaf 0x1de37c688cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 12 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 20 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 15 7 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(prev h 23 5 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x105175) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ea3545a895)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1da394668ad)) (.fork (leaf 0x1762744d88b) (leaf 0x146685508))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xe2dbe37a)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1d6394718a3)) (.fork (leaf 0x15e27c4888f) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xc758723e)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x6d05a)) (.fork (leaf 0x15629451883) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x12f8ae)) (leaf 0x1a23344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1c23646b859)) (.fork (leaf 0x13224444809) (leaf 0x1398c2))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0xb6d66234)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1be2844f897) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xde1a433863) (leaf 0x12b826)) (leaf 0x19e32463847)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1de3b4758ab)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xd65a5348)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xde19c17827)) (.fork (leaf 0x1722a452889) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x108e0a264)) (leaf 0x3b86f0d019e3286308e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(bitC h 57 0 2 (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(prev h 14 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 6 5 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 10 7 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 25 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ba35469895)) (.fork (leaf 0xf21d439855) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x2023e440879)) (.fork (leaf 0x17a2b45588d) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1722844c889) (leaf 0x144681286))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xe05b924c)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xc357f2fc)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x7)) (.fork (leaf 0x1c22844f891) (leaf 0x160eba296))) (.fork (.fork (leaf 0xf21a433829) (leaf 0xfb5ef25c)) (leaf 0x1d633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1ae31c4b857)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x138840))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xb2d5e2ba)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x112a23)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x12a824)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1a625449883) (leaf 0x140850))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xd2d9e33a)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x7e0dc0f817)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x1508f0))) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x105e04262)) (leaf 0x1be33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 13 6 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 5 4 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 21 4 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 0 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 9 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(inc h 24 4 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1be3646b857)) (.fork (leaf 0x1ee1dc39867) (leaf 0x13683c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1622bc568ab)) (leaf 0x1622bc4782f))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x2023c4778e9)) (.fork (leaf 0x13a26c4681d) (leaf 0x14968b288))) (.fork (.fork (leaf 0xe619431843) (leaf 0xe5dc4250)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1d239471865)) (.fork (leaf 0x19e2bc4780f) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xcad8e240)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x1005f925e)) (leaf 0x3b0680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1f23646a899)) (.fork (leaf 0x15623445883) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xbbd702de)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x2023f47d8dd)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1498e2))) (.fork (.fork (leaf 0xee1bc33847) (leaf 0x12c8a8)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1f63ac718cb)) (.fork (leaf 0x13e2644b893) (leaf 0x13e675282))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x12581a)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1722dc1c837)) (.fork (leaf 0x15e2b45582b) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1021c43786d) (leaf 0x10ae0e41a)) (leaf 0x1a233c64851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 15 3 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 7 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 22 7 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(prev h 25 7 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1348b8))) (.fork (.fork (leaf 0x10ca17) (leaf 0xea1cc32863)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1b22644b889) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xdf5b724c)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ba3344e85d)) (.fork (leaf 0x19a2b44e88d) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x11e80c)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x2023c470881)) (.fork (leaf 0x1822844f899) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xe21a433849) (leaf 0xf95eb25a)) (leaf 0x19e3346584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ae34c4b857)) (.fork (leaf 0x1021f43a83d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xb0d5a2b2)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x3ec3f87c0f71e43986b076)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14d693524))) (.fork (.fork (leaf 0xea1a432845) (leaf 0xe9dcc252)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1a22c448889) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xd0d9a244)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xda1341680d)) (.fork (leaf 0x16e2a4538a3) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x10716d) (leaf 0x103e003fe)) (leaf 0x1de33c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 13 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 20 7 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 0 2 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(low h 123 [124, 121, 127, 115, 107, 59] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 16 4 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(bitC h 53 0 3 (by decide)),(prev h 23 7 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfe1dc39867) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xca15426845) (leaf 0x17e2ec4f89b)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x11419b) (leaf 0x148689288))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xe45c124e)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x10f1e3)) (.fork (leaf 0x19e27c4788b) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x120810)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x2102202402803004)) (.fork (leaf 0x1c629c51883) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xff5f725e)) (leaf 0x1da3344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1c23646a8c9)) (.fork (leaf 0x19226444809) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xb8d6a236)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x10ea1b)) (.fork (leaf 0x1be27c4d81f) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xf15db256)) (leaf 0x1131c7)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1418d2))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xd85a9248)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1622b41882d)) (.fork (leaf 0x1d22e454889) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x10716f) (leaf 0x109e0c416)) (leaf 0x1a233c66891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(bitC h 12 1 3 (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 14 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(bitC h 48 1 1 (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 22 5 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 18 5 (by decide))⟩,(bitC h 34 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 11 4 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(bitC h 54 0 3 (by decide)),(prev h 25 5 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1aa34c4a855)) (.fork (leaf 0x1ea1d439865) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1da3345688d)) (.fork (leaf 0x15a2944682d) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x13e2744d893) (leaf 0x145683504))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x12781e)) (leaf 0x17a2d45683d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x116a2b)) (.fork (leaf 0x11318d) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x11f80e)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x5602c)) (.fork (leaf 0x1422744c821) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xfc5f13e0)) (leaf 0x1a23346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x18622c41803) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xb4d62234)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x2023e47b8d9)) (.fork (leaf 0x14227c4d897) (leaf 0x1478de))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xeddd4254)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1d239454869)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xd4da2246)) (leaf 0x1f62fc5e8bb))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x14227c1081f)) (.fork (leaf 0x1622a453889) (leaf 0x1518f2))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x107607262)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(conC h 10 (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(prev h 21 6 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 17 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 10 4 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 24 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1be35c698c7)) (.fork (leaf 0x1ee1dc33857) (leaf 0x11762744c))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1ba354668c5)) (leaf 0x17e2bc5582f))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x17a2844e88d) (leaf 0x1458da))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xe6dc638a)) (leaf 0x2023045e8a1)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x14224447889) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x121892)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x14620c11803)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x101dfc260)) (leaf 0x1a233c6588f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1101d9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x125e44486))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xbdd742e6)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xf55e3258)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1f63ac6586b)) (.fork (leaf 0x16e27c4b893) (leaf 0x142854))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xdc5b124a)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xee19c2b847)) (.fork (leaf 0x1d62ec568ab) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1021c434831) (leaf 0x10ce12422)) (leaf 0x1a233464851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 87 [85, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 15 5 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(inc h 23 3 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 19 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 12 5 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 56 [52, 64, 24] (by decide)),(prev h 26 4 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1a233448851)) (.fork (leaf 0xea1cc31833) (leaf 0x10de14266))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1a233c2884f)) (.fork (leaf 0x1d62bc558a3) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14167b284))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xdcdb2362)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1c23746689d)) (.fork (leaf 0x15a2744688b) (leaf 0x13b846))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xbf57723a)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x2023fc78881)) (.fork (leaf 0x14227c4e899) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x12d8aa)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1be35c69857)) (.fork (leaf 0x1021e43a859) (leaf 0x11862926c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1a233c668cb)) (leaf 0x1de2bc5382f))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1ea3945a875)) (.fork (leaf 0x1ba2844e81d) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xe7dc8250)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x14224446889) (leaf 0x13666527e))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xce595242)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1322240c809)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xda1942682d) (leaf 0x102dfe260)) (leaf 0x1a233c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 12 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 15 7 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 23 5 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ba3544a855)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xca12422843) (leaf 0x17a2d44e895)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1762744d893) (leaf 0x146685286))) (.fork (.fork (leaf 0x10aa13) (leaf 0xe2dbe24e)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1d6394718c3)) (.fork (leaf 0x19e2444788b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xc6d8623e)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x6a054)) (.fork (leaf 0x14e29451883) (leaf 0x14c868))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x12f82e)) (leaf 0x1da3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1b235c6a859)) (.fork (leaf 0x18628c41803) (leaf 0x139842))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xb6565234)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x2023e46c8b9)) (.fork (leaf 0x14227c4b88f) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xeedd63aa)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1aa2744a893) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xd5da4346)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x7e0dc17827)) (.fork (leaf 0x1622a452889) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x1328b4)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 14 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 6 4 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 17 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(prev h 10 6 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b235469855)) (.fork (leaf 0xf21d439865) (leaf 0x110619430))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x2023c440871)) (.fork (leaf 0x10f1ab) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1b22644a889) (leaf 0x1438d6))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xdfdb836e)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1c237c6789f)) (.fork (leaf 0x19a2b44680d) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xc357f23c)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x85)) (.fork (leaf 0x1822844f891) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xf21a433849) (leaf 0xfadee25c)) (leaf 0x1d633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ee35c63857)) (.fork (leaf 0x1021fc3783f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xb255d2b8)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1111f7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xd219422825) (leaf 0xeb5cf252)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e23a472869)) (.fork (leaf 0x16625449883) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xd259d338)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x13a2540e815)) (.fork (leaf 0x16e2bc53827) (leaf 0x150870))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x105603262)) (leaf 0x1de37c6788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 13 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 5 4 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 21 3 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 0 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(bitC h 58 1 2 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 16 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 9 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 24 3 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xee1cc33837) (leaf 0x115623444))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x17e2dc578a7)) (leaf 0x17e2c45788f))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x114a27)) (.fork (leaf 0x17a2744d88d) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1288a0)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1161e3)) (.fork (leaf 0x19e27c4780f) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xca58d240)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x640a813024043084)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14d86a))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0xffdf83ee)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b235464859)) (.fork (leaf 0x13623445883) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xba56d236)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1121fb)) (.fork (leaf 0x1be27c4b81f) (leaf 0x149862))) (.fork (.fork (leaf 0xde19c31847) (leaf 0x12c828)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xd9dac248)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xee1cc1b833)) (.fork (leaf 0x1d62bc568ab) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x10c16f) (leaf 0x10ae0e264)) (leaf 0x1e2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(bitC h 48 1 4 (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 7 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(prev h 22 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(bitC h 60 1 2 (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 11 7 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(bitC h 54 0 5 (by decide)),(inc h 25 7 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1141d3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x134838))) (.fork (.fork (leaf 0x10b13f) (leaf 0x20238440861)) (.fork (leaf 0x1d62bc5582b) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1722644b889) (leaf 0x14267d284))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xdedb624c)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1fa3746689d)) (.fork (leaf 0x19a2b44888d) (leaf 0x12964b276))) (.fork (.fork (leaf 0xb215422815) (leaf 0xc157b2f4)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x2023e470881)) (.fork (leaf 0x14227c4e821) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xf8dea25a)) (leaf 0x19e3346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x1ee35c69857)) (.fork (leaf 0x1021f43a85d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1da3ac728e3)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ba2744681d) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xe95cb252)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1a228448889) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x122894)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x13a2340e80d)) (.fork (leaf 0x10e1a5) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x10616d) (leaf 0x103e00260)) (leaf 0x1a233c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(bitC h 40 1 3 (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 13 3 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 20 6 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 16 3 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(bitC h 53 0 2 (by decide)),(inc h 23 7 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xf21dc33857) (leaf 0x114621440))) (.fork (.fork (leaf 0xca15424845) (leaf 0x14227c4e89b)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1e23bc678af)) (.fork (leaf 0x3343685d09c1362484501a) (leaf 0x147e88288))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xe3dc037e)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x10d1e3)) (.fork (leaf 0x15e27c4788b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xc8589310)) (leaf 0x1ee2dc53897))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x79072)) (.fork (leaf 0x15629c51883) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0xfedf63ea)) (leaf 0x1ba3344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1b235c4c859)) (.fork (leaf 0x15226444809) (leaf 0x12263d272))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xb8569236)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x3f43f87e0fb1e43685d07a)) (.fork (leaf 0x13e26c4781f) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xd219c31827) (leaf 0xf0dda256)) (leaf 0x1101c7)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1aa2744c895) (leaf 0x141852))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xd7da8248)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1d22c454889) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x10116f) (leaf 0x109e0c264)) (leaf 0x1e2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(low h 77 [78, 73, 69, 93, 109, 13] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 14 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(bitC h 48 1 0 (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(prev h 6 7 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(prev h 22 4 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(low h 125 [126, 127, 121, 109, 93, 61] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 18 4 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 11 3 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(bitC h 54 0 0 (by decide)),(inc h 25 5 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1aa34c62895)) (.fork (leaf 0xea1cc32855) (leaf 0x11161b434))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1ba3344e88d)) (.fork (leaf 0x17a2b45288d) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x145683286))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xe0dba372)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1be33c4f85f)) (.fork (leaf 0x11218d) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xc4d82302)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x4f01e)) (.fork (leaf 0x1c22844f821) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0xfbdf03de)) (leaf 0x1da344668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x14622c41803) (leaf 0x11e635270))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xb4561234)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x2023e47b8e9)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14785e))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xed5d3254)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1d239464869)) (.fork (leaf 0x1a62cc49883) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xd45a1246)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1422741081d)) (.fork (leaf 0x15229c52889) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x106e06262)) (leaf 0x3b86f0d019e3184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(prev h 13 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 5 7 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(prev h 21 5 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 17 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 10 3 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 24 6 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ee3646b857)) (.fork (leaf 0xee19c2b837) (leaf 0x11762726c))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x1722dc5a8b3)) (leaf 0x15e2ac5382f))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1422744a81d) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xe6dc6250)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ca38c52865)) (.fork (leaf 0x12223c46889) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x121812)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x12620c09803)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x1308b0)) (leaf 0x3b06e0d019a3286208c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x19626c45883) (leaf 0x125e44274))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xbd5732e4)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xf4de2258)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1d638c5586b)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xdbdb035e)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xde19c27847)) (.fork (leaf 0x1762b45588b) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1021c436869) (leaf 0x10ce12266)) (leaf 0x1e2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 19 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 12 4 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 56 [54, 52, 64] (by decide)),(inc h 26 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ae35469893)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10e615266))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1b235c2c857)) (.fork (leaf 0x1d62ec578ab) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x13225c4a889) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x12681c)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1ba3546689d)) (.fork (leaf 0x19a2b44688b) (leaf 0x128649276))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xc05792f0)) (leaf 0x16a2cc51833))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x2023fc60881)) (.fork (leaf 0x1822844f89d) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xf7de825a)) (leaf 0x19e334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ae34c63897)) (.fork (leaf 0x102a03) (leaf 0x13783e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1de3ac678cb)) (leaf 0x1de2fc5782f))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x17a2744a81d) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x129822)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1a224446889) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xcf597242)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x19222424809)) (.fork (leaf 0x1ca2d452825) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0x1035ff260)) (leaf 0x1de3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [90, 81, 25] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 20 4 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 21] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(inc h 23 6 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xf21dc39867) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xca15422843) (leaf 0x17e2dc4f897)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x17627c4d893) (leaf 0x144858))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xe35bf24e)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1d639471863)) (.fork (leaf 0x19e27c4888f) (leaf 0x13065927a))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xc758730c)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x72064)) (.fork (leaf 0x16629451883) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0xfe5f525e)) (leaf 0x1ba3346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1b235c64859)) (.fork (leaf 0x15224444809) (leaf 0x12163b272))) (.fork (.fork (leaf 0x10914b) (leaf 0x11b806)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1be2844f81f) (leaf 0x148860))) (.fork (.fork (leaf 0xee1a433863) (leaf 0x12b8a6)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1da3ac5586b)) (.fork (leaf 0x16a25449815) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x124818)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x620bc1682b)) (.fork (leaf 0x1d22a452889) (leaf 0x152874))) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x10960b264)) (leaf 0x1a233c668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(inc h 14 5 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(prev h 6 5 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 22 3 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(bitC h 36 0 4 (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(inc h 25 4 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ba35469855)) (.fork (leaf 0xfa1d439865) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x2023f44087d)) (.fork (leaf 0x15a2ac4682d) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1b22844c889) (leaf 0x144e82286))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xe05b9370)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1be35c6789f)) (.fork (leaf 0x10e18d) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xc3d802fe)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x87)) (.fork (leaf 0x14227c48821) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0xfb5ef3dc)) (leaf 0x1d633c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x1ee35c4b857)) (.fork (leaf 0x2022043c841) (leaf 0x1388c0))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xb355f2bc)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1161f7)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x12a8a4)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1a625c49883) (leaf 0x1408d0))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x123816)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xbe15c0f817)) (.fork (leaf 0x1101a7) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x105e04406)) (leaf 0x1de33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 13 6 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(prev h 5 5 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(prev h 21 4 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(prev h 0 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(prev h 24 4 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xee1cc2b837) (leaf 0x1368bc))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1de3ac578ab)) (leaf 0x1de2c45782f))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x2023c4778d1)) (.fork (leaf 0x17a2744d81d) (leaf 0x14968b514))) (.fork (.fork (leaf 0xe619431823) (leaf 0xe65c5250)) (leaf 0x17e2dc5783f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1ea394718c5)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xcb58f240)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x1005f93f0)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x1f23646a859)) (.fork (leaf 0x13623c45883) (leaf 0x125643274))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xbc5712e0)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x2023f47d8bd)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x159eac292))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xf3de0258)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1f63ac718ab)) (.fork (leaf 0x16e27c4c897) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xdb5af24a)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x20230440841)) (.fork (leaf 0x1762b4558a3) (leaf 0x154878))) (.fork (.fork (leaf 0x1021c437869) (leaf 0x133836)) (leaf 0x1a233c48851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 15 4 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 7 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(prev h 22 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(prev h 3 4 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 19 3 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 12 3 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1b2354698c5)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xde1ac33863)) (.fork (leaf 0x1d62ec5588b) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1422644a889) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xdf5b736c)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x15a2744680d) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x11e88c)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x20238460881)) (.fork (leaf 0x1c22844f899) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xe21a433829) (leaf 0x12e82c)) (leaf 0x1d6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ee37c6b857)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xb613425843) (leaf 0xb155b2b4)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x10d1f7)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14685c))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xea5cd252)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e23a4728c9)) (.fork (leaf 0x340580a012223846010) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xd159b244)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x16e2bc548a7) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x10a16d) (leaf 0x131832)) (leaf 0x1de33c6584f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(prev h 13 4 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 0 3 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(bitC h 58 1 0 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 16 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(bitC h 53 0 4 (by decide)),(pinD h 24 0 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfe1dc39857) (leaf 0x114e22442))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x17a2d4568a5)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1de3ac678af)) (.fork (leaf 0x11519b) (leaf 0x148689510))) (.fork (.fork (leaf 0xce19431843) (leaf 0xe45c1380)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1111e3)) (.fork (leaf 0x19e2bc4788b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x120890)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x610a212422843084)) (.fork (leaf 0x1c62cc51883) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xff5f73ec)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1c23646a899)) (.fork (leaf 0x1922a444809) (leaf 0x12363f272))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xb956b236)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x10f1fb)) (.fork (leaf 0x13e25c4781f) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xde1a433847) (leaf 0xf1ddc256)) (leaf 0x1151c7)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1f63bc758ab)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13d673282))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xd8daa248)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1622bc1882f)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x153876))) (.fork (.fork (leaf 0x108a0f) (leaf 0x10a60d264)) (leaf 0x1a233c66851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 14 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(bitC h 48 1 2 (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(prev h 22 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 18 6 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 11 5 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(inc h 25 6 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ba3646a895)) (.fork (leaf 0x1ea1d439855) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1be33c4f88f)) (.fork (leaf 0x17a2b44682d) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1da3ac668ad)) (.fork (leaf 0x13e2744d88b) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x12789e)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x2023846e8a1)) (.fork (leaf 0x11518d) (leaf 0x13d84a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x11f88e)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x5702e)) (.fork (leaf 0x1c22844e891) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0xfcdf225c)) (leaf 0x1da374688cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1f23646b8d5)) (.fork (leaf 0x14624c41803) (leaf 0x11f637270))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xb5563234)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x2023e4748d9)) (.fork (leaf 0x14227c4d88f) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xee5d5254)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x16a2644a893) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xd55a3246)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xda19416825)) (.fork (leaf 0x1722a453889) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x10760740c)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 21 7 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 17 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 10 5 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(prev h 24 7 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x106a0b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1da394668c5)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1422744681d) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xe75c7250)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1da39452865)) (.fork (leaf 0x16224447889) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xcd593242)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x18620c21803)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14e86c))) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x1025fd260)) (leaf 0x1be344678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1151d9)) (.fork (leaf 0x13a2444688b) (leaf 0x126645274))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x11d80a)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x2023fc7b8df)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14a864))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xf5de4258)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xdc5b1360)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xba16c2684b)) (.fork (leaf 0x1d62b45588b) (leaf 0x15587a))) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x10d613266)) (leaf 0x1c234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 15 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(inc h 23 4 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(bitC h 43 1 4 (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 19 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 12 5 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 26 5 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3ff67d88b4c9ff73ec45a54ff99f822d0a7d7cfaf15e13fde7d78aee9feb3ebc5764ff39f5e2baa7ddcfbb15a13ed67da8ac09fe33ed455f4fb79f6e2aca7d5cfb715613e9e5518fa71f562a527f7cfa715213fb64cb87689fd7265c2ea4fe9932617227f3c997096d3f964c984949fc726440854fe1932a02227efc99100ed3f764ca80569fb70bcc1734fd9933e195451086529faf19642de862a9fab164c2ca89b69cd339a47be4fd3819e266a7e8cc631f1631927e7cb550b8a2d5a7e6c6bb0d7a1afc3608f830ffe20044db4fcb85fe0ba27e4c17d133d3f1e4cd80cb1c9a03427e2c06f00d53e865648acb1f4713c44d04fb1968e3e245a44fad96ca2d9c7d4c5d3133e04544d44fa596aa27845ab4fb397022e0c7dcc133027a26742fa899e9f7f2dcc7c88b749f872ccc5988b0713b62c227e0caf51f823ef47d78b2d1f862b845788b011f823ebc7dd8b2d1f862cbc58a8b17160e2c2457e8aef1f7e2b7a7e1cb1f163a2b5c4ec8ad89f833f047e18faf15e63ef45728fb915aa3ed45638fb31f4a3ea47d68fb11f463e847138e2514ad3e867d08a649f473e8c5394fb19f6229f27d6cfad15153ea67d48a9a9f4b3e945554fb39f662ae27e1caf516093f067d78fbd1f762c6458d8b0716122bd45808af115c63efe5688ac913a62b2a7d3cfa714fe3e145404fa79f4e2a0a7d7cae71f1e2ba27decfbb1f722b4a7ddcfbb1f7a3ebc7d58fa7154a2a9c54f8a93152a2a3c5418ecd15013ef67db8ab49f773ed45614fb99f723edc7d98ab69f733ed45624fb7955a3e345574fb595763e1c55e4fb39f4a3ebc5544fa59f523e9454c4fa99f5a3ea45444fad9f623eb453d4fb19f623ecc7128e2314a93ece7d08a629f633e8c5384faf9f4a3eac54b4fa59f523e945434fa99f5a3ea453c4fad9f5a3ebc7118e2114a53ebe7d08a609f5b3e8c5374fab9f4a3e9c5424fa59f523e9453b4fa99f523eac7108e1f14a13eae7d08a5e9f533e8c5364fa79f4a29d47d38fa91c3a386c5264fa99f42296a7d3cfa314d13e967d28fa71c3e38745274fa79f4229727d2ca6b1f4726545334fa1932229627cfc0091432002a7cec009142e002a7cdc009142a002a7ccc0091426002a7cbc0091416002a7cac00913ee002a7c9c005138e001a7c8c005138a001a7c7c0051386001a7c6c0051382001a7c5c001137e000a7c4c001137a000a7c3c0011376000a7c2c0011372000a7c1c997132626ca7c0c995132226c27bfc993132e26ba7bec991132a26b27bdc00b131e00227bcc00b131a00227bbc00b131600227bac00b131200227b9c00b130e00227b8c00b130a00227b7c00b130600227b6c97f00153dae4be800a9ed325e40054f6792ee002a7b2c97500153d8e4b1800a9ec325840054f5f92be002a7aec95d00153d6e4ad800a9eb325640054f57926e002a7aac93500153d4e44f800a9ea31e0c0034f4f8f02001a7a6c77f000d3d2e3be80069e931dec0034f478ef2001a7a2c777000d3d0e3ba80069e831dcc0034f3f8ee2001a79ec74d00053cee3a580029e731d240014f378e8e000a79ac74500053cce3a180029e631d040014f2f8e7a002a796c5ed000d3cae2f580069e5317a40034f278bce001a792c5e5000d3c8e2f180069e4317840034f1f8bbe001a78ec5dd000d3c6e2ed80069e3316bc0014f178b5a000a78ac5ab00053c4e2d480029e23169c0014f0f8b4a000a786c5a300053c2e28c80069e13145c0034f078a2a001a782c513000d3c0e28880069e03143c0034eff8a1a001a77ec50b000d3bee28480069df3141c0034ef789b6000a77ac4d900053bce26b80029de313540014eef89a6000a776c4d100053bae26680069dd3132c0034ee78992001a772c4c7000d3b8e26280069dc3130c0034edf8982001a76ec4bf000d3b6e25e80069db312ec0034ed788f6000a76ac47900053b4e23b80029da311d40014ecf88e6000a766c47100053b2e003846f00093b26003846d00093b1e003846b00093b16003846900093b0e003846700093b06003846500093afe001846300013af6001846100013aee001845f00013ae6001845d00013ade001845b00013ad6001845900013ace004845700153ac622980089d5f11440044ead889a0022755c44b00113aa622480089d4f11140044ea588860022751c44100113a861fe80089d3f0fec0044e9d87f2002274dc3f700113a661fa80089d2f0ca40044e95864e0022749c32500113a4612580049d1f09240024e8d848e0012745c24500093a2612180049d0f09040024e85843e0002741c21d00013a0610d80009cff085c0044e7d842a002273dc213001139e610880089cef083c0044e75823e0012739c11d000939c608d80049cdf04640024e6d822e0012735c101000139a607f80009ccf03f40004e6581f60002731c0f90001398604980049cbf02440024e5d811e001272dc08d0009396603480009caf01940024e5580c60012729c0610009394602f80049c9f01740024e4d80b60012725c02d0001392601580009c8f00a40004e45804e0002721c025000139060028023000d38fe0028021000d38f6002801f000d38ee002801d000d38e6002801b000d38de0028019000d38d60008017000538ce0008015000538c60008013000538be0008011000538b6000800f000538ae000800d0005) (ReplayFast.packedGroup 6 0x315a8c9cc911f26324a8c8cc9f0f1a32828c7d18f1336357418f8d5aa31f356c44d8d5ca31b36fc4908dc09f7726ac6f4912d1bcd462e7048f9d1c153ef67088f9f1c253ebe7fb8b031f5e46047de8ae09fef3fdc8c58fa11f75462e8c08ade9f432b244d08acb1f4241644cc5189990a26a411f8c82a30f170c34b5185821e062c0c25183933e063c024904ca3032b5c8638ad8a2ff2cc459985a10b3a3e0a8becccf19c6339466a8cd71992280c660517b933e05f47368180a2f33e0c7c78f80a2ef269c7a28f3f118145d64cc8f8b07060e241a689b504420b8c05380ab1ca203b47c051738eae1ee28b8c885110226da8b7d12d081d45b635f86bd209145967c5824f22c945ae27084e509ce26644d1841b05ee089c14c5169894e3e0a8b3c929122a24228b2c2250441458e4858a471209458634e89a0a2bf170c34e515d9b460e746d2515b923624228acc51f090611f28abc89d0edd45564cd912122a7147428f8f7ea2a31e248a7c919121145364d184eb0a3e20a47988f7ea2971e5c84e51499b460e446d2514793423c7c78d8698a28b26847758f831e463ca434c5143933e193c89c8eeb1f0545064cd8eff1e1215da89fd1370da641d289ec825134544ee34a89a0a273267c8838f1d0c9d44de36a86d9209144d64cf87330ba2441a899c99f13361ccc88390870b9e13dc7c151319a4e34a486c8877134544be4828a37121944b620e9123134d44ae20589aa9d130ad474482baa253228c4528f7ea24f189c4ce5125933e3c6c791864ca247250c4d05121933615e477d911f8b0a3e0a88ec70b0e121c3c4cc899d008202a288dc557133144663c987951efd3da625a8055133d3cbe1c383891f013d4e7a98f2f1ed226da88bc34506863df288ac3b1077226d2889c89b133544463fe88031f053bee4cd85791df615d2887c8271345443646189a6a21721cc43c8f82a21324643c78904a20f192c4cf5105934e0e24083835ea20707e4880c12503a543fe4d48233070e43f61c089e506f543ee11982d5056d43e62718550a1ef19dc33a89b6a1eb37bc21e8df0a1e721ac4338f82a1e31f0479887b49ddf278c0c150a98d9a26da877c78f0f61429e82487b2a1d32efc5ea4e459c8e3914865509b89ee1ad2859ca1f0afd4376069899a9c8b00cc4ce80350062266401b8e47123e41ec72290dd0be642aa86ec99d123e4374859909aa1bb266c18889a49c8b391401880331c8e00d472980371c863e1486e90e91332267448f907b214e422c83690ef213626a4873873b215243ac7bf84fd1dde1ae2877c99b06222692876c82f134543ae4d58431212241843a989a3134e42de19690b6a1d3267448f90e92166426a874c99b06222692859c99920da42cc82487890f6543968728998a1cf267c83e89e52099429e853899ca1cb158c2b48552a1c7374c7cc8dd4a1c33be47808580a1bf27c40e850dd9ca63914721899f1352044c0f9907ca0ff07cc83f50db8666103a86ccd27059634a286bc0d5133543567c190d38eae20ba868c7330e6e3f4a867c32d134d43364cd89d5019d432e17289a4a19317cc48450c7810e14144cd50c599f2343a861cd671f2e35a285ccdf3217143064cd81f9019d42fe17289a4a17b0ce420250bb8666101a847d08f1bf942e68478dfaa13342644d150b78836103a837cf3d20dd42d63ae89a2a16306dc85889a0a16713a44d050ad845e42b2858c6bd0d7142be3e687c70f6542b63b089a6a15726743138f230c4942a64ce85f90b661892853cf291e4a188a845d08b1339429644d84b1210d426e84d8998a147147426e50a18836102284fc88d213b0b9c4d2509ba0da41ec8395099853a27e414f50978cb6197c4db50959b460e2c6d250938fc628843f050918f62290c3d7508f9bee3e6c6fc508d87ce26a2843d0871335422e78d8f1d0c45422648f87890bfa241a843c575145615da839d073133142167888f0d0d71420e77a8f7ea10317447bf507f835a073a83ec187133d41ee38c89a0a0f33c1c7928f82a0ef0b944d250758fd21fac4db50738aa228ac2a75071933a189451a8622a0df3c4c7bf506d934a2234173506b9e123d447c150698fb6290c3ec503ba076268a833c37d13fa0dfa832c91f0be624bc3c48906a0bb267438885fd20b9418e20489aaa0c31e1c82fc7510f6141764ce848d123e189282dcf8320921d8c3f0505980ea13cc4d15057934e0d6c1b18e73070e3e0282ac99f02260f747e4503584b240d2829c3dd07be192a828cf890b7217e42d8504f85920b147c0504d8302267a825c6d120931fb43f38f82a08f122c3f687b4a08b0cb420850438aaa2662820c339207f10cc202503990ba40e281ec9a505f60b9a81dcf49105640e64308f82a06f15644cc503584a23df2819c0710d2d40c621984350d6940be27984ef133202bc816c0d901b63e02815c945081940a621b8404a04f20144038f7e9e93268c4138f491055409620f8696a04701bc0535021934a094c7ed501f93320c0c03a80a6a03b09ec13e8f80a03738647144fd19fa231ba80ccfd118d9405e7e88c6aa02b3f4463450139fa2319a7dfcfbf16fd40467df8b7ca01f3efc5bd500d9f7e2de2805cfbf16ed3eb67d68b70a0133eb45b750079f5a2db2802cfad16d5400e7d68b689f633ec45a950019f622d427ffcfb1169d)) (q (ReplayFast.packedGroup 6 0x3fbc6e6918d1b853fbe8718dd69f573eac8c78d649f57430c6b84ff19fe2463c6b14ff1a18635ba7d0cfa1231e357a7d0d0c31ad53ff67fe8fa12312323a7d0d19319393ff68c88caaa00b40147fe918919193ff68c98c9aa00b46446545007a00e40148c48c8aa00b464c64c5007a322329a807d00f200e46246445007a326325a807d19119493f467e8900f239e314a807d19518c1406680c900f239e3142807d19518bd405e80b900f239e313a807d19518b9405680a900f239e3132807d19518b54036806900f1ffe2d74803500d9f662e228c0d181201a40147fe8b5aa3033ecc5c34ff39fe646047d08ff11f563fbc8cb52e38b8e2682970c48f1f6a266296fc89b063e266a8b9c6bb0d7e1b0435e8f8322e245ca79fd0491f061edc79f87dea2b346c488c8f7f095a45628e4c9ab08621012898cd271a5244c48e452dd826246aa8eec2f723b94b6e4d2831123694b664d282f305d1470e4d484312385444e174831922254b5e7c3807f00d5436e4d5841b21b54b564d5841b081d428685089aaa5a73e148ac52d19f0e020c03552cf9f0e01bc03550f19f1204d408881029e6b3cd487850f99332148c87c52cd913642fa851cf8721454296852899aa16306b48584fd79fae2672965d1ad040d410682089aaa593198c0d08b33166216442c591d301de2662963c2bb13fa0af2962c99b1caa393c06a52c39cb6398415c52c1857e275c15c52bf83a227ac0ea52bd93421a7c512869ca5773e441c4810f0316041c09052b989da3e3c36c88750a354ade20689aaa56b103c4d550cda19a4372959cf8f01294ac6327899ea55f19544cf52ad880a26aa955c40f13554aa61bb89a8a54f1a6c4d052a58d322682951c69f13414a867ca873ea53f19444cf529d8ca6267a94dc62d13394a6614c89a2a52f3e2c3a75295918a269a949cf9b12c94a467c98784a51f3e74227528d81562662945c2e913494a262a88998a50f153c4cc52858aa62662941cf8f0a354a0641689a2a4ff20a44d14feb9f523faa7f0d0c71fc149f67c58220a4f720ac4d152799f1a133a93bcf97114149d61ad89a6a4e73e2408152718536268a937c29d134549b615089a2a4d70a7c4d152699f2217ba933cf8700d549960578998a4c7029c4cc52618152266292fc0ad133149767c2802ea4b7060c4cf525986c6269a92bc35f134d49561ae89a6a4a70d844d3525186f226a2927c381135149361bf89a8a4970df44d452499f220482923cf9907fd49160bf899ea48705644ce524182a6267291fcf8d00cd48f60a7899ca47705544ce523982ae267291bcf890b6148d67ca8218a467231c4d352319192269a917c629133948b6311899ca45718ac4ce52298c4a2672913c8cb134d48967ce897a9f3f3e7c4c052238d2e2682910c8c1134d487e066899aa43b032c4cd521b880e26aa90cc57b1335485e7c384dca42b15fc4cd52138aea266a908c57d1335483e2bb899aa41b15e44cd520b9f3e1152904c99d134e042478d8f0d1fd1481e1c68393136948164ce85f3123e18a28cdcf890d0e17442d85203934e2494891910c9f6b010c249899c9fff3ffc7da8b3b167a2ccc5988fc324063ed459d8fc316622ccc59e858b163e2c8c5868af52335480e4cc80e1163a2c8c5868af523353ed67da9203240a3ed457a919b161e2bdc7f991811f423fc47d591971fde2a344e58a8ea40b3ed45848b0d15ea466a901cb07161a2bd48cd50f39a4e43cc694520182a226728ffc9990e1613bc82151fd8cf240e28fdc99b0402013406551f9977219845dd51f781a2266a8facf850f1612bc23e51f39332037c05451f190de21d44db51ef921629144815197a32e2a827ddcfbb1bd947b67dd8dea9f6b3ed45944fa19f422b328c0d18115b547ae0c9866d133d47a61298257125e240a8f3c9a30eba222441351e5934213b48f051e38c9a267a8f0c9a10d7e1a6a8efc3e107aa26d28eec9a305fe1d7441751db98161b0c60651d993421af42de869ea3af268435e869f1e361ada8eacd2710c634a28e9c66b035247467c18f931f01473e62491ad188d473660c8c0b13ea30328e5ccd50fde335a8e4c871136d471e17289a4a38b0f7c4d451c3847a0e028e0c11306fd3da67b484b3133546fe48d9162a37b13b444491bba09245cc7c151b9830a267a8dbc4e509ce13844d1899905ee029a8dac2e913fe0b928d9c85f10b626da81fd03f135546c62fc85ff1efd46be4b68496a35b07fc39d899aa357077c0e851a983be07448d3c1b503663df28d2c5030ae9468e7708ee90f5d468617088631345467e306860f1efd46761bd89a89f4f3e1423e4fc18c12180c7bf4ff98f1224643dc4ff793421a7c518869a9f5f16ec34b4e6b9cd63a147be4fb193363f4c4eb80d49f5b2464453912e9f7f0b1c16189b49f4b33541408cd6a33346647d28fbf1f5a40045b18fb11f5e2bd47fb8afd1ff23f0c5884faf9ff23f0c7d78b1516563f045a24fa59f662e328cccba1173e46645c78fa5172146668008b5f201240447dbcfb3171540068008fb71f6a2cac8cc8faf162d3ede5a08fb5164e2c7458f8b3f166627745984fb5a3322c4c57a919b9fea2be28cccff51fee2bfa7facff52332466c7da8fb7232e3e9a8cdcfa1159d46668c08adca32f465c4cd8a9d09662a7a8cbca9d1ed22a7a8cacc551f2a) (q (ReplayFast.packedGroup 6 0x1d447bf541589023e9aa09c5cf0d7a1adaa08cf2d1e421adaa07c99d0b7a1af495e540da07e26a2a05c91928131d74a03c7b11dca1ee286ac9a3207640e427690d4a80b12242c2911aa80740e47c1875725014ffe9ff903aa803266c2c184f924314ffe8a390b0a7fb268c3ae8941221d4fee24689250f614fe627f9216a7eb2664443848d27e94fde2c29078a7eb2664277871925114fce2f9860b235626729f8c4e525494fbe4da93ed83ba07b40e953eb934e1d742e19202a7d3173c85853e7933607e48fb5123928a448c4d153e59dd23b949424f03a4463c0c8b053e3837206ec7e451e7934625048f353e19252244448653df86920d5c95553dd9dce48b29edc1b1035e4e129ecc6b70d6a173c27b9048a7af16fc46e92209f3f24b47cf53d5835a4e2a9e9c23f10a60ad29e8cf5b136d4f3e4ce924113be490a9e6c9a304560b1493653cba18e02dc90953c9a38a0f6c3ec5383a0921b249c153c781ee03d44da53c589ee160c2c053c3890a3e9a9e0c6050c023dfa9dfd0c7010a484a9dec31105d54eee3ec87dd1e82450a9dcc5fb0bee3dfa9dbc4871f4d4ed64d5834113514ece303892f12054ec67c8904ea75f2664275858320854eb64d3922724621d642df8f829e9748c47a5910ca75745b482493a98b7e4a929d3c753252d4e9638485fd0e053c2e4d184ed254e3c2c93d52e1a74649744ce92e1123e1ed27d1cfa313313bbe4cf8eef20994e8e01c812724b94e8611c927ca16f42dc4d54e659cca398c956539f8e5a1c0a9cec9ab086e4ab49cdc1b1035e3df29ccc18b031e413a9cbc33f067a3df29cad23d13ce48029c9d2432723062c0c78f80a71f0c44175538d8bfa247c8b1538b83e6077c09281d8a1fb43f44d45123a24610844d351bf8bfa46fa9c4c527242d4e1e182888913454e1613082631ef94e0e83a86c520914e063b39296a6ff34d469b90d91a364df667e8d06a32b266493289d124c1405e9779313182e4d947e88c29202e464c98c8c03232a32dc9b393211832401c670936b218a30b467a8d092032401465c8ccd19c633dc68593291a424cbc69a93311a8e4cd47f892ff1af6423c6c48fff1b36406c6d590b9231e4c029bdc99901de4de6039928ca6ef360c6cc53759b0636527d0cd771aa63e829b9cd2d1a7d4dc697a8d1ca6df340c68e536d9a06345a9b5ccdb19e14da68c88cc4a6cf32c466250079962332a8cad195200d464e8ca9192a6cb3044612514d982230aa973d2e517f54bbe5f38bfaa0272f9c6004ffb9ff62f527d9cfb3175d403e5ca8baea02b3ecc5d452f7972a2ea297ed2fb25fa350297dd2f925f634ba97cd2f525f2346297ad2f525ee341297ad2f325ea33ca979d2f125e63372978d19125e2331a8c8d191202a403c8098c78a32346446595015a5da40549778c3ca5db4bac9768c26a5d74ba49758c12a5d34b949748bfca5cb4b949738be8a5cb3fec9728bd6a2ab3b2476391411336448428e91551e6e45327fdd0031ff62f02801cfb320062eaa7e2cf871f893ece8058fb3172d45e614287f50fee0a0c8bc51d38cc606848e94f9d8e363e744428927127e25ea9b1c89d10fd4d8644e849ea6bf2274297535d926622c29adc9330ed94d66499849ca6af25544a9535592aa22ba9a9c97112a14d464b888e0a69f25c443e534d92e21daa9a5c9710bad4d264b884b8a68f25b42e55345841a082a9a1c20d00f14d06191808aa67f0c8c02c533d8646099a7ddc3ef07d9462e1f783cca31b10fc2124ff5888e0f22984d3091fe946069848b232302463459c500ba612402c8c58b24a1c7438c7dd5303a1c64c0a97fd2ff26054cee6d08db0a673367c6d853379b4236ba99acd9f1b5d4cce6be8d8ea66335f46c6532f9a963eaa996cd251a754cae6918d3aa653349469c53279a4634e2992ccf91a214c8e67d8d0ea6433344673531f99a6339a98eccd119d14c6e6698ce8a6333ff465e4fd198623f4298bcc331fa14c566048c1ca627301c60e53119812307a987cbdd17e54c365ef8bf49f6f3edc5e6530b9f6e2f2a8cccbcb23322ed27facb2320154c269848ff515f54c2657b8b0ea037380480d50019bfe406a7ffce011c0940266ff8e04a60f4c1c5d95011a60e2ec27dbd30723322eda806d00d17314c1e9838fb7202240247ff900116c14c1e8068b9ca60b40345cd501b9c06406a847cdf5211d3eee6f28fbaa607378c7dd51ed9bc247b2980cddf23d9438e6de90e2a5ff36ec87151979b72465a8c7cdb7232d3fbe6da8fee9f5735647d54ff19aae3fc2861cd552186463c6b050c3a18635b297ecd2b25f7345497ccd0125ef33bc97accd925e7330c978d191195d3ff66408ffca00b31fc802500798fa401a8c4cc7b200d464e63b900ea323404c8c8919318ea46246435193a32632528c8d19119453f466228fd0a033310c80c50179882405a8e7cc3f202d465661d9014a0274bbc80991951872473c6255195a32a3162977cc2325db303c975cbf925d32f94973cbd325cb2ef47fdcba720073ecc5c9500b966e46027d9d18d1f66402c8018b59166a3fea7d9cfb317094636590918b95ee2c2a7f9ca8f1fe53ef65468ff2a037406c7de918b1c1d3ef67de8e16a037406c8c6918b1c1946367de8e14a1c7438c6e8918d1b8d438e8718ddaa32f465c6e7918d1b89465e8718dd89fdf) (ReplayFast.packedGroup 6 0x412472893b0a89f513c8248feb09be47849a58f6712de25aa9a6d4170fb24d3411f813d25524fb4a47534d935626a421892d5134e246420a87d9120e242411f8f6b1e724aa47f683d7269a52444b78f74a927266c4d581b5134a06cc9c281ad134245b435c86b5135210c47d49493134626ac0d689a122da1ae435a89a908623ea43e38641095a522c3cf87990f4222147cd813d27da4ffc0d689a122da1ae478a89a7289e41247f584ed26964a9430985c30c21522e4d581ad134245b435c8641174a26a4a3084311f52522c09e93ed27fe5232a45c7c7134626ac0d689a122da1ae435a89a9086243d49aa8da521da443c7908f052091524e907908729261e7c3cc922f209251ac8a3944f03ca416420b841328564f1c9465493935626a42188fa9291a105c209942b289a26d48cc813d27d9523e1eb89b4a82f26a4218892f07ce4aa411c91a71c963924750c9a927da26d41eb924d1d42496a917c9a309da450493f4f9b93563ea44d0890712123dac78b896b12de4d2c9a98feb129a3c7478d944f1f3648bc20b942b27df04949f753ff882e104ca1589b4a91b268c4d089a712324ff43ae944f09da4122a43c3e3136951364d48431125e0f9c9548239234e392c72493ed289a3f228ccc9ab036a26940d99385134626a42188fa913421f649aa823f21da443c9548f0509ca0f8c82489b50b9a3c7478d942da7da0494a1650f58f8e36cc6a88cfd134626ac0d689a122da1ae435a89a9086243d46c98d1323b62fdc5f091cb195a33046ee8d7317a234f46768c2126aa31cc876910f1e0a1394824946b1e3a3c6c0f28bbb16ae30d48cc9011261e2f1c9898bdb1fa22fbc98c8c03264230648628c2d2032401465c8ccd19c633dc6858d1f26564cbca43891922a21ec47669128a90f3604998933528be36ac6cd8d891af63fc46a3937f19ea337c6648cb52312473c6148c1517fe2fac5ec8bc3175a40345c78b910c3e18843d853558ea21d743cd890712123dac78b88a9115a4d549a98973129a3dd67ba896aa7cf26a4218942b08260bf4178830f05c626d49f68139234e4e8411c834d23393e564d189a1134e479c48c875d289e46f2846c9a5211a26ac0d689a1036a06cc4d2916d1f2a06b44d0916d05ee4e1c9f38f69290e3b54a4689a3134206b45048857107645bc9ff86b921da139478a9416a90f4e1c17b81ad134245b47b4948729194f9e9c382f7035a26848b687e727ce268c0d689a11412214c42b883b135245bc3ec93ff0d720f9c86a90ed09ca3ea495485cd0ea208e4a4753e78d6a1adc863885509f6140c7d487d91f06266c7c8831113524f9c21883e7205a08cc9544f95a51642741888307061e0abc156938513364aac28191230d6a1ae4429883b1f5226a487e92a91d460f9c1eb87d9095a3e5478a813d27da26d420b8419134e268ca2a875d29263dfa7cac9ab035a26848b686b5107625244a392ab22461fa43f587e72922268ca43879f147a45c493f8f9509da26d47c18417289d4236846885529163da43f0508d935606b44d089a5211a26840d682f7270e268ca4a9496a11b4a2c15782ad211a26ac0d689a1128e214c4a4883b135243f43f183e712524aa47d490b10d721afc35d8f83293645c44d192d5134e1d64a4c549b93565254a1892d5134d423635a86af0d7e1af47d49471211a4aa2a4cc8db2521525e35a86bf0d7a3e0c81c876310b152564d189a11412214c42b883b22de26a43f193ff21da43541f384e50ea242c42e68f7f1f523e149548239234d524e272927ea923268489189ab25aa10644d389b512323e549f68907136e04947b3915f1339523e7bf8f85234d523635a948ba18e140c4cd8311291307e490e5487934606b44d0916d1412215c41d916f27fe1ae487690d509ca173478e8f1b0ea21e6c3ce8f7f245e12b4a2c899aa90b1b044db54839a3e34d2840ced9210152060369266a8ff34d46a34edf9d8a3b0476f9142a8fb36246a38ff11af551ee0fc813b039d51e602893a2a8ef3b8476c920ea8eb269417d909d04aa093c8d354739d3626d2a38d0491f061d8c3f1546f85ee4272a36c7590f6951ae4d086bd21623c6c8b05469a4523b8c91552afa3622412902d205145e449a840c99f1dc6120484092ae9dd707940ef899d0916247ca1d94071dd61d448d89126a8cf4cd46bd945f28cb3624a31cd9b1b5546868d08f80a8c337241f38dcaa8bf4bfc8c7908f2602402485c9000a8bb481c7c0501797d62ffc80b545b870626d2a2cc1df2205515e0d6941314524fa2a2ac7670ea6228c94b54538d7e3e0aa28c6bf2505513e4d390b10b7e513aa15d42b1351513e7909220a89b07ec4da544ba70e4272a24d077288f097c12d91a6a88b26949458a012139510e5f58bfea88350dc520943ca877122ca1d543f923e1ecaa1ec4a9125e1f7aa1dc91f28731ecc51e87b4a86f12a449787dca86b139490b54338d7e1ad2a18d0491f061d647fc542f8b7a488aa16c99d1c963ee448f91a7245e3e2c2438f7ea8570e0c1eb924ca84b06b44d194252826435481c8a2525021d5c7c194298d7e13ec35a54239336225ca11542782723dfc7c591a6a84b252c514916f27d24352a11c99b0a0612c49095421933212243d993e51dd2507e511911aa83b269417b928aa83744347939226a833073c4f481d4a82f)))) (q (q (ReplayFast.packedGroup 6 0x4f9c875817303a607940ef940e9e2b2694171830f1b660bf417889ab25563c547c2948d234d3c568248f91134a0c4458e82e3061e4e1c6a882fd05e226ac8b792ab1bde268c3f487e71a2626846ee8d731a7a33b44d48d9321fe4f9ca3090951eea43f411f82a304721f648d3892f125a04e45d2948b1b024ffc78a90ed1eba21ec4a6936312ad4d7e83b82b51d06469c724948909ee13f482490f51d1241dc4d582b51d06469c7248f91292e2c749ff8e4b27da391c7c292ab05763a948b789a31a2626846ee8d731a7a26a4a3090951ece4f4c4da87d9285624bc4968ba526be523ca458d80a6bf26a4a308d931f224ffc6a88def13461fbc68989ab1342377469e8ced163a3c54876910f1eba0b6c277894d1f02255c0cb935f247e14aca4a54a1a5164274188899b09ee13f482494a121e93c6e35b89a908624aaca4d94a3224613dc4d1904925aa0bdc7c88f211e36451ca4e89a722c2416448c85472442498c94690ad1ca2413c93554a3a18e26ac4d0916d0fde26949559123293613dc27e94a3134a0bf417889a122463ea486384f709fa412487a89a927ce50ac2098f6720ee0ad44da8e83235d528e824928b213a528487a549b934a266c1889077056a5224741804d234d4b4e21889a8a93f26d41de81912471526682c84ef24c55286a4e8413082e0c444cd830f060e26844d490ff294226a4a4e8413082e26847b484b1095a52649f68ea103a6527c4da54a1a942049409c813d293226748d385bd25a63a0ca4d92a4a94326a4a4e89a127da074c4da942b293f27940ae8383248e43f41de8e83133a503c8d385bd20f6391c952905924c552764d081e503be45842de899ca93326a420984171342049409c81c7133a469c2de94991d064a9438c949aa9333e2c4d0869d0d3616e48b58f7ea93743f482c9174a92f07e481680d6a92b03cc906548d93523dd47b54f15934245b43ce8ff328f94ffe5998b3101de03cc7c0548b8eba44a42df9297246e3dfa7bac413069a0e0c9d089b5235f469c09c93eca1eb26844d3948712321d742df89a91f0a48848d388dd1ed708e487e5491a70e269417e82f1135645bc95590c71a2606d40d98ddd1a7a1f0c3e38f691b9652447b49387134a0bf417889ab22de4aac4d189a106220c3c171899b09ee13f42b184ad20922ccca4384131e2e3dac09e93ed21d626d27b5c9ab25561f1c4d28311133612b48cc89a7082636046d984b1174a2c74171830f270e354417e82f122de37bc4d189a122da1fbc6898ddd19da26a46c9909527ce27947b587c71b963da467e89a3035a26848b691db17ee2f848e58cad19822bd46b98bd11a7a30843a8875f0f3a3dfc63893a11fe616d48d38b5722c24a949d19011261207942778821171e3edc982900f25ee30d45848d291ff64c3c5e48bc525de4c4c5ed8bd921e93dae876910f1eba13bc7b5891f124226740ef812503a64fb40ae91af1369524683b8e89056a0aec9c28e831d4a36cc8d38f851c96391c7de94890ade13dc27e856309622c748248b33291e1f1c4d094911346479c2729198a923269c6c090c71ed252244d48f671ed21f1c2b784f709fa158c2588b1d20922ccca274f659e4e4582a47c9a11346521c7c88ba51f7a4fb46a88def22da1fbc6b98ced1352364c84a8f67136a3a841eb8383291e24643ae91291ec9523e6c0947d21da0b6c7c0819721ce491c0e18921077a4f3c3d88615281d5226a44899a9ecf07ec9d8c3e32415513e7c88ba5135242546c989ab134a4fb46d98dcb270e354417e82f11bde268c4d0916d0fde344c6ee8d731a7a33b44da8ea107ae0e0ca3e90ed221e3d7416d84ef1ed63e044908f9b832e491aa3eccfd134626840d691db17ee2f848e58cad19822bd45e88c210ea21d7c7bf8c710b6a2d5c8b092a520224c240f284ef10423edc9828c3503a62c24694930f175a057480a931317922ee45e290e91fa22f6c5ec92ef28f93d9609e87b1252e3ed48d8899d03be06449e750eb827a26ac4d4838321fa08e48d393a324ba26747da891f21d646c278bc13b27da4d364da83d3075e0eb2a43c9a712321d7489485bf221946be1c192469ed726844838f6b0f623ed44a6894f26a646bc4b78fe512d616f438d9160a1eb3f44a3ecbef17d64c646018bff2642306460b90c5185a30a49939019239e4cbc8029189266232e465a933522fa3324a2f8cf719be36ac6858cf51b36347c9bf947ca33344a48a85493935606b44d0916d0fd21fac3f3908d036a06cc4d286b90d6a3ea44d48431255645bca4989ab035a26848b686b50d7226a4218916f25563ea484681b50366269417b82f105fa4e1c7ca9095082650ac9f39077270a46644d581ad134245b435c89a928c23ea47b48641174a43d409e93ed136a07ec1f18fc8a33351343ec9199047e04f495493ed290d524e945909d06220c1c18793852926106420a934d135606b44d0916d0d721ad44d4843125aa269c48c92ab082a10644d2928b0622266c0da81b3213a4e14187830722de3ea43e38f690c8212b4750813d120e3c5c7b287990f423e6a78bc9a7123226949458311133626ac0da81b3213a4e140d689a122da1ae435a890712123dac78b9129289e268414b875d09ca1ec495390a31f6a0794931544fa89e268485688b922c24a940f29059236e138426f928d24d6) (q (ReplayFast.packedGroup 6 0x3c6a7bacf7505c652344d18e51134e2684863949b1d1213dc97089a8a91b1ad435f8f831f264b844d44f75a70e269417b89a31ca2269c20982fd05e206b44d091c706220c3c4cd93e71eea52347d484f70d6e4d7c7c15491a51642741888307061e266ca4892d5082e104c4d1946b09ee451c7c189a921fe1d5c7868fa9021e45d435b5491836a26940d993851b660c4458e899b061e0c1c4d091231a7a33b44d389192922269c188899b1342448c78a946b1e2e13dc27e90f51f0552464d18cff21d6106420a9490a28f06b44d08f910d7a527435b914721fe50fa728c75d1ff148bea4989ab134206d40d98ddd134a34f467692d31bde4aac8b7922f25aa507417b8419082a269c1888307061e427448c899b163a4e146d98f1519fe43aca48522f93564b4c8b792ab292642344d089a5134648bc4d189ab25a645bca49908d13424e1c7289387134626ac969916f2556524c84689a11bba2694676947d218e1a9c27b84fd289a4e1c4d282fd05e2268c969916f1a2606d40d98d3d1f2243d4a4e8413284e0b8c9c28e89056a36cc9ff8e83234e3e147258e471c924fb40e9949703f62c748ae89b4a84f4b4c8b7949d134a52348e3544d9f0650c48dd89a91f26269c48f92e1133a0b8c0ef948ca8fb4e1c4d282fd05e2268c4d581ad25a645bc9559493211a26847ca841328fa104c4d282fd05e2268485885cd228e3ea44d493e72856139483b8f67289a26d43ee93ed095a509aa3ec9a921fe3dd41718f6725c21afc27686b924f63ea443c94171e360afa728c99b29365164863899d123e1ee43d987570ea2121c72889a121621734a3e4e519f0646f435f91e5145e4a92917d28b213a0c44183830f133651ac86386a709ee13f491789a325a645bc4d08f91293a43d420b8413293e4584952854720b252649468e471ca2469c74192c321fe3e02917cf8313521d5c78b8f0d082e104c087922f09ee3e0c3ab8f9313521a9ca1f81e503be07748b0899d136a247c7cc838323761ed487e881f0c321d943f187e1252224b42b18f5b254245c2917d2a7254a49fc0f28a2f10e6267415c81251d06074c8d3815d245d52464d494910d7e1b04a188f830eb21ed47da854b26c24164347869124c645dc7a581df038e070c0ee87e321261f8447589b507ce3da4915819b20994d869b089a712321d643da854b1f6a3e4c6a790d9134230d4931926100e652844d389190eb21ed42a58b091f6a3ef46398f93135251846c98d7f134206b48ed8bf717c2472c6568cc115ea35cc5e88c2116ae488c8bb8f4b244246043f1909311d23d5446d9305125a505c5d28f531b464c1c5d6810f16663edc5e48f81202a4c3c5ed8e55178a2fbc5dc8bd9202d52460d689a1134e24648af9491134e24644d08fa9282e1f743f18f690c8212b47508125027a26748cc85c3254a45dc26f8f82a9231ae427b94311f063e4c3ac87b51f6a152c931905900e6524280bd0e9202d43ae4d08f910d7a16fc8af9161254a151c82c928d24c63944723904f234e3a049354f159232268414b875d1ff21ed441188871f6a498c9b0c1e503be488c9f7c5c3133948be72393cea87f50fc4d0549f8b8216f44ce812527da527aa35c311061e0c1c4d181ad134251ac917841708264fbc0d689a10622268ca35922f21fe104c20b89a9061e0c1c3ab8f0d1f52043c8ba86b8a7df3e0c35f84ed23ca1ae49528fa9145e50ac9f7899ca2eb1aec360935f22ea50fe82c84ef29324a347238e51287d45d64d187571e9249fc44288811e861f8c494892d136d4d7e4d481df03ba26744da891f07064d7c87e87650fc53c3687f8413082e26a4187830713462684a159417136a1f8c0ee93ed047e3d0c09c8f0d24fe469c82c84ef22e93c364d4837b02da0e02917c9a11336268c4d389190eba1ee43da88871f6a3c5c7c186bf09da48bc35c92a50c8212b42e18f0d1fd63f949b085d89e2f269c48c89a30eba1ed47da87b9110e26847c98f1726be1f8c8bb8f430d2249fa9afc929125a45ca78bc9a122be498ca4c92611cbe524695294a18b864b8c4ce9393824a4e4a8afc1df133a07948af89a0a8d726847c8946b0d7a42c48a3949d0a8e41642729499251a43d47238e5121fe50fe8d38f811d064b0aa3ed14709ca3dfa8aed15d1f7a52740e98d51134637bc6b989a91b2650aca30817502ba2e949e7891f0f721d746c0947ca91b0c3c9c382fd05e24f9ca4691a70272074c0b993a324ba26747da943e9e3708fc3f152e193463e0c8dd8f490eae247c82c84ef0f6e43b44ce8fb510e6077c09293cf24ca4b1c72d93909eeb26948e3830f05fa0bc40d689a113524f9ca468f751f52469c87e86b9027208fc35f87e11f063da43ab92e0a92742344d581ad134226948b69493218e3c6ca4990c7135626848b6908d134a4b4c8b794a125aa507417b89a7062242744cd84f720924eac7c8949d0b7e41648b0854724c64a347238e51234e413c74182b8a943268ca4989ab134245b43f789a5255645bca5089ab22de4aac4d19493036a06cc4d282f105fa52449c291c706220c3c4cd84f709fa412487a84131e2d5246846949329224e1c4d282fd05e226ac8b789a30d56431c6d9935f292226944d5916f13461aac188899b09ee13f482490f51e2a0c3c17e82f113564aac209813d27da26d417193871342) (ReplayFast.packedGroup 6 0x4b4c21889a8a5a74b4c9178ec3135651d47609049035a3e3479a89ab13424aac89192d3245e3b0ca3a8ec1209206b47c689a51dd63b0ca3a8ec12092269417b82f105fa4e1c4d1940b2876269c4ce841303be04949f681d303f626d40c883bd279e48e401c834f1ed6469a775d28b213a4b7c188899b094e1f743f08929125a26a411f83e721fa4aa47d4810f0d6e1abc35d86c1218e140c27e82b9209e3a444d18f8122e20b6c775943f24f53cd64cf9437288250f496f941d2516268c9c3940b1e6a269a7bad2ad086226a2a33d32d26fe4cbc6a393311fe2519a79ac9a9047e0ad415f90c71cba1abc7978fa92339521635d9484a5a748bc76189ab28ea3b0482481ad13423e3476289a525a64aac8b78f35135606b47618ec12092268417b82f105fa4e1c4d1940b2876269c7ba899f095250dca20943d125e4b7c7b689ab25a63e3476289a9047e4f4c15f90c71cba3cbc8ce8fa923c61ae477186c10f6e25343a894869e6b4a2c96f8311060e0c3ca1b899b133e129c3ee87e1125a26a4429823f07ce4aa47d4810f1e6a3b0c7609049286e267c4cd84a725a61f844d4823f21fa3a8c3ee83e7255250ec4ce81df024a4fb40e9815d284a28f4a49943b134224643da8fb528ee526492186a725c64a92a49c9a7082e516aa12cec31d824124a1d940b134e105c7ba4f3593464b5482789a70572246486386b928ee1b0479a894d290f255c8ab8fec9eeb26740ef841325a604949f681d303f626d40c883bd279e48e401c834f234e3dae7b589a8a45f26ac4d2922f061a41dca2392ad086226a2917c9ab245e51d49568431135148be4d5922f255a10c44d44e9b9f0646ec3ab9341943a1eda917c9ab245e10c44d4522fa45e267c49789ab134206b44d293411d36507494589a3268226ac4d092ab224648bc4cf892f1eea06b44d282f7270e521ca1290772926434c35a86af0d7e1b04a4885d11f0646ec3ab90eb1e92247c87687b70fc61f7c82c84e509de26744398fb51d9a22647bf81df057649944cd8f8b0166469c72581d29d370c44a51899b1fc345b49ec5493a2da4124a4986b4a68326849559123245e267c4978f75134a4d048b694a3283a4a2c7f089a2a68326ac4d092ab224648bc4cf892f1eea06b40da81b3134a4d044d589a12556448c917899f125e3dd40d681b50366269474d89ab13424aac891922f133e24bc7ba81ad036a06cc4d282f7270e5094a439077270a43d44d289a12556448ca439049211a13b4887927b13523bb49aa88791eda18e415f823f0fb143d687a87e30fbe3db42578e51134248247c191bb0eae3d2448f87b721da13bc7da8f5d1fca25349ab849a9d374a2c84e92df06220c3c9c2899b09621f743ec89a9209208fc7c784ed23ca13dc0f286b9241e421c7d48591233a4aa49468e9b07d20a5c9a18fdea683268c96a941d05ee269c96f8311061e42748af899b270a12c43ee87d913524124429823f1f1e13dc35c920f210e3ea42c8919d25524a3474d83e9051a0fc49a082b8a9474b7c18887dd0962266a7f0c6bf1f061b048b682f7270e52448758f6d0fc54d069a08fe0a6874d0c1f950d3a18e524c15d8f8310e6434a87ad0eb1f0613b493d8879057e08fc4d450eb8eae3d0c8765487a5be0c444cd84b10fba4124276914124f53dd64cf89ab13423e4435e945727d24b4c8b790c7293a3dd4a4389ab134a268c96a82f7134e43ac84e4f75934a266c18890771d120ad48168e8321ba39248d35487933e24bc2e793e9134213f4258910723c6182c7e086090be6198c7c59487133a4f3c01c91a6a45f26ac9178431135148be91792df1eea26ac4d092ab224648bc96f941d13464a2c0d68ddd19da1af487a8413294626ac955922f25be507494589a1224643d42098ddd19da213c8ae922f0f7e1f1442789ab25564b7ca0e89a5251606d40d99077270a268489190f508261af4a4e8f9105fa0bc44d189a921fe3d9ca4f92a509ca50b485890c7056a0aec74191a71f0a392c7238e492856525c58e542b9356268435e949d134a074c17e82f113523d9c9f689b5285605d47de89a3293e4a942728f9121fe4ffc6e58d131b664e1c6ee8d3d291e522c6c0944ea9471ad435b8851294645727bacf7525be4a2ca0e89a12556448c7b689ab270e3e544d090d5134606b44d490ff1dda394497086bf24113dd64d5941d25164e1c4d092ab22463e5486a89a3035a26a487f8f750d6a1adc86394a3293613dc9705493a926268a7bad0d50d7e45b4970549193461afc35d8f8323761d5c48e891321da21b44db508d934645b482486b9292713b477f927aa41313b490491e49ddb268c4d0916d209213b48f291e724134a9493d8a2f1eba3bfc4a686b9129e4d1c9044f959342269c7ca91e71df250c28aecd1313421af4a4e8f91036a26940d992df20ee4e146d9928b270e0bf4178941d134634f44d490ff1ece4ffca4f92a509ca50b485890c729360ad42b98e83163a469c7c28e4b1c8e4fb48ae89b4a85b3ea42e68f1d285650b44da50f5934626844d38f9521ea3bb48f3522f935648bc21889a8a45f48bc6f89493211a26ac0d689a11bba26949559123292226ac4d092ab224648bca49908d035a269417b9387134639444d38f750826269417e82f1035a268435e86b50d6e431c7d489a927ce3d9c83b82b5282e))) (q (ReplayFast.packedGroup 6 0x48bca6392f8a5e73fcca63922f25e633c2ac4cff3298e4052976d4c71fe64bb2ac3d4c71fe63fea801d4c71fe6400aac2d4c71fe6402a984d4c71fe64c22972d4c71fe64b94600530fa6164c3a986d30b26194dc6a63922f1fe64dc297fd46125fd438ea3090e2a60751849815197a8c2465a8c7d461231d4cce7de9332ab073ef499855819e6a3fc27d5cf351a9a3eaaabfcfbd1af155f67de8d7aaaf7148c2928f7eaaf3222c91250ad8ebe42b44d155779efa55d611c82b4aae71c2caae5571a402394c91c556f826a04e47be556d934608b41799298aad7147c3048fa6aad3147c30493c2aacf04fc0a08f7caacb244448b89b6a243266c76284a52241558e36d86d71f0555864d0867b2abf1afc7fb555d8e62181c381555b847e26a293dd25f13924a3293fd27f147a49eaaacc3dd02223f228bcccd522f2335aaabc2cf05ae26d282cd0591341555612782551ef950f64cf892f1dbe50f2aa9c9a505ee0ba2aa8c12d235542664d182f7213146d68da89a4aa9f2ccc2c58b30a8fb268c67f90d928f955360f981d6aa9736b46c98d96aa93267424195478e3248a2aa2cda32a1e3692aa1cff3298e400c8748ffb23f22e92aa0c99f03e6044c8dc553f999232b465a553da11e4c0485c9528aa771ac451d86ae9f871cb43458fc2aa731e1c3c58f7eaa6f1a044d055358d7e13dc35955338f122422a98c39b135154be4d2825305f60b9aa96c91912193ede38489a0aa4f1d548864eeba5be432a985d4c726163bac5d18fcf2a4e3eda775d0111f6d3f3e9f38b8e9f7b35cc9da8d74a98f2d54a638b5516ae3ef47e789a09f7b04244ce54c7934e4b8c5ab54619352372ca3094c69fe73fcc8a3899909223ef2917d22f1dd6268a79acd511a9e3cd4a95c88d133154a6703901aaa4f40349835403a806268aa92c1f91dc5548e4d492a9233a3ac4a2d54f5825e53d2a90c99903be00e4931551fa3f22e42a8ec9a9047a0f6c954551b933e173c331929caa3307949f79222aa2f04bca775515934613b443c913caa273bd47799212aa2326ac21890b6aa1f237446d8f82aa1b0f9c1ee8906aa1718d40cc804b21cd542609d813d1209541e18382eaa79b08fc11e87ed2879505ea0b93cd1f0154163ef91392091540e863850305714f5e9eb89a6aa030f9c1ee890ca9ff08cc16292c0a9fb2ccc0708b30a9f7268426f91e0a3373dfc2dd8fc113423dfc894919aa9f30bdc17554f7847a0c3415f52058be64812a78c4af29e153d602794eea9e7252c95554f1a4fa52e411d892f0fb153be01c925ca9db3b74773920ea8df51bc4d24ecf9d9e3b3490954eba4323b6c90954e9934e3e0c9d687591e9e1ee2a73c9990b0a1224a0294e594464a12a19c4f72865538e2c38589136d53863fd89130f715016a028998a9bf266c2c184f724295376a628a232751536e4cd8f83094e4482a6cc99f125e12c47e093baa9af266c2c184f724313916722804724b953564d389a11d863b1c2df93ad1e5a4582a69c3dd075953460bb81732499533e3db87b90922248490054cd89fa428aa65c9990e32123483954c9861a24bca5154c7925e267a9d4c9a10d7a4ea2a62c9a10d7a16fc8b05071933a24942e19070a98724843d954c18e2e1c7c83a54bf925e12c43ec50e58f663d1c3d8541f9332158c2b4941f21c952f64ce85f3235d52ee390871903a604944ce4f25a4463c94953542f93421c64a1754b9846e49f2a5bc99b094e52caa5ac03d24b93b967748ee5250d52ce4cd8503210d520603d9480a963163c2c689b6a95f077c09881d2a95b269412e94ab861a471aa36d04928da3e0a7ecc99f0cb2173c7ec4e9ba0923a6aa33ccf51a1a347ca3354a9a0923e0c3ac87b8a6834d043dc54a7a38a1f72a52c27f1f0146be4ce86590b7a3f5c50e929aa92b3be477e9180a6c70ebc4da4efd9dfa3c1c907540f8cb23e0a750c2a5054643f277ccf011df2483a80bc4f7210d3d4e6cb8da6a9432ee40cc8bbaa6c326a4087838920cd4a8660586cb18193e668fc8ba525ed4b0e0b193cea84f268435f84ed230151364d087150d764af2a3ecd071e2f346c698518193424a9451792a6a13741248b6909a9f8713f43575309a6123f0c8c04f159ed6469a8bac07327213c367da848d24c54fbe0ef93ef1341451e7de8fb51fe551ae65a8cc8a6bf2ee43398bbaa91b267409292e09e37368c46e8da4a82f268c03982c921314f9e5dc81931775526e69382db1a514b864ce8f81272200fc9e74f95a8e2513e3f69440a91710ec11e82b5140e0b02a47c9a9233a27ec9265497933a16f4339922aa85736146cb50b1a0124002a16cbb90cd62eeaa4fcbe317d545764cf85cf253a3ca435c4fdf933e173c35b8f2925394d0e3f6943aa6af0c4486e8e8920593d760fc81d2a413302c3678c0ca217349c8858d289e3f1ad478f86aea6ab267c2e786b91e52478a776d0ed1e0a443a846c239255143d61f3899ea1d726a42158385233952460f281df133a247c7eb50d384be096c7be549383de074aa12c7dd14821f7aa43c4a70fb93b8e0ef812503a552764d086bd29393db65dc8663177550fe4d48d93212a4cd46cd8dab28bd3bae63890ad18e53cd66a793871aa148be638875f18e5516e1c2945aa8931d7446652d383c607744da4f7593563dd44d589a525a60c34a2452d39356) (q (ReplayFast.packedGroup 6 0x59f64cc8521133553ae28194eaa04726648118f7cacf708c493e5679933a1c247f85677aab608dc3ec5295934e4a5451f9230aceb149c2948f7eace706440c689b4ace3138c90b566f936e1b0449d92a6acdb1e3484e566ba5be41dab34cd352c5e572ab33cb91201e26745e18bc527ce2e8c97b566583be437e86f81d2acc7269418a90d3219559867928f82acbf267c7e09106acbb1cb42909218acb746b40f986b4acb334c469991d51a264db28c4c2f913694c463a993faa967266c44b94b2a55f246c957529392724a4a98ad3152622302c6068c0313ea2fda780d2851e024a22abecb1d15ea4c22729c9a724ae48e49008e531e5d4eae9d589a0ab1b5634abe4fab9f5655f2ac1cfab2b05473e8e79188a02340445e35333a60e2f22abed57d2665595eabe8d8a9ffb430c6968d44a5fb3e849178ff3298e4bf2802d005245e3ff465f5655a00a32eaabfd0051971430e861957eab033524ac05653a1b2268c88586690cca44c287ac93121e95946b2889a10e4207ac4cc5651933a1c744d0562ba25258aa94bcebd252d55ce2909572a8af54dca2b4f0b9e162682b1cc8872c7144867619120aab304dcaac564f83be07949f79228a9bb53744d054bb8e1652eaa51c30d294551563c79454a7e7181c9f9564d8a421c942c3920ca7a710f49e953898d0a13949c451c1935210cc8e0564ba246108aab4c7912ad153be02694eeabaf368c6d291492bad49fe93f89a2a2cb0cbc11c9164ac931a1427a84df271144b6896912aac8f54dc7dc86f3039d403e982900eac8b46b439681d2a6f34de44cc5643a35a07d4a9d5641923e4392b1fc75d12321ec28cdd19b134158f60da89aaac7749f47be563989de58d2b1bc4890f6d58d63ae8941106158ce2dc9222ac630ce44d4562f9a8e5602b16c4b1220d58ae7bf8fc10ba219f4b105629934239444a093aaac4f247c24687b0ac4b267c39593baac4746b40fc899f125e3f0425793baac4316ec91b5569895655a2ab5c4ab2ad5428e27190a2ac3f197494f5225927e4892b0cd6191351587619a83371ef957a64d095e9244554664d0871d0b8657a4a8c55eb933a269caf58ff10bfe44a2b0dd5eb134d58664a592b5065a26aab0bc47f1f4d58563ae93faa1bb266c8fb89cf21b9584e894912eac235634ac154ef824e53bab07d0032b0e43a49f38ba2ac1b36a46c99374ac1734c4b04d57f1a86430ab03d50f21f958164698da4ac072ee40cd8bbaac0303942c5899aa183266c02990c0a81f1974a0751fd97722eec9af91fcabff1a2c3448f7eabfb3cac7c14e3f9c7e38f45998b3127fe03944cc954f1335552e6bf8d851b3a4cec97f908f2a5242e4980954b231d57ee68f947fa8fe5602afcd09513514a5e8948755252d57de66a8a0319ad4dce9b98fa0abeb12c43ee55f3933a490c4e69238abe31ad4af7ca330d65448e89189a0abdb04b40978f7ca4f749ec4cc55eb8b86246c88655e9947644eaaf3cbf723b62ffc60a5547933a1234aa3532f93322c2499755e5a31e5196abe9464a30b46144cf4e8ba5523a2c92655e393421c648ec55e1933e19642e7929cabbf268435e9180a40f037406f920720594d8e1d99362a39b306c8e68bf717fd57761b383690569576e19d93a0abb349747be5209a54248247c155d7872e26d2aeacc0b2ac63032ae9c99d03be4902ae8c1a3034e26d2971d2e30b8a2672ae7c08124cd573669a8dab1a8e366cac095cbaafa3622ae4c9a907ba4aa2ae3c9a907ba4932ae2c3991351570e3849222ab83431c90b55bfaab64b02938c9a324da27449384fa38e1613bc9445059a0b23e8aaded50f1f1a3e02addcf8d05aa3e02adcd40729d156de08892a8ab6b267c92d89cf237156ce781950eab632464a7455af84023f22ad6c5f1245556ae4ce92e32475420e7e98e5b24394b8e08492e3134d3cee40e905924dd3f1ead18fc71d123e0276bced71e76420aad4d1cb19bd56963dc94072b49569e3ae89190f72502cad2cf4d1f05568e4cd80d900fa47da72fd2631cbe4982ad0c9ab035a40a2acfcbb9177606840d48f80a23f160c88f4e71a40239c4920559d933648345139210ab373ea48ce559989624832acbc0dd01be26d2acace911f013fc64ce85c3123648a2967c083259d42ee4d5841b217550fe01e9331825e4802997d3092b0a53f458e4fbd8a5217ec25693b6a407269c3a992029ff7267c087818b24b551767c88f829cdb26a4954924f1cda5172805d4511f05451e441888b136d517e49587eb28495186a308d9d2676552ca2f500da98e266457a8ba3201a2eb44cf914716122f0c5e28bb917764bdc964900aa02b531c5d18999228e2c2480a899f21d2547c7fd4f35a8c23cd47de8ccf26364314993932f266250fc6c48d7b1fe2351c69a8d1f1a1645f467b5467a8c23cd47de8ce519ee337ca335593a98e2e944cf899d17224f9c8068bad17855646a30943eab1f5184a2f558d9e6a4cba7d0cfbd1e6a3e827f7d4611fdd430e79a90c2a60b531c9825193a45e464a8c8d4c7245e3fcc8c88ccaa31348bc8c452eba98e3fcc9758c2aa00b48bc8025319a45e4c62808d4c72021562ea63900c9f673fcca638fb2a60f531c98352f59fe648bca6392f51a2d4bc6a63922f1fe64bc29b4cff3298e48bc9b452e7a98e3fcc97352e9a98e3fcc97452f99fe6) (ReplayFast.packedGroup 6 0x292489e4ff38fea3e0a917c1db03da074aa49c1db29253e864d58413084e4aaa983d373260e529686c8cfcab231afc35e94850fe63e0a980d30121714c8e209841713694bce97989a4a6d313bc9fa976d24015c8eb918af5160e26644cd8b1d2a9e4da2b87d7232e1d4cbe57a932eae6f33acb9b9322aa535cdca945461ae6e595ca3095912949583eb918af52c1d430e675972315ea430a97ecceb15ea5c8c97e530799d62bd4b9193071f4248bc7f994c725f634faaa5d7372a955deeb9b9460a8cf33acb9b94669e6b33acb9b8f34a02b2bd4b919014aa875c8c57a9542aef35cdcac8558fae6e563a9b5cceb26d54646b918af5260e4642975caf52e464baa992cceb2649431667590c49f672bd47d952f599d62bd4b91930725e95dde57a972326d14b9e57a972325cd4ba657a972325d14be6675972315ea4c1c97c558995ea5622976caf52e464bb2ac3caf52e46561a801caf520054c2657a9308a1d35c8c87452e5ae462bd4972530fae464c3a985d72326162f745fa537199d65c8c57a930726e1423eb9b908ea1735cdc85c577599d633d2bb9d72317b55dc6b918bd8aedf33ac67b51f5890a47d2bb6c88709224a22bb5c88727f95da64cd872d223e5d9e8599218aecb26941889076aec7225c2539470aec34124a12575f912e12b43ec575d9fee5a7abadc9ab082610a495557598836412a7a3cee520723e0c7a39280a09749641b692aaa27f44fc8259074adb31224b6c9424aeaf26ac95589f324355d56290911f0ab540ee792903aaea73d24b935751933e1cc4255965eae9f0c5483b54538d7a514ab4fd2a7257a448cb4f574d807a5b42ba5d6e7220d5d269719222ae8f225ca5f52f3862242fa93ac99b0a42225ca0094daa8e7495ca3992751d46495a978d72319d62bd4978936b2bee4bcaa9ed737260654f278cd6af1f1e543a788cf111e324432ba2cc1717c64bbaba1c5490f615d0648d85fd12095cfe4909240ad2310ecb48573d89623bec9dd573b933e12c449792b0a82b1284a0a5739a5de39ce8a691ce9cab248448253a58e5a19ec9d24e4d9c9a39548734e759cea39cc92155f7abee3302b9bc9a91bde10f46f8530dae462f6c98651cd980a4732b9ac99b1e5e420c184831728b55cce4d087e70fda41242749731ae4e40dab97cfa9087a523a81bd043143640da7b2cf2d1ec95cb6863807d2429468e8d18ee9148a1edab95c431135141e634891ff25123b8483c57298c1604ac4cf5727a44641e4953572593461d5cb7f5723979e54dc5e857219356106c90d571f934a0bec84e571d935610dcb7b4eb79d6e12bcb8356f793565bdc956571b9caa3e02b8ccda71a36365c69896e4ae2f0c444cd5715ab96366a864c91f21915c4e9b29192ae234db49b9570f95ea47e44ce959f1c7e583ab86c1f528315c2e4ce8e3f27fe4e44083923aae132bd44cd8b1f29fa400ab83d1192849561657a9585265d5a965f68bff2d495c1625888970fc95c0e6178ce320325c06abf8cccadff268c44384ef22795bf64d282f725155bee3c787911efd5be64d38919244d5bde506912aadeb0a1c15f56f38d061a147bf5585ab0a4c24aa78b1eab6f26a49cb823d2b6d43c69cb90f0a46f183491b56f1aca248028c4c2ef23115ba603e96e8a663267401c9330a8bb0b54439945caddf4b8caf456ed99c645f466a8cd72d4e32d43fa95d52dd7473c60a8c28add30b6c96356e79cba5b8a93cd2791f055b96b048d84adc73cbcacd56e1a8fa5822b6fd04f29fe0aec03e8f80adbb4a949719200acc34784b3050c3a60e430ca63922f1fe64bec6a251cfa60e473a97ed30725f9464e9839192a0334c1c80c5317a60e4c5a7e8d3071fa14bc698392f0a6d34c1c9b452f3a60e4bcaa2ed45d1f015b6e30387312561529e1ed94a6adb34a9c91192871db641e2b6bc2bb05724b7caad87e2adab1aa43559218ada707cc0e756d1809a4972791cf230cad45d6936926f045245d2b67c415083259cab66c03f0352574ab65c419251d5b264cc803f2329397615f8e5d05695b1e17982eaad8b2664443848d25114c8e65a8ccf22fa4c6c67b93231a164c9c68f96111a6a4cd4b1794652b1d5b0e4cd805329115b06290870b0e055afe75f8ebb133e12c4b2f5621914a5882a94cd071a424cb4b08933525fe423ca9490b92602463c6d58d9b2b9658bcb5ecd3526fe5aee8ea8d12a93f30648e691db293d5ae645291bead6f26848b692bcad6b266c0298fb0ad67526c8858f8d1e5d5ac682491bb091650e2782cf051042207cad256afab8a54c47c0561f933e12a4b0f5563aac626827efd15d14523f7ab56c72b2bfe3dfc2e886b8ad572ee433c8bbaad53267c258873122715a9e66a87f719ad5a9660b8be125dd52966bf8d84ab7b54c4ade55fda8d257f49155423a8461ccc4cd4fa599aa335c7d294a4ad474a6cb50ca1d24555a7e93a92e3a5c62682b4ecec51d92500ab4dc7070e2626dab4cc4a90cba4ac2b4bcf931f0556f6ae295bcad2b13fc9095693aca2488ab48c9a902265722b47c13d20fd444666a911119ad5a362de86bd0cb249a2b45cedf28815a26042831105695a1e0ef899d12825462b42c6c10d654c1e61b965118694cce99993072d062eb2983d307178d5a0e5dc8bbb174a27bc5d15681a1ea26a29e1c525278559fe2c885971f05))))) (q (q (q (ReplayFast.packedGroup 6 0x59cc1838e5cb07b44a4c0356bf8ba25afac1dcd271a5260e616882d913695fbe66091cb2fdd60de7df82beaa2f55f4ac29309160e2c7c0629516b06b2e940bc8ba29e8b3d3c7a254f584be53d2c19cf911f0160c6874960f25922ee2c17c36f06da0e24aca543f933a0f0ca1f552d865a54b44d3582da18e4292c15c9a505f65f32c14c12d303657b2c13cd351a0e58bc68d8fab2c165182c12cc2d2031608e4d28311236942cea6b911f216555d621895751ef960865e19770b03f241c5258902b03b46d4186976cb03755549d05819960e26645c8899d21d2583c7b6917eb02f35fc6898d1f265a58444d38d0726fe346cb178d7f2a52572c6d18da51e36552c1cd95bb2c1560568e98bbab0270c1c178928ab023337cbba580f8082574ac06cf912cfd602e97b90e8a95752ac4d258099f6a01043d855d19a4e34a4bce82d905a25742bc4c8872f11601e4848a391219601618891b4b00734d4b08962f2fb15fb668991792b76338c993976f2c22342c99a8d1f2fd960068748beca1731cc4b1651eda1d24bbaa2ecd271a52526ca2e4fef862246d290ac4f7242942c68588fef23da42e2bffccb71991517643c945caffb221c8248f830eae533abfdd2ef2e255fe666f97751a0d5fde74c8e9d24715fd63ae96f8afe72ee45dd959f1f1e5e3abf8cd131806527c61690192afe2ffc60a931f199a30a467191cf2ede32d499297ef9992519aba2cbed2e895fb6ae6958eafd73e4c8bf57e3ab963774bf1543fa87e2672ba2cbf72bce2ffcba257e99b0a346cb0557e79852473aacac2bf1cba5652bf2cb071332266c58e954f25cd5f8e6cd8dab2a7b463ca9e57e1846a49f29b4c9990e164da2befd2ed23255f769739712afb7020490e57d9a66a572ca31d4632b1d5e268249788afaf12243d957d5a76a5f4e8a889a6afa340e4a388f83209229043ab9290af9f267c3958fd8af9b0b9c4d24f199b463c646d257cbade63c0abe4d55b2b355a66b4c899ea94b12a495856599a12346cb2c94a51a615f1e4ce8413264659cc0f39240af8b01f486e4fa7acea3dfc2568fa6af0b4a9c95296512f094cfe3ae8919267d5f0e0f88fd2a26f44dc89f5349a6921262be0c5bd25795efe17d82eaaf77266c86697bb24395ef6042921caf773ac4acb57b9927e24ec4db57b785f624644a091e723ba1394b7d8f04af6b3dfcb6ec4ff2711390e4d395578eba24644a0910c9fbb500c51290d4a67f16fc4664fe3a6ce4daa92ec2fb271d5a7e33e867f1efd414e430927ea30f26844a09186a0f7302c3618c0caf175e2c94352fba5f62684277899d20f60e8c1cf83a513520f744cf85f3286e26ac21883dd133e268427789a5217e414c95695372d3d39de0e78e7703a150be4d08719285e3c2c7c157a39336225c2819218a56701f407182cf25655ece96f94c91e8252faba4c8d5136d4ef617d93bca2b33dfc7c29158a1572674246891f2155414e188899b0e6612c485286a520a5495e92c925722465d22bb2c75d227959c63459670a86f26844a097a6af575c744d357a78b8657a297dd2fb13495e5e5d19797133d5db696f899b133e3f042588733214a44d427b911929b1410e7709042af1b13bc7d7c9411f5d4bee4d492fb134e5e34bb6899f13562684bd8894109de5e9cbd583a3074a10c4bd792b51f0a1e24a1b8ef52eca41dcb15899b25be5ecaa1bd43725e6266abd9cf37297d50dea789153213a1d54149910e9dbf267c76f9436a01740e4805576d87460e7c1d283a729a626a2bd3c3a5061a41dabd5c9a92f56267cbd3976d25f6269c4d589a1128213bcbc683a3073e0e941d383d107b25eccb28907b03a2074c0d997a308625ebc95a878924ba00f4a5a92011ce249047b492e31fc6393c73c810d267e3f74188938f1d56555a92ec8871232394492e916d1c865b72bd9c9a125f6269c277978d12824784bd5899f074a5a043c493ab294641daa78c88d21395e8ebd8966b2f463e143ca94f1234d5ec630185d12c415ebe4d5843127425eb68d392acaf47409cb3891192f455eae1d1839f074a0e9ca6989a8af5300f4a5a816724755db61d2830d217d59c62809670af4f5e3497d89a7073e0e941d397a7134213bc4a0870b24464b8c2e181c9213a4804051976caf4f26ac1d192ad086226a2bd2d2df0622535abcbd5892f2d5e8ebd1962aaf1b26a4a9b83a32f195e8e89493818eaa4e02bd0d1972a795dae277976aa4bb52d492e84912f3f221c3ae87b0a4e73ea49719272af3b526c7c0979b9a4e0b54694579992321e244875797a1d2547cb075795910e5e4e8248e50a9af535ca6d55bb9a4e34a4a4d95bb22155e467d497509e8b3d14a53578f8cc619ac7c152159d923b1c88f9215143e535ab0bc4a3233e585c7bf578d935610c4956578b9db63b9c9585789a87212248dd57879f1e3e0abbbd77726d540ae4a5902aaaaf011472180bf1ce24b1c74495571f015e169719238af07121494452fba5f626a2bc0c6bf0d7a500aa53c7df143e1f8a97dc9ab25f606b4a9b83a5294e4bcc4cd577f92825372a53c3db0f120f744cf89a109de0e8c1cf83a5074e5a0496684b10e6652fca53955b22da5d749ec96510e3210f48b792a525c64494ab890491f1e13dc797959b0d714bee97d89a8aefb076c0f681d6a99b19fca6652fb874626ac21892aca98f) (ReplayFast.packedGroup 6 0x269c196932320ad3abe65a98429ebf3d7c4d54ff5a3b630529b2c2fb04e949e688f9278b0e7556c7f65863933e2e949f392f0a1633d0ca534e63934a267417d80412f9a09b4aaa8e6324015fde4ce81df024a43fc97051df97722eecacf81a5059a0b4c8ef501d934e0f0c17d8041049a441480e8274b05b5554a5a576d89fa5db2abed57d2b0a54945834f5f935226844ce8f5f2b4206b4b8684312d024ed41b9832d134e2464a0c91ad03e6267cc1697f7133161de4cf84b1294e61dca8250e39b0a463c6cb90e31b4e423c85857f78f124fcc484582db11e0afcc1682b8b123431c8524f5f935226844ce87891ebe26640ef9891024a4afc7719537036a46b40b18f75235326749da832d272e269c01c89190eba2504c2f5891933a26a44d2989113423d7c4cc81df0f1210c48d497f704724ab4a9b81b52bda074c8d68f74afef26844d489a531223d7c8d48c2117c24cbcb33977117d6579c61491cf17ee5fdca9b899f13321e242188db330c60c444cd87331ee9618e95a8ddd036a06cc5d1899f19822e44ac59333261a5dcc5f7931518423f448ed8c03183230b480c900523964c84b2a8ccd19c65dbc9928b091332344c4ce8e5d057e0a3c67e8d0b1a3e4cb4c31899b163e53f4c399015195a4bbc65a93651992464c66f93672eea4dac9bf936d2cb256047d594611ffa3fd48615345a3ce4a2a7fad79b2b3d618ea9b87331ee95fde21892aca353267c4ce899903be10c4b4093b506e60cb419e833f134e24643ae894122a24434b9493f325c646a40e981b52fee00e49988eb130c60fa473c83eb07e63fd49a292cb062261cc15a83c701660bf49304f5f933a26a44d298911ebe3abc4cd919b2a6e4d440929103245e594409283e307ae221c4d084ef0f1210c4b4092b522463c9495391e522da621caad836f0fbe3da4bf48e512f12248492b5887b10e43f29a8ceaf163e4c245c88ba325ee267c4ce89a9134a62447af899b0622466ca9b8cc12b164ccc986977317c22fbc98a8c211fa226848ed8bf7180630646169019200a472c99096672ee22facaf38c29239e59546668ce32ede4c9444384ef0f12364c2188db31bba4ad4891935106de08e49e68da3234e4184bb58293251541864d38d81269e1d5ca299661254a5944971943f195a34f4bf8535188624ad48918ddd110e268427791db1b2630845f08d131b664b04c47828f134e360493f8f49212a0b54bf990e925de4d948c98cb7199234f4a33519b88624ab2757c9a9134a62447af89a109de10c4b4094cd1d5e54dc0d981b523364d44aad82391efa3e144d096810f12529c8b687e70fda2674092888709de10c495a91232cc24a94b2894bb25c659140bb81632fd25e149218921007212447239061259a3dfc834941f21094d464ce9681134226a421889a51ebe3abc8cd812507c60f5c87e922f310f13bc95a91231d46621cc47976b057e106492a5887934e4c8c96a8307310e49fa8cdc4ef299a221c3c4899f2d7e12c4ab48f7f0ea2466caad9297269e269a8cdc4ef2336269c9a7d2b525aa448c8874eaf88624ab2b5fc99f0e665afa7afc9a108622674b4093b506e60d94196833d134e24643ae894122a2623cbb596392df24434b9492c1057e0ae47a88f5f0b7616fc4cd90c71d5e54dc8d38f8530e21844309934b269e4d449a98feb11be3dbc7bc894d2a6a21ea757c4310572431c15f83071d5e4b04a0c81d11cee46b40f090a5133e0f5cc4a89b4b0e3266c39990a4b12b1054895519b89de53344a08733233662543aa9871221d625e18880c30569625696082bf2a064b7c843589188625a041f294f71342267cc48843130da4ab2c49d32324b162469da832d134e2464c4789990f122424c3693f2b11f5dac5029638b11b2ccc0758b30b1174b5467e5889a18e5b5ac18d0e930622eeac06cb33166260349ff588785a20afa92ac30713695fa621892ad036606d4aaa94b52f5d496692c89a6a2f3344cadd91791a6a337cb1797752b96341cbf4977aa4b349644ef9254adcb5b94bbd57bd93360214bde8f691f8d6216276887924fd620e891841b221d620686994aab0ff556ca53587da6122e444ce98472c1e05a458480a3279d3f1e15a8fc72ab63e4482487dea51f0f0420b928eab83522437e95c0b0f707e40ec528f85fa07a49475473934e037406f9473205961e606d818f247d4e2627e9388b0ef1e6c3cf8eecb0eb1d5c3f387b6b0e7555492e57e1a88e53d4bf05753a246106cba95871940a20c2c37c9132cdd5306a6092a6b0db0c34a2390beb0d7472cbf8566facde2682961c99d024a070c9615869aca24a9ac33d4530d6d60c65c898311339619650282beb0c74f3cc2f8941134d61867c9967eb0bf4f3c92192e322195ef6bde899ab0bb2c1c4cc8b91133a266c58e954f2c1d616e4d581ad2ded616604282012439396672c9262b0af0c449455855acae366abdfc30d049a5efac29c5212e2e46d27f3cf691fcd61460ed81d89fdf3fbc4d2570f80823b8c0b195d2afc306d48d3961d2fc160665838b91303243a47c9970eb09f36acac74ff399aa335cb538ff2b09b3e2c8d45043a0864a22a39c10728e5612e4cf8ba527ce4ba2c24d57d2b0a5164583584797222674c22c99f174a4f9cc0555a9ab525dd2c21ccc9302154b69da952cb08359cc9e7583fa722)) (q (ReplayFast.packedGroup 6 0x734729834f2b36441c94e84a92d9a47427f6c99d06960d3c91dd239139248ea8c9c9a91ebe2694c44919307c6623c82b89a708624ab4955975b133a4a3c0928fed302659caac9d5932ee13fb64ce81df1fda4f3c1a580391e293fb64ce81df2ba648e401c834f1e29464ec4789a71352464c218985aa3272e44ac59333261a5dcc5f08bef262a26744d089a91ebe2694c44988f23263fb4277900d2ee22fac8e693172bce30bc80c900517464cbc97b8a2509da267c3988789134e415c218968125565cec4d38431216e33f482b8ddd23b62fdc4cf8731251e360468996811b6608f418694f72e963974694901d23be32b4874957f25de45348e78cb51a7a3cd2b9dd6a92e7612c482491072a0a528c7d4955b1cba4674b7391d306960d3c01f81df24793fb682b96811fda1e2421892ab2246269c85b927f255a267c39889a1037a522cb5496bf23de45a44b3896923ca621443a870520ea5b5aa45c30d29153fb6218899f0e621e244d389a1255642dc891927f2e9612c4b5f910723de1b9495391e522da5414a51955b1e865b9c7c69660b0ef599cbb851efa3de241cc3b955b1e723d0c7f688a922ae22caba5c99f047a0c34a7b82b5310a21cc863915d1f063e34252974aa3273d7c30389a9133e0f944ce9729134a6224c479057086226849c4919f232613bcb8593d517ed5c2e4d48f5f0c0e267c1f291cb19822e44ac59333261a5dcc5f08bef262a564cbb88beb239a4c5c4d091db265e611c8098c15185e406480293213112415cc4789a70862364c84a8d811a2636cc977914d239e59546668ce32ede4c94bc85193933e269c87f8d930ea226848ed91cb17c2564cbb88beb1982344c6d992ab216e448c8878887265e611c8098c152326616c5fb51939722562c999930d2ee62fbc98a95932ee22fac8e69317185e406480293211a7a26744cf93e7174a269c84a8d811bba4aac85b912319fa443c8628889110e615c584932f163a611c977914d239e59546669467199232d465b8cad23260f0c020970b25d95e4669e8ddd255a519c6648cb528ea32b2a0fcce12ee9623e4d48f5f3112269482b843113422674b40894112321d74c47941f1232415c21896810f12601c45d92ab216e4ab41a896811232601c45188a52cea26844a08431271260f48948f85282a5e4485884ed2f923dac8d357c9895a1cb4be49750a83f266c1888789300e229445d90b7283e1394c1e9129303e259c4b48fcb30ae46d4c0487b121da1ee4bdb8ecd1ec63e44b2886dd205e43fc89c4f63a57a3d8c89f588f923226a47af9889134a415c21889a12d02623c4d48f5f311226943ae89191342250482b8431133a5a049c4983d255a1e24c03981f114a228c894896712d259d4a0a93fd09da523ca6281df28ea3c148ee8fa71f6a52629fed681123226849c4983d0f12601c45288a3303e25a44b391290862415c956894127524ff4c328ff72ac21aecc3696351112444c2569404b11f266c1888789300e4aac956988f010a06bc0d892c72aea0a3c7c2912909ca4d12c47cd7f2d0224644d0899b06221e24c0388a51b262e44ac59333261a5dcc5f08bef262a2c7c98496672ee22fac8e6931729fa37743ae89411a2626746d98bf72bce476cc478c2f16124064b07900525de45348e796552b8213b4272983d303e259c4b48fcb1a7a5bf494591b5281633f4bdb8cad2a8a16fca62973724421c144689130ab8326844cd96810862415c956891906221e24c0388a30eba2504bc193fd1fee1aecae0891912ce25a47e591b52c695706c0f919f2d0226843c495610862607c303899f07ca1bf40e595c1286a3da48638fc6a83f479cc2b57c9af925412858c9a1254a49fc8b690b128a55e0ebc189a0a2d34124a5396d72ab60a3c15a927f25be21cc8b487dcaf0716fc9108f2d25494ade77d93d72091523e48c96810e0a1a4c910950f2f223d147c196a911ae43f483a987eaf235a041f29791291d501682487dca7fb26849fe9681271260f43c486e5303d4ff64cd83111f96554c9fe51f184ee52aab1ac75d2c6a1ee4ad287eb23e161968308fa7095a1eac3d287df0fba58d49fe955b25be6192c1ec9190c1a183cb7d983cb11f1d7448c89a1128210c4277870b110e623ca6e91e129ee1e2482496d7300e1eec86384850a6a50d48945057ad024ed419689a712321e24c035889935626844d48f5f134a62244d390571332221c38584ef08625014a9b868321424adc891910f0ea25bccabd9782a80b3d7c4d489a53112269c82b8431280a266ca0f8311086226844d390571332221c38584ef25aa4d3c95a92ad0f121d5c89181c9039a488c93f966125c65ba42448ee52986394aa02c999110e268438584ef0a42501481b97532569507e4d4843113423d7c4d29889134e415c4cc88870e1613bca0f95370d06428495b9123221e1d443d4957b2511507e4d48f5f134a62244d089a720ae26741e189990e1613bc92b975d06de10c44d390571332221c277941f1332221c38584ef20e61ea49a7541f93360c44960982f1f1a514c3ab8873216e4a02c44c999110e268438584ef2d022504c478919135610c4a7b8789300e2294451957b25121214b7991291e4a5cccc449434a0c30934a555887917e22ecc035351ab965de28cdd05924f5624ea2d9892a0af0cb44d5532381be) (q (ReplayFast.packedGroup 6 0xbf4a225345933a58e448c9681135246acb94878912124ed497655c1aa6e221ca3a95c0a5e334f4a7e8cfd1a0e348469a962f1f565184b048d3126de4bc48758f6d2f6d58e64d2875d1ebe266444396392a6e06d40d989a10f125dac277934505e6555484e5639933a3d7c4d49681134a266477289a12c7221744d084ef1282588cb2895e90b7e402ab11d2bf2e16267a772c8871dca54dc0da81b313422504bb5963929ba40e43c4934f28153b96a0c89a112825dacb1c88610f123b944d081f9133e4b7c18a96231f2a5154c3294dc9dcb4a2c1498fc722554d3eaaa8fda9f8f284490d53459342250441893a9268957064d089412c7253749a2c8612b4d5e364d086830e165e329c0c8a3270161ee0ef812530f55a2eb45899eac6b4c2497b58658cfe58aa782cccd291f338cbb9513f934213bc4a0970b133e266ca0c92bf235a5944a5995e9095a16ec89f500b89de266c281911f2016266c44b94b7235a50629fec07f24cd44fe7bf911927013abe7398eaf1a0d5536092954c9ec733f4c13cccd19c65dbc9939826a1633d7cb4090b1134a3d8c3c4983d13425b74272899b210243aa817c04105f6498a7b1c99d13525a048588f630f1254b43c481df03a646b48d595371ee93d8eb948789303d5d468d381d8a147266cb3f9453094e483abe4d45325494f1e59993c7166142c64d48f5f2d022664443875d123226844a084ef2c72218485887892a5a5f24a9b93ab275250943dd8ed920715f2621892aca1635a04bb5891907ca267c85886090f1254b4b098f872f9254dc0d990a32cc6266abe4d21b05265112858c789303d3ebe4d086831f5d48de45286890b6e173491b56c18cf65b02976c43125595756c08941f2d4e4d9caea9712ae17266c25887332965609e66497733022347cc1357fb93422f848ed97faa2af35fc9ba56d7995a477a8b4cfbf0575479e9329261232a41648f3553faa7e6042c49d893134d47be6908d34acef59dc7be548ba84a3b64a1c523daab643f279acbb9034a2eea8efd007239660427cfc9491f3d4c8e06c80dd01b64c8a940ca25250159c62919670b02b60545dc5325abda074a802cda32b7a3692a9ecbb92f1e2eeaaa5d6572a96366c84a8dab267654f2adbc9a5061a42fa934c5bf24d15ea64ce81272f51585e2928eb52c2d45d64d1830322e9588e75c8eb52c4538c67188e2d2b6d61b6c3689a4a42b48544cd50f1836638c48785317a62e40127e8cfd120094c6698b93189fff3f4498c508fa11e3ffa804d08f20115dbebb79324a03b5dbc6865773aede342a808d0112ee54cce9999772a03330bc80c5771978a5dc2ba5c43d13514f462cd85910b2e16649e893acaf8f105cbe3542f9e9250bab98d73113315cceb9989989e8f3d1c4d150b3a166266a83cc68d20f1623ec4789a4ae7760144d25881b1022692bc2d1812f094e7ea9b939ea987530c4d24fdb9fb62692830d0611349615ec2b89a4afb75f6c4cd5381900a4e02b48d69113513ade75a8eb6ad9b5b344ce569d9d965a72b6dd6db133d5976b2e899aa52f3ae494b532f865604a41db94d2a01b1e3413251a3a76a22a2bd8c67d2f61533627094ccaed75dac4d15037a06e2662770cee123453a5e96f8e492195419e83389a89f7b1e2c7de5559aab2267ab26d64d13353fa69718fe8acb35964a3e56e59a625b92840c2f723cd5f0e4cd95972f8626d29ffc7fb0ff25212c30cb33166261849ff54c385ee511294ec7ff24ed51ce4cd8b1d2a9e4dc2ba6c2552e993ebe7d789a0af7706bc0d89554a86b1404a1a50cd93361cb493a57bd824e048c7be5885b11e0762ba6c1272e995f8639597758cf61c0a875d8571349453660a8e72a39f3484a3f52eba5d6473a8cecf6924393e8e7d18998b07f269c48c875d2219600e68f9802a0af13e494150a389fe428ac47d447238d518e99a9462a327221c48e9192b11321849405667a1d2404ac27d33b309d464e38f9224a61b03847d84f5f9ebe26aa78bcf172b013d7e7af89a10cf64c32c1ed83d303d4c365c8958b26664c34bb98be117de4c548c98b1f2612599cbb88beb239a4c5c4d2899b06226224c478d81134e26a47af905708622684689899d1b663774c1f83d707ca0f8c66091cb251e5d6c85b959719fa4374042807d17ee579c8ed8c2f2032401499090c5233a611c977914d239e59546668ce32ede342c68f932d21d60aac6938d352b065de4ae595811a62346c683977519be332465a8cad07864414bfb583f934a464c4cd83113112623c4d389a91ebe415c21889a1133a5a044cf86070f124a3cbad92ab216e4ab4891983f133a2694c44988f134e464cbf0899ab07f60fcb4480852ab608cc96398852f7a46b475895051ed24334bdd8e9928e560fe8918789133e266c188843113422674c1f823304724f3494e8fcb236a1b948e891e51f22441449091baa53b267c3c4860713360c444838921220a4742c1fc99f0e56448c3c4860706224b0472e82b5310a431c8ae9049307e3f2c8da8701253a50d449094c323761ee43a89080b07f448cc42899f0f12181c4838921253946760bd81791f6143ae87f83e313ca0f5c4cd8311258243ac8ce983f2b2e60bc01f8049247e3ec474b81f12a45604e0f381f1246947464cd902d0396469cad18fb1008a3e0294ec99d220a267c39589a703be) (ReplayFast.packedGroup 6 0x59a2c45c9ab065a3484683843131156266bdb9898aae355c4c1758b99ebe47144d557fb97ee5feabeeccc92ff14a86660958b17462eb4ac292f72ee22fdc9998bf11806527c98593152b0e5a9480c931726424314689899f2fce595466694672fda33249508f6d2fba32dac5bcb912b162eb4ac292f72ee22fdc9998bf11806527c98593152b0e5a9480c9317264243146c9899d2afe333467194672ee6332468f8cb526565844bbc95cb2c5e34d4a4d979b2b76567c95092e71ce5624614782bf2582624415c568b933e1cacb459668a1db1644941584f999a338cbb98d1f218a364c9939611304e32d4bf396a51a6a43a4b178bb9177650b4ae581a91b363c64c27568b933e12c4b5496532561406e27b86b8b063266c58e9830a11f423c80d4f47a162269c4d4832d1e8e5756c3692ec9e8f26847a395d51242267c30396812162269c3c489071ebe513c4d4832d31361c04a11843121d64aac444912321a957564d296d9a16226a4b6c95d52b6d5b6685889a71e8e26a44d0899f1ebe5b64b4590ed0e664bcc4cd568ba1623d1c4d489a12db251bc4cf8f5f2d164bcc4cd58b584f2471aaeac9a7065a511c976568b8f12269c1969681112e39ecc549052adb334f485889a713520cb4b6c968b0836412ab45c99d2162269c7a389a91342476c5fb8b912b164ccc5f08bef1806306498593132d163084c1293171982472c9908ba3175a267c7b6982117d6579cbf39655199a338cbb78ecb1ebe47546d98d8119fa5dcc994961121da46b43999419163e06cc0da93092aaa4bdc65690e9196a4bbc66497132baa4d9c683936b1a424dbc69a8d312c5e5824ae58d851bba5deab6cd0b1134e26a419696d90836412ab6cd0b1134e3d1c4d4832d1342267c7af8789289e5b643c49681112e39ecc549052adb35b644cd50ed865a515c9765669acd25de2b6cd0eb11125b62b45c7892d1652ac7a38f5f2d0243b44cd92f32d173d1c7af9681216226a413b90ed1336267c39586072d162684c4d98b52db3269c19690eb31520bdc86a50ed933e1cac4d0867b0c0e5d1c8768853285162d67a38f5f13425a049c398b5133e181cb6e97472d7e12c43b396d9284962d6875899aadb31e847d351cf9a0e473a7a3d1c507ba26a27a4c9a120a6266427788871e921c2cb11903b1e8e5b62c59c99913421c2c33d96610fda5b62c58d1a730f562be33d85030e5a529c8b686b4b15b0984c5257858d865e12ae6d3351a0e563c69095ccaa0f12bcb565179ac2245e273cc3d907a2267409889a7076e0cccaed92fb133252bc94798a50072574c73c989305e2541ac01d3273005588eb1189a0b15713bc385975ca28741247c18f8d09523e043ef82d52b7d47168e289a8b1371cac33d97b6a337414c824942509523e0c81c90d52e4a49fc9c3919aad2b267c4cd84b1112e5a54a1191352ce947168e292fb1331471685889a7066626741db89a531520f641e8899f238a4a3c1d283a70f12471ca5192df060e0c443f39893133612c4c4d899b133e268433d86070e625b6c8a181a509da3bf4bc2589ba95e46ac8d6989ab153448c82550b1a16254d41ee89a8b14f16fc91058a5a34e46aaa9ad0b1074654d2c51c4fd242562864a09052a6cb0eec9b2589fa3b639cac4ad019262d5a563988601278259d4b4a536580824d92876c99f0e62225c25893bab13b12bc9e15535935254d4858899d13422504c4e83a521d942064cd908121d543b68e283db134a43b44cf872b238e4b7c188899b09624214a379894b13b52bc09891ad235654dc3c48f74b13754dc7ba5899a85239ea829c4ed20a562568a08ef924fd43b64cf872b134a1e348e392df0622266c258928909fa149c9095289933e12c43c392889ddb3bb4ad290ecaa6b42c497d89989edf4eacb1b5353a5560a4cbe65085933e181cb125289aa724f0489a57539a625602c32d6592b013e56b2a8ccca01734ccac052d783624b5ab11c4ef0e163c92bdbc5cf0d7a5eda8c5ccb723153eee83a9092a31733246bf9466a59700e4aba4e7ba09251c42549424a9eb28a435c588989d66222978c4eb10c220c2772c67b28a64af2ae0c4ef0e1657a2b83d0131fe93ade33d94530d41400614482baa013402480057b78d7228a4a0951f5ace255ec8fa8f7ea86b579cbf35639966659fc59850b1a16258e451c89192d023d7c4ce86e50df21c0437889a1128250d43c4980711462294894934523ca5314bdb8ecf20923adcb83899f1d9a61eca3a9438af6f4d144d294c32f6e5112767c99b0a06225c7678fa6a68b266444384851f4558e67af9681135226744d2963903be4d14a9b81b5134257044ce8ee5184226848ed8b912b164ccc5f08bef035a2fdc6018c19304a2674a2c8ba3175a2c24ac292f72ee22facaf397e72caa4c2c989931728ea32b465a8ccf263645f4bb78789133e25040da953703be4754978972903a646b4a2b8f75272e53d401c944f23ce40e405d91dd25154bc6584899f2f622e8ca7e91db184224646d98909276a37747ba8733163e4054977971323be407499492f105ee43aaae0c99b0f1257040928ee302c659148d48f74ab835704a3a899b134206d40d69537133e1ccc4a0899d03be2464b408f75276a0cf419693972bda60fc01c81d323524b8c8f38eb11cf63a7490092cb0412462c7dd83c707d2)))) (q (q (ReplayFast.packedGroup 6 0x471487a92fb1b6626947b793b506e6454430589a12efe13bc4a0878912321d7444398bb1fde46d44cd9871294613dc9d558bb9ca2502cb1487b10fce5984299965103a646b490a97a5258262ec9454f6f8f1210c4689875d1bba30844cf899d25da4ad44d081b50366448c2778d3d1ede268427792b522461e2448c875d110e204c9a9828f2aaa3944a0596290f621f9c8b696610a7a4a0c86384f72e2e0aea7b7ccfd2dfe3dbc21892b522464bb40da8fef30525fa47b491b513361ccc96f8f469edf3dbcbc591cb1342476c5fb8b912b164ccc5f08bef180630649859313304a4c5c99094dd09de1e2448c875d110e2e8c5d6899f133a32b4728940b0f6255fc3f3910b2cc21524583958525ee5dc4c2752a1900a201c7e089190eba221c3c4970b2332121425790910f7646d496f831520d2211c42289a12bdf45b4af79898afe30c34976944720ed62ee1449514a80747144d59403134243d44cf87891086213421896f71092212cc3698990fc628ccc5d540393560cb4aea8c21133a26aca0192fb13422f845c8958b17462eb4bf8899d1356500c97d84311a7a472cb7b8d131342476c5fb8b912b164ccc5f08bef1806306498593131842609498b98bf19fa36046ee8db325b661b46568cc12afe4c8466690c519c65dcc68f932b2c224a844d589a50862267c8e290f525f65bdc4ce832d28064ad4c368cc125b632b4188928b1a7a472c3c491231342476c5fb8b912b164ccc5f08bef1806306498593131842609498b98bf19fa360484a8ddd1b66221c5d18bad101e5ba493e92f72612561458f8b070e6612c405198bd1f1608e4c5a92c11de6545443993552b4a40ac8a158bd933a077c8ed8bf71722562c9998bef1806306498593131842609498b93212afe0cb421892b5082e3e846ee98bd03a64f3c7588e9d30714a866948d352c5e572cbbc57f1963a4c2497b97711336553c19684311a7a472cb7b91db17ee4ccc5f78c0318324c2c9899825262e62fc67e8d81212a37746d98cc12fe232b41e19475220a2c1c6c992a0afe32fdc5f58d932fe147d68d69418b11310c4c3696f6b17745b4359502b9242441293ed1db17ee5dc45f58d932fe1500e4d592fb1b6626948e290f51746267ca018a49100a201c4d089190eba0cb444389412dfe1e24b159721216e3e142428375234e1ec4127927ca8070cb44d091db17ee2e44ac5933317c22fbc6018c1926164c4c6109825262e2504a6e8431256a0d641aa92d50eba5bfc2778cfd2dee06cc0da8d131bba221c5d68789239634f4a01878913422504a6e875d2dfe10c448c8887133a3fbc3d895a71ede12448f292c12ca208e4c5e9200a8072c7498492f72ee22facaf397e72caa4c7ca01899b09621cccaaa91b5259a3d1aa01cf6f2f1632b4a058cb52216609abc5d4f719813d1ea5191412755433e8858d309edf53743ae89a109de221ca8a88731ede3e0ac5cd3c5275560e66898c21292660e44da8d2725820c2c11996e9304e567c65a98212a6b5f9cb6ccbeb2bcd6076c0e89a4b16b267cab496bf1efd60767f7981ca38b26a48e298b52db219ec4d056d9933a5b644d59535134e0f0c443899f238a1cac30398b921ea3f7cc5f90cf124226843858f4709de5e2ca01902b135626844cf872b0c0e43d47ef98bf110e181c3958789317654f451486bf31121ae43a885d123e962d68e2899d135654d4c5f8f47133147164ce96d9135654d44d383c3195a433cc5c91c51b664754c5a90532a6e4bb2829c9ab219e4bb44ce96d9135654d44d383c3195a30844d091db17ee2e44ac5933317c22fbc6018c19304a55fc98593131ffe433cc5c91c517462eb4829899d03be26ac0da9535134a2684b6c89a7078632b461091db17ee2e44ac5933317c22fbc6018c19304a55fc98593131ffe62fc67e8d81219e3774c5c91c51b6647545d18bad133e5c2c8e5931f218a57b44d58789219e46b47ba55ed83a6050caf68bb9297260846608beb2bce5f9cc115053960e561497b977117d6579cbf389ab317e33f44d383c3195a32d48be97731b6647544d598bf19fa333c98d90c51bba34f4aea91cb19fa330466498111a0e59a2c5acc21133a26ac4d091db17ee2e44ac5933317c22fbc6018c19304a55fc98593131ffe62fc67e8ba3175a2c24ac292f72ee22facaf397e7196a45f46679773263643144d598bf19fa34f48e598b51bba330466498111a0e59a2c5ac277316940aea14902b20a554f63c49788b1772684a2b94292f115e063b39746acd336044d393291a4259a2b6cd6d91356433ea9a90ceadb326aca9a89a123b62fdc5c8958b26662f845f78c0318322e8c5d689a52db22c1cac292f72ee22facaf39019317243d4bac978113324c2c9899317238a36cc4cf91cb13565d644d084ef110e5a7467e8d811a7a475461097e72caa62ec98f9053218a54f487497fb196e45f4bb993292c2257548e58d81134e37746608cc93022622c69a962f2b965de2bc0c999110e2684277899f0e56181c33d870b2eba5e04bc5c4892f1554fe9b397231fde32b2c11cd3d199a338cbb993292c225de4ae5962f1a6a348468398232a7d453eb7d914ea38b47144d55347a68e3fa28cdd89b233562fe4d3832d083642dc1b69258aeb3269c1969758b17b04bc8d392aca973096ca5c58bb934e0cb4c545669ac22) (q (ReplayFast.packedGroup 6 0x62a4bf4970f2a6e469c0b38999007a13bcad54f6fa2fa333c98d976f1a265fba9b5d1cb26d55c3e4ce81252e1d591e0fc9646ad2732b48e58cb519c65dbcbf7580fb01e2672ad5d3cf2b565a4ac35ccc117ee32b4c3553658eba1ec2c5bc75d0f753f7e83795c09def3bdc4d45899a8ea46aa8e2ccc123963f8a87acf432279400635f84ed0d72431c77f900122793bde77b90f50cf62682788c9a1128213bc38596611fee56463f89590a1eb43d48308f10a1eb267c77b872b21ea47144d09899100a201c9e087891fbd62664d091db17ee2e44ac5933317c22fbc6018c1926164c4c4cf8ef7135662648e58cc11e2243d45d18bad133a10c4c5b899b163a4c2497b977117d6579c80c9317264234f430396a91b264d9487a98b713363bdc4cf91c513563c44c4c96bf1ede26929b2c9a71b0242541e1910526ca4bec7b18998a6cb36ccbea8ddd317e33f486297ed199a595473992ef28ea61727b1c789134a0e947b193650fde528ac5bcfef1e2155c612993bcaa0f1d74443891912121ec42429128afe360249324f119dee3c444d597f13112269abf8c99f07b6181c87a89192fe24ed43c48908afe35fc44d25899a1ea283c30397d29fbf3f7cc4c8845145220fc73d90690d7e541ac4cc99f313250a441e88412a0a1abc25785d1204d3d8e1d291c69e23472c6608ddd195a47144d58ef721ea2e44ac58ba3175a267c5fb9333261626747888ef71ec619ec4d04f63a39633046568b912b164ccc9858ba3175a43d44d58f631dee267c30397d32ae22c24ac292f72ee22fc498a8bf71806527c98c932113422f845f595e7203255fc6668ce32ede47144cc89a50f123774395899d08620c4497695ef256a344c89198bb1b0262fc67e97731a3e4cb469e9611316e36044d381cd133a077c4cf86072fa61e246d9872b1f163cf479b91a72a66240ca1e8039124224744b486e5279e4414b4591e52a365a5c8e858b7b16e3aec7798ef127d25e444909533120e1b948d19223268e22aabc8cd81134e36cc88295bb1a6a58bcae59778b16f472c6608cad1722562c5d18bad21ea26ac7b18ef7133e181cbe995711612561497b977117ee4ccc5f88c03293e26845f08beb2bce4064abf8ccd19c626748e2899929fa26941888431256a448cc5d98bf19fa5dcc985931526324c84bb787892bde344c68f932d1b0234f4b0889a7212a476c6d98ddd316e2484483896912ce5a2c58f901525de364c7399790b16f43d477b89ab1ec6267c30397d32ae226644d2843106224bb40e68d3d133a62fc67e8d81134e1cac88298b71f0a12bc8d3965f256208e4acd96cd2b2962de84a8d131dee43d44d58f63133e181cbe98cad2ae22c244cc94fd1b66472c6608ddd17463dfcb5f8b1f316d3c464cd8b1d09624c2497b977117e2300c98a949f26324c847888d13086251fc87a8431133e266c258872b141e39e4a9b981d133e266c258872b0dbe269421892ed256a06d40d99123270a4794966951325124212c0ed135134a266c97681b503664e14bd792cd1f0a544cc0e9068a8ff36cc30397d32d525f5495a8d932a6e448c4d08be1134a34f48ed8beb2bce4064abf8ccd19c65dbca3f8789133e181cc0f89190dca4794b12953d25be62ec4cc547f934e3604c5f909528ce33f46649773196a347c739932d25de58448749779285a572c885947e9e232014b4a58bb8f12607c3728fcb298a4794bc957d3a76a5f4aab8cef7134219ec4d084ef1dee1c2c8e2899f0f12269444389ab21ea10c418892ed2bde4ad40e681c92246588c8f292232f1258a49718921134e55c492b514f934a0bc4184928aa54313b489e58b3ae4a62ca7b1c9ab086239e40da81b3222326949c292f29f4b3e947c79110a8070bc4a2d4ef7a38a26ac77b94032a6e43d44cf84311ec64a844cc93f32fa93bde8e294031356377477b9537184243d45c8958b17462eb44cf8bf726664c2c6568d3d1b26453c6d998bb276a0dcc1b88365065a44ac7888da3134e35fc89186090c06591c3ae93f3307e409cb7d91ad2df2266458389a117c2344c79388872b0a476c5f7940b25ee4c4c601910b2ee23ffc60c8beb304a579cabf97e72e6e624467e58bba80626aca9b92ecabb7221c2429090a29f54dc50792ec9e2354dcb7b912b255a269c89193b50eba2464788914eafab5bdcbea92ac9cf3283c9564f63aa5e4bec4cc5403a80626647b189ab21ea267c73c93b5141e0cb44d3915128ea4fca73cd47523915f4e19697d29ec7500c4cc89a5238a26ac87a899f23e21e247b1878923e226741d294af25ba39e4aed91c725e646b44d097b1234e4b7c4cd8f85096252fca89981c9ec72684af78cad184226845c8958b17462eb4584958525ee5dc45f08beb2bce5f9c65a899f1bba36cc4cc91f119822fdc9998bf11806527c9859315304a4c5cabf91cb263e344c7b155ef90862134424884b2bde1f8ac0ecf371efd3d8e6649811199a338c80e8d1f26fe5dbc9968d3d2c5e3eac4d28c2128c25824b2c936b26ce5fec87498311eda50b4188910b283a3d8a950d2a104ee56da950d0f51fde266cb5f899f09621ccc8da92df2a264a84c0e4f6f933612c43998431255a26840da81b32aaa5ebc9668f852a2658ac950d1191e6e1f62a01d1c521ea267c4d292fb2806269c95089ab0862500c6bf89a7133e) (ReplayFast.packedGroup 6 0x3eaca3096092cb24714bfd984702f23b8c4cc985d09de61a4881586bae1e3bdc4d483dd135637741f28bf717c226749f38b912afa403cc108beb17fe30844d091db2b164ccc5f78c0318326094af397e72caa33046668cad2dda472c65a8cc9302240749859313262e4c6cbb78d3d1b6662fc67e8d0730d64754b34586b9352269c84a8d812e1e3bdc1ee8ddd07ca30844d091db17ee2e44ac5933317c22fbc6018c19304a26749f3957d201e60845f5930b26264c5c69e8db31b2661aab87d37d184226845c88be1133a3bdc9f3957d201e60845f595e72fce26a41f283dd1b6604944d598992e1e5fa48be89a91dee5c3cbd489a4a2fb35fc4cc8c211342476c5fb8b912b164ccc5f08bef18063064c12965526164c4c98b8cc1199a4c6c7f7985d2e165fec5d28cb722fa3324bb7953eafd3267477b951b13522fdc5f093e7172255f4807982117d630844d095e72fce476cac5933317de300c60c98252caa4c2c989931707ca3304666931b13560494c4c970f133226941ee8fef2f5261749178d7f2ff632dc8be8cc92ede5f4cbf4570fae1e3bda9becd3d184226848ed8bf71722562c9998be117de300c60c9825133a3bdc9f3957d201e60845f595e72fce59549859313262e26a41f28cc1199a4c6c5ff83dd1b663d7c8ea89ab21624df477b89ab21625c3a9beccad239632d4b768cc92ede604480e8ddd317e4df4b344e399c72477ab7fca492dfd62b613198aca3bf38dc71d92e0ae47338cbb7551b9dee26a41ee8db307ca33044ce93e7172226acc24900f30422fdcac5933317e2300ca4f930b262a3084c1293171a7a26845f08beb17fe579cbf39655199a4c6ca8d9723134e35fc4a091df13425c8c4d38d7f1356546c610899d1dee4f9c5c89849201e60845fb958b26662fc4601949f304a2f845f595e72fce59549859315262e26a41f28cc1199a4c6c1ee8db3024a62647b78805100e3f045d298472ff632dc8be8cc92ede54fa7b7c99d13563bdc092989913325c8c6bf89a718424f9c5c89849201e60845fb958b26662fc4601949f304a26845f08beb2bce5f9cb2a930b262a4c5c4d483e51982333498d83dd1b6634f47f7985d2ff632dc8be8cc92ede377491797e906ca364c6d18f6ea3bf32b43ae89190f12472c65a96ed19925dbc6ee9811203a477c8ea8805100e4ca47e09611308e5fec8e28d091a4234d4b1795cb2ef63614b048d3126de33f440b87b11da2409c8948f0f307d477e610899d27ce2e44c24900f30422fdcac5933317e2300ca4f982513422f845f595e72fce59549859315262e0f946608ccd26362ffc65696ed2ede32d43ae894107ba36cc4d28d3d1a2610c48ef97fb308e05e431e863b1dc62664c2e84ef110e591c188962920024a2a9b5d55b0fb154fe6ee880723aa26644d289a123b62f846608d3d18422e444ce88491fde54fc4cd941f26d6407468493291a42584469a962f2b965dec6c296091a624dbc67e87891fb65d7c12a824f2252469c89f57e9934a37742188d13134213bc4a083dd1b660f8c1eb89e51a7a049497697e9255654dc0d981b502ee059ca6e955529763f6cbe68ff72bd233f48c486c325c65dcc75192491a3e4cb48bc572393425c8c4a089a913560cb477b899d024a10c4bbc875d12321e24b78875d08620cb44d289e5133a04948d5928f1dc64fb4961803930126294444823925160c1ca9156f1933213bc4438e5128161ec43f3849125da4aaca9b835906aa5bc4b305779af522692b91d51b1842267477b93e7172226acc24900f30422fdcac5933317e2300ca4f982513422f845f595e72fce59549859315262e26a41f28cc1199a4c6c5ff83dd1b6634f46c09723195a472c65a96ed19925dbcc08901d2ef24754402880726523f046ee98bf31165844c238cfd1a6a5fec683962f238a572c9b796e4aef33bdc4d483e517ee26749f38b913092403cc108be117d62ffc61089a12b164ccc5f88c03293e6094af397e72caa33046669723195a5bb48e58cb51992604480e930b262a4c5c98d976f1b020f746d98d3d1a26347c996937f2c2258bcae58ddd2ef13c2e183928aae473bdcb87d70f1349546e4ce8ef7135626844d483e507ba0f8c1eb89a5024a42c47af89a7065a546c4cc972303f2591c881922f29760784c4987890612266444389a109de269494582ed08623c2c89192b49e173c2c792927f209220d4bc8572393423bdc4d589a907ca42c44d3832d2a36266458383dd1ebe47546c08c21133a4f9c5c89849201e60845fb958b26662fc4601949f304a2f845f595e72fce59549859315262e3304666931b23b634f44cd8b1d30ba5c2caa797fb174a32dcb91917d1992507c9b5976f203a34249948d212c2234d4b1795cb23a23bdc1ee8f5f23aa36044d091db17c236cc1f28cc1133a4f9c5fb8b91195a472c9b88d312c1236146ee977aaf2320e43f151d1934a42c4b878ef6aa37267409281df2a4a46ac4cd95372c8a1e247ba57e5afca50f2b45d2b9136d609e40b880d19fa34a4c13543dae26476c4d05307a5ea4c1a8efccad23be471480e96591a3e5824996937f1b0a5844b1795cb2ef53d8e4d5832d0862418a973c9a125ce476cb8957a9935610c44ce8125065a0f0cb7b91652fd24aac8d38e4906b25ea2b87c9ab086226844ce8125134e0cb41e196f722ca))) (q (ReplayFast.packedGroup 6 0x266483c8ec92a79592e8948f85268a5bf48e3964b201a3a8c7b558bbad02601c9da89a11e7a26949559123255a54dc4cd98bb276a4aac956953726463bc489193b52ac258a440b964b1d464da2c5dd19f22524d142569681264662ec8f294c525be50129aed6812a365c3cbe889211ebe601c79e89ab276a26a421892ab1d52448c956953713423a644ce8ef7134e0d2c9ae899d2fa2269c1e196812a3626acb878f5f1242601c9da89a908624aac1a591051d52448c956953713423bdc1f18e991de24da47d186bd0d7e1b0ca9e89992b2e453cc099892a6bb2024405935d1ce63f7c4d28311134e44149da84312556448c956953713420f8c79e95971f96453cc49967303ce07c491a86c323463c4c9529059103613bcbf84fdf93324d147ef4e73a76a5a044cd90fd2346556c78994a726465adac09d67330253e8e99192a6a6d33bc4b40899b21fa556ca5387ed0fce4c8cb3058a9999a62a2a20cec30b7e3ada788c9190f12601ab0bd19f134219ec38584ef12824a9c35d91e52c465e3488c9617303e3e0c4b489670eb61d8c78887e32522223c467966eafa35a04a8d970f2fa251044cc89a109de1c2c4a095e925c619ec8f289a513563bdc4ce8919110e58a43c498071352614c9da92ed024a07249b457d18f125f4413b95b6aeb31bf43808902afa326844d489a52d02546c4d5970f2fa25104bac8bf71b66377469e8fa3239633044ce8ef727ce2e445839585201e6084ac5933317e2300ca4f930b262a32b498c932123b619ec4cc870b09de364c5f08beb2bce4064abf8ccd1ce60c444d3832d25da495cc55904b305e1af435f834f024a07247c697fca50b26642448585250939ce6c089a730ba4bbcafc8e733153344cb494fa39f463fbc4cd5759949226a44cc84ef110e269cb40832d2eb262a4c595345933214949a24fa3ad02546c7d1867b13413e8ea2096812a3626acb8789a113321484443968109de3e8ca7387ad0f4a1ea4c0394a7276a26a4c5598a92eb243d4a2952dba33e22948948ecf93361cb476754418f125102882c32d2eb55106b40951b13565c3cbe8899d1dee51044d484310eba2464c0393b5255a4aaca9b912328ea44140ef891926462674a6291e5209204947289201102a5bba882cfb5301250e440a87ed0fce5984991c6e50dbe5432c57c849109662baa20cef713520f948e58cc1135626848ed8bf71722562c999899d17c22fbc6018c1926164c4c9f396812a3619ec4d3832d28820f8cbe889a5229e4a3c1eb989303e25c3c7d0967303ce4c8c91a86c331562c24ac2900f30422facaf39019262e4c84bac8cfd220a412c84a87891a7a37746d9831125b610c49768cad2afe3334b348e7325de04940da81b32fee611cbe3807d2bde4b2ac3ec04105f64982a20cef713520f94660899d27ce2e4458e9309201e60845fb958b26662fc4601949f135626845f08beb2bce4064a208cad2afe333469e96812a365c3c4d289a7065a3e841eb83e32096105c9e3841b19fa4c2c98a931723964c846ee8789212a19ec8ed8db32cd239cc977812503be611cb07987d16124a2cc55916d299159a66c98ce32ee632b48628cc11b0232d4b498cc91a2660448ea8d072cd151064d489ab134e0cb4a3a92eca07734f45fb8be125de39cc65a8cc9302240749949611266a563c6d58d9b2b9658bc69a8d211a0e507467e54b79336225c281872d134219ec38584ef296e59742a1903aafa35f444cc89a5288253f477b970f13520f5c1f189ab21624c8c1f291cb198226744d091db17ee2e44ac5933317c22fbc6018c1926164c4c9f397d116125614807982117d6579c80c931726425d6467e90c51bba269c94787891a7a5a04a8d832d1ebe47546d98fa13152453c825919b312659cc5d2984703e24bbc7399655199a338cbb98eaf2fbe2c7c092987b2ba658f40d9889721ce3fb420080391ed259dc87e57dd996e5f72757d1cb198232dc66498111a0e59a2a20c9ab21625c3c4d489a52eb233f477b83e5239633044ce89a123b62fdc5c8958b26662f845f78c0318324f9cbe88b092b0a403cc108beb2bce4064a208cad2afe333467197731ebe2c749859313262e4c848628ddd134e4a3c69e832d23aa0f8c1eb8db31f424f1cb0792ef1d5e59a2a20c9a9135642c44d3832d28ea4bb2be8d70f1dee26a41f28789239634f44d289ab133a42c44d091db17ee2e44ac5933317c22fbc6018c1926164c4cb40951b0cf6269c1968cc11ebe47546d993e7110e62ac38584ef0d7a1afc8b69257284a0e2cbb197d1163e51042448edb2612611c2ad900f25de6084b5290191ce64c5cb2a9321199a338cbb78ddd2eb233f4bb996691a0e60446648cb530a632b2a6bc99b0e5a535ac35c2f1060e4a2ac55d8ab13415c3e77b83dd135141e64d0867b13325e3438584ef110e55ec95390792bd14df64cc8b092e11546e4d08ef713520f741f2951b133a049469e937d2e1e1e244d597d330d6454445296ed100e409ca8389992a4a46ac771899b2a6e46b4281975f095a2114a128f1f21355bb64d089411bba0f945fb8be1133a4f9c5c8957d201e60845f58bff1842476cac5933317de300c60c98252bce5f9cb2a8cc1199a32b4b7691cb196a3324c08901d26164c4c98b931b2ede0f746d98d1325da347cc139537265a4dfc728962f22da) (q (ReplayFast.packedGroup 6 0x267c09295409d0b3a0c74292a8af533dac7be5351934e36049a84e699d0a392c7345395a72a26728b7d74b22dd45f67c890f2af2f5e5cc055091a15a4242bf4d4691ec961a69c2946eaff7467c7bf96fb2cea4edabafc99d2362247cbaf5259845649628d0cd29293646828d1cb0913322c744cd90e92a862ee45dd935f23466182c13cd9b267158f6b1e89a0a307267c0fc9182a1471af4851575f8b72551aa92c99b062a014c841535d933e04a47be935d009a051c873550782920514931517b81b202e405e80bb016a45ea9bcc0d926f15cd67b49734aec324bcbb056eda0921e24beb9430ad4b4124a53567794361ed2b1ec4e923c14f0e3c8919f2785574e257892f20d1393e856926aa37346e47278fc8a48b279c9224eaf865a26a28cdc2c924dd484e90980e10b0147c68f89876a59736ac6cd95cb2c5e5f1e86c8d34a30f461c4d05669a2465d5aba7d74f134944be48c912ea58b60848fc9876b0172e8c4cf899d171e47e4c05504d9a52349c38a871b21e945ee8bd904d258a3e0287ac86510d226dac59d74b25595ff67fa97e6aa3726a47c08f2f2a3560be69996089f6f41647db9222a097266c7be804d1f6156d64cf93911f02043cada5175822608040e05399a73245d29b4c9a90316063c9c8823326d162ae0408fc4afe3496c7d48eef0e5a54ea7b2cf031eca3e0a831d06313553f364d58431272e4ad2c5fd8bf0ff23f329ffc9a1254e4ffcb305325a83206d49924e5b9cc2396c15d510183be44028f8d305133e2e945d691f09e272fac602949ea64b077c992504f9c7a38dc03e904f05755e9e4d087192f4d468e3308195133d48d63c690ca9fbf08e49604e73a5be4a2a91cc921123e48e2c09d1191f4d5fd6bfa89a6a80b4b8cb288fb50c3648029b4d59521f93fd6ac29305175a60845f692e51fea2682b48c9a904720cecb48529b9b56463c94d5629933a17c48d75323891a2494317500d9d164e427d1c91b12095b0e4cd83152d85629e4d389a11eca629a978c88725e141e64cd94e32cb93bb644482f71dd93c9e88692271e4e46eac54ccc12caa62a2b25c99b06224e14c5dc08121b958de3f69636a31b3b142449754b13f4ba4c4f57c593360364be2523ba4762672bf7cd132fdd4cf618783072ce54d767be93852da15a864cd8b1f29fa5622b4dc6c72705471665691c4a5374c0c9809008a12f267484b85f125365a6cb50529b933a17c484b929a9d534ed4196983eaa5b0ce4a96552b85fe54aa743c9a109ca50daae4c3392b9152869d281251339567e5dc8bbb2b3e26748fc899f29423a1a90ed0c70ae24872b8dd3cf1ce25c6ab81c3a9278f269417b909c9fa7266c797945b009207c40738fd2aa97364caa589a8a96f5bec94b8f7e9e93364c6c38d971b5a4c0c8049301232e455e7a991571b513d7ea55825d134962fea4287fb1f99418e2199062a50f2664443848d250d525e446909c9faf3f5ca4b904caea307e4ba857758e5a5dd2882d0c5264d5046102920a9e5b3cb4a7a9410a30f13948c3503babfa3ace2768eb6a5375a6c94d5615910e5852c57c5bd1dc957be27791869d3357f49185211a42228b49075617910e1234848506f82760eb2743c1951f013a3e7478e86a1630e5c1c889b49d0f3a1c9284f539352364c84a8f52ac671a0cb195281a1aa40e494057b5a04e5ed28f8cf991f9e6082a8dc10f2b8d482690489a4ac0b58146d1551d935210c4a8e4f99a01e60847cc9770a34b1cb48d24e31935210c47185209862a41dab83cbe117d65c1c4d055c1ab822682b53ccc126424c7466a8cd72d4e33343fa957f24125f4660a9018ae87221cba1581bb0363df2b87d3b512054f069e0989c9def1e2477b970f07ca26a2b87d6812e1e5f44a8d91f11dee42c483789a71afe5a044909807100e44a440292db149236ccb0b89a513323a64be195ef05fa43aaaf7cb092b0a32b44cc89a907c6364c6ee91d52d0233044d091db17ee2e44ac5933317c22fbc6018c1926164c4c4ce93e7201e60845f595e720324c5c8e593212afe3334671976f134a453c33d95ef315e0c44c238eb32bae40eabe1c26d04e64272837c99d2fa20f0c8f890b1100e5a04b8789212a36601c4d0867b20de5a0477b951b2fa23a648f890b1133a0f044d0970f124226a41f19807276a3e84c57506f93324d14443870b09de41bcb5b95e910321ee2c57c9a51092210cc57906913363da4188914f2f853c16abf8f04a1635c3c4d489ab08625a04a8d97d1124247c44ce90b11dee0f8cc0393b51d32268433d9105317e269c4d2831108620f044909807276a615c178989301ba07c4955834b21fa556c15991f701ae225c7af58bfb17e4aac8918f48a20b33044ce97d1135642c44d383c3239632b45fb8b912b164ccc98589a123b64c4c5f08bef1806306498c93212d02546c33d970f135210c449091f1212a0f046c08ef707c6601c9da91d51d3236cc9f38b1d26123774c5f91052556403c67e91230696364cc1090c51e9252dc87e8beb278e2c2415695e72c1e5c0c81d4f5f9ed241a28f8d1f10f125f44b40951b13565c3c7af8921300e4ed44d4843125563aa4956953713423a6477b89a526ba0d5499e826d04e6427299ec3c7079e0f2c99e918d31760c44b2591231e7a3bc49d49079134a448c4d0985705fe39448b68fa2a0f3) (ReplayFast.packedGroup 6 0x1234b204e3193520f9471858c7935610c419692d4aa771ccc281953ab18b300c60c58c3935610c495a58c191a2235c4db568d8b9e5a32be4c9a10eb222e4be44fe99982472cc215823935606b47a355b5a30656d2b16c92f2c5952e63918702af0f5aacbc351a3a5ee468aaf6c4ef0ab5414e97195c0ab4b447cad258399dee268a74ec9a7123248c42e189a09d63266c396920ca17b42f44d55143935610c49564fc3ae963ea40df8fc2a0574b8c9ca5029a05226aaad2c70b2e6d62d67a79676b17b3dfc3a99676a4fb1d64b3b5229a452267271ec70b1c795ba639685031e3d613e33d94dcaf172674246922c9e8f26ac21992acb053064c339899cae2f1d647c14e55a76a0e8472a505789d6415a919c99b0b12224490c5227a44e28c491953538b8618bac48d0f51a51417e443905eac5b58b44cf573789d240dab7cc9250b86551a842ceb921ce3da49e1504588364112bf5ce3f26be5facacf5289876a4bec1d65229891a48a29d0c9a927420d347b550578b06218482b5633ac662682c0ec4852c7d39e67c190392e4951fe4929220a30f26843849186ab2f58bcb04954b9f56552a903d207071e0e54acb56cd9efe54e4c4e52b1a35a1cb477155b1ab62269a8cdc9a300e6466ab2fca3f0f6548f691e87e0a7334e64920508da11a26a29a3d1db2e254a6e6cd9337253547462538fd524213d5e3ec8f570fc15e462c8859728d95b96371852ab117266c44b91a4aa4726a41ed8339238541162189044a17b10c485e58a5933612c48a05253934e0cb4a2d9252a587044483356f193324fd438c84ef14564a1a838c99d091a41c2bc3d35f2f0e567ab69c5fd0be63ee4b69899eaef306b4b6cc9a117c25b62adcc5d10e56514ca7a580f933a0494c074eada1e63e348d04e7d9cfa3a9c75689b49daf46b439581d29deb10c44d45189ae964ab2745d453134159f64d4967d1da22692b9ccbf723b65ce2921d0c72a754fbe4d08ff7226e24f449195789d2726ac8d390bab14f50a4a385799a2525e6281ac929125a5212924d24913524cbc76889a4a3bf01247d85249935626944d4924923be268c4d386f70dc640d48ef89a3134e1d7448c89a11282629c2dd88a52219629e37b91df13461b8c4d389a11282479409889a90a4226648bc89190eba629c0ef833924920f74b3a8f8b0f12412477687b5251642747da826323ce52648d38e93244650dc0ec92e327de07b40fd9201248644540ae8e8aa06b266c4d08941298a47944d189a106725dac3ae899930f606cc0da9035231144fe129906e9d17109c7455249a492266c294913f1332477c4d189ab13520ce44d386f70dc626844a094c523ca4bb44d38941134a3bd40d981b528ea4e1484e89190eba44a4a95910d0b763b5cadc5179934a094cb8f5249a27e26648ef89a3135626a419c89a70dee1b8cc3d89a1036606d44a09035298a47943ae9189934a4e1448c909d0f124124a9587b8a27f26ac4d4852113362694c1bd83725e5400689192aaac8f26ac8d38fc69e1f3e4c9c84ed1b06e26aabbdc6c32ef540d61dd90352d355dee82c8ff6a3bf26a44d291df133214844cd92f3306e26aa7b7ca3f0f6d477e4d589a5135260dca37567d934a432cbe6831105ee59f271ec9a109d2558271bc9a504ba56dac1bc33904c2098c8d392ecab1f062c083815aa90f1fb4a435869b0d22692b27c9a70b86246c7a550639356106c1969062a51b2664946925f1f6a593a965cd071a424cb4b0893352596563aa59c1cf235a52ca72bd6091f37436469853b78bf64eda9c0c79327013f1e4d58fc7225549664d3832d134e3e047979258ac773ea408986aea77326749dc9228aadb3da42588ffa9d2f3da474b87d8acef59dc3dc5417861e482ab81d7030bfa181c4cf899d2e520edc84c89a3134a505c20d89aaa82f0bdca0b5703ae06268a84cc99d020e062c91d5703934a0bdc2fe899d076e239c48097290c0e267c0c78e3924765c0c0829099083626aa84cd0992ada0c3c945556d820a079c0f489a5076e3efc1e9956d00de0a2c9c295531c8a0a8cb1d509985ee4264936806f044e4e147228f7caadb0bdcab69299215a0d4c7cd87ef1cae1ee43da8a1b24f5485e26f84f5242d5a6e09494d2af2f5614bcb5543aa86583c4ce575f9d923b1ca7e963913353fd629084eb110e160c24687110ab5533eb28870b03a15b1e18896c6a02340445dc93332b162e445c789ed17753f964cc8fb51fc93c9ea038f269ddb0bec77652db91464b6ac42d8851349627ec4f89a0a5034a044d152ebab0e4baa9a0d341299d604e8cf9812ab0f561c7fa57fdab0e5ff28c6cec323194f0675a93c0a8833b2ca204ee59dca2682c02d80513495e0ebc189a6a67f250499f4ebf9d7e5d7a9e1ceb527853dce7b9969aab9357244d44f2d9e423cb2c3ed87d133146968d2899ab0d761ac4d257d386725f4ac4ec605313940be8178998a5db4bb44d558a1b142268ab60c72d2d8152060da9480a9eb53d435b521da35a4872908d211133551e612f9478ace3201cb3856dd900e5b72878ce2d21e1444ea959112a343468469352c5a58a47c27cccf9930ed495692a98369c7738ec71b959e9c83390471e959ea72726a475491c0a7df266497185c327de267472f93929d9f3b3c7bf4efd9df63bf437086f5254d54fe2f9915aaa83)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x30c0649665133e54dcc4787891eda12c4afa87d920921f9c8b6909b09ee160c27492832fe640c441b90fab1274aacc4991230fce1d5cae092e326813f2e4ce9585160e0becba691a7049e4e3a85ac70b09de2504a2058df972261dcb9c984731be2e8c97b90b5163e60647e592f31c925de458f973929fa40540e593c09f9761dc8d397792e72611c5c898df17464bdc87489a1216a2c7cc0c94fd202a267471a98db2fce3cd2c49d2ab224659829e0d0eb24af02747d84f3597722eec8f5866703563cd4a168f6d1c7651d49798789134a3e2c71993851d02495c18893c0a4af26943859537134e4a3c92b896712d2453cc498317085a5bf495589a3224613bc7e55257934e181c385872b2a6e1c0c48381cb0a6255ec49085d124ae5cd48834fcbacc259bc4369724a7831e249e089a50c0e1c2c8cc8fcb09c25584a1850b5b0ee5de4b9c98471722637c5d192f721d22674a168e3b13421cac5dc8bbb23d6199c7b68e4131b65f9ca9b89a5216a181c979878d2dce1e34303872b17722eec8f58667285a3db47208e3b2a6e3e1412f8255096258b4b7189a7303e46644b389690a4e13f495c95f5297e58942c087e722da41d4aad8f092fe640c4949959aadcf469c7c58e8304b6093cb5f962d2dc659d44d3981f12ce25a4b73857325715b9e258872b17722eec33395f52c4a1f9c8b6907509ee5fcc81885812b363c24949ce9107324b044a39292a5734b7c44b8567112626dc21891132dbe50c495c89a2adc71cac303962d096238ecb7192df112e10c4b73955b046642a4a8256e38e56181cb1684b12bea52fcb12916d2ab63e3c27b90312dc542a676497f2a16b269485a92f29ee71fac3f48f7321524e0a71ace2d1c6a469ac6fc9a531be637412f825b234d6376c3b9739308e2e444ce93e721d263744cc8b092e1212c4bf398db2ef206b4c6f86070f1a1caca9b9217036606d437287011342555487081b3036a55544d087010dca072c0e4878d0e562674a9b8f85009a391c73a92df0ae6225cb7e93e9134610c495598571ece453c889912305fa4794a7790492b7e39447529841134d39d6258872b133a41a4afa955b0fde45b49ec974b21fa39d4b568311056a56549b493cb247d43868d38e831d0243840d9914f0dca072c0e481b50e562674a9b92df0ae6225c88996fd2aea4a2c9f489a300fa030417e843125563bdc7b392c122463a948f2967320920624728810f134e43fca4650e1abea521c3f3916d27b245bcb30916121c241242e78f22a42f61dcb9c98472ef2637c5c8899d27ce43a4c6e899916125c240d698db2fce181c3c6872b133a54dc0d981b5039226849c28907303e248448e8913134e426471c921725be15cc44b889311324fa4a4284312fee01f4af88f8f2aea4f4ca775217934212c4a9b90692bea556c8b693d92e9643f47978f8f20924fa4863831127a55ab6afa872b22da4f6425890690a061d9cc4d88452d5a485c73d58df934a0c448e353cda2de5312bebc6bd22da5f5a85ac26104c6469ac6ed8dd30ee5de4b9c9847035a636cbf390b531ba61dcbbc9739308e06b4c6d97e72a6e1cac0e490c727d24f344d0870b0e56431c9f49537086261b4979878d256a448cb1e91d72ec2213c32086aea79b268438589a508624bcc7f7807d0f1a4a2ca9592b5224658f49e690492b8254f472892e31242637c9a053cd93465444b7a89a7279a50c285ac72b134a181ca9b81b3036a07240e589a10e1646d494590770f124e14c4e90b52a561c2c4ce804d1c8e522406b85210b16027474a91ff206e268c27082f52332269c85b8fa1279e10b4b3950b5aaea42d44d09457036a06cc86998e12ec2140c8ce58e18f1a513c4d093e92a6e475cbb086410d5e5d2c41992b51f06448cb929113216e50c44d358dfa15a394ac6ec3111349475e3c48e7aa16b58f48b79428ad4b1e24a3854efa9de097c3c696a4b1b7636cbf3892f2b265ce4c2393092b0a2c7c5848b07134a54dc39681ad13421c2c85a98cb11ca51d48eb953d13460bdcc2b58dbaef224bcac958cbb196268285ac9a10e1606b439695372d82238ca3a91d731962694a9e89a305ee615ac65d63d22de50ca8ebc9a513421c2c39683112dfa268cb1184ef22de475ac47c9a5062a623a717d02d240e08cc87e58d7862226929b4d36931a3036403e80d6a9534124bebd7d729515f9ebf398d1133e564cb9c98d7308d56be4cf81132b5d3a2e48c85212a6e1cb42c085850a7e14ec2a0854321ca3a2c7fb58d7933a4c2458e9585160e53bc3c68b0931ae0cb44d458d7934a0c44c6b58d1b1a25de4c3b9585160e2c244d4832d2fce38bc3c498cb31af269cc6b941d216963464d48339065a269c9da878931a1597eb1b87ed0912597ac6cc753244d5f9e8d3833d13515de661097792fcd635e4d089a72a6e51d4a0e98d7134613a435f89192e863fdac6bc9a1134e4ed44d29475283a4a2ca9589a31232250479358d5934a4e148e358d3975a6082c51c99b2cea628c7bf58d1923224bcc0358cf934a555417d909ca0335de480c5227a44e269ac66d3b5213a0ea44979806ae7326845f09707035a5ce2c65c99d18425f9cbbc98772612561458f8b1d160e03249924fbf93463efc93858c980de499aaa6c1ad2a99500e17e9402ad93079c07896c8ae37498472f971aac83) (ReplayFast.packedGroup 6 0x4c24c22562dac5a267ab68c03b02720954b685135a6124c12883cbf117da47327accbf723b66312748d30b17e24c52ac7c3c32b1d527e5f88c03293d624e4cd8b1f29fa3ecaa81cbf726164c4c98a91db17c62fbaae8d5d1033a067cc1d502384aa408a834c1df205d50f6ab5899aa5d34ba4a1e53cb99823324ad44e639666166c598502385ee093c0209022abf7360499496112bf64d42b51d6a31339482e102842f2415508e1de923a9c67269417a928a9c6b41247b794a89d13269418895529e7f614c4d2568b8b42167474d556b911243aaa8bd35f2d563a6a94ec439241549164cf83e5022656bc100805324895d964a09764a28f344ca3e4f49acae364c6cd8f48b09361244d551278916449abd6d7ad13553e6e67f89a326de3e6aa5cc67b0e0a52e2bc3c4ed0d7e2184941567b86560984111967a9c77268427694369e0326642468f00ab8b368c6d288db2b8a2ee45dd8e3b2f0e3c644ce866b1ef74f9c4cf548b8fda522a978d02725e14d9e4b48967226d437676889a89cb7266c03e8e5b21b95d5638584ef2ea9461e45189a122525bcc8c3541fb022507cafb93669ee30c841f0920aab5f267c02983e52b5d58de4439636a7732494a36561f8ea63dfa88dc2df05ba59caabed3332022562c9828ba32afa2e3aa8ec253075958c6b18951ca9cb539488d5699ad3228ccb0f4eb5933a3ae475a8925090e4ee27bbd6510e1207528fbc99b062247da7bccf791eee3dc47bd91472539558e7659562a85b5a041ee981eae9f221cb205121a48a3f22abac26f2139612619c8f46a25f1e34897529bab964a6ac18d83117221c644d05831aca2562c7cc93092b0a2c74583854d0a8214dc2a489a5135660c44ce959313421c2c38b871f30922e8c5d698212aea267489081b3036a5d3a890d309163a1c2cac28b072ca20754aa880c32e9e499c0509444aaeb0c44aba899d26122c74ac99121062212c45dd8bb90cda50b47b69585160e06cc0da951726122c7418884b10e666124ac28b071f1624bc3c496bf2ad63dfc27e858111262264a0e94752d15545e7be93250186545c3c69555125e3cfc4d48f8f08623a22abad4cf03aa554409780c32aea615c05092669d133a24acf574fa6122c74869974eac1f604c88c9780aaeb4484aba89a8b0631c644d0512189621cccc6d50df8262437abf3c99f174647e4c69529f9e266092877c9190ea643ba790cf2b1e424a7ac2ec9a1127a53129f8c9a112824fc285cd0b9133d5ce64d2952b288961460f79850af2f5e5c97751a19332269c443875d275e4a14a0d8f82a39326ac19e91c8a7e3268434293f0a2fb45f48d05891b122349a98fc1e1078a5b2a98dd31b263e57dc6665599ab32266ac1cc9a130722c7498498772e72611cbbc985d2fce2e444ce9121161260c497b8ba32c1e38d4a3c89a49c6b583c71a91a71c66508c86989a4a84752acb07c78930722c7498498772e72611c497985d17222674bf3977922422c24b07975f1666266c39894230aba15849f490492be9508ec1c8b1d261261dcbbc81c9039a06d40d689a50f125ce4c23892f13362e444ce97e730ba4484584960f16662cc42cb975f0e6254dca118e6327962694258975f1662554c96f94a3242641a43f390492ab66034a09974b2a054f2e4d193cb25be1594889928b27d2025cc30989323754f2e3c4892f09625d7c598873120d257d49e5955b0fce4124c0694132e960ae47468e911dee493ac49c9211ce144864cd87312a6e1484385957303be26940d681cd12ce25a42589215125e1e24a3a91210e1613bc443918d312610c44d451219346554c96f94a322424834b2687e7209241d429d97271eb2504aa81c2c52a05623e5f08f12b07360e44d44e4ba5be6352c6fd58525ed60e6c1c98df16125614c3b81cd2ef160e6c6f98391c964bcac1cd1a731be2674c1c988f220e1e2489a8125133d441ec6f9877039a5de289ad309163e3e2cb948733125e12c40929135220e454c7d493c5259a10c47425839b1be4bcc7259839163e4c24c3b97391722637cc23817117464bdc874899d13426064a7e90152ef25a0473397e71e6a469ac1cd8df133a60e4c6f988f1d0160e609791a69d033e2c4ce97292d0206b40e681252ef25afcc3b958516122c1c8a98789278a4b7c966941d1d0260e29e2c99f09621ccc9e293bab1bf637c4d058db8a06225c2c058dfb1be56145838b0926122c7cc6d8b912b1626744d296892ca21c2c38f87170a9a15042a491032c8a074cbbc899f174603240d981b509622eb4bf998210ae6224c44c92cd17722eec7b6942d2dfa1e34a23955523d65a2ab44d8df2b0a2c1c9848b1f133a5a2439992b1133d5a26c6f9585160e26945849309163e636cbf38b912b162674a9b968931be26947e58789133a6124ac28b0716124c2458f97e72a6e072421898d721d65bf4a9589a309de4634c495689933e2e8c2588bad2d12267ca9b92df0ae6225c2b3856d259a5bf43c689a3086243ac27791b5222602942ad84892cca268c277878d2a6e624ab32d66503a64fa4a2398cb312e4124c3f5689afe614849e283112d12267c25885030b0214ec95187e70ec61e24b8252a38b0a54dc88f945325455a26218878930da41a43ee955b20925a2415a90c726a95a2e4d1968b1e7d4a8e89292a2afe75de4c1081df03a6)) (q (ReplayFast.packedGroup 6 0x51fea3f89a6ad6b266c0fc96b49c5f38bc4d45015a246630ab83d385265d58a6b14899caf9f17c4be756298e1258a2ab3c1b52acd429e09d94d2ab4b56944cc4f019e02429a887d52b05e6443a883ccb7200d492e8d6872d039d49464d492511422492aa75c72d29d541a68348998a3d34bbc8f68e3f30294fde8918fc6a54f2664953922327ee40da964d80117762ee44cd8b1d259247a28e8c3bb2a39596668996589f335c8cafb976eaf775614bf38b90afd32e8cbf45773a91e5dccafbd5f7199150be277942ea34726ac21b985aa3d36004a8f900ead070ccc1d65229933a249491451df9336036c8ef57718f9e1f243dc5585ab0a6084bb8968331bd4b460fc81ceaa5333f44d18d932a514486890899ea46348c44ce92d1049a1e3417d91e914724a2c96f973b1336468c96891e92e760bec94592df135210ccbdd912d246226747cc91d0a347468c497873109624f549dd51a3a7aa267a88dd11b13413e664cd873109623bf28e8d3d5133d4b5e65a91ed22993ebe3708faf2ce95eae8a991ed174a58d288dd1db2dd556ae4ce83c32b5547a691892d123d2181c4ce93d5133d3f264cf8fc91dde080c88d9390a3d348c44ce89a908665eec95693b523d24f544cf502baca240aa918c9a105f6094c96889a908665eec95693b52dee269c8df928b25be259c3c696d322b6246c494892d2256448caaa964f2246269c2e192310e125eac33d916120663d8496b92671336431c8e857ab8cf63d928bcc99b24c602c4290858b2ecd456eb7b92ad134e4ed48ad52d1aaaa5eec96792d1134641648bc92bf27aa59444ce94372f5545e64cf89a908665eec8bc89a92f763e649da903e9f331e3412997bb27e624bc48c8908a2f35bdc4d3580ba24644aaac7c9a127025bcc7bf85bb25794b16b048ead1a61537e4cd8b1d2a9e5622af3d8211f9e4c22a4fc2f72a56532aa1ed1ed1f9e4bba7c0d3911f020654b515449924a512277fc4ed09ee3bfca1e9764ab874aac4d091230b86570aa81c71920e160de4d2983713555646ac89452a0cb268427789412f4d54e6a9c93a6b12b2ffcbe85309a6126084bb896832c695fa689a8bad2ee25f9cb6ccb912c695bfeb7f89a29d23269c4ce96792c3647c624391289ef7403cc008b9123f23dec5c756ff8eba2504b7f976aa53f4c3c94f4e85a026627c98a8f591d095f5e35f97d69f6744d47d9577399ca5dca80ecce520395dbe672976ea637338c80e5655acaa4c6a740d655199d55feabf931ab0ef300c60d5011a0222fba75fd01117e14c2e808930aa6674ccc5f7589fa6662fc2809d3332615550eaa19012a5df550c977500faa862fb2ac2d585201d4c16ac29304a6134c2480758199d8e6062be4c8b72f913bf677c8efcabab57544d54e9780a23a5aadcc6832b71561eac3989eb11362244d555efabde2682905c31d24155d96bb289a2a78706d40ec512f84ba44bab4cd699133d4de69bc8998aecf5d9c4cd578789f65e1a7bcc59f1ef15396a728998a63f0c0498f4eb99d724f0a75dcebb1d7d62763c5989caac73b0cab1539d9fde4e74c3b899d1356247c5c7958b26663a043728b1d261247c47488bf128ea5b6481484372e3a4ed489689a71d3a593c2e186ff0df25fa2b6ccf592db262529ced8771d021b94b14899d1356247c4d282fb0df21bfc3788789125e3fbc4cd952f2f9a093c12a928b319a51d4bea94a3273a5d2c84d5877935261dc4cf892f1d021bfc4d597d3134a41941278255234e4bb2832c9a505f64272c3bd87720ca3a0437286ff13563cd49ea8b1d26124c149999503293e26ac4d293d51e6a2c7498493052666540c48f82fb20ca123409281df00823a0437286ff0de21c041e18be117de579c8f894df024a077c0b2947503b1537e0ad92e30c5e18dc32c863529be40f43c6904929464a2aa4fc9a71352527c4d5891f091a4d4c96281b3067e4bb2962c9a51e6a266cab48637207a094caaa8f872331527e8f88bf117c2579ac3bcb912b164ccc4d58f3527aa2c74a81930930ee2fc45f095e6a0cb26a45849585260a4ccc4d58e8127aa540c5fb90650df21b94a4f81df134a40bc82c89ab1e6a2c744cd8b092b0a4c140928041258a3ecc8ec98612b1e269c2e195e9224651d47e3549fa93e5b64c4a55e79e262fac98b989520324e2caf355578b86555a740ce81301645e47cc906596125614982933330ee2fc474889ab27aa3d64b6c98949f33602c8bc8e8116125614982933313561c247cc93d50bfa2fdca819775249241948f8949f2db262527ccd179301626ac79a899aa2f345e47408b092b0a2e3c5d2930526663e64748899d1fde468c8839707312945e64ce917920c9602e7408b092b0a4c149998ba3175a4b145f88e91133e2f8478998952e0e602c7f78b1d202a38fcbaf9815308e4bdc8745847933e54bc83252f797224bdaa07c5f1281e4d4a740cfef1d013cd6a3a987a9d0326ac58e930913363a0479a870b28ea611c33d955cb08f4e94982933323e23a444ce9847308a4f54ba24e819e6a1c2c4cf86072fc13cd62908fef13356066a0785bd0c5d5d16ba29894a3472c24ac291a2b0b30c44c2c529fa62a4a7a86fc1df21bd55f6abe8c211d222fc47e8982517c23c4a742d8251fa14a7e94f8fd0a2a724bc8a858459722562c999899d133e564cc3d9107163a) (q (ReplayFast.packedGroup 6 0x4e264d184e5271242029a4d2951e963d92c64c12923a14e8e13193a29efb4bb49da8431301619ec7be92ed276a42f44cc833f1f8e37746bf98c926924f9c48c92ed276a1e2485e98070c9236cc4cc8fc71bba10c4c058ea927d64b8c2dd8d9324320104be181df272948665849305174a2eb4c10989f27d62e44c6f9801239a1d748099315123232b498c92192ad61f1c3dc521993361cb490c84ad0f8e1f447288817271252da90cccfd133632b4bfa8f5512321d74a0d91db1afe10c46898d3d2b6233048e587d30f8e24b425393211ca2442c8628885264e58445f096672fa25d1468f8d352c5e572ca318da32a8a236477f9218b193268c67f82f73192266417b9856b19363246568b09260a24643c498070c922e945d693e730422f845f5989f1e2610648ed8db313362c2498290130c922e945d693e73042627c98a931913320bdc86c8d131a7a530c9458cc1060e0c3c8e584a72642364c86293272c225b24a3195cb27aa58bc5fb8d3517fe347cbe897449efb267438485c31e063a62967c11325da0cfc9da8fc7239210c4c0592cf1efa3e14be582f722425ef41018eef1e165b3abe5c99d0e12170c74c92032f953b4e7be8039236d5b26b648998a43352c490c5349a7ce476c48c92ed276a1e2485e98070c922e946d98999067e3f1c6ee8d7f26923b4c48c92ed276a1e2485e98070c9236cc7e38ddd0862602c3ae93eb1b264d642b5956b300a3f9a9acd3b52fea3aa42dd93592d021e244cc82f70832105414b927b0f8e1f449e398572aa6266c183830f2cea59cc9d388171ca240bcbe182691cfe42c44da535999fa19245d293eb1eaa4b8c48c875d1da619ec8ed8d7f0f12266c58e96750a4e157c599935916124c145d693e73042627c5c898df30024734809931525ca5f4498b8d3d13320cfcbe191b520c260ac9188041060e0c3c6608bf723964e545f0932125d65f7c0f481e7218a3e5465b95d72fdd4d663e387d1125a129ca9c87b9287245cc7f2881526b214b4b728ff6a693268c67f82f708322f847449349319232b29a4cb09260a404c5d69821313e4c54789931917d64364689899913362c742af8d3d2986554c5998cc1060e0c3cac491cb094e4c84b338d93218a5f4499397452c22347c69a962f2b965b24a3158c9a78e554cc67826b00de6324153926aad933c64b6495d69fcf50243d88fe726923f92ad8d41b2e7253dca0495152b6142c68589246b0b706b4c2d905d123226a408981f321e21e2481490bd276a601a8bac4331e8e4e5c03f91752ef6499a90fd77b0381616e4d389a90866616a878cf692d02192489053419e325f62867d62f2b965184a3196091e36433a92acda322920da492a4e99934e26742fe891b0b86593c74c4f4da9ba52a2b1bd6370ea255eab92c887086213bc19692d52ab2448c911966125c61d5cb928f4d2681399673290f09fbf60e4c54581bb07232d288bd117270a4e8ac2cd859133555d67b48fa90c82496ab98d667223558067dc81292451507ea0f8d06a06f286ca365257975a579aad2cec92b495d3612695b6a61b1f1c3eb930cab5b267431a95ac9e7f1b9c79f57dbae26471468451378e1644dc9f7916109d216fc8244e6da15a08b4b3b5083b0224072780c88d05ee3c029a8c91922522412ac0cd071a6a346cac18d312b024d42ba2c7c70fae5d12986ccd7261938ce7c18f932b695226a4490f2a82310b418b9410aee732d4bb957ebb0025fac8075183895a5ed2a44c67131213b6676e8ed92459482e9c097b49db7266c79780e91fa53cfe39686eb1ed246b43228f3f13463b6c82e878912321bc44d589a9086226944cd83112a1a4484905948925e604947689183021e38cc945908321ce458cb6f82ed031a4ed41598e6ca0bb26742e1905c9db7269c79f8edaa61b3304c214edb934654444d453ef8e163fdc9b393eea327259c8c9555988620cb49554f3f8e5a221c4d486450e163da479f89411232556476d930d216a58f4a18530d9ed246b44d2864513523cfc48c9559261a26744438edb1282266c18897db09de1c2cba689ab24ae4e5c81b96012e623e4c9c890e702465554aba981aaab326948d6899b06225f6c29285230dda1ba489491632ab24e1483b4f3f934a3da48d6899b06225f6c44389a909de191438589a71e7e26743778edb1356544492b843121fe0cb4955903722465804b9893912e4a439c42e88731fbe5ef2b00c99b00fa580490f4f3f934a266c1888887135213bc8d6870b1ed212342fe891f261a1bb479f8fb1210626ac92b84310f1243fc1969287215e241c075951aaee73a04bb955ed8b7a5a8a986c48d1336221c9fa930d2bd9495e4cd925721d547ae5f091eca597268c67f92ca9d433cbc75055fd89d257f2914d22913395fce21891652f5948a62e192289db73b6c76c95ecad13170c991574599ae33047825845935610c419c92aaaabb26a42189397249d48963869224a05726844a08ff7230240ac95250e9afd24b265d1899f163a2664583954f2b124b2294dc999160e553c7d952c5a58a3612a94cd93263654a468f90d9265234d4b08962f25354bde21684271369552e69b8d311ffa5604aa550ff93520cb487f5847865a35fa869c60d120962ee7ac8be31e2548264cd89a5061a4824c5d90d2abdb1c2caf6575788365d5a71ece3d1341) (ReplayFast.packedGroup 6 0x268cc3c98590962129c4d484311efa3da46ee90b71afe4d048678db2a683344c4d190d919fe2c24982901327ce2e945d69821313e4c546568f5926324064abf90c5264e34f4b088999134a0bdc8e58d93135251146609701291e347c0e581251a6a439cb17818f2681433e4d28ed128dd5af67be81ad1efa3b54c2c98790eba2504256953713321cb4b5e90cf134a26a4768932ea19f433c7f29387134a26a476897cc9fcb1d744a08789123212c425684a72c7e39447f287c722da12649a5979911f260fca0d8f270b763fac80d579992821e2448c890f2f32229427284fd27525172b5ecf7d1352269476a843130b261e4584930520264f9c2588ba5175a6084c4f9315195a3d6498c90192afe1cb46ee875d1282246450f84ad094e344c69e8d932a6e26646d996bd1efa269476a985930f21e2425684a7135210c4a9b8999065a55641a8835906aa3dac73494372a5639443e3916d310e4fc48cc5437933207248d386e500724cc4a4c94369cd31d743c489191cd2241c9a887b5125224b42728fb522e640aab5ecd7f219e60e465a8e811f325af467e82f721d655d49da97d322c6530c49689672daa62a2abac99905ee25046c989a92a6e4aac14a828f1dee53dcc5495451e32479480d818f007e59447d495751cb24232b5ecd7f0eba25048e58cad1a7a26a48679839196a5dcc68f932d2c225af4c08930d19925f4caea8cc0a8bb3fac35c508da11a5ef2c3ccf7d28ea2662867d1872c355b564a0872d1b463694b02954511b24794a19901b29621b84b6a56bd9b26341cb5e8d1b219d61664d28d131daa34f46c98f7d16124c1480989991ed2266c58f989330b243ac3c495e717ee3a24979952b05f6627c8ed98c5134633f4b1f8e51281632b498a90191d9a3ed43e387ef0f9645b48e593192afe61e466090c528ba3c64b809327291e347c69a962f1f5643746ee8db322a246649f8946311763fea76acf7d0bfa18fcac98b09260a627c9f38b91174a637cc0091cd203260e43068ed527a2460c67f9703195a5dcc8099315262e59548628999196a18346ee872d0f12460c4d18a1f094e04ac51c863f1a7a26946c989a92a6e3da4a888d7f25ae52b40dd81b92d2241f46d9818f1e324b2aa56c9a32a2235fc6ee8789123234f4a56942910965154b24919ea95b55149658db3295a23ec479984528e2448cc4058a7add2629ac40cf2d27594b5e8e5981125ae3324a568cc0ae073df4a3a8998ad234e8cb48939aa7a3344c76a8f7d0bfa60e458493050c7e564cc4f93e717222e94c6f9801239a404c98a9019262e59540958a391a7a26946c989a913323da48ed93d11a263b542538f7d0bfa60e458493050c7e564cc4f93e717222e94c6f9801239a404c98a9019262e59540958a391a7a364c4d4953713323da4b818f7d28ea2662b81ccad0f12472c65a8e811f323774b8181bb036206bc0dc988120fa41540c78db325ae3c6498d96931fce48ec6bf57038eba1e2448c89410e5a26a421884a7025628e42fe9703295a0ce41ee88fb11e6571cbfa941b1e8a3e0c7c7900d20355c0e6ee91cb0e5a26a42188d13094e34f46d992d726363f9c67e95111afe54a46d195451e32406c0c795751dee0d9414a92aaa7a3268c67f82f721b243148759327163a472c9e88f7d28ea26629e8ccad196a5dcc68f8d352c5e3eac9e894ad07ba5c0c660956d27c635fc6648bf72b9660446cd9147267658246c28d971b5a37747a497a117c24dcc6d3936d1e365d048e253d19a7a1e246d992d7228e3774acb5417aca2531291dd51119f940367d4900d2ae9571e4d289a9308a0f7419c8431251e0edc7d0835106b2571c91d815d282e61acb3952d7a39660449868cc9307a33047c396c99c6262027f3cd131a3e4cb46ee8d931352605c683937f2ab2346cacb835906aa34c491d818f28b93b562fe863f1daa26644d2899b21d63a24a9582fb0f12268cb1f8e510f3a1e8c7f34ffb9afe572a80dc6bf20355d16b1797d99bba5f62c13d657304d3d9658489992c6a400c5d297b730c1633e7c392ed067e633a734c7bd0f8e607aa75d4eb13354d4e48d93529c833904c3058c987ba0ce4c644f7d9efa26a27e2c709124a170c9a4553597c254d27becf7d13495d06c3097dea6a71c242fe93529ff34ed49564f7d9efa0cb4976573b89ca4b3c42e8eb6a59f1394403927eb00f267438485c31e063a627becf7d123210c43c492ed217a602c9da9807259e1d74c1f85bb0f8e460c4cd956b2e763fe28c1d38123054b3e5849305123226647be92ed276a1e2485e98070c922e945d696811b660cfc218980b2256377433d91db20263da44d18cff05ee10649678be117ee4ccc9898f592e8225a44b38d3d298651bc945985705620c1c187899b163a24a42538fc50e5a579c6c98e692aaa2fac6568bff26325a9c8628f6519fe2c2498293331eb22fdc3248ba5175a579c5f58bff2fa25d1425389a32d0235fc4cc8f6927ce3fecb6492d716662cc4c30856327a23c7a96bd2cb2b124b5c9864f659eca2672ba0cf6913323df448c92ed276a1e2485e98072d0219244d184312256105420c833f23925d0448290d3133a4fe4c3d899a9ecb1c242e1964f1eca3a729fcc12b13320bdc33d850327f2212cbf8933d25154fe6a2a919f2cea3e1c9fc81df1da53df621896f71ef9)))) (q (q (ReplayFast.packedGroup 6 0x26749f38789291a607c4978ba531be60045ff97d12e0233f4a4789a320264c4c98c93212e4626644d58db3024a61ecab59839281632d466498111a7a3f9a898c99b163a59d409294b92eea4bb438681cb30722f848989185196a3324c088d071a36552c9b691c52fbe38fc73198611c7216fcc609220ae3726944cc89ab133a26a421882fb00825c6c4cc899d134a26ac4d48431273a077c732902328dd5c6e4d390ff22ca077cb8d97bd1cb25bda9cec999133a01049ce89a505f619eca468b912b162c24ac2989f1eb226ac9f389a90862364c8ed8bf7198237746d989a319fa2504c218999133a2694b6889aab087266c58e81df2932610c092914b303e24bc5d298df30022ffcbe88be1275247b48a696551efa431469e9475302e4ab4ad48e552fbe39c4c30567fa5c659fc78795f2b08726644ce804105f626ac4d4843121fe0f0c8b2971b272a5ef41ac8e591ec552365c8958b16125614c4f8f5913562fdc8ed9013262626749f389a9198237746d98d130c0e2e94c6f980117fe5f4498b948d308632b48e596a72e025c8c78a948d21b2344c5c8958b16125614c4f8f5923b62fdc4ce93e70c0e2e94c6f980117fe5f446609843195a5c048099313262e5a9c8e59723264e37746d992e117c247b48a68d3d28f93c564d38d81212a106c7b19839196a3324c088d3d2a514b865c8958b16125614c4f8f5923b62fdc4ce93e70c0e2e94c6f980117fe5f446609843195a5c048099313262e5a9c4d28999291a0bdc4d48d930cf637746d98d1312824b844a098430cf61b7cbc952e193361cb469e86fd0dbe631c0ef8d7f1d9a554c5f091e525be47b4906914d26f64014b495843935626a44ce89a5291a2664218946f03be399481157779982472cbbb548d9722562c5849585313e3d645fb91db20264c4c4ce93e70c0e2e94c6f980117fe5f4498b89ab135210c46ee8db319fa523465691cb308633f45c8958b16125614c4f8f5917ee26749f38607174a637cc008bff23b6404c98997d1262e523465696a7218a472c6609701291e268c4cc89a91b2637746d98d3d25c226ac4ce89a908620cb40ef92b52dee0d541ac835126623c52970d8173022332465a914d17c247b2c21c9a71b02425469e984330725bdabc9d1e5298a55acbc9548d933a04ac4cc89a5135626a4218948d1332267402089a505f6268c09589ab135210c44a092e113361cb437e86df03be51d4a4c8ecd2516397c93092ad319e510496f93b5233e48343aa967f1e1e5cfaa46c9a721fe077cb8d52e193325b444d54f7d99823e547be547d99825c0467f8d131efa32d468f8cc91a6a565ca3e91cb3021426684c92e09f87031cb6f52c393520cc496150678b425392bfbc6072fc138e69b0899d03be049471c872d13523cbcbfb90672e963f0ca4694151efd619e4d4832d238552369b0899d03be049471c89a91e5e52348338f931f52619a726c99b009239347d853799332077c9bc94ff2b695436a8691c4ae7f5cfcc2f55a9996e3324ad456d183be0494b68925d049e5d42915d1cb2eed5ade18896deb087330468996a72e02431465a98432a514e664d1899d00824e62b8dc99d13320bec02083c32e3554365f097dea13326a484c89211caa54349b05563981a558c60551879d823b0c7f952cf934640e49674ecdab5a26aa7bed1cb291d61e68ed8bf730022ffc8a68be123d9401e65696d7200e4072b2cd6592c115c464d18cff21b25c42ad6d5ad1ebe61e4ad696bd1efa54dc4cc899d0e122694a6189a30bfa59e47da8ecd1236170ca3487d5230d56b64cc96bd134a3df47b495ad2d6e268ca37826104c6469aad6c9992d7a267438489a51efa170c48d95ad0bfa59e47da8ecd245651a4a9b8f6930f2287c4d4918713460bdc0e581c9039a498c72f950b21ce4164c1496971f015ade4ce87090b862694b5b899b2a5e1e2448d85fd245651a44a0875d273e437447888f92f9a51247958f45237a3ada9cfc99d0bfa59e47da8709273e149c0da81b3027626a4748938508620ce4c2293a12bb15adea9789a52a6e43ac744952b13465adc7285697aac25a5aa26d39f0a4e4d428c3c9a9086217f448d89990e121e242e189411d52570c8c38ee5257a5134b5b90591f46459ca2488d512ce25a47a889b722e245cc93b859b05f6497ac3cd6bd133a26944cc87090b863df4a9b899b21d63a24a9582fb13465adc72853a3b13e623c80c52a192823c6caa2903925413b56796933eb17f259c4b498bead7b3df40d696bd1efa26944d189991ed251bc76a93a304c2469a76acf691efa5af44d18cff1daa129c2589879195a460c58e91cb27ce2c249828ba5175a6084c4f8f5920322664a618cc12e02523c8099315263255fc86291db17ee269417b8d3d1b2626a4a9b8db31bba2f845f58bff2a2235fc0e5812521ce062c0c78f19259660446648cb530724534384950723da4164ac491d930c1460e4cc89a505ee43aac3ccf7d28ea266276ac999134a5af44d182f721d6266ab5ec9412d7a3b544d289a91efa54dc48c875d30f2460c2dd88a52c423aa4466910d1f520e2cc2c953321ba4cbac3cd8792d7a3b544cc938913356166b409066a71326943c4956b25e63a24b1f8e511d9a1f1c86e9199100e4e22c3ccf7d28ea2662ae6d0c52ee64ca4b0895ccad7b3df40d689992d7a) (q (ReplayFast.packedGroup 6 0x1e243ae8ea92c2a411c97695c31332072471d94c520b24ee48de8f0cae3f170c4d584311cca1c2433d899928ea5c7c97696f72aaa4ed48199069300d5c6e4d589a9086219ec4ce89a52e361c2c09290530f12570482991cb195a26944d5971b17ee476c5c8958b20264c4c4ce93e7135210c46c9867b198237746d9979321b2631c6bf8be11c7a4ccc7ac9319264234f4bfb8d3d1982472c8ed8b912b16404c9898cad26324c845f08919135210c46c98311209e5bf49459005160e2234ac296ed17d653745ff980b2fa23f7abfbc99b163a1484396930917d62ffcbe897f712d2259c51c9605315260e48a68ff92f555fde68991cb19822fdc8ed958b20264c4c65693331eb24c64990930917d62ffcbe897012e464c9c48c87890e16364cbfb8ba52c6a47b48a6969328fa3c6cbc455c1934e43fcc6395592dee268c89181c909de221cae08f252c7a5c949719789231a48e44cd93910622396ab02cda31b4a581478d90052a8a236c46c94e30592129cbd2972d258d5e4e48c87890e1619ec4d190b512825e4cbc4899b1d923bfc2909768a0a726944d5971b135210c482989a52e3626acc2989a9086239943858bf723b62e44ac59013262619ec6608db32b2e2f8471e93331eb23fbc4cd8b1d2a9e1cb49848beb17fe5f4498b934f27ee53148da87892f4a3b14bd98ff32a8a2e9499089ab135210c45f08b911fde2c749848beb17fe34f4c638d7f133a4f9c6c98ddd1a2658d48f6914d1f2a5c8ca338cc9196e5f7c58394752aa65f0c895830f060e5b3cc075053934e0cb4c6395592dee5fcc4d191230392414ca1f534f836a4d3aacbcb912b1626944d595971fde2c74984989f1eb25c6c4cd954f134642d4c2986f1242a3fcc69e8a3912d225042778cfd135210c4732870b17ee476c8099313133a4f9c33d8cc11bba36cc6898be12bd22fac9718bff2fa24c5c99090c52316526c9939481160e4bbc8a68f7d1a3e34d4b178fab28c258246988d1b1a0e56a4bef8ba5096224bc3c488872eca4fbc7a192a6a3172e444d58fef163a4c245f58bff1a7a26a42188db323162e9449797ed3072453495692ef160e0bec48c878931995fb64d5899d024a26a42188cc11bba36cc7ca97ed2be60724bea518ba00a2e449848beb17fe3fcc4d5899d024a4f9c4d484311b2633046ee8d132c6a47b48a68f952fda57cc0ef81c9160e5bdcbef918a9e873d0c3ef559793462504b8d90b509de33f44d298530e162fdc8ed8b912b16404c989899d27ce33046d997f7174a564cc4f8f591fde266c58e954f0e5a58d490a98011fe62ffcbe89317264243145c889ab1fde2c74b1a8d3d19fa268c4d484311cca267409293e7198237746898be12bd247b4971914d1efa3e5468f932b2b2e33f44d189ab135210c46c98ddd03be072458396f72fbe56a4c0b5597abe6063c0c5979d1a6a5fb4acb8d311a36341cad497df160e5206b8f94812aa95fb60c589a90862364c80293912fda43fc6bf571b935626945fb91db1722562c8099313133a26a42188d930cf633046ee8db31a2626645849585313e3d64b8d896912ce34f498e90d905ee42dcc2b89a71afe2f844cd8ecd17d61cb45ff97d1262e1b940ef870128de3994a0e902325be32b4bd48efb241a472cabf970119fe4decb91948f200a600a98ecd3d13562e44ac58b092b0a627c7ac899917ee476c8099313135210c46c98cc11bba36cc689931d134626acb8d896712d226644d2899d135210c433d8ecd12821bc437281df0e023994a0b8999133a077c092894105f601047f790692e3e46d4c3e95551cbe52644cd92df20664ea4b3f920ca82f5e4cbd4531d934e360484a96f730724e8c7ca9317263a51d4b49579193362664945926325be3ed4bc8920caf53266c48c89990f1225048f294c520923944a1c9387222622047da9261241a1f74a4c8599125259ba998c9a9135610c4732899d03be0cb4aac96f706aa0d641a881b526625ea2815c941135655641aa835920564e54a0b91bcae372e44ac58b092b0a627c7ac8bf723b6404c98989ab135210c46608ddd1b66344cb8d8cad23964c649909131134e36041969095291a4284c1c93a31f2a32d4b918cc9302234f4a94548d935226ac89889a7065a10c487f8d8119822fdc8ed8b912b16404c9898b092b0a627c7ac971b195a4c648e593210f1252344cc899d1bba36cc6898cfd218a04940ef909929364c9c9769839274632d47be8cc91a3e6044ac053c388620c440fc93c300fa63440269576a26333045fb91db1722562c809931316125614c4f8f592e3632b498c91cb26421e244d28999291a26749f389a91bba26ac6d98d131232607c8b1892f276a228c4528ba531be60045ff97d12e025c8c89890d9264e61ec4d2899922620bdc3c4948d303e24bc4d4942d13562674218812526f161ee4cd872d03be59d476692ed307261ec4d49015135610c495a98c713320bdc3ae82972a42498cbd68fb530123dac3da9113256d61ee69e947ca2635c6c8e58cc117ee476c5c8958b20264c4c5849585313e3d646569319264226749f38789291a607c4978ba531be60045ff97d12e025c8c48c9163114a228c9da8929125a26a4a168999135619ec6ee8db31a26268c67e89410eba523c68f932b22625c6c8e58cad19822e44ac58b092b0a627c7ac91db17ee) (ReplayFast.packedGroup 6 0x601c7f891291f6a46daaa4d3eb134544fe246913e9df719ec71792870b861c24b1b89991df626a480a85fd1236488cc03954909c244a277dd71b1df626acc6489a89df738bc94389251332123433d971b1c7a26a480a8ed129ba41243c4913fa0da1eca943d71b13520f744ce9287077644fc4d25287935226ac2188e2f202a5c6c4ce92492c6e246494389a5306e38dc76892ed2a6e1e24be692cd0e5a54ac7a689991d9a433c77d89a30eba50248dd8f2727ae23b49b590fca50f26a4b8d983713353d3671e8f4cac6f5c6c71789a9134a26ac21883dd1da256c48374e93876a44fa717c9a72e3638bc4d28e932e3658dcb8d89a71c5e4a1cc5789ab2a5e269433d81b3036a4e14be6891f270e592c4d45637a17a26a2749c9a328de09841318e92ac971e24c229875ad62448ca135287ae364a1c4d5813b133a0edc4d281b3036a4e14a6989a8a50f42f44d4568b923e509cb584e2f8cf65c6c4cc870b1c5e5a2cc5784ef2de24a1ab45c9a71346631c4d45287935626944cc899b1fde4bcc780878d04c2098ca95848d250e469cb4598752436592c8918f892c6e5c9a717d71b134e26741db89a51c5e0f744d44e2fae3626ac09d96831da226a27facff52f113c166568cc123963c12961c2fd13364d849618e2f2c9542463968521216a4854bc4575db15e19ec38496b11d823b2427686bf1dca5d7430e9090a9ef32d47f4574da16a5e22c54d1cb198232b45c8958b2026627c98a8fff264237744d592ad17c260e4789982531514b9e58492e6abab1d6c89e571bae3626a4aea974d29ee268aaeac9ab13520cb4aea56b5934a0c348e3825b288a266cb5a96c303f20264040956f310956964cc85211d8e56929bfcd1326fd56c61aa834725555d364d589a5061a10c411e986d288a5bd47e3510991464422a7bc9a7128226ac4d2843129ee0c34ba6944520ee5754144878d276a24643ae95b0a6ff4dfcafb8d1ea03b344c99593271a3e436467e9772abef4c6cafb901c9db726a41f2899b06363b6cc33538b966616845985637910e58dc821571bae3626a44d581ad2716266438591fb0bfa40a4b8e93b5134e170c788905d22a64c8cb4081932a8147ee9c58999135247ec290870b2e3626ac0d6811303e610dc4ce812522c625a44b38a390df21bc44d290292e3a44ac89693b5134e4efc9d7878912323c4489b915313465354b4096772b4a44848dc91850eb252a47e1911329b5458e4ce938b133226a48fd852113565c6cc2d870b035a10dc95696f722564ed44d3912322c64e2c4ce971b135606b421b8999255a07cc09281d903b607849da912b2dee26a48fd852130b626947f791b525be0c3c183964d1d62160c2c2858927661e2489189a71332148438593e112323c44abc93ad234224b4ba453b3934610543c496cf136a4ecc8ba51638f12246478895791f5a458ca80892d0de6550489b94d5032659dcad294a90eb21e9c93c53bf83e606b409281d903c22694290985b0e16044c21b8fef236a4b7c1878307277e421c0e086ad298a535c27e8ea71cfa588488c967307ae5eccaa0517587ae55028fdd71b135606b44cd867b010a1c2c4d2971d062247ec8ba89a6a7175c6c4d581ad086e4e2c9c686f920525c7489693b5300e269a9c6c9ab035a4e2c4ce9029276a4e329d7c521134e24643c4870b09de25044438e51275e52a49b385bf22755b16303892f303d4d1e9a391c4afe726ac19697f2ae37476c5fb8cc11bba26ac6d98d131352364c218971b0e1217f44d296c521b2631c4d38d7f17c2246cb0a930f19fe4c4cb8f8cad23961e249888e3d091a417469e93e71c9a1cb4b60852112d2259cb02949f1e022c7489a93331eb24c6499090c5264e5844a3195cb2c5e34d468f948f2e025f445ff8beb30422eb494d8ba5283a5ecca074e4da0ba0494246878912361c244cd831103f24a2c44696412dda503c7c88e4d2d6d4c46b8d89a52d8a5c7c3c491cb195a2fdc8ed89a917c24c3c98998c7134e585467f891b1afe43642fe8d93198237746d98d1313322c2476682f7260a4ccc7ac93192642431499393110e5a34f4744941d2c222c7496f830f060e51349da98cd22c62e943808bad1df65674af38beb17fe5f44b80948f1a3e34d4b1795cb28c6368c6d29149200a0e5c969937aa89b2664384867b1d123ef439682f70f12631c4d3891b0b8617f480a92ed298a3edc0e4944d251a1c04bc853119d12266a780c3112515527e290848d0f12246c384888d293e3c0498884e1246e604ab8fc9a9318e269c48d85c3135610c473287090cf65c7cc298fef13361cb49a78ff927ee3d2ca6297a525b15c7ec6389a7135610c44cc971f28ea602ab62c9ab134a5c6c4d4867b134658544d395592246509cb628789123e62bcbc489ab134a268cb62971b0cf626a4b0a89a72ab2448ca13891f0f1262bcb58956b163a4124a1d910b1f06472c6568bf723b62f84987931308625bdc0e681c9039643fc67e8e65198237746d98d1313322c2498293331eb24c6499090c5278634f49c3928b2bf65ecca478ba52e022eb4af39018a787266c8ef956b278660ccb5858af8e123b0c76598aead8b26944d489ab2e36268cb0a89a708625bdc3849475133213bcc2996c4ac2b26ac38489a9086219ec2e1891b128258544a08709135219ecaf7971eac2b))) (q (ReplayFast.packedGroup 6 0x601e4d19511135159e6b3c98072b8626a41f2971b133a1c2448d85c30bfa51a44a089a913563aa475a875d2e7644a474888cd0716470ab3cc9a3300f530cae1c99d2b86170c4d589a9300e250475458079356570c9da89a9065a19ecc0389a51ebe26ac4d189a9133a570c9da91bf27ee246c2fe878912125a0417b928b25be51bc19e96790e125ae40e49475234e072c0e68e491fae3c34c6d90592ac15ae64d18e891335570e4ce87091ebe17f4ae196b9237e228cbba9393133a58544d25775acea5dd29c9c99b134a268c17b9856ab872674ae1961513493c0e44b88a5246e3e0c3ad8763119a3d3c8e38a470fb53b9633d8ee5257a1d8cac887e0ab8726a44d589a30862570aa44d0f30cde5222a7bccad29ed570e4d282f7133a1c2433d928b25be1e244b489671236170c2fe94692cf24aacae190b722461514c0391611d9a23a4ac887dc9ebf3d7c4d553dba90e51c27afcf5f067226a27afc9ab1ebe4f549ed899b1ebe3c0c4d589a907ba5c6cb6e8941133a1c242e18eb527265d5c1c5912928915d5eb8d899d0eba5b744a087090b863ad4492912922193c0e7af8f032eae268a781cf5f135619ec4ce89250b861c24b3491611e0617f4b5194691e525c5c4d483dd0b8659a48e095b328fd3c1e4cd84ed09f21a847839210a38f225c3f053dba7b626aaaedd5db25e25e229edc9a527b60c448e3585bb0b63b329edc9a51ebe4f6c82089a8aa5f13a47fb4f5f9ebe54ba793c86109da5ce4bb2552fae3654bc79389ab2ae2266c44b96dd0e5a140c4a0867b134a26a4872875d319224643c490911d9a483c77495d513361cb433d971b0b7e3cb496d88ccabab416caea858d20365d2c4a489471f525724aad87e11eae41d48b89224a1cb5c6c79389ab2ae2266c44b872d0a0625044ce90e50e12170cbb385210a523b34907892527ba3acc7ce971b246e482a7cec78920b555c6b8d8f271d1255c443084ed2ad65d92ab8c9a52ae25c6c33d8f2712821d7474496ff025224647668f9d2cfa1c348f987e90e0a41242df94052b8e4882a02cf2d0e5e63028f9d651025226a4c648789284a50e43dc8fb5270e22048f9949924c2501406e89a90f120f74a08833907620ee490392f7222648f2a02d405206a4a92b3ecf27128219ecb3e8f27128219eca62567da3ca269479389a92ae21d74c64878912324124ab587b89f3b5c6c74489a9134a55c4c6496ff1d9a24643c48f270eba250438485c3208e3acc7ce98af1e4d3e76b58911320b555c6ab8878d25e555c67938e892ae25c6cb7f8ecd2a5e26747ce89250eba170c38489410cf6411c759967d2d62416c82490391f0622045208895284a4a447aa9485257959f679398af133955c6ab889a49e4f268ca6189ab1e4e26a44d289a306724394c648789123259f4b8d899b112e1cb433d988b29d65e8c76685830a7e1c2c9e6946ca1cb0ce4b8d899b112e1cb4281867b134a267438485c328de1e34131825304c2249487285211d9a483c9ee91a7202943964ce89250b861c24b8d899b0e5a19ecc4597a31d9a160c29f853b0a86469cbc590e50f664fdc8a24f279d12268a950d16d1fed5d5629885392fae3fdaa97cf5f2a5e266cbaa87892a5e4a844cd872d2e36140c44b867b1e4e1c2c290965d280214ec29f85431c6a1af47fb4f27aa5e5c6c4d28ecd31161b8437d899b112e26a495082f70e5a19ec4d58339279a3c9c7d3916f1dfa416c4789486aeab5d9c2908ecd2eaa269417d825321395d563c489a313361cb433d971b12325d5479688f9267d5d564cd88970a061cb44d192111dd2250477e905a9dd33ba4baa55d59336140c44b94332136416cbaad47728715d9e4d1894113361cb4b8d8503112e622ca7597671d9a14ec29f8543216a5d5481c95d49f4f266cc458527112e140c908872d0cf650cc84d905b0fc251dc2cb87671f4e49ec7c4806f30d14a864d2825328dd54bea9789aaadfb16fc7969220aa5f54bc4d289a92e365bf448c878911e223e495089410eba4374a45946f265e5bfca0d96bd2072509482484ed28965d92950ce89134557368ea8cfd0eba32b46c98cb51fd25734ab5940925415bf64d483dd134a19ecb8d899d0e12170c492905d11fa23fc478896912ce23e47f88ecd28d250943f587e90fce45b4b7e894120765122b7ecfb520ba26742e1870913460bdcb7e946f075645847fb9123127241649379299212e497c746917a9e4f1cb44ce85c30e1219ecb8d93cd31b63c9ca1958db933a24942e187092e36636c76c95ad091a51b2c6dc72d20b651a49ee86fb31b53ace7648eb2a79b4f34b74581b9bba26ac6c989a92596450cc0d8fe89ee310b41028f709e4f45bc7815685928e5a12a69c7ed1db21f829eec99d09164f7280ad18928665ba482d5637a40e3ec2943cd931bba4b2cc638d7e9c5f129c2c298dab12b2fdc8ed98949df726ac4d3832d195a4964c1c92eca4b3472c66097012e46364c4d390951b02377465a8fe92bee4b2c8ea95cd2a2233f2babd7571355623671f988d24b1419e4cc848920cd5c6eb8d8efb13520ce44d54efb934a5c6c77d952f1df619ec71792870b861c24b1b971b027624944d490151da24bb4c2285fd29a63c0c91194c503921e24824913f1e4e38bc7669059250e58dcb8d9249029a46dc93193b705ee44a4aa44f279d6a) (q (ReplayFast.packedGroup 6 0x41e683c8f5ea957506ca744f5f9ebe52ac7664f5fa9625c6c33d875d12323b344d289410f1a3d7c306860f204e59e4b6e872d22523b547769444acf359e44cd89a51d9a096ca3c98b113553d7e4d2971b1ebe60f4a5896791d9a51e44d4935104b61e343ae8919128254ac17b940b0f723c9c81886bd28a63bb481c8f4f100a44f43478691119a2294c5f9774a063502c281872d0cf61d7448c8941135653d435a90312e5e5bf4a7493b52f594d46a228eccae5f0cb4b97835129e560f6b3c89a513363b3412d9479316226aa83cd67927aa26aa7afcecd134a0934a554ecdacf226ac9ea8ecd29625c6c7af9381128259e44d290792dba1cb42818897233e077c48c875d0f1260f44829351125a24a44528529095a5dd4c0994b924261c347da9265232a46cc93090592a5644f283cd71b296241e48e58cc116124c148098bf723b64c4cb3c93e731266084c4f98c5195a4c649908f5f1d9a1e24b628ba52d426004c4a8bff17c247b48a68d3d0eba24644cd8ddd0cf626a44d58db3134a5feca9582f728163944c0495cd1afe10c419695b12eba45b481557fba1d6266a83cc99b134a0bec8754ecd934a3b34a58971b27022504b3c90792dba1cb428188972ff65ec4b0796751f6a077c909919524ca498482c952b0eba531c8f357fb935659e49ea8b09260a404cb3c93e7174a2eb4c10989f262a5c6c83c88970a061cb4a5896dd0cf63b3451c9381198225047ac97fb2e36225c281872d2dba3b3451c938112821e2477289191d12469476792110dc216ec7748eb2aff75fecb8d9079112e269433d8ecd29624e044a0967905f63c1c4d282fb21d53c1e8d292110dc259d42dd8f071f5d5fee65689190f12472c98c93212ff62e44c6f9801312a3c0c7af878929621d7448c867b1a7a37744b489672e3626a4b3c8db3237e57346bf90eb2ad6502c72898091ee640aa781d1a524223b3c3708ee90b763c1c78157fb8f121d7448c96dd2702250438485c32ff6411c7594fafa70259d42dd86e10a525b744b489411f5e563c82c86c10d7649ec2cb859b2aca3c0a79ad0c526513ace7598f029dcb2694b8d878905ee225cb6e8ecd12d2259c51c93812cf23b94b3c8f3513553b968d28ecf24223ebc37085bb20b23b942cb927aa0f359e44d593d520f22e9439591eb0cf63b347af8a3929622504b8d989b0f125d848a9944f259e50a4c509129107e2114ae95079acf226ac9ea8b09260a59e49f398933042627cb509801239a47ac8099315133619ec7af8d3d1bba25a44b389a52e3652c44d48db3312a4c5c8df965520f254ac17d87892c7e502c7288fb50f465644ae68d7f20561c24c578e3b1d3541e6875899aa37f4f9cc3c51eb9d12266aa58c9a3298626acb3c93d5296232b48ed8f5f23d61e24b628ba526162fdc98991cb198246fc45288a3149634f44d4967927ce36ccb8d90792cea1cb49d28b912b26562cc4f8f5926324c847ea8b1d31165e8cb1a8ecd0b0660048e58cc113565c6cb7f8cad0a421c2cc4a867b0e5a5c04b918e2f2a8a5d3467f8f05250e3fa465a983927ee3d34a629036a0f3268c744899aa96359e402091eb0f1246fc45288a3134a5c6c4d589a305ee26a4be194b12cea1cb483c93a503be52847fc93f71f8e4e54920842d1faa4b8cb6792db2f4603dc8db911d2bd152c64d18e89133547ae4d1971b135646fc45288a323d659d4a58985b1d12622aa58d71b23d6140c39694b1134a268c17b89ab25164b7c8df88f511d2521c45288a32cea19ec9da98a722de62cc83c91791c7a3a2ca6e9762a2f35c6c4d18ecd1d12622a83cd475135547ae4d18e89133546fe8df94c3134552c64d289a305ee51128dfc9ab2cf24f548df8b912b16404c7af8f11125e564cc4f9315174a472c6608d3d2e36268c67f8d93135259e49f38db317ee3d648ed8ddd296235fc7ea899b163a1cb4b1a9801312a2ffc98b9321218a47ac8df96792e3641e4a588fd51336140c39689a513460bdc94592df28de19ec48c804104da45e4b28870b223a4e5480f92e3254a3d2c8515179ae36266c28189a513460bdcb3c899b0e5a04940ef917924024164b7751eb995a3c148f58cb51fd2341c9658d212f8e368c6d28f1b265a58bcac1839911b65184c0692752c122c24a868f9aa3d747ac8a64fd5934a268c17b8311251552c64d19511135141e64d5967927aa3d7c7888929125a5c6c4d289a313524fdc83c89a32a2226a283cd537127a24e43c4891905ee4a2c96f831113361cb428190791d9a622c908852929623f5482d51bf9ebe46fc4b489670bfa246c2e18709134a5c6c4d589a305ee26a4b3c878922a645448b39681300e616c2198113216e4a544d481130866170c4d182f7224659a49fb833d036251bc9cd97bd1c8e392492d8193031e05140a596891cbe5b2c7e48f811d1e49b294ad295221a42b43a993b71f6e3f148b0926b1f1a1fb42458f610c5e19d487b90f5111e3de43f0955b24f6494473096aeb00f17f448d85c30e122694b8d89a305ee4a2c96f9807091618bc7738edd06224842c03d8070cf63f14c0389a513460bdcb8d8f5f0cf64a2c96f85fd0f12459c8df896912ce246c49c8fbd134a268c17b831125153ef64cd872d0a063ef483c8ecd241e52c482d53b78dea4edcb7952119336140c908505ba0b648dc79698d93145) (ReplayFast.packedGroup 6 0x4d22727c9a320f226a48d88ff1036606d4c348db3123e5ad483c89a51346507417b8e7328de1e34a618be12a6e3f845d29546aa33268c17b907908624afc82289a730163fe4a8c961b20b2393a78ccda31e320dac1b2818f24b55a7e76889a89fe3247c21892bf208a59444d38ff10b86602c7fc848b090e5a7aaa3d1db1842268c7448b1d171e4c245f5943517ee530c89a9333253e3c4cc1295ed2a8d3f8639994bf2992214c7f05547af1a51dc2e19547161151de4d190d9298630847448b1d226a4ccc9848f13304a33fc7be947529ee341c8f7929f2bda43149948d3d2c5e3eac6c989a92a225e346bf971526724bfc8049301231e36ac9628da31b4a3c6cae2936f11b658e4bbb503d8e521ce44db51f1934e25043ae91f0aa4f269c45195269cdb465c77d56039b4e55b66bf942aa3e32674b0d91f12bd560d64d4842725563a8c87e57d9934e360484a97d8aebf4ed49f54f6597ee46b4584878923da4bbcb1a8f652ebe2e94c1a8f912ada5d8294cd16f25495d3e9a187192e9d4d0e3c49342ae9f247c3c484ef2c2e5d3c40c96609df74c0c77d4f5d9352268c4d389a5216e10b41968fa1083641e483f9619036a06ccc348db32a6e5ad428182f717c21e24610899d171e247cac593331eb26094bc697792612561458e8b09229e3d7404f92d32532580c73698d322da57c45d2569fad3e4d2273cc9a51cf240f2a76d4ed28ee48b273cc1f31cf248c2abec2fb2aaa0baab5ad6b52af939e609a81b3039d57967ca8cb5203a3324b089811266a4dfcaf253b1ae26582c8e4d1c526dd5f0635e97c0aafb266cabe9837135155f658f9079133651645c793092afa308489a989f03f22f8478998252bda26a48e489a72a2233f48628431276242541968d811b66364c5f58cc11cf22674a7e95a12ab25bdc7328bf7286a448c20b9537036a476c7ca8f7d28724fb40e9949d2796266c0fc91df135213bc04d809f2302412c3618f6b1e5e4acca2d53cb96124bbcb898cb72796341c9b089a9134e10c4bc696f6a6c3344c9bf932b1a36560c99a92ff20124c048c78dab2e2a5d4cadd983b07ae4d82a1cc9a9133607e4ab782391ed650e4b1b531ba3964c6a71dd1cb2e455e364d48d3d28ea5e328e4d079133651640fc91c91cf2073ca9b899d03a659444a08e3b293a246c3c498571fde2224b585687a56a0d4487e51c9a0f2266c73c81f9239206d40ea968720b2573a8e4d0790272266ca2c899d123639e44a085c3135207e4ab7939723923f3421882391ed654dca1c8351284e3ec406c95bd0eba4882c10d2ff2c166082756cd931352402cb8a933925fe4024980918f1b5636b46d18da51e36365c1cd8eaca87305ac0b792a8a7630c749d84ead9b0a3ab47fe543ba66a62bac10d855304139e64d1899b134a0bdcc2b52c59b2626a46d58dad1b46369478d8d9707364b127cfc72f1f3d61d66c089a71352364c84a9874ac473f3cc69532fa602423ac5bd2ff316d3bee9809008afc74cac68d96112a725f8a8c3cd1b230e5fe2717d3091f9e3ecabf1d3352c5e5f8a7a9cdab1b0a4c0c7a99009232e4c02ba2d32729065844ba258afa5fe60866d598b7b16e4022af2d2ff2c5e57948045875ab965f8ac5bd18f26015796af29300afe74ce4ae59337a12a3642807cd85201d57b666091cb264152264ce90f3291257b2861d2f91a66430a7fecd311ff94dd69ba8da8acaf595c6ce55cbab964cda807d5cb1b3954e66908d36a657347c99553139a3e34da809d01326254c2e9859312a61f4c3c9895315a0264c52c16d30b26294bfe6ee92fea607377498153019bba4c029bed52b25153d967b2937ca22f0d1488b4e659cca26aa715ce2b30593af675e9538b0333b2cc0c4f019e022692bf5d3092fd55566aac89aaaf9f5f3c4cf50e9a1d2266a964d2c91335550eaa19585201d41e683c89aa9d270cac1ee8e92a0f341e44d391a313525fcc83c89a7316e61d4c109889135210c44d28cad134e0cb48ed8bf72e3634f466098af23962e44ac5901326264bb4aac951117c2448c9998e2f1eb22c2498c958526424e8c77d8db31da24cba717c72d0cf61c2c2908e2f2c7a588c73c58af8f12225c33d8709123e4aacc57912323ca4124b58943b2872220444296a50c3a40d495e57f3934a26a483c89a705f6427412a97f2b16f19ecc3a872d2e36140c4ce87090bfa62dcb519079134e60844d4832d123e1e2421895592246509c7af90492d621d5c42e876325224e1c1c5928b055a43f2b51c99d0b7a1af4b518f1d0d713d7e3c48f5f1f053dc6a138e9ab16f62dc83c89a728ea5bdac5bc9a505f65c6c157928a9fa71cb42908e2eb0eb41e44d391a3133661d48a789a907ba41e47e989a6b0eb41e44d389a530ea267494789a9133662dc18a8f711c625f1476d9208b16f2f845fb8b1f226a404c8ed9313316e32b4c3a8b912612627c7ac9319239633049909079135236ccb8d8d3d17d6625477d5875923e41e44d389a9316e266cc10878930e93f4e4d2899b13525044196831121d65f14979843105fa3f4c9614f5fa09250eac5bcfef133561d633d98af2ad661d4aac578d995a4962a58d3172afe4962c10c9a320f2269ca8889a89f673eccc105079ae3641e4a58878d28de5bfaa58d07929625c6c4438919216a59c49c08e3d2f1a41247bf8485316d))))) (q (q (q (ReplayFast.packedGroup 6 0x3e8467e8f052656520cb178fab266a4d8c4d498c719fa4c1421892ab036a364cc2a97152c16360468d96872b620d64683823929ee469cab797792b0a2e3c9f381df220200e4c69815b02ca2e929b1cdab1df6463c6d9813b30d60f74c6a93852d064fb41879362a7d7269c9f5875d0b864884a878f6b21fa469caad8f8522523bc474393ab254a1c6ca538e51110240d2a8bd079134a26a4a3a8789123e5d54aab95371eea46b40da81b308624aac89195171b6604ec9c281d32f9a5274444964aaa2f41e4a3a986d0f12247cbaa81ad2d6a26a4aab95371eea1ccc5d291ad1dc62e3c21892ab2246509ca8b9779239632b461091db17c22fdc9878fff19824c848088f59304a5c04b919343285e34f46c98e7320f251d4c368789123e5d540d696b51352555ca9b8f750e662e948d68ee3171e10c49559123284e545cbbc91cb195a30848ed8be117ee4c3c7ff8cc1264240447ac98252e025c8ca178d3d1b264254acc9079135210c49559123235a06d4a9b96872ab608e494b91a72ade3e140e9965122be3a1c3518f7f22524142739c9a71afe39cab2dcd2922162044aef4e73aa8a5792acccd812bc9545eac5930931a62c74ab59516aeab41e4a3a8cad184206b48ed8be117ee4c3c7ff986d1982472c99081b5036650bc6898d3d134633fc86c8e89283a61a48628b1d25be36cc993913526663d64c128f05290658bc7d59831963a44d44d190d919fe41e4a9b8d9313525ad4a8889a71afe5c5499c92ff20124c048c78dab1b5a368c6d28f1b2b8a365ca9888db1b0a6184b058d1b1a0e53dcbbc8e2f31a62c245d29831223e5d543999598a85f50bc73989a90862555c956542f9ce641e44d484312d6a54dc0d6986d28ea4d0c28188970f12247ca17812503be4404b2295571eea400442594272cb63c7c8dd94711102221481a542f934a41e4a3a891f30da1e24b5a8897035a140c7399343036a06cca9b8be1135210c46108b8f2b164ccc7ac9825285e212c424974f297e2c245d2958531be5de4b038db3027661acc6a83dd06724e1418782ad2552493c83798352c763a7c9699644ac0f39cc8ea907930da51d48e581ad23b62f845fb930f184232b47ff8cc126425c04b918cb529ee57dc99495371a7a26a42188d932c0e5e3467e89410b86341ca138ea923de5514b178fab266a4bfc8049301231e36acc2a97152c1635fc9b79687238a0ab4b89928b23da2224a8b542f971e269483c8789036a06cca9b8e73135210c4b5a942f027663541ee8339270a4fb418782ad249e3dd4be69645280659444d38e8723e150bea3a891f0f1239cc9a18db3285e41e461081ad17c2562c9998f59304a3a2458e93092ef2581aa17d079184206b45f0958b26663d64c1291db17ee4c3ca3a8cad1ffe61b466091cb264254dc7398d3d135250bc73991d520f22694c369475239606b48ed8be117ee4c3c6108cad1ffe3304990958b26663d64c1297012e4633f478293292a6e34f44d484311b265ad44a085c331425dac754954516123dd4ac287332ef22e94a7b98df1a0e47bcb178fab266a4bfc8049301231e36acc2a97152c1635fc9b79687238a0ab4b89928b23da47f48ee542f934e4964aac977922464c24ac28b1d161255aca175557a76a0cb4aab89a6ac0f41e4a0e82ad035a476c5f08bf7261e3084a3a8cad1ffe61b466091cb264254dc73989a908625444bc689410eba170ca1392211d52581a739d079134a2f8469e89a92d6a30844d18e89298651bc17b941d163a1e3473982ad055244d499993152d3e36ccaa38f591c9e140ca8c98251f161d9ca9b81b528ea4c5caf6956f297e32b45d2891f1eba4f9c0ef910131a65914bbc945510963ccc79e965b1e3e426cb1d90472a225e34a2987e3244e236cb4092509ebb269483c89a328de5074b4f89a90552551ca8c9475123e5ad417b8e730f1a530c7278767297e2e9465681b51f1655bc5f08e89163a44d49998f59262a3084c1293172bda54dc8ed8bf71b6634f45c793092ef251547998f3d2a223d74a3b961b1612448c38c96771e764a82a2ac9a928aa4962aa3c1ad2a31393eb5a89a520f2268c17b8e7328de1e34a61941d2d3e393c42494bf109a212c154830f060e26a4a8c953728ea551c09281df22025914b2d95111e3e426ca19963b134e471c3f185c31ed2129cb40925b2772514c0c796cf0c2e187c7c9919b1f01551e6108be1134a268c7448b1d171e4c245f59435298644d49998f59262a609498b95ed23b62fdc17b8e7328de1e3442494bf174a36cca9b9475123e5e34aa394770b8646c45848ef1091a1c64af18ff729a61afc9dc4e4f934a41e44d1946f283a5a7c6d98e89163a44d45f09333262a0aa4b5a82f71ce61e34a618cc121b233fc69e8d931352308472793e7024a4f5488091ab31323d648d69537036a32b4c1293191fc23dd48e5891f2e0257b47828ba5065a39ac20197232652634c4d38d7f1c9249c4bbc9611215a53dc8238d0723de58bcb8a933925fe4024980918f1e3236aa727d079134626a472781ad2da63fc2727d6b50a06476c83c8c21134a2f844d18e89163a2e3c9848beb286a2fdc17b8e7328de1e34a0e94c3135210c448f8e4f1f0e19fca668fe116122e94c0589a317c206ccc348db328ed602e95f90451fe259444d38fb90b86602c7fc924b29da) (q (ReplayFast.packedGroup 6 0x4422aa0c43307ca07ccaa0912b253a5d6ca2250c1923226644d289a10e1638f433d90c1195a2c1c9828be127aa26849998f592632476c4cc8e3d17ee4f9c4d18cff0bfa181c5c89593174a637c5f5966723da62548a6957f196a5dcc86294592822266c58e954f0a425f7c69e96d72e72341ca7393092a8a58bc7d59464a1835b044cd831503f24304a9281250f125ce4482890713524ed445188a52d024fdcc59957b298a62448338e32a8cb4c24b1789a91b263f1c99a841b1afe5192a08c9a9134a5ca44d1860707ca504402981f9288a3f1c873975b85da5b3ac4cc60f0f22241272bd36f1cad4c2686c91eea8b343649945497a92e52a2c0ec887114622947bf96fb303943a64cc899b2a9e2c745838beb1c5e43a2822d40922154426884957aa1c70ea48365821ac5e4ca47d593353041402e68d95392016438a83cd74b0d6557fe5838b1d29be50f2c4ec72b313a57fa90ac5210e5a485297ac88d1e0150be184942eabff3dfcaff85d129e9432e12e90caa0bf1e3c82f50e3ae2a36acc1790e2a187430c97a8cfd21b23ff2a84c91f0f1254229ead333262950be17682eaaa3f2e8c4cf8b07133a2e44c6f951ea9bf2c1ca6f8998ac1b4dcc9bb960ca3d33614b2b8d93316d5c666d59718aa9b1e24b6255319e0a32b466097011a26472ca7b8cb52bca4dfc6838da31b4a3c6cb178d1b2a6256ecaa6551fa3da547c8f4508f8c0e24bcc4e9198afc7344c9bf8d072c5e346cbf197151e36522488592ff2c16423c6c2942ea24f344c6838d1b2c1660bca4d979b26da567c9154fbb90a6213c7dd56178eba2494b0b51e9960e26648f491ecb0e360548f651e99eda4bbc8f48ec922fd5db64cd899f125e5db4c38522b998248aab9ec99f2e7a266aa44cd9326715b0e84a89a8af774c14bdd5243a0223d629edc89727b54c3e98789aaa53b0c4c94e4e3b9f2a38eac48d8910c86191c92196c2b123190ca9d504d933a4134c4894890cea449a987c789261e26749ea9079208a4c3c5c8899d28b22c74984989f262a3084c4c8cad1ffe3d64c12957f23b62fdcbad93b5219e077c09293e72d6a269469e8ee3235661b45f081b530723304a7b8f9523964c6cb9191a90316063c0b281612f3a2e9488b96351b6647b4b898fe31a1247bcb179861261e267483c812503be433cbad9899134a46acc3681b5235260e461090451722516458e9309313e3d64c128cad1dc64c547ff957f02c2445c6d99330b0c3269c6bf8e43128224643ae85bb0b7e6184b2291cb195a346c9b88d132bb62c22b22d60b1b0a595c6c998b6a35346a44d45899a0f24c3c4ce812531315d6e3c4975aaa9b5c54c5b575baeb641e4987899d024a61b48d5575baeb6269c48c90cf0eba41e4987899d03be5ad4aa681252c8a46aca9b8f75134a60e40da81b3220207ec9f691cb184241145c89459163a4c24742989f1eb2609498f8cad2afe3304b80972327ce26a421892ab315236ccc3598ad07ba5f348378889222a6024c1a58a9935210c49558d93134e24646bf8d3d195a3304b8094f726362f845c89309133a62a44d389190eba25046bf8d3d134a472c6568419103a507440b9783060e3944aeb909b10965792c54ccfd1a0e62a467e91db1a364dbc68991c52dfe3d92c54d5392c5e5c54c5b8d271a52475443c880d31525024aa25835b06a3a8c11c94d12bb162de994960b2c22361499c8d971b5a62dabadd30f133a41e409291ab30724c7c6568c21208a2e44a2c8b1d2612627c0ef954d1eb260949f68e852afe5d6c9a68db3266334f4998929ea63f41e4987899d024a6262b64d715315f36ccc575655a5be554a867c9a3219e1e34a374f659eca5c4a867c9a91346433c4d194c319fe41e46109045261e2e444ce9459163a4c24c4f81df2a9a3d64c128e85134626a45f08beb286a595486290d92d920cf499281fb03da04948d58403263e32b4bb99329318e35fca7b8d0723de560c4d389192a6e36cc8ed8bf71b264f9cb5a89a51a7a5074b1792df2e2a60c499c8d1325fe3f848048ba5260258d48c791ed258a5c4c8e4531f934626740ef8125263e4e6413883bf1f7d5b266d990791352268c8a181b53186106467f8c21208a4c3c5c8899d28b22c74984989f03be55347ac98251d0a2f845f594352caa4314c638d7f024a269469e96c93132507473c8cad061e0c1c9f695d73035596e5c79542a69b2694c358333027606cc0da938531aa5f3418782fd2699473e8e79714ae335c64736574faa865baa800c41922555196a329516a53f3304b8091cb2e4626a44d390951b02364c94f58759b024ca4ba9958330e94a7e92c95e4a08b562c89a8b8f28b22c72b11d6232b09555e97f8d85201250be6cb93011b5a463a987c9a9261e50bc2189557255950be83c89a517c24c3c95f81df171e562c99981dd03c650bc6898d3d1b2626a461089a319fe436474494c3283a411458e8307061e35fc98495d7253e3c4c5f598252bda43149939611266a39e4a41962f2e2a36aca8bd0bd1df65d566d9918e9cf341e46108f051efa39e4a1a530fa85e344c83c8be1135210c4b5a8c212a6e06b4c36947517ee330465691db261e1e248e5891f1ffe4c84baa93432aae545c800974f2556509c584930526663d64c1297012e46596c9f589a528ea61b40da81b31a7a364c4d498c7212a) (ReplayFast.packedGroup 6 0x472c6d989a113322fdca1a91db2a3e32d4b898e811f325b5c803944525a20c3c86c928b05265d3a92accad196a51147408f98a88b269497684312dee35fc7e38d3d1b6632b49688415288a330492a95e4a88b26941869445047a5bd2968c9a508625bdc6bf89a71a7a36cc4d18cfd25a254c2721c9a712322504721574fa90658bc6bf8cff1a0e5b8468d8d852cae364cc5b507bae6247e483d8b912e9d4b4648c92d09c87221c3ae963f2812390cbfa9677090a3d3c97852d1a5a2268cb7f84ef110e1d744a09765061a08f497684312b6e0afc9da878d10f2506cad350cd93321c2c4cd90cd0a42447c93e5159911a3c02b9bc4fb0d7e57c297ac91925ea52a288fc9990fce412488f97369d77267475d9158a02f405c85e89a8ad3b268c27788872d3a626cadc967125021d44b66554d933e2c1c9828ba52c462f845f55017a02e5bdc21889a8a02f266480b87892a9a268438589a7123226a497693f7276a62648698905134e266437e86eb0de65354b9996770eb21d4c93a8f7f1e0253ec44694a8aa9b5534b7b8431135155364d090172e36267c4d3954d217a26a2b47cbe12ccd405e80b96f7086226a2968c32d25d9405e4cc89a1134e405ca81899f2df230847dc92d12d1e26644d398b3133a585c67f8b07260a2e3cac2989f163a2684a818ba529be5fac8e698251e0a266c5fb943529ee341c4cc89a731662674b0b89a319fe33048e58cad160e4c145c79585313e4c547ff9321218a51646bf93092b0626848ed954f2a062e9485d8db31a7a364cb17946521b25c54ae28be126e262da78bcd1321b23c5a80bc9a7202e40fcc2489a8a02f26a485e9016a07f24643c489a9086640fc7fc8fad120a5a3c4cf5017935262cc4d390172a5a33fc4d0878913464fdc7e396fb134e1e2461089992a9e225c75689190f1250648d681f9133e55a44979613096257d4270851d0cfe62e2756ccc1239632b45fb8b07260a476c8098fff264243145f093331eb2609478294591b6635fc4d38999163a5c2c874899f174a50d49f395ff29ee5c4c68391c526124dbcac18ead25f22e4497685c32f4e4ed490184e1255d5bee4cd941903f25bec4cf5017a02e42f44d45017aa5a33fcc598cc1239630846568bf7160e4c144d091db20263ffc99090c51346436468989a70f1235fc6d996fb133e2e949f3812525a2588ca6f989f31766004c1294351e0a53dca418d071a365d4c6c997151a7a62da978c75d128216ec2df92f11f05542669e95e4aa5b26644d089a9134e221c3c4940b1ca224643ae8941217a4bb4a9696fb276a1f143e3899f29565424a0c899b235a405a82fc99d091a3aec48f905f1efd62cec59971d27e962ce4d489a713322684c598ee11c6e44bcb7f4e379c6e5f82770cee1133a62cc4d096f113364fd44cc971d134e540cb7c89a91f7256ba897cfc705265112770d3f5134a468c4d38437255a4ed4770899f225e56da770c12520fd5dc67dc92d0a7f7631c67e517fb03245fa71fcb33166238fc2ce9814a7eb4fd44d396f7086226a29face3727ea1e24b7d53f5934262cc48c875d1332221c4cf93f527f626644d098b32dfe51141498fc713514feeb8d878927f62674a0c81f913361474c0e977112194fd66568bf7160e4c144d091db2026267c5d29623313e62ec98c98b31b661d744cc888727ea3b844ce8b9127ce637cc0098952afe4f94b8d8c21024a50d49688cb52fca3a048038f992dae611c9f289a51ec626a2c23ccfd26fe344c9958d3d2c5e3eac4d48d9325da611cbf153e5934262cc4cc96ff13523f1c1499444a9cb41ecb7558b3b1662692770c99909123b84a72542193321224a1093e51edd540ea81899cb16762cc18690caa177266485d89a71342267438c9071133e170cb7c905d11f651ec4cd94cb21c6486c89192032c3e5e9a8cfd19f2d8148a64ce848d0e3248a487791b0adf73eb497689a8b16726a44d198b3134a3d8e218823d061a44acb7a9444a0e73e0c2749072a48b59048bf58b3934662cc4d3841b1f8e26a2a84c1f925a25064a84899cb16762cc4d489a113324914b7c8125248a26844cc94cf12323d8c33e867f2df624149da92ecb16726a44cf87891f5a450a7b3cd0728c95be6b7c899ca48b26a49228f671342267c304860b13324fdcb8589190f12073ca678fad2c2662cc7c3867f09c21404b21966324e6488a7b3d2452d1e3d9a7a3d3971e8d3d9e922813d1ece54ec4d44f67a5a2266aa65c999091a532c877961f89c246c2a9dc9991342268c922813d25a254ec5d28fc727ee106cb0f89a319fe49146108cad17ee2c1c98289a123b6404c7ff89992a9e04f44d292d1163a38bcc4f98bb304a55fc8628be117d650d4bb994591f8e106c6bf8cb52bfe5c4cb6b8d072612560cbbe8419061a10c47b38d3d288a4304a32561f933a3aec38c97a7091a17fc270961f2bd554ee281863f0c7618f4843953b25be462491a8faca1830bb4aeb4f6393324fdc48c94dd2c7a5ce43c494a8a48b268c4d08999248a5f844d3841b1ec626a2bf0d71b133e181cbf05245934626644d09245134626644d090c120ba269c20d8fc7135149164cf86072fc2269cb90832d135143064d190c1134e106c7b189a8a18343044cc89a1135249144d189a5218226a43039540a48b5b044cd954d24895f8638597e12f62))) (q (ReplayFast.packedGroup 6 0x24644d097d71afe3084583930517c24ccc7ac982519fe3c1486c8f531b66344c8e58cc1195a4f547ff93212e025c8ca9b92ef2a8a34f4ba2563faf765de4a7b8d3d309d4bbe0fc84e929763fda7a9d7112fea26ac0d981b522215c466569447198230844d097f5135606b4583930517c24ccc7ac98252e0243a4a1a8cb529ee4dfc8e593d51ffe4c84b91901d1336344c8ed8bf72a6e26644d48d932e2236cc7a996f117224bbcb8991c530ca3eacb1f97d89ea75c446d98cad288e330461089a12fea26ac0d68b07260a2f849998f59304a5c048749435196a53dcafb91cb27aa3ffc99097231a7a613ab1fc9412c7d5c464d589a90862364c6569447198230844d097f5035a2c1c9828be126663d64c12970121d250d465a94f726fe472c9ea8fff26425c8c80e899b1a26476c5fb953713320ce4b8896f117224bbcb8991c530ca3eac69e92ab2cb2448cc2a93392c7e269c6c090951ea558fe443899b0f125374b1f97951ca23b248f284f728a221bc3f5871f0a6642cc43a903cae2326ac4d483390862364c6569447198230844d097f5035a2c1c9828be126663d64c12970121d250d465a94f726fe472c9ea8fff26425c8c80e899b1a26476c5fb81b3036a54dc4cc89a319fe436cc618d07134e35fc8918f1729ba560cb8a9489134a34f49c296e11b0a365c6d68e6d26ea5c448e2971328da41dc964540da936582a83bc99b0e6613dc8529076a02f26744cf93e7174a26644cd954f163a2e446108b0717c24ba2839c789123e266424689a10f661fb4839571d89ee5142b37c88f2cdd45fe8bf97f4b033123438c891f0be660629fdd329212a34248f79583266a4bfc8049301231e36acb8a975327f64dba8bfd839123e47e44d097f5160e2664c1c9779091a1c642f9964122fe3ecaa23c9a52fea26aca2395b6a48b2c7c922584f9346486c67f8d071e2e344c68d90d92dc247a46bf98c72d863644c105245960e2664c6f9589248a2e4290dcd1321b2520a977cb071332266c58e954f25dd53568c78efaa8db2e944cf89991336553caff556dad8655b2b88cd132e215c66b8a9718ae634c24b178d9326de395cc2a90d92a2235fcc5b4e3fa1b25d4a83dcb07133241ec71f9730ad571e2448c935f2d5651b2bfad7f513554b26497878912324124b7691132be95a3e9f3968ea8a313a42c19450afeb5fd497689a8afeb5fd419689a8afeb26644d097f5259253544d3921b2246613aa6ad3b5134e26644d097f525921c2c48c89a927ee19eca6a57f5934a26a485e97f52e3a5fd480b93b52819405e4d0901725925fd48148999134e417451c870b1e22454c4d49681133e10cc9fb811322421e244d389191332268496495a51fa64eb2890c99b040244840268f4700fe4ff433d921ea053269c51c971b2052267c9da9152afeb4b244cc89a12fea41744d390f913463abcb9050f993322674246870b110e4d1487c905eafeb5fd4b9596f6afeb405c96497f522463f1c4d457f5afea04944cf9877276a4ab421889a8b0ef269c51c9152afeb5fd49da92ed13515fd64d39017259228e48a989a12592405c38097f5134e24646bf91db160e4c145fb901313321c2c656899f174a5534b8d962317fe627cc3b97d1263255fc942899b163e1e24c288be11c7a390c9d68cff271650848629589287a4df48a68317228626a2942c9a712322664ad29285111a59b47e993aca50b56944d3891913321c2c942878929d15fd64d389990e16268c27788872fea47fcbb2904320d55ce6b9c9113125e475a9d6c9a7275a3e0c3ac98b4a80f501ca5552039dea5bda964d2c9217a26a2964c9a91332268496492032df2269c19692ecadf3540cb7c9771133d480e964899d1342266cb7889a324063abcb90520393364b244d08999202e269cb7c88f7135226744d385c30e323f1c9fb92032bd2138475d50739332123438c964120e54b264d492c9065a4bb2964d2c9133226844d396ff1afe3af48e58c21195a2c1c982970d17ee50648ed81f903de07f480997bb1ffe26a4c4f98c517c260945f5957f286a32d47409723228726947e384191a7a32b4780914305da0a44149833f2bae573c67f96632ee653dca2c8d072c22519275ec9a91d7a0cb49764ebd93524b244cc89a71336225c2188ff9283246b475e8c21195a2c1c98292c9133226844d396ff13522f849ea8fff266643a48e698252afe1e242188ff91c8633fc86291431afe34f44cd954f024a52cc83f8f690962129c5fb9435174a476caff8cb52ee65c4ca2c96d72c22341c78c94649d7b267c2589153210e180c27f8855109a3af47e052c9a59230844d08cad160e4c144cc970d17ee50648ed901303f207bc0fe8fff2f76627c7ac98252afe3c048e58c211352364c7e38eab2a6a4952964c9a91332266caa78b1d0f122c1c97693b5259250644cc899b2a9e2c748e58c21134232b45839305024a5df471792bf03e607ecc4f81e11d0a3d645f0982521d255fca1a8cb51d023e646c99444a593267cbdd92c9125e43245c88be12a86364c97684312dee269c9da899f22a65ca40e881e117c232b458393052f76627c98a91cd26323084c12957f1cee50648e589a11332401c0fb94e524a9401e6568b07260a5eecc4f9315239a4c6461098252afe269497693b5133e24bc3c490c908625bdc7e38d3d1a26) (q (ReplayFast.packedGroup 6 0x588cbbc91cb27aa3ffc99089a924b226a44cc89a12e225e1ca8896fea4b334f492c5707ae0e26a2bc3d447239633046108cad160e4c14bfa89ab17c24f547ff9321134206b49998f59304a5c04b91899f174a588cbbc94f7196a57dcb888999134e5bfca2c8d7f2a6e44fcbbf8cff1a0e4c24ac18f1b1b264cd4bc397f51332269ca9b913f135253748919844af0f36cc97f90092602463c6d597151a7a58ba89fd13f13325e1c4ce891f2a7a5fd4a9b89a113325e1c4ce87192c7a448c89f9559135154f6a9e89a32a2226a2a39c9a12fea26ac0d691db17ee2f846109447239633046568b0728e62662bc3c9a5288e30844d097f5135606b4583930517c24ccc7ac98252f0e5e7c3c4913f2e22472c6608cad27aa3ffc99081b3036a59ac6d98d3d2a9a5d842589739163e45fc94f554da88e472c6608c21195a2c1c98297f513562f849ea8fff264226840d693331eb26094bcf8d3d036a06ccb88913f2f0e59ac6d9954d286a4a7ab35c3330f120edc0989385075a59acb408e7b2c315e1e4cc97f5134226ac0d697112f0e1afc82b8b1f110e5e7ca2391cb198230846568b07260a2f849ea8fff26424ccc7ac9825036606d48bf98630d7e415c888899ab0c736cc69e929eac33267cb8389a8af0f44fcbcf97112f0e36cca238c2113425fd44d581ad160e4c145f093331eb260944d1841b2396330465693d51ffe4c84a9b96192e6e5534a1a8d3d253d5e1ebfa89ab134206b4b8881b3036a54dc4d289a308365864b9b899f2e0e26a2bcfc9a12e222664b7f913f2a2226a289fc9a72e225fd44d0953713321e2448c913f12825e7ca9e963d0a7a5e1a89fc9a7288e5c444cc89a12dfe472c6608c21195a2c1c98297f513562f849ea8fff264206b49998f59304a5c04b9191db17ee54dc67f8f05227e511cbfa89ab134206b4b888999134e1e24a9b98632d56557cb2887170e3e440c4cf97371292251c7dd56ab9332269cc31878925e944fe4ce8b8f2a06123438c913f2b0a2e9469e955f1b665de4c6f96ab29ee47b468389a92e264714b985863b0c636cca2391cb198230846568b07260a5fd44d58be127aa3ffc99089a1035a4ccc7ac98252e025c8cb888999134e5bfc67f8f0523b62fdcb8590e928da50d4b8994f7238a341c69e97311351618ebfa89ab036606d488889a52e22511c4d589991342269cb7f97f5036a06cc9c28c21035a2c1c9828be126663d64c128cff1e0a44fcc1c94f71a0e4c2469e962f2396330465693d51ffe4c84b80972328b235fcac18b9123b62fdc4cd8b1d2e16553cc31899f174a4dbc72b93e725f23614b2b9489258a39b4a548ec121e65832a54c9190f1241b4a54555f89d2557a89fc9190f125fd44d581b3036a2684a9b89990e3226949c2913f22da54bc8245711afea2684a9b89992e22267438c9617309e5f044d195111351613eb88899d309e266444397f52c2e54dcb4591232ab226a2c27d7f5135632b4a238cc1184226840d68b07260a2f849998f59304a5c04b888b8f2b0a5de4a7b8cb52bee472c9ea8fff26425c8cc2797f513565c444ce81b3036a26644d29111270a266c8369072b09f36cc69e984eac2f32b4a238cc118422684bfa89ab035a2c1c9828be126663d64c1297012e222e3cac2977929ee32d49bf91cb27aa3ffc9909723203a26644ce87191a26476c5fb9537134e35fca8196172b062e944d18cff31be43646838d1b1e2e58fc9af94c51e3647b489195cb2e2647149b68ffd1b0a595c6d58efb1352463cc228db2ac7f269c4cc9711133a511cb0b8cad198230844d097f5135606b4583930517c24ccc7ac98252e022e3cac2977929ee32d4afb91cb27aa3ffc99097231a7a58fcb8889a5135626644ce97f5036606d48889385133641b4839563f9b66613ab88ccad288e330461089a12fea26ac0d68b07260a2f849998f59304a5c04b8897bb2ef253dc65a937f23964f547ff93212e4640744cf8ba3133258fc2778f531b66344c8ed8bf72a6e5024c108f6d2bc62e44c6f91ed2e264714c328fab288e2684bfa89ab035a476c6108be117ee3db45839537133213bcaf18b9131be47b4b8991c51b265b0c69e9658ad171e24b455821a81226ac6569447198230844d097f5035a2c1c9828be126663d64c1297012e225eecbbc94f7196a57dc9bf89992c7e221c7a98db30f12344c8e593d51ffe4c84b9189a91b26544484a8cfd1a0e346c69e929f304224648225409995a511c6608c2113425fd44d581ad160e4c145f093331eb26094b8097112f765de48e593d51ffe4c84b918ba3133258fc4438f531b661e248ed8bf72a6e269c6bf89411232585ca0494dd1722442c69e98df1b2632b4660970129ee32d49bf962f2bee344c8e595e52e2a5714c5b91ed2fb6346ab88d44718422684bfa89ab035a2c1c9828be126663d64c1289992a6e5c44b1f943b134e26a40fc84ef1ea636cc3c491cb198232b49ea8fff26425564a5d912323ca3c94bc4891f307234f494f543b83f213bc443878912325f5ca5d8ff6ac7f268cb1f951113515b0ec2a96c3287545fe3c497f5135606b461089a1286a45fcaa6563fa88e472c6608c21195a2c1c98297f513562f849ea8fff264226840d693331eb26094b80972319fe3c147a98db32c7e26ac6c989992fea5c444d19159288e1e244d3965f035a) (ReplayFast.packedGroup 6 0x38bcc4f8ba52b123dec8e68c21304a3e547be931b19fe56a48329016aefb04944d489a51b265bdcbbe8d7f2e2a4afc8da933903c20c3c18395172bae36aa7e7d3172bd9599eb338fcf2a853ff65d2899f1a265c6c68d8c212ea648ac7d5936d1ffa6154b6193391afe555a74ccfc727ee106c74c56c7aaaa5b1a7c3cf87225206c483193f71d31455e6c98d871b2e36b48ab8e6ca17b42f48ad558597c22c1c5c8958517d6267483d89a0aabb0d5c1a88ef72ab93e7e4b48f9ea3a304c48e8527f9fde3b0ab19c9a32c66409c93f52f9a5f243647fe4e2f9c5e5eeab47cc212d1d38ee6608e3aaf0b54dc0c5978525755a3eb47911a9f3f22547cf4ec39d865fd40d689aa9d873b0c4cc89a120ba5bfc6c089a7227e268c8ea8cfd1356476c583930517ee404c38594472fea54dc6568d3d268a626cafc899f174a364cb11989f31764e8c98c957f1e0a43149949611266a535476189a1227e4d14c4d969aa9ab36cca6a8dab2e2a58bc8f78d0729ee5f04c1c5345a88e3b0c4cc89a120ba44fc4d193452fea54dc7c489a323261e24b3884ef110e1c2c497944f2d3a409c40295b9313a3b243ab86bb1cf6538444a966e9f133b0c4cc89a120ba5bfc4d389a9212a364c7c48db3134644fca238d3d21f21e246c091d5110e33f44d591db160e4c145fb90132fea32b44cf8ba527ce588cc4f98bb27464c64abf8f05218a4ca4b08933529aa36acb8a962f23de341ca7b983930f2247c7fa92449f132664bfa89a1288e44fc76189ab20ba268c9a290f92d361e24b7f89a713462694a27969d204e3e24adc8ec9036a59aab4dcec31332268482e96ff134e26a489f89a321f20edc4d58333134a5fd44cf969b04c609848d3505d93562664bfa89a1288e44fc761905d2e46626c3c4944f29e6181c3c49537211e454c48c84e11c7a4124be49676a9e7269c20d8d3d2a6e26944978db323b62c1c9828bf7202632b44d4832d29e65cdc73d8f83222659045c898392b0a627cc5d93a329615c8eb919511135160763c487eb12525092b91d447239632b44d091db160e4c145fb9013133e2e94b11989f31764c64bfa89ab274655fc66097012e46266489f8ec320ba1e24c0e8cff1e0a51644d38d93123235fc6d99537219a1af478d8d3d2c224cd4a6a8dab2e2a58bc9848d0729ee60e424693530cde3c74a7a872f1e7e3ae4c2e50cda27e26844d389190f123b0c86689991c7a4bd2c0ec9a72ce26074721505d934a1e2482e892f288e2684bfa9537227e3b0c4d5905d1352525c19c841b29e65cdcc4d8e7b1dd6098c13091a6a92f26ac89f89991d8641744d0989b2fea269c71e949704c609848d354979232525a82ec9a92a2226844cc913f134e41744d58999134244fcbfa955f1d85617638586bd298a617491b8ff71272138483a98bcaabf26a44d39537039606d40d9870b2abe267cb00878912320ce44d29385214e427c1dc96ed2fae531491b8ff7224645bc27092ab2dd2109c216899b26ba50bc7c59673210a3dfa761d7f5135606b4a2397f5135644fc76189a12e365f3cc1c94f7133232b458393052f764e8c8e5989f262a623c98c957f19825c04b919537133e1caca09901d196a4dfc78b89a71b0257e486d89a309de1c2c4d4832d22de3c9286dd74b2396330486d95111b663644a844f17a16a268c67f8d071e2e3eac78d89a91b264cd485a89a31e3654dcb8d899f0e56504cba58d131a7a5b84c2a8dab216e580c7364ec3934a5fd44d581ad13562664bfa89a1288e44fc7618b07260a5c6cbdd989f262a472c6608cad31764c6480c93212e36267c4d484311346221c3859537195a5e54b8d899f0e1654dcc228ed1224658f48248789299242fabcacdb30c0e24bcbe98d3d2556448cb1e968b2f2a60e494f5795af2a268a761c9a513325fd4a9b89a1135244fca8889a70e16557c761913f13425c6c4cf944725922662761c99b0f124bd289fc9a12fea26ac0d6913f0d7a3b0cb889447239633046108cad160e4c145f093d51ffe4c849998f59304a5c04b91953713321e24bc3899d171e123438c891f2bc64d7c2de9585297a42acbe0908b09c25e2cbbc899f174a3ee48d889a319fe53d44d4982929ee3e2c3b38f051a0e46b487391a72612011c7248e97009a45f483688f311de51cc9148db330e95e1e4d28d93135244fc4cc97f52a6e2684a2389ab035a5c44bc3945724d2269c6c08733163e1c9c39a970b0f121af48e58cc1184232b4583930517c24f547ff932126663d64c1297012e46476c5fb81b3036a57dcb8894472fea26acbc3913f1342515c8d687270e6a24bc3c4953713321914a5d945f284a1fa4b8384ef2f723c92b83c9992fea54dc4d09447135606b40da81b32e2244fcbc3945724d2269cb838db313521ccc58f8f6d2e163e448e58cc1184232b4583930517c24f547ff932126663d64c1289a3083662347d997791a7a4a7aafbd7bb2ef232d4a7b95f724b213bc8ea95e32a3e5c4c8e293fb1b664e141db81312d063b5ca4983d925f659440f090ad257a3c949719123127e24ec92990751f2e61bcb3b52599352269ca8889a2a4d31c9c39a85cf125e1e2435e94dd123224f449c9075284a59dc31988bd24d15e1e4d297f51342511c4d581ad036a06ccb88899f2f0e5c1c6d98cad19823084583930517c24ccc7ac9825174a)))) (q (q (ReplayFast.packedGroup 6 0x266c4978e93135626a419c89a11332268c277927f1d86094c4cd90652f622674c6491d11dee42b496690769d27269c1da8e9322ca5afc96695672a3a4a248569077933249fc761825320ee266c25887331352421c27e91192792536479b910f2f9956264d289a92a86267c4d189ab1d862664c64899d1d2641944d35543934a550c93f899b13325624b85873313563b0c89581b5036655547ed512b935626a4218927f13363b0c4cc912b25da0cfc3c48fdb25b2555496f90a5297e431caad9267051a0ae2aa1c9a5135626a4aa189a7065a36045839305133249fc4cd954f163a38bcc4f8be11e2626844d184ef19fa5624b858431096224bc39993151d864594b7b92b5234e406412a8fcf259a53c484384fd1a7a46d4bb681b5234e26a419690951a26364cb8d956f1c8a5de47be90c52c224cd497f900926024cacb8a962f2906349ca4d8ea0aedb5afcbb69119297e3cc479b9882aa872694aa1899924fe266c4d095891d8646d496f976d0f2652fc79b976aaa8734f45839305133249fc4cd954f163a38bcc4f931517c23c4c4d091db134641945c895432fa23f3c67e95892e16344c80189ab278a3084ac28f7d218a26744a084ef135210c46608d931d864f9c0928e6520fe54dc0da81ad2efe55545fb907723da3fccb8997ff2ff2346ca9c962f2b1a52246bf9559065a0d449ef97af1dee00f4716924d02be56aa83fc999135649fc4cd89a1134656244d4970b086241944ce812527ce34f458393052a9e2c74717989f262a2f8478991db1722550cbe88fcf19fa344c80193c5184256147be90c5128213bc3998cc11b263b0cb7b907f1afe533c8da8bf72c2257a485291ed0b7e13dcb898ff32fba52229e2d27f133626644d095892e1624bc76186070a425c6c8da92df2eda1e4c9e252e9a66a5036a419005a5fe58bc804971526564c02a44cd1b2a7258bcb8a948925fe4024980932b2eaa4014a06942aab0f561c9748cb7232144d6bf4913524ad4c0e6d69302aeab36b4baa51979b5a465a8e6cdab26054cae6d59754a6ef36149bb4e81996e3a0297fcdb325fd5dbebb7932aa18b43149955329aede4ca2c00d80123996046c088d08aeff5dfc4d051f58e5647d2a1ed43d2f2d38b67168e2aae875d0c7615589a4fe2c744cc899b2a9e2c1c5d29589133e26ac4d48ec3134a26848ed96f123462f84b3396eb229a3084a1e870b0a424854396867b31162fdc2568433035a48cc7ed9063304644ac7329555134e4ed48918f8729ba612c93a964f172148ce0d6843324665bdc4d351a3ade226846d989a9234649fc4cc899b13425bc44d589a5133e26a4761870b0a424854396867b31163da47e98fdb236a093c12a91a72c8e448c20d89a729ba3fe493a4fd3a4fe266c4cc8521311612b47b4867b1fa61c2c4d589a513523b0c4d1923309de269c196843125da55648b28e65036a073489191a72aaa5984a5a885d2c6626728d1d1a32efa468c583930524fe2c744cc899b2a9e38bcc4f8ba52b123dec8e691db17c2599cbe893151f9e38ec660931b28b226ac4d28d3d133e26a476184312a2239946bf96112a2e267c4d589a5135210c47328ec305e634f493f8999225640049fb91b52f9a0c3c18382b12aaa499c82c82972f4e33fc4ce9017024a48bcad495d71ecd5df6c6389a6a3473084583930524fe2c744cc899b2a9e38bcc4f8ba52b123dec8e691db17c2599cbe893151f9e38ec69e899f1982364c4d489a319fa47547be932923462c1c982927f163a26644cd954f1c5e627c5d295891ef647348ed8be12cce5f4498a8fcf1c763df49948c21135634f44cf8cc11b2626a47619065133a2e4480b93e72b52341c8f784312c5e3eacbbe81ad17ee5ddc9b7960b2d8635fc8f451a3934e360484a9611266a4bfc8d1900917ee4c04aff918f2e2636acad491ce9ff3106c891899f08624bb4187830705623fe49cb92671d32593c82c81252d9e409487392e3038a57cab33ce2f174a56247bd9667133d48ce4cd8521311612b4281872d24663e7c4d196dd0cf63f4c38584ef112e4e044a090b52f6a467c93a90390b76259c3b1875b0d4244f4ac89035111a59b43f156f1933249fc4cd89a123b62c1c58e954f1c5e2e94ac48f7b133e5c6c6108be12de25a3cb2d96eaade326a44d5899f134a26844cc927f13362c1c9828b1d2a9e38bcc4f9315174a56247bd91cd2e363084c128fcf086239946d98ec31c765bc4a8889a72636545c4d289ab13323b0c4d48431236a0c1c187971b257e5944a8889a727ee400469e8d1321b24c9c6bf96111b66364c90d97452c5e368c6d295d72efa236c73b899d1f72246c2e195fd2f4d5bc6583930524fe2c744cc899b2a9e38bcc4f8ba52b123dec8e6899f2e363084c1293151f9e38ec4d589a5135210c46898d3d1b263b0c4d18cfd09de3df4b788d13160e4c1493f8b1d1332266caa78e2f313e2e94ac48f7b239a267cb8d8c21304a4c547e78e3b19fa3df499589a319823e544d489ab17c210c48ed8d3d1b263b0c832899d1722405c9f38cb72b524dfc683962f1f565df40d68bf72eee449c7fe936d30aa5b0c6938d2929364ce46bf8879200a402ab78c9a71b02425419696f72ab24594ba297ad22465bc4be1813904aa39144ce97852f39545e0da95551fb54c6e6608b07260a2c744cc899b2a9e) (q (ReplayFast.packedGroup 6 0x53146bf861f2f595e6ebf9960b305e349c694979b2f2e21e4acf8b0923da58d45c8934330323a6a96ed30f1356267c497958b25ba3bd4bea5423934a1e244d5930f133e24bcac581df05f60104a1191f52aa25b1c89989a3293262ac4d397b1128243ac8da899b25be528c2589154ad8f4bb44d458ab865a26a2899d58b008226ac987899f125e077c4d2913331565b1a899c99b096244caa11d4751355437e4d5930f133e24bcac581ad21be4fcc21b97d4b07760ec0839422a26759548998ec9277546562c891949e833cdca898fc0a2ab52fc9dd91551e82514cc3e5133933e266c2588733125e3b7c9dd91331df2514c8ca573d933e266c398973cae8f214cba3558b9356562cc3690bd261e267c4ce85f3235d562e9878ba3133a2e3cac597e71d7e267c8fc90bd30322c24c6f9801305a58a46109825262e52f438a871b0be65244b4686bd2ac63e444d28cc12bda24bc8d792e91fb2472c790953713362c7c8d687351dae3da4a7e97fd1cce3e5478d89ab1d5e06b40da8bf717c248acbef9587302256dc7d8930f133e26944ce90bd0cb248142f991af29223f6476b8f1b123e60647da92e9235a5a344978f211ed226ac8fc899b29fa2e3c5d18b092c52308458f97fd2b165f9c75f98df300260946608f952ac62f840d68bf72fbe56dc915982d262e57b435e9371261e267c4d2899d217a17cc8d794911fb23b5c9748e671356266c0da955527794dc6656899b29fa47e4ab18b09035a2fdc58f8be12b0e472cc0893712a723abcafc89a91b2654cc0d6899b2a6e3e44ab3967b205a435c93290c720b257c48b795deaa6754cc45a8d81261247549ba95832d914c26ac3981126e254e44d18cff26123b0c97c8fab201d3ec668983111f625dbc68d921d2afa40b4a9c95f1195a5e6cba58d931eb6430cba992d520ea61547d589a319fa4ce4ab592fd1ca24dda78dd0bd261e267cb148c21174626745c7958b2fce3afc8fc98191612637cc009825198217cc974899b29fa2c7cbfe8f952d1a24bc7908f69292226947ec8ed70e6a46bca9b91cb305a4c5caf68659240a121ca5e87150e36173c35e95631f22269c6bf8f1b11a2237446b98c1135626a483a81ad17ee540c5f0922b2ffe56dcc089079261e26944cf899d0be642f48d789ab036a52447ec8ed71cce427283cccad26e254e483c89ab125e26742f989a92fa6364c3c4891f209a223c99497530fc6560cae597152ab61d9c8e6962b2012140498095f126565d2c1d3924ea0f341e44d191711ca141e68d6899b06223ec490e80db20f25b7a85ed0bd133a26a44d5843122b6268cc3696f71f8e5d7c956515b934a0c34aa95205933a247c90250bda61e267c497899d0be626944d489ab08621e2485e9537036606d484e97d322b64c3c4cf892f0be626a44d287892fa610c4b4c82f725aa630ca9f89a722463b44a7c938f25be266c25895e0a2b7268c95591232d16509ca95915aa17b26ac3c489a908624c3c4cf892f133a17cc85e509d85f6555484e515ba0925324945553f88624c3c4cf892f0f1254fc95591230be6456ca9b9495134a0bdc875549593361ccc2589655292946aea9b86f3235544f64d184ed10c244f2b5dcf6909624d5c4cd582fb05e5aecb0551af933a267c8d78f771fb160bec17934726d94c264d18cff2ff24c22c55c1b53155514e4cf84b1125e1ccc76f93bb28a613dcc5290ecb09b182cc268fc0aa7f4ed4196953f134d3dde8d68f76a92b52549dd577399fa5dcc98990c5265d4c4e67e977328d633f44d194832626461c88553739b26344c656910b2c1661548ab937326da47147f196312a4639bc7d25503933e26748fc899b163e53f4a8155e19232267c4cd87330b8617ccaf094951f054bfea41962f2e2a4ce497f900926024cacbaa95c52ada50aabd6c9ab135210c419695592dee5eb40da82392ab956c64d584312ab256c41ac9200b18f631c6bf90d91a264c2c6108fff2afe4414b0889ab08622f845c8899d1b2607440e998392ee6486cb17971526724bfc804930126565d546d195c5229250acb058d1b220e5c4c8f69635163e2c7406480c3292607f4aee91690832630aab6d60b23da55b2a81cbf71746267c5c7950325cd3e0e7c1875922ee4884a878f4f2a46424a921cc21304a2f8492152e9933e1ccc7ec5005934e42546c098c717c233f48f697732e263cd4883961120093fce6c089a71fe657e497453779b024ddc4d34e41963a266c8f68e4128794dde9bb930320124c0499b9196aadb5c4cab6582d9d7e60b289ad1351d7d5c66b179718b15f58bcc2a98aea6134dbc9848e3eab6f3304bff95b69f9f33047e791cb1d01441e883941ea6eb4ca4b5d976ea66f369c99b9374afe7269c6c0900fa01e5fcc97f900926024cacbaa90951b2250aaab6d107283e346aadbd1cb210562be7d598ae9d8743649945005a66a47bc8024e81a20a3a0293fc9a524fe3b0c12695b6a91f5c04a4794832b064cd497f900926024cacb8a8d3d2c5d4ba6a4792e8ad934cd4ba996c8b15f4ce4c574e819d02523ca41962f1f565ffcbfc8d1b2c16615499c92ff2ada4022997d6112c5e4cbaab6d301265655b4baa532fae2a572c8e6932b265d49fe93f954320423b0a93fc9a5133249fcac489a91356550c19c92ed134256844d184ef08624aac8918ec304a6) (ReplayFast.packedGroup 6 0x5cf476f93bb1df21f9c3719660a08326ac21b81ad261e267ca118607125e5f544d581ad208226a2a5fd73d297e59d479c9758af03267c497899b2f025a52a11c9ab134a4c3c4cf942327e606d486f958b03be182c76b91ab0be624bc78089a7251e3b1c7658f910d7a173cbdb941327d25d2c86396bb224a478cbc793cf0072469cc26961d22d64a62947d58b1356269478089a7251e36049878ba321be267ca11860b248633049f985f330723e54a3a91cb195a51ac84187891842476c5fb930b1fa257b40da81b303be074c8d586030c1254444d18cfd26ea5fe469e96112c6a07f40f791112ad64c4c7608f8f0d7e13b488591ef2c5e5fccb058d1b1a26409cb8a5313a626268c3018609289e409c7ee53139a264c4c68d962f2fe6582cadd95d1307558d666089ab134a4c3c4cf942327e617ccc1c9475195a51ac6108ba321be476c5fb930b2b16490c7e895ed1f2a472c841951113464dd47808d811a7a584467e97f90f122f840da81b3172224bc4cd8b1d2c6a41249878ba3133e508c2f98b91163a58d44cd84b11a7a54444d18f01134e51d465687891842437c8ed8bf72616562c4d5860b24863f44af693f3036a06cc0ef8ed7307246ac760901b221626a46c98631065a2eec7ba90051c963d04a5f5049a7b6412468994c92626346cc6a962f2fe6582cc17949b30e15c566c089a71352364c84a832d2ab25c5499a91233106473495290ad20124b8c9808e53076e4caaa88cf01134e54444d44f0193564c3c4cf94230c16562c8d585f303be246478089a312824e042df93a913521394c268fc1007256c4a9353819a7a33044d589a5261e267ca1193f30be660e4a3a8cad28d6472c7808cfd2ff2268c3ae8c211746437c8ed8bf72616562c30592431fa257b47ca908326ea250448c8789036a06cc0ef8ed703a62e448d5892f2702344c68d93132c5e3eacafa81fd03de43ac8a791112ad60bf4a05910b2c1626a46c995d7315d57d68e58cad17c2476c5fb8cc113362c74afa87e70fda4124b1c910b20364794b058d930c625d0cc2a8bbb16124ce49839156abeb57d488987b8a703268c4a0944f27024b3c7e04f01a8ea32b44d2878913564c3c4cf942327e606d40d98ba32b16437c305924303be3b5c8d585f323b62fdc49782f71a7a3c04aa9946f30d2266c96f94a3096252fc8b68f4127b23dd442993b51cd600e48a090490b9e478c795933f135233fcc6351419336450477c84f72e3a4654941547593564c3c4cf942328ea4fcaa11c9ab261e267c49794232fa626a2a11d423195a330461090df17ee476c9878ba313564b745f09011318a6094b8081b5036654dc9858fff23964c843c4958b133e46b4a8989a319fa3c1469e8f752c5a26943c492dd2a6e46b47ba9513134626ac0da81b32846437c987899f125e24648dd951313462504a11875d12321e2496e9537235a3dd469e8c2121be2fdc8ed930f174626ac5f09011318a609467e8f05036a06cc9858cad1ffe33048e59321133e3b1c76086bf09da509c8f2910b254a2e44c1c97431e6a51ac58497f931be47bcb178fab1c8255ac888913d22a6344c6c988bb1afe4bfa720cba323b62fdc9858cad1ffe33048e5932120226314c128f051d823b1c8858f3528d65fe48f7962f1f56266c72094332e26364c42591c51a264dbc7e7960b304e4dca8ddcf37096212a4257899b2ad644448dd91991de64572b16c9a71b0258b46c089a71a7a33f44d18c2117ee476c5d18be120226314c1281b5036654dc9858fff26423b1c760910b1e6a5844b8c91112ef250cc4d48d931096425499a8d1328195de658f97e92ef251acbfc91ef2c5e5fccb058d1b1a26212ca14571993463b04763910b19fa54dc4cd8b1d28665fa44d48d9310965de484a93351a2651ac98997f92e3158b6b1694fd2ad644447f98b1f2fd25de4a3593752ff25844a2b8d131a3654e4b1797f32c1660bc694949b2f2e203cc0a8b0923da589cb6c562d99fa268c6108ba320226314c12930b1ffe33048e59321133e24bc4cd84b12c5a44e49dd95052ec226a46c98e4b2ab6344c21890952b364314b59948ea8af24bca27945710865a927f9cd81134e267c49784b12c5a44e4a8297611352364caad8d130862566c86296b32c223fca79bc99f125e44e49dd904922263942a89d1ad25ba54dc4d28789261e267c49782f721d6554c7ba899b25be528c25894bf0fce544c4248f37101261cc9ad880aa35b508c6568cc11842437c5fb91db261e2e8c4d592dd17c24044c6298252e0254dc9858fff23964c844d28789133e562c0ef91ad0e663b5ca57932513362c7c09794fd06225fa4ad1977928d6420c97989a5261e267c399899b0622554a979c9a319fa55ac9ba97f91a7a4bcc741979b1356437c987899f0e66266c8758d3d1982508c65692dd163e5fa4bbc946b239633f4bfc8ba323b62fdc9858c211ffe4c845f09011318a6094b80908313464dd4ab589a5062253f4ac591ad295e28cc39387352a6e1e24497944f23aa47bcb178fab21a2268c8ea8cfd0eba2504b7f8d93227a2c24aa29797276262ba868d7f32c164dbc8e297132f2e2c24277809d21a247dc7b490c7284a6074b42916d0fd25ee4a60579b9a26346ca9c962f1f565e6c68989a32ad624643ae894126ca502c4d48d9308624b04a8a94312912))) (q (ReplayFast.packedGroup 4 0x472c37291e527b65414aad8e5d2b36474c7f651cba39633046568ba323b62fdc9859319264226a44d390951b02267c497860708625f54be98d9319fa268c395867b2ae62c24bdd90192e023c14bb98ff31a265d1ca19581f963e607c4b389690dca442c48c8941281639448de93fea217269c88598ab1b02269c8e58cc1195a2e8c8ed8bf7261644d47ac931926425fa467e89a3133e513c5f08d1328865f4478290c52c22520cb1797f32c16346cbfc946b13524bb4aac983922464d0c7b8581fa39633046568ba323b62fdc98591351eb24c6499097e9133e1cac33d8607125e607cb879089134e36045f094432fa2513c68989a925da4254c1c8d932ee5442e4cf910b2ca65292a27d44f1dea480c955912321aa212cb9b9456af033b449878ba32082476c5fb930b133e508c395867b1a7a26943c48607135624bc660899b163a5e0425896bf2fd244d468989a91b263d6421894bf25be595488991b52516268c67e8cad23965f4c98c932125da4aac80c91232e023c14b4598392d8a269c6c08ff3212a5dcc27691e0ad8b267c395867b0c0e2464b628f37281646f48f0c6e523c152fe4cd899f0c0e24bca5f4ed19da260dc4d44ed1934a4c3c4cf94230e5619ec3c48607135624bc4cd84b1135210c4be992ab1da2448c85f92cd2946) (q (ReplayFast.packedGroup 3 0x2694bdf8789061a26a411e843127ee4ed49be9515134a4c3c18689a72f7e1e244d493b526fa4fdc48c913d29864c3a89ec9a30eba44f2a8ac2bf2986545289ed13d280d4ed69da92ecaa2b268c4d389190eba5454a03530fa61e267ca118607125e2694820867b0e563b447c896a9313644e4a09915d13363da4ba590c726ad3b469879041133e508c395867b1a7a26943c48607135624bc76897811fde43ac744952b1346607c98789a51356508c3c48d3d20823b44bc083111fde3a24875952b1346267c395867b0c0e24bcac58ba309625b6c85c89a908625f4cbea92ab17c2073489190112d165b147ac9839134e) (ReplayFast.packedGroup 0 0x9a124fe26a4987988913564c3cc36930f1356)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x408400400a000008000000000000004000000008400000810000004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x408400400a000008000000000000004000000008400000810000004000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleBLeaf.s0 := TripleBLeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x408400400a000008000000000000004000000008400000810000004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 52, 59, 82, 87, 122, 183, 205, 207, 218, 230, 235, 242] 0x408400400a000008000000000000004000000008400000810000004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 41 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 121 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j7.mp hpred)
