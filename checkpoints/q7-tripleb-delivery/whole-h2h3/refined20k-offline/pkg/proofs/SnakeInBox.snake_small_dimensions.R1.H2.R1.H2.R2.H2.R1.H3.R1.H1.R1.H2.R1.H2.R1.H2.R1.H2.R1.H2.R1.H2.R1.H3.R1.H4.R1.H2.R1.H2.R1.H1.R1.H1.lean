import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b232462889)) (.fork (leaf 0x1b616c2981b) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x19e27c4780f) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1da1b43284d) (leaf 0x114621440))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1de3ac578ab)) (leaf 0x10d1a7)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e234467891)) (.fork (leaf 0xea1a432845) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xde13c1780f)) (.fork (leaf 0x1b62ec4d893) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1da39471865)) (.fork (leaf 0xfa1d432855) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xe214427849) (leaf 0xc8589310)) (leaf 0x1722dc5a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1be17c2d84f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x87)) (.fork (leaf 0x1ae2644b893) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ba3544e85d)) (.fork (leaf 0xee1cc29833) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xb8569236)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ba3646a895)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xea1942a845)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1da3ac728ad)) (.fork (leaf 0x20220430841) (leaf 0x141852))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x124898)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(bitC h 18 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 6 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1b633c6588b)) (.fork (leaf 0xfa1742d855) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1ee35c5b877)) (.fork (leaf 0x13a2644a893) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1021c437831) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1ea3cc728e3)) (leaf 0x1d62bc5588b)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1b6354698c3)) (.fork (leaf 0xee1a433863) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x15a29416825)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1021e43b839) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x122894)) (leaf 0x17e2ec598ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1de33c4784f)) (.fork (leaf 0xd619431823) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1b22844c889) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xc157b2f4)) (leaf 0x17a2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1d61ec3686b) (leaf 0x134838))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x2023f44087d)) (.fork (leaf 0x14227c48821) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1e638c69873)) (.fork (leaf 0x19a2744688b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xdd5b3364)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(prev h 4 7 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(prev h 12 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1b6334658c3)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1288a0))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1ea3545a875)) (.fork (leaf 0x14224447889) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f23646b859)) (.fork (leaf 0xfe1bc3584f) (leaf 0x11762726c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1be35c678c7)) (leaf 0x1d62bc568ab)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e234466891)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x130830))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xba16c0e81b)) (.fork (leaf 0x1ba2744d81d) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xfe1dc39867) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xe214426849) (leaf 0x121812)) (leaf 0x1722dc54839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1de33c6588f)) (.fork (leaf 0x10218428821) (leaf 0x12c828))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x6a054)) (.fork (leaf 0x1ae27c4b817) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xe618c29833) (leaf 0x126645274))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xbd5732e4)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ea35462855)) (.fork (leaf 0xe21a433829) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xea1cc2a853)) (.fork (leaf 0x14227c4e891) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1de3ac678af)) (.fork (leaf 0x15224444809) (leaf 0x142854))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xdb5af24a)) (leaf 0x17e2ec4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 12 3 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1da374688cd)) (.fork (leaf 0xba1542681d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16a2744c895) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1e61d439863) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xb4561234)) (leaf 0x15e29c4782f)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b635c69853)) (.fork (leaf 0xce18c23827) (leaf 0x106605262))) (.fork (.fork (leaf 0x9611421803) (leaf 0x720dc1a833)) (.fork (leaf 0x14227c4d897) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1d638c6586b)) (.fork (leaf 0xf61cc3585b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xb215429845) (leaf 0x123896)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1c2344678cd)) (.fork (leaf 0x1c61cc33863) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x15222414809)) (.fork (leaf 0x1b62744d893) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1d6394718a3)) (.fork (leaf 0xfa1d439835) (leaf 0x13d84a))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xc4d82302)) (leaf 0x1ee2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0xda1ac3284d) (leaf 0x11161b434))) (.fork (.fork (leaf 0xa212422809) (leaf 0x17e2dc4f897)) (.fork (leaf 0x16a2b4548a5) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f23d4798e5)) (.fork (leaf 0x10f18d) (leaf 0x145683286))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0xe05b924c)) (leaf 0x1ae324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 1 2 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 5 7 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(inc h 13 6 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1b633c668cb)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x11018f) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1b235c6a859)) (.fork (leaf 0xe21bc3382f) (leaf 0x115623444))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ee3cc5b8b3)) (leaf 0x1722a453889)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1e2344668c9)) (.fork (leaf 0x1ca1a432845) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xea1541a815)) (.fork (leaf 0x1ba2844e89b) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1da39462865)) (.fork (leaf 0x1ea1d432855) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xe214427811) (leaf 0xca58d240)) (leaf 0x1822e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1be3446784f)) (.fork (leaf 0x1be17c2781f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x5b036)) (.fork (leaf 0x16e27c4b893) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1e61ec39863) (leaf 0x124e42274))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0xba56d236)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ea3746a895)) (.fork (leaf 0xd219c32849) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xca13424845) (leaf 0xbe16c2784b)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x14624c41803) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xd95ab248)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 7 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 11 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1d636c6588b)) (.fork (leaf 0x1ba1742d84d) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x10ea1b)) (.fork (leaf 0x1aa2744a893) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1e61dc3a873) (leaf 0x138840))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xb255d2b8)) (leaf 0x1d62ec5582b)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e635469893)) (.fork (leaf 0xee1a433847) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xee19c1b827)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1de3ac7186b)) (.fork (leaf 0xfa1ec3985b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xe615429813) (leaf 0xd1d9c336)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xd619c31843) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x14620c11803)) (.fork (leaf 0x17627c4e89b) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x2023846c8d1)) (.fork (leaf 0xf21d439855) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xc357f23c)) (leaf 0x1ea2f45a895)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1d61ac2582b) (leaf 0x110619430))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1822844e821) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1438d6))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0xdf5b724c)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(prev h 0 5 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 9 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 5 4 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(inc h 13 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1d63346584b)) (.fork (leaf 0xc21742d855) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1a224446889) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xde19c2782f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ea3cc6a8d3)) (leaf 0x1d62bc558a3)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1ae354698c3)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1422741081d)) (.fork (leaf 0x1422744681d) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1d239464869)) (.fork (leaf 0xfe1dc33837) (leaf 0x13666527e))) (.fork (.fork (leaf 0xe214426811) (leaf 0xce595242)) (leaf 0x1722d454839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1de33c6388f)) (.fork (leaf 0xce19431843) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x2102202402803004)) (.fork (leaf 0x1b22644b889) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1be36c6789f)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x128649276))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xbf57723a)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1d21e434867) (leaf 0x10de14266))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xea1cc32863)) (.fork (leaf 0x1822844f899) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1922a444809) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xdc5b1360)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(prev h 12 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xc217c2d84f) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x2023fc60881)) (.fork (leaf 0x1aa2744a815) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1c23746689d)) (.fork (leaf 0xf61dc39863) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xb6565234)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e636c698c3)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1722dc1c837)) (.fork (leaf 0x13e25c4781f) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xd5da4246)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1c2344678c9)) (.fork (leaf 0x1ca19431825) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x13a2340e80d)) (.fork (leaf 0x17627c4d893) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e63ac718a3)) (.fork (leaf 0xea1cc2a835) (leaf 0x13065927a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xc6d8623e)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xda1ac2682d) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xd214424809) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x16e2bc548a7) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x19e27c4788b) (leaf 0x146685286))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x12781e)) (leaf 0x1ae33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 10 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 6 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1f23646b8d5)) (.fork (leaf 0xe21bc35867) (leaf 0x114e22442))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ea3cc5a8b3)) (leaf 0x1161a7)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1a233c48851)) (.fork (leaf 0x1ca1d434865) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xba1540e815)) (.fork (leaf 0x1422744d895) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ca38c62865)) (.fork (leaf 0xfa1d42a835) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xc214427811) (leaf 0x120890)) (leaf 0x1f22e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1a233c6388f)) (.fork (leaf 0x1be17c2d81f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x4f01e)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1e61dc39833) (leaf 0x13a844))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xb956b236)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ea3646a895)) (.fork (leaf 0xe21a433865) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xca15422843) (leaf 0xa213c2684b)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1da3ac668ad)) (.fork (leaf 0x14622c41803) (leaf 0x13d673282))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd85a9248)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(bitC h 18 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 11 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1d633c6584b)) (.fork (leaf 0xfa1742d84d) (leaf 0x129822))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1aa2644a893) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1c23746d89d)) (.fork (leaf 0xf61dc3a873) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x10614b) (leaf 0xb155b2b4)) (leaf 0x1d62ec558a3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b635469893)) (.fork (leaf 0xde1a433847) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1021e42c839) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xd159b244)) (leaf 0x1762cc5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xe619431823) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x11620c05803)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x116a2b)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x11e88c)) (leaf 0x1ea2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1d61ec35863) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x101147) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1422744c821) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x19a2744888d) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x12689c)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(bitC h 36 0 2 (by decide)),(prev h 0 3 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 9 4 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1d636c668cb)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1a224447889) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1be3746d85b)) (.fork (leaf 0xfe1bc3384f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1da3ac668cb)) (leaf 0x1d62ec568ab)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1a233448851)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xbe16c0f81b)) (.fork (leaf 0x17a2844e895) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ee1dc39867) (leaf 0x13f84e))) (.fork (.fork (leaf 0xc214426811) (leaf 0xcd593242)) (leaf 0x1722dc4c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x19e32c4784f)) (.fork (leaf 0xd619c32863) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x73066)) (.fork (leaf 0x13225c4a889) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1e61cc31833) (leaf 0x13b846))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x11d80a)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1ea3544a855)) (.fork (leaf 0xf21a433849) (leaf 0x10d613266))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x20238440861)) (.fork (leaf 0x1c22844f89d) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x2023c4778d1)) (.fork (leaf 0x15226444809) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xdbdb035e)) (leaf 0x1fe2fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 12 4 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xfa1742a81d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x2023fc778df)) (.fork (leaf 0x1aa2d44c895) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1e61d439853) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xb5563234)) (leaf 0x1de2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e635c69893)) (.fork (leaf 0xee19c23827) (leaf 0x107607262))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xee1cc1b833)) (.fork (leaf 0x13e26c4781f) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1d632c5586b)) (.fork (leaf 0x1021f43685d) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xb215422815) (leaf 0xd4da2246)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1a233c66891)) (.fork (leaf 0xe61ac31823) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e6394718a3)) (.fork (leaf 0xea1cc32835) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x11f88e)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xfa1b43584d) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1f23d4798b5)) (.fork (leaf 0x19e27c4888f) (leaf 0x145e84286))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0xe0dba24c)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(inc h 1 4 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 10 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(inc h 13 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x19e3346588b)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x11518f) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1c23646b859)) (.fork (leaf 0xde1ac3384f) (leaf 0x1368bc))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1da394668c5)) (leaf 0x1d22e454889)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1c234466891)) (.fork (leaf 0x1ca1b432845) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x13e25c0f817)) (.fork (leaf 0x13a26c4681d) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ea39462865)) (.fork (leaf 0xf21dc39867) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xcb58f240)) (leaf 0x1822e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1de3446784f)) (.fork (leaf 0x1021842e851) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x6604c)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1e61ec39853) (leaf 0x125643484))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xbc5712e0)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ba3544a855)) (.fork (leaf 0x1d21a433865) (leaf 0x1338b6))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1a233c2884f)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1e23bc758cf)) (.fork (leaf 0x18628c41803) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x12581a)) (leaf 0x17e2ec5783f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 7 6 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1ba344668c5)) (.fork (leaf 0x1ba1742d81d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x2023f47a8bd)) (.fork (leaf 0x16a25449815) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1e61ec3a873) (leaf 0x11de34270))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xb355f2bc)) (leaf 0x15e2ac4782f)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xd219c23827) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1622b41882d)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1de3ac5586b)) (.fork (leaf 0xfe1ec3985b) (leaf 0x1408d0))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xd2d9e33a)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xe619c31843) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x12222408809)) (.fork (leaf 0x13e2744d81b) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e63ac728e3)) (.fork (leaf 0xfa1d439865) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xc3d802fe)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ee3646b897)) (.fork (leaf 0xe21b43582d) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ba3544e895)) (.fork (leaf 0x15629c51883) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x144e82286))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xdfdb824c)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(prev h 0 7 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 9 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 5 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 13 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1d633c658c3)) (.fork (leaf 0xc21742d81d) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x340580a012223846010) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1de1bc3382f) (leaf 0x1378be))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ee3cc6b8d3)) (leaf 0x1d62ec578ab)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ae35469893)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x7a0d416825)) (.fork (leaf 0x17a2844e81d) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1de3b4758ab)) (.fork (leaf 0x106a0b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xcf597242)) (leaf 0x17e2f45d8ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1de37c6788f)) (.fork (leaf 0xe61ac32863) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x2402803004003004)) (.fork (leaf 0x1b22644a889) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1be35c6789f)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12964b276))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xc05792f0)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1d21a433829) (leaf 0x10e615266))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x2023c440871)) (.fork (leaf 0x1822844f891) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ee3cc71873)) (.fork (leaf 0x13623445883) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xdcdb2362)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 8 7 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(prev h 12 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xfe17c2d84f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x85)) (.fork (leaf 0x13e2644b893) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ba3546689d)) (.fork (leaf 0x1e61ec3b873) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x11b806)) (leaf 0x360300588ae1582a048030)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ba35469855)) (.fork (leaf 0x398370680ce18823026) (leaf 0x10960b414))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xba15426845)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x2022043f841) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xd65a5348)) (leaf 0x3783f0600bd1682b04e03c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1c234467891)) (.fork (leaf 0xda1a432845) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17627c4d88b) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1d2394718c5)) (.fork (leaf 0xf21d432835) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xc758730c)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xfa1b43282d) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x17a2ec568ab)) (leaf 0x16e2bc53827))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x144858))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xe25bd24e)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 91] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 88 [87, 86, 84, 96, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 10 7 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 6 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 14 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1b234464889)) (.fork (leaf 0xf616c2581b) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x19e2bc4780f) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfa1b42682d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1722dc5a8b3)) (leaf 0x1111a7)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e234467851)) (.fork (leaf 0xea1a432825) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x7a0d40e815)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ea39471865)) (.fork (leaf 0xfa1d432835) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x120810)) (leaf 0x1722dc5a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1de344678c7)) (.fork (leaf 0xfe17c2d81f) (leaf 0x12b826))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x4e01c)) (.fork (leaf 0x16e27c4c897) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1fa3746689d)) (.fork (leaf 0x1e61dc39853) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xb8d6a236)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ba3646a855)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xca13422843) (leaf 0xde19c27847)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x12622c41803) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd7da8248)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 45 [37, 61, 13] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(bitC h 18 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 11 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1d633c6588b)) (.fork (leaf 0xba16c2a81d) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x112a23)) (.fork (leaf 0x16a2644a893) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1c23746d8cd)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0xb0d5a2b2)) (leaf 0x1d62bc5582b)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xee1bc34867) (leaf 0x103e00260))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xea1941a825)) (.fork (leaf 0x17a2744681d) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1021e434839) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xb615429813) (leaf 0xd0d9a244)) (leaf 0x17e2ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xe619431843) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1b22e44c889) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1be35c4f85f)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13c848))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x11e80c)) (leaf 0x17a2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1d61ec3786b) (leaf 0x1348b8))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x2023fc4087f)) (.fork (leaf 0x1c22844e899) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e638c59873)) (.fork (leaf 0x19a2344580d) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x12681c)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(prev h 0 2 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 9 3 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1d6334658c3)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1f23dc798d7)) (.fork (leaf 0x16224447889) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1b235c4c859)) (.fork (leaf 0xde1ac2782f) (leaf 0x11762744c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1a233c668cb)) (leaf 0x1762b45588b)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x1e234466851)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1308b0))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1422744a88d) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e23a4728a9)) (.fork (leaf 0xee1cc33837) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x121892)) (leaf 0x1f22e45b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1de33c6584f)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x6b056)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1e61cc31853) (leaf 0x126e46274))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xbdd742e6)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1aa3144a855)) (.fork (leaf 0x1d21c434867) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xf61cc2d853)) (.fork (leaf 0x1822844f89d) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1de33c5786f)) (.fork (leaf 0x19224444809) (leaf 0x1428d4))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xdbdb024a)) (leaf 0x17e2dc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 12 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1ba3446684d)) (.fork (leaf 0x1ba1742a84d) (leaf 0x12a824))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1aa2744c895) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ba36c6685d)) (.fork (leaf 0xea1cc29833) (leaf 0x11f637270))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xb4d62234)) (leaf 0x17e2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e635c698c3)) (.fork (leaf 0xee1bc33847) (leaf 0x106e06262))) (.fork (.fork (leaf 0xa611421803) (leaf 0xea1cc1a833)) (.fork (leaf 0x13e26c4b88f) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1d638c5586b)) (.fork (leaf 0x102a03) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xd45a1246)) (leaf 0x17a2ec5a83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1e2344678cd)) (.fork (leaf 0xe61ac31843) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x19222424809)) (.fork (leaf 0x1762744d88b) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1e6394718c3)) (.fork (leaf 0xea1cc32855) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x11f80e)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xda1ac3282d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1be35c4f897)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1f23d4798d5)) (.fork (leaf 0x15e27c4888f) (leaf 0x145683504))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xe05b9370)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 1 3 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 10 3 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(prev h 13 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1d633c668cb)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x11218f) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1c23646b8c9)) (.fork (leaf 0xfe1bc35867) (leaf 0x13683c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1ba354668c5)) (leaf 0x1d22a453889)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1a233464851)) (.fork (leaf 0x1ca1d436865) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17a2744d895) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1da39452865)) (.fork (leaf 0x1ea1d432835) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xcad8e240)) (leaf 0x1822e45b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1de3446788f)) (.fork (leaf 0x1021842f851) (leaf 0xf15db256))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x5d03a)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1c237c6b8cf)) (.fork (leaf 0xf61cc29833) (leaf 0x125643274))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xbbd702de)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1ea3746a855)) (.fork (leaf 0xd219c32829) (leaf 0x133836))) (.fork (.fork (leaf 0xca15424845) (leaf 0xf61ac2d84b)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1da394668ad)) (.fork (leaf 0x18624c41803) (leaf 0x13e675282))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xd9dac248)) (leaf 0x17e2ec5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 7 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 11 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1da374668cb)) (.fork (leaf 0xfa1742d81d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x110a1f)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xf61d439833) (leaf 0x1388c0))) (.fork (.fork (leaf 0xba14426845) (leaf 0xb2d5e2ba)) (leaf 0x15a2ac4682d)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b635c698c3)) (.fork (leaf 0xee1a433827) (leaf 0x105603262))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x620bc1682b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1de3ac658ab)) (.fork (leaf 0xfa1ec3585b) (leaf 0x140850))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xd259d338)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xd619c31823) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x18620c21803)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xf21d439835) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xc357f2fc)) (leaf 0x17a2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b235c63897)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1c22844e821) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x19a2744680d) (leaf 0x144681286))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xdf5b736c)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 0 6 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 5 4 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(prev h 13 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1b633c658c3)) (.fork (leaf 0xc21742d84d) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1a228448889) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1be36c6585b)) (.fork (leaf 0x1de1bc3384f) (leaf 0x13783e))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x1be36c6b8d3)) (leaf 0x1762bc5588b)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x14227c1081f)) (.fork (leaf 0x1ba2f45089d) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1d239454869)) (.fork (leaf 0x1ee1dc33837) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xced96242)) (leaf 0x1722d44c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1de33c6384f)) (.fork (leaf 0xce19431823) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x610a212422843084)) (.fork (leaf 0x1722644a889) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xbfd782ee)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1d21a433849) (leaf 0x10de14426))) (.fork (.fork (leaf 0xce12423843) (leaf 0xee1cc33863)) (.fork (leaf 0x14227c4c821) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ea3cc69873)) (.fork (leaf 0x11e23445883) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x102159) (leaf 0xdcdb224a)) (leaf 0x1c631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(inc h 12 6 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xc217c2d81f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xee0e41b833) (leaf 0x5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xf61dc39833) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xb6d66234)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e636c69893)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x10960b264))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x20230440841)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e23b4758cd)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xd5da4346)) (leaf 0x1fa2f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1a233c64851)) (.fork (leaf 0xea1b434865) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xda1341680d)) (.fork (leaf 0x1b627c4d893) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e63ac71863)) (.fork (leaf 0xf21d432855) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xc758723e)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xe21b43282d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x17e2dc578a7)) (.fork (leaf 0x16e2bc538a3) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x19e2bc4788b) (leaf 0x146685508))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x12789e)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 59] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 10 6 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 6 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x19e334658c3)) (.fork (leaf 0x1b616c2581b) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1f23d4728b5)) (.fork (leaf 0x10d18f) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1b235c6a899)) (.fork (leaf 0xe21bc3384f) (leaf 0x11562326a))) (.fork (.fork (leaf 0xb613425843) (leaf 0x17e2ec5b8b3)) (leaf 0x1622a453889)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1c2344668c9)) (.fork (leaf 0xd219422825) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x13a2540e815)) (.fork (leaf 0x1422744d88d) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ca38c52865)) (.fork (leaf 0xea1942a835) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xc9d8c240)) (leaf 0x1722dc5a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1be3446788f)) (.fork (leaf 0xfe17c2781f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x5702e)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xf61cc31833) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xb9d6c236)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ea3646a855)) (.fork (leaf 0xf21a433865) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xba16c2684b)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1da3ac6686d)) (.fork (leaf 0x18622c41803) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xd8daa248)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 7 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 11 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1d636c658c3)) (.fork (leaf 0xba16c2681d) (leaf 0x1298a2))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16a2744a893) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xee1d439833) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xb1d5c2b6)) (leaf 0x1d62ec5588b)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1e6354698c3)) (.fork (leaf 0xde1a433827) (leaf 0x131832))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xde19c17827)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1de3ac718ab)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13866927e))) (.fork (.fork (leaf 0xe615429843) (leaf 0xd1d9c244)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xe61ac33863) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x12620c09803)) (.fork (leaf 0x13e2744d893) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x2023846e8a1)) (.fork (leaf 0xf21d439865) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xc2d7e23c)) (leaf 0x1ea2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1d61ec3582b) (leaf 0x110619268))) (.fork (.fork (leaf 0x105147) (leaf 0x1da3345688d)) (.fork (leaf 0x14227448821) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x19a2b44888d) (leaf 0x143856))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xdedb624c)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(prev h 0 4 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 9 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 5 3 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 13 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1d63346588b)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x14224446889) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ba36c6989b)) (.fork (leaf 0xfe1bc3382f) (leaf 0x11862926c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1b235c6a8d3)) (leaf 0x1762bc558a3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17a2844e88d) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f23a472869)) (.fork (leaf 0x1ee1dc39837) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xcdd94242)) (leaf 0x1f22e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1be33c6384f)) (.fork (leaf 0xe619c32863) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x79072)) (.fork (leaf 0x1422644b889) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1e61cc29833) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x11d88a)) (leaf 0x1762dc59833)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xf21a433829) (leaf 0x10d613424))) (.fork (.fork (leaf 0x102145) (leaf 0xd219c32863)) (.fork (leaf 0x14227c4e821) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x19226444809) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xdc5b124a)) (leaf 0x2023045e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 12 5 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1ba1742a81d) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1aa2d44e895) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1e61d439833) (leaf 0x139842))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xb5d64234)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e635c69853)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1328b4))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1722d41c835)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xd55a3246)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1a233c66851)) (.fork (leaf 0xda19431845) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0xba1340e80d)) (.fork (leaf 0x1762744d81b) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1ea1d439865) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xc658523e)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xfa1b43582d) (leaf 0x13583a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x14227c4e89b)) (.fork (leaf 0x16e2a4538a3) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x19e2bc4888f) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xe0dba372)) (leaf 0x1ae31c61847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 10 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 6 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(prev h 13 7 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x19e3346584b)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x128820))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x12223c46889) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1b235c64859)) (.fork (leaf 0xde1ac3382f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1ea3946a8c5)) (leaf 0x1762bc568ab)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1c234466851)) (.fork (leaf 0x1ca1d432825) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x4207c0e81b)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ca31452865)) (.fork (leaf 0xf21dc33837) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xc214426849) (leaf 0xcbd9031e)) (leaf 0x1f22e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1a233c4784f)) (.fork (leaf 0x1021842c851) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x6704e)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1c237c6789f)) (.fork (leaf 0x1e61ec39833) (leaf 0x125e44274))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xbcd722e2)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ea35462895)) (.fork (leaf 0xe21a433849) (leaf 0x10c611266))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xba16c2a853)) (.fork (leaf 0x14227c4e899) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x13224444809) (leaf 0x13f677282))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x12589a)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 7 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1a23346284d)) (.fork (leaf 0xc21742681d) (leaf 0xeadce252))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1aa25449815) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xea1cc31833) (leaf 0x11e635270))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x11a804)) (leaf 0x17e2bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b635c69893)) (.fork (leaf 0xee19c31847) (leaf 0x105e04406))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1622bc1882f)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1d638c658ab)) (.fork (leaf 0xfe1ec3585b) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x123816)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1a233c668c9)) (.fork (leaf 0xe619c31823) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1322240c809)) (.fork (leaf 0x1762744d893) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1d6394718c3)) (.fork (leaf 0xfa1d439855) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xc4581300)) (leaf 0x1ee2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ee35c698c7)) (.fork (leaf 0xfa1b435865) (leaf 0x11161b268))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ea3545a895)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x10e18d) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xdfdb836e)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 5 6 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 13 5 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d636c678cb)) (.fork (leaf 0xba16c2a84d) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1021c43786d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1da3ac728e3)) (leaf 0x1762bc5582b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ae35469853)) (.fork (leaf 0xde1a433863) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xda19416825)) (.fork (leaf 0x17a2744a81d) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1de3b47586b)) (.fork (leaf 0x1021e43b869) (leaf 0x13766727e))) (.fork (.fork (leaf 0xb615429843) (leaf 0x122814)) (leaf 0x17a2ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1de37c6784f)) (.fork (leaf 0xd619431843) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x640a813024043084)) (.fork (leaf 0x1722844c889) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1be35c6785f)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xc0d7a2f2)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xe21a432829) (leaf 0x10e615428))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023e440879)) (.fork (leaf 0x1c22844f891) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ee3cc59873)) (.fork (leaf 0x15623c45883) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xdd5b324a)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 12 7 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xbe16c2781f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x7)) (.fork (leaf 0x16e2644b893) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ba3546685d)) (.fork (leaf 0x1e61dc39863) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xb7d68236)) (leaf 0x10e1b1)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1aa34c62855)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xca12422843) (leaf 0xda19426845)) (.fork (leaf 0x17e27c4781f) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1da3ac728cd)) (.fork (leaf 0x20220438841) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x124818)) (leaf 0x10e1bd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1c234467851)) (.fork (leaf 0xda1a432825) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1d239471865)) (.fork (leaf 0xf21d42a835) (leaf 0x13e84c))) (.fork (.fork (leaf 0xc214427849) (leaf 0xc7d8830e)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xda1942682d) (leaf 0x11462126a))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x17e2ec578ab)) (leaf 0x34c398570a814e28843026))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x15e27c4780f) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xe2dbe24e)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 2 2 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 11 0 (by decide))⟩,(bitC h 29 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 6 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(low h 83 [84, 81, 87, 67, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 14 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3b3a15ec2a31d990ade4b18a52856b158c559855885672144425883885631a2c34a86c6855f199c30f42ab9cea133473b42a9949a20dc589883485473b240bc8eca85432b4c209429b8536291214fc75f0eba057a13bc8b504ed0a6e3608af70d850a56083816285271d6c3ac815e84d305c413442779166057a0efc1df148d09d6438887314c509961328a4c820b04140b1426984d22922139c7f510c509c652788651626218a09dc13b14a109be527826f15860daa137c36f149d09b63aa8a5684d729243298a5284d31d5412d42678aba295a132c80704c71f8441b4261860a0bfc0a6425f949e058c12a87f310d5097631d8a5080fb124c24d807d0992058209ac8f3026a23e212dca4914361dca12cca0113cd095e0ec8a4684ab21d4437816284a729342f38875107509463558a42849f2884524424b9206092a126c3ab075a053209dc13b11ba092e4838162849316543bc42478232046c0b04245913222740af424390d2293a09dca5111b204ec46e424186ea0dec0b0423f9dd63bea0d9c1b31a8508f60d98d40847706cc69f4225836634f2110c1b31a7505fe0bf8c5c843b05fc62d421b82fe316210cc17f18ad08560bf8c548307060c627421383063132108c183189508360c18c488417060c6234187830e30c2104c187185d080e0c38c2c8403061c61541fb830e30a20fcc00b184107de0d38bc883eb069c5e341ef834e2f120f6c1a71785078606b8ba6834306845cb41d383422e520d1c1a3171106ae0d18b86830b2de40d5818516d507360d58b668397290437f41c9948218120e3ca3d0bd9071651f82e283831b7436f8a62821f043c52241b39a6e000469c41a983aa291a0d2c97712f2057a0cfcb9f1742067631c8a50830f30940b68c268307310c622817182e21bf45244171948e05c452a418198662a8461a417f98a205cc629417d8cee292a077cc11181e2f8c54c8be481b32fe40778bfa8017002c6058bf917f603f40058199034e302c06c8bb917922f6c00581a701ae302c06c8c0d17e22fcc5f18be517ae2f1c0d98bb681fb2f3454b8bce81b32fec5fc8baf151a2ec2005c1c101b2069c5e58199177a06945d681a1173a03f40bf81810306061c0be800b1df23bdc596400b80162cea0bec17d1691061e0ce8b528307061c5b0418183062dc20bfc17f170103f60cf8b8e81b3069c0cc80d70342068c5ef8be1179a2f3c5e48bb917762ebc5d88ba9172e2e2407e818503022da45b58b6516b203645ab40fd96f22dcc5ba80fd035107060d3819901ae2fd45fb8be317ca06c45ed8bc9177606ce5d38b9f150e2e820d8cbe517c62f345498bce835706ac5aa816716ad06ae0c08b5883531acc52241a7977e05bc5e0419981ae06945d540d7834e06a40cc818503022dec5be8b7516d22dac5b28b5901ae2d5a0d4c1a31715069e0d08b98834b06940d1819f171906960d08b9a83472e0c0018b8483432e440b48b92833f05fc0cc8b7e82ff060c0bf8b6e8307061c0c18b5e830f06740c38b50833b06740cf8ef71dea2caa0cfc00b167106760be8b46833305fc0c28b6c82ff060c0bf8b5c8307061c0c18b4e830f061c0cc8ef51de62ca20ccc00b166d061e0be8b44830b05fc0c08b5a82ff060c0bf8b4c8307060c0c28ef31de22c9a0c2c00b1669060e0be8b42830305fc5a5818103063bbc7768b228307002c598418182fa2cfa0bfc17f03023bc47778b248303002c599417f968205f651f8b3c801728ec597400980122b8c005417b80122b84005417980122b7c005417780122b74005417580122b54005400780122aec0054005800a29cc0034173800a29c4003416f800a29bc0034003800a29b40034001800229ac001416d800229a400141698002299c0014167800229940014163948228f452f4161947e28ec52e415f947a290452d414d947628fc52c414b946a002a0a3ca2d001505164ea800a8287200c003413b9002001a09cc7ff000d04d63fe800682671f6c00141318fae002a097c70d000d04963858006822f1c2400341078cc6001a082c661000d040e32e80068203195c00340ff8c36001a07dc619000d03e630b800681ef185400340f58c26001a079c611000d03c6307800681bb177c00140d98bba000a06bc5db0005035600385d9000902f600385d7000902ee00385d5000902e600385d3000902de00385d1000902d600385cf000902ce00185cd000102c600185cb000102be00185c7000102b600185c3000102ae00485c1001502a600485bf0015029e00485bd001502962dc8008814716d400440a18a3e002204ec2f50009026e1788004812f0bac002409585d20012049c2b70001024615a8000811b0ac4000408b855e0002043c187000901fe0c1800480fb0604002407b82fa001203cc179000901de0bb800480eb02ec0024071816e0012037c0b5000901b6059800480d702c40024069815a0012033c0ab00090196054800480c701fc000406180fa000202fc07b000100de03b8000805f01d4000402d80de0012015c06d000900a60328004804f00bc000402580520002011c027000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x157209ac13514a512de2b08a568963156452b44af8ac6295a255c4b714a912863bd8a48893f1ddc52444978ef22922245c7751491001e00387d8890b00043ee448382f2289a240c005100911de4318a4e82f705ec2db40e581ca290a23ac6a9148511ce3538a4288d71e9c525446982de1992230c8df14a1114e47d8a5288a323d4529444f91b629420e5c1710395113600082b888972374528444780061872220c83f149910de41e8a4c886b21b4527443390d6293a218c867149d10be0b6814882eb05d4229442382d2020206fc0df148503a60748a4281c3038452140e381c6290a073c0e714850ce619c8a4c8843059c01841db83b6291a19bc3371499107e25c8a548833130452a4417897e2952203c4bd14a910060b9818883af075c5234073800601ca156c00705590da61b48a4e87ff20dc52643fd82f628c21fcc83b14990dc61b88a4e86cf0d9c52743f391f2294a1f8c8f314a50fbe4f58a5687c3002451b43dd93ca295a1edc9ed14ad0f664f48a5687af279c52b410d821a2912085c10b14890f562ad8a5687a71b1c52243d182d2187a1e7c6cb14890f363608a44877b1b2452242038d8629120f7c0090b75068e26784d514c1031610180c51832306c6088c0f01de07bc0628c1901de303c6088c1b0dae2fec5ff8be903462f340be8bce83df290c0908bf917fe2fa40d180fd979a032c5e740c5877a07bc5fd8bf901fa07bc5fc83cd077a03140d18beb17a207b41ad819f03a606ac1cd81cd16c629e45b243cd83de2fe41de8a4317ca2fa406281a281fb2f8c5f480fd034503165e680c5179d0f2e5258aff0f4d0f2606780cd02990f1e2168927081d0f16648873719250f0e230814c8223044452243c19486030c08f80e287370e6c5bb41ef83de300a178c2f11d7d0efe1788ebc877b07bc602419f833e2e8a1adc35b17650eee52887ed127e23621dcc839149908de74c8e9b0a362952119c233154608da1becdab06fa36b21dbcce10f0e338a1dacdfd121237fa19dca4d0672026c19d41f38e7607cc0b1800502c10ece68e81e11a350ec66d588771b590ea63b98a48874f102c5488414867b0cf452643a59486038454780de874701643008a4486b309541ac816283bb077452343a183c21f143e38a47148a146402b81a8873f05ac52487c5148d0c9e5278301087e0c9a1cec9051202298a1b6c2c90992125a15aca4301d229dc07242a793d2226c528425b9492193c12d41f98a26063c27541f5945217ba0f0ca4b03c20a9c3e68a4683c31f4452241b1887e110452281a78c9e1b020ccc2b514ad061e01a81b68307293407c80ff106906061b68a4e82ff1c94393815e81db12ec52a40d98e421c640af40d7949a202c4df883e81a336ac1c68dac801706041ce817f03060684620818703ea078400580d70332069c6108c0f18462f340d880d9179e2f346088c0f173e2e840688685148503665d38bbb01b22f3c5e68c11181e2ebc5d880ed0d62291206ccbc9176e2f1c5ee8bf101b2301a0f0c1e117ae07e40778bec83eb07e407781f517e230240058c22873b0dac634418198f631e41ce818118d50e760d08c3d04260874104c36b18cd0686104839d03de30240d081f517e50e7660f81ef18062fe45fd8c1d18222a6c60741ef83422fbc5f681b1034706145e941a1830a07845ec418583de0e741cf81a103460e6c0c2439f833e2e921cec35b17690e6e1ce839b148a2dcc3008b74873b293c1ce839b148a2dd42ff8b72873b291c5ba805d16e50e6e5b9805916e90e6669480071a550e466b180051ac90e3e6b8838f1ae20c3c6b9438f949a0e3c6b8831b1ae50e3e527880f1ae50e261c48a451c62111471943899c620adc719437f9d1e0bdc74842f185e23aec2bb8eb885e30bc452b436f9db605ec76e41f79dc6002477241f583c22f740fb835b03322ee20f0c1f506de067c0f0436f86b62eda0cfcb9f033e290c04c8ba086d7317c3948a4a86cb294c1b28d571aaa0b8452a4365949e35543fc8d5686c705940f181dc86bf291c0f3804b04ad0a1e670828719c50d6e5d7826b176107666078c110dce1b940b141d59b4a36e46dd8dab1b5a367c5668d9480ef291c0ea807703b10d663f3883e86af24ec49b8a6286ab1e0c3c0825486a70004183835286a321e41a8435385860ae21a8c87d02c50d3e1cd887714990d3673a84d31ced0d2e46b8a5086930e741c981608687295c4f28b1913d50d060328069046101be03a806f04610cfe58089b68653157c52b4327949e09040b0804d04dd0c964b7897102bd021e52286c5010e0c8e3688162807b091c01e80e2863b01040754315848e058401e80ea80b72074411815e80b3016c02c8a468623116424a83098992132c0b0430589da13dc53042fd856e291217dc88b112a058a080ca5111ba2c3c46f4087948a1b1408086c080f3295403c808709790be646c8a5085ef14044e38a4c85eb132c0ab849885e7130455384ba80b7016c3018a4e85e33ae475d8a0314a10bbe52587c70eaa1e9a176c8f714a50bae1b58a4e85d3325c65642e78c861de2089c11314890b8e4708a5085a723f457a88fa83bf291c0ef8aa704ad0b3e75181771d49045608a8a44859b058c3f388e08597373c6f142c79c7a05d471f42bd9d8a0af2159c2b314990b164ae8a5285831df452442a38546)) (q (ReplayFast.packedGroup 6 0x45c24b46018efe1802304cae7086d181601d816084bb097431b80e08c0730446078137027a0582300c78514c517ee6fa8e0a8bdf382c70e45ed80aa15fa2f3c0f901e2080a2f1ca4f04aa058c3f984348bbf1fa41fc45c38b86293a2eece5d0bb739b473d45d99d32147474d45d78a720e2415184d504120af410e45d5898a29822e9c0f701fe080a2e8c7f50fc625bc24245cf8f06058a2e6c171095516f62de8a548b971044564840c8b9332fc66a45c38b862c442e445c7949a179c2e345c9949e17dc4e882428b8f27142e2c3b916160fe22e1ca4f0bee274421845c18c560f42082ca53148a193c1f98135020a0f4a2dfc783092d16f62628509082d16ee3c18647092d16e631383d08383270c0e045b794921be43c084a08b6b04bc09284a0859b29344df87ed01f70ffc07d84408277294409d824b0c6a0b322d9c24b02c61f9c23045af948a1b3c32283d283f313cc0fc45ab94a21fb450782f88b4f29342f489cb07fd169632583d08b47290c49e85e9148618dc3dc84748b430b0c0a6459f910621fc53143bb94a2283c1dd459d818e03240a6459b939a26e44db4599949a13e402083388b2f031c06485768b2b273c1f0459392ee05fa2c7c1b9153e06fa0a0c33b0aca06e209fc141027e29822c4cafd08d5161e148846a8b0b064c0a6445988b611640a6447192f6295c2388a548b03053c0b5842e8977290c063857a86b30d64526419d833a290a22fc1e7007e12ea1e1c45f078515fe01a80c9031a10822bdca43051a022407045798f861ea42354299853211aa2bbc46f08da05322b9c4ff02b615be0da8aab036d15a60df856583c6079c0b042f385e629522b1c29105dd158601f81e70375157e52b89fd12da0f5a2aec67907a1156e49f8a508ab30c7c190814c8aab1fd424242d185a21fbc52645538e1e292a2a6c285045908967268e290449152e7018e148a93375c6f9453f9bae37b2270cdb11b8d133e0e98d9a898736146cd43999b0a36821c7c399071d13066738cfa897f339c68044bd842a3342224ccbb19a10ece65d8cd683f707ec656403d807a32221c8cc6f19110dfe01e8c8286cb31bc6414221841a0ecc6d9420d83a60e446ce41d386ca074c10682211a990d961b28d8683a70dfc0e984cf1a250dfe1b584c319f90dae13084c119d1098610a84bf19a5085610a84bd197908560fd8449195d07ee0f9836b193107ce01e8215190900f610581fb18e100c600d80191486030c01e400f801e00340b3805304c200c20f8c73903e207ca134c26b03c209a21b7ca2b0c110bc651487be85af16cc16b4185830a13820d5c18517fe06ac1bf8c1684170614105836f18010b3e16782f089a7134c17844db859e136a29cc4d309b514de7398e808a6339c4740452f9ce639fa295ce711cfd14a67298e628a4b394c73045239c4208f2290cdfb1c21147e6fc8e108a2b37ec70745139bf2383a288cdcf1bc9142e6d38dbc8a0f36a46de45059b5236fa280c21b1b2106ce68381b289eb34240d944ef99ba33ca274ccdf19e9139e65a8cc68017002c65244e58016328a270cbff04150616270818517a913865e88bea83ef3b4c0fb421d9da207da109ced31dad08267688ed6818b031464641cd818a322a005c0c50016323a0d0c1cd18e503162708209043a084c06281a1187d13860e68c7689bb073463a41f79daa07da151cec705450bc675b82f089b73ad417843bf9d660efa26aceb1077d0b3e74682ce89a73a2c167439b9d120e6a1c4ce8707350d6e742835a847b38bc11e423b9c5a08ea163ce2b058e0e2471b42c7858e390a1d9cd9907230d946c1421b9aa6086a10ccd51043108466a78210871f352c106436584420e3c1c88d4906ca35621c8c3911acd0e3e1c78d74836734640d942019a2e08020f6cd1503d90e6668881d28443133c11083991a1e0ecc68f4399873234b2267ccf909873394260cccf097f32e425eccab089332541b5cc81042b07ec636420b982a06aa0fdc37f06d608541058c37182607ea1b5c36b18c10dfe5fe836f97a22f9a0cfcb65033d08fe5b1819e83ef08fc0fb836f1dc107de0fb8ee8847f08fc1bf836f1dbd0dfe0fb8ee6859f0b3c750837f1d2d0b3e1678eaa87370e6c74f837f1d290e6e1678ea886b70d6c74e837f1d250d6e1678ea6847b08f41c48e3a847b0b1c723423b84760e2471c423b858e3912112c225071238d2112c2c71c81086e10d822506ca3582112c3911add086e1c78d7c8433086410d83651abd086e1c88d6c84330e3c6bd4211842208641b28d5c84330e446b54211871e35e2106c20d04220d946ad4211872235a2106c38f1aed06ce0d9820d0766349a106c3991a69080611e820107663492100c3991a6507b611d81ed0766348a0f6c3991a61074e11281d3076634820e9c3991a5d07360e6821b018a30ec10841cd86d631920d5c1ab043208341008c3883570dac631419f83da0d6c0cf81d3035607341cd44459c4e10a471242b7856e29142248a4f12be294a153c5750b160a9a1c0c1690c4a187a17ec1690c5e187a040c1690112020215cc2b9088a0bf215cc915082105260b6845b02a20522158c0010586116415c4009801228da157c169055d06261588a4482ef141c0bb84cf0702148a0abc173099605940f18157031112ee0dc8a9d037512e652b856115a6) (q (ReplayFast.packedGroup 6 0x295c44d8a010e8a1a121f9ca531136286c1f9477391361dca3bac89b14ad0ff650683fc8ee706943b8ca010ed71d14376446388c611940a6417d8c560e82065c0cb02fa290a2d3c7ed0b4d0446522811114fa044a3b4c23f0a491d966c08d888ec303040c686888eb30e1c1a78a608e9f07cc0fd82e90c7631f22ffca53076a294202ec05d0bfe291a3a6c92b14a11cfe521808f05691cf6703873b8da6386416341278ea61d440af4071803e00746088c0f0c06049c521866d148901ae03580708e731f1c52247378c9e294a2f7cdf50bde08ea39ac2ab14a90d3e6d5834f1b590e5e19287e509090e1e6d68dab070e0e5c2a5ca4f076229321c5cdab159a36b21a7c34f0716293a112c54b0449194672d8650846322c4529407180e208c2399ca4b0f821eac235472992b224ac490472190160bdc4db4719837e29ec0de46e582421b9452145b9892e2bec24f431b8e8619342dc40e781ce290a187c31b061e293c4078a4c8e230c24036c22f00da08d234dca4919960edc66a8cea89bb290c5f284dc8bbb0e2436585dc83ab075434d436386c6291a387c95114a51c365248687022e0412385c8ab115e057a1d0c8af0c9a0f421cfc39f0741068e08e811f0346091a384ccf11996335226cc2e70c3e058a176c4d914c10b861708a54852b045c24b829505d902fe05f80c102991c1e3658e5c8e0b1ec44e483fc8e07295428784aa8dff295428784168dfb1a0c340815e821b042c547810c8ddf1d54376ca1b13dd1bae3e383a8833b1ebc31b8474813302640ce404d809a044a0eeca4703b629f40ee46e9829e1b8e146822e8dbf1fdc2554067821e019c08546139b2a293c6da8db7076236042614143888203ec0a181628baf038403580e286471b3c19141b9836e01ec0dc43a3823a047c530405d80ba0e8c527449189920b24248452380e201ac11642e18ff20b8452744dd81de082c3478bf88343291c0b281e303b505760ae8c7f148e31ac31d81a1190e326a11bc2370c25134e11b85d6888b08dc269423f888a148a112c23f088a08921adc23706b50b1e22282c6871f057426e41d38c1a0e3a0cfc15d0c1a067c0e98da084231834108436b82ba067c1b58d008433183410c45018c1a14020e6c15d03991b760ae81a0807b067c0ae803c818b0574062420d82ba18340cf820c899f067c0ae860d099d12f60ae819f097909860ae819f04c108860cf815d0c1a08846e3437f833e05741bf46d5833e05741b58cfa83f705740cf81fa83e705740cf81f2841705740cf820a81df05740cf80ee842b05740cf821519ad139e00584e68a7308dc29c42cf846e0b3a26dc23709b50e6e11b839a871308dc1c44529847e14a2292c23f0a4908ee222823a847b1114711823c8da708fc72746cb847e3942364c66f0ce6057a363ca430186107407242d185a22942362ca43023600ec07446c38cde19cc0d246c182c20c2416484948d7f291405c85f3010d039e0738a7501c9112e2278b0b08951af645388a902bd1aee52280c302211ae6020828d0ae51ade670828519c51ace183830d02991ac652b875514360f72336cc110dae303a07ecbcd179e03f43368a428d5b292c57e82ee8d2339d43488e7686f30a34070437786ee0de453046ab92a22482354c24105ba0dc2353c09905f11a8652180e31506039a34dcd97149e36e46dd869786fa367c332cd7f1b11194e6da8db706fa35fc2614651846e39bc329853709b60e24307c2a309aa0af434b45d9900e20340af44e5937e26da005c15d09ca002c31d8c7c80170734005423f9c9211c47254237846e293c52a8e9b0bb219920cfc60f033e194452185eb047d183e526823f008a067a306c60d14a11116222860f14991a6632e8a428d2f3b640fb45b38b662942286c50d09d51a561e28c6a8d27056c0db4691933626640b1451d8a3a143c4db468f9822048460745bb8b762922029c0530d111a364b689ee8d17286c51084ae8d1300d4210468787a603cc1e6468594ae286c1ec45bf9492190c2df467b8da61b545314677948a1b3c32183d2809300cc02484208ce3143c275461d937e1872333ca4d086e11042f582f7036d028e24a849301461752157c649055d19964e88a468cc726cc1ee4661949a271c1dc4139877204e41ff465f85be113232ec94114a1196e01c842085372914327829a8bbf293412a85df02c51966526825502c61fa422046098c12110232bc38302c1002650c80088cab294c50d864f07e1194e73d8e7d0556399473444019cd239e2173cce10f22338a0d5c16508010616524825506aa0b9a077c18501de06aa328c23f0086067a322cdb50c8336246cf463d9cea266c73b463b992207ac649463982c2159401d858e820f294c0838a488b87293c43a85c282bb30d40ae8c3281db29540768ac3082d02360a6808d092518c672c8e688c5f023c18442d594a20b4451d82d48c3b0bdc30e462d996e32fa313c0350b1d188e0ad822e8c4325dc30d461f99c21e54671461d82b6126208bc497022e0ea2004c9cf0011040e171810305f1186e3f084848c331474523461786320c4c0a64431949e10c458882428c2b17d421846118c22057a309ca551cce0aac2958e6d1cf6175a308c0010299183e712855b1c4d18366a282d11a8d041e32383f3020e125a2eac4c70ba9182e50d864f04b6) (ReplayFast.packedGroup 6 0x192c3b044cf899e083427088c786fa35fa461c6f3132122fe26184e0917b10ec522444b920e112a45dca4d084e0ce2086c10d14891e3e52b8a010f1d22e60d28342885f29144ae864f07a5054e0a9842e916f27cc1ec459f9b56167c6d6434b8fda0d2a43fc75310fd1a5663e8695148d094607c82508c8b365c5278a4d1b020df432248b180b6155243fc64d0fa11a561bf86948203092c31981008fcb19a433a887e8ea31d443a9805b024e0c9444a465d8cba24ac20745558fca25bc2aa48958fca15522d5c6370b55224e2f5893d0fda0ffa0a7c1fd029d1a5617486950e9d194e6cb8a4f1b16367c329488392c20f822ccc8970b310abe31482ae8cef1f9417c415585221ed40aa43cf817a02ec19183cf15d619da2f9cce1107a338a060c323018217cc43dcaf3079d20a63d389551241053e0a7842e86b317142f283588e53056c4144047903e1ca2019c033008d213e26784e08487293c1218aeb0869211e43d81628acf220c52544af94ae159c2c684ae89ab135415e48398ace15b453048298b1627f424944dd9052137211bc84f058e08da3a7c83910521d3a328c84f0ca106ce423884f03651836427823689a7213c26944e1908e13820cfc839105218340cf436b905220e41b54511908e1442165c847059500f6414803c899f20a441c84ce897b20a441c84bc84c320a441c826086ff20a41bf46d5905220e436a41fb905220e40fd41f3905207ca077c82901dd0ba641c82e8842b20e4414821489cf20e4273400b9072002c65a8cc88547213c15142bd909e0af2447c8471b95222e41c8cb2911320e46584887908e3732442c28903ca06f22d5c93d0b55166640f8598893b056c2ba849c91072954287871d148d011e023842090ff291421f840a90fb103454a84148b9f1e042e7487982a210ba007c039019e003a436c03900a121ae0ad8575092521a61e4840a8b3324ac33a86aa844329342138598841b20e44238829041a138442882208c1f213c26d860e82ab055438c807f0469219e38e8a4690cb33b465b844885f705bc17d48638d460ffa430c9fd14a1217e52b88a30abd216e41c882906fe18ec174427d84fa298225fc4bf03d91f7e02088568ebb1d744bc87de90af054442ac4ff036d21466ca838b1b2d213e76086191d85211e5288dc114a6227c6e1484399b61c2241fc1710c3203b20c1ca4d030603fc58a8436907b0a1414081608e471c8c0c88a46907729443f388249073329c654875794961d5c52448378ab62932015c02b02c116163838e6c832b06542c244c18982074a41ac575046920ce21f80c3082520c64148a4517f61a3c0f9482f82be1c2c242482d91362942415c829148a2fe433681f2841720a410584dc90532f340658bce904f1b4c6d1482594a224f431b834a9047204c40b815e8e931d1c3a4815e8d97090413d83768417082c077866d17f5113e04c844e832706540c9824c8837106c365482194961ebc1e543499b560d246d6481983da33ac67f47cf8e763962100c151092507b630681ec836718342748cdb036633bc2808d030a16080416586d30a26368c3b48db90a5637343e784d283a718340e948118c1a080227ac60d09e9203e30681b2841b183410644cf8c1a133a110c60d044119ee4f8867a8e5319ac3944051819e014421046ed915a1bb20eacda503a9096652b88a304b120360ac84cb0931201e1da8de88c5b33bc38483b70c59201652487c5024e057c37d82c09007294c3f9890305a520066d588851b5915c62b8817a8fff36ac6d680d10cad16ce05c80bd0b651ff600281628ff7023c07547f9802a004412647f79b560bec6d647ef949e146402b83668e7f290c08c873e8fd705fc52547e98d0205fa3f1c519149d1f7e52b877707b9183668682911a15031630680c50dc2321a062c0c5193d1b866488c9318fe2abc63e451b8a36295236dc6db0dc2058a3eec043051a06fa3edc7f50bf2057a38fc71f14951f6616d844c8faf19e433e815e8fab293c02b843f06cd07a60f481e514c11f4631483d088a3294c1f88b1708a11f3e6ef8e7b0f9b37d473687cb9c161dec38347bf98d60e4464d8c9d0c7631f41b247bb885229323dcc7c70cd20f4a3d9c73b00bb381c70483b51bd214fa02cc05d00b22912170c2e114a51dde45b8a528d971094530429b948a257414d452999c20a046714525904e20a414943db93fa0f6a274c4e919b2332a1edca5707ae2c241ed40fd948a2fe407e80ee847f08fc294423d847a14a2108c23d0a4907b60f68210839b073464f460d818a3282294c6cb0a510b1e3658e5e84370b1c7018e1a84330864306821b1b251dc610c8d8e8da708646c642c7858e1b4a11dce1f047518665298a211491146e28d8a4f13a6186223fc0130eed0e5e058839688f711ec23f87108d7f226c3b840c1816e1afa029c0c100a5182e3058a488c43204c31045d1902617422bcc57914951d863a4862b0ab916060c58580869b01443b042ed9cea39dc1a682ec8897112c528400992b600222e2c5c5149916262c48a4a87230e3c1c8417d8e8605f23d3c829104e057a3d0c9c502711e6e3f689bf07fd1e6650083d88f27286c1ec478f8e960f5a3c5c44d02991e2602a83668eff179421b42d385a6294a3bec7ed14991dee70e823a8ef3295c41481a507b91dde2bb865e8e8b)))) (q (q (ReplayFast.packedGroup 6 0x192c52280c3051a22c402185c5149221bc43a864b148a18ac5078a430fda19341aa85c10f3e1db4379824b09ea113c4a941319492294c1da8a55149621fc2b88d7f0e3a291c28c8d95149e0ec463587270a3621544a58be504160e4431d833918fe02c448586dd018a002c66284e919ee243410c850b0da6368c6dc85110c26219446f8d891b3e0d1449a85151016115c5538723029e290c146850902d21c942728eaf15a616a43f689bf1d0602943a8864d06d6257433c87c70aba0e0417e846b026205a45218ad30b521fb406182db07ca156c1a680fb11f6053432c80e90fb22522098c687079a0f4c2f18059026205cc09b8a4307ca0fa42ad8689027a23ec0a680e90fb2253209bc179080616743ec844d05c2114c46088fb01be04dc31c41799486038407288fb008604fc49d88c10b8a05e44228275143e23fa1b5ca43051a32dc73383b10c7602c467b8be50b5235fc6358a4517f6030c347826111b20fac20e8dd11c2609f46ed84c11bee130c7058de709c21dec6f8853f047e381c1b548d985b60f4437e8e130c4a130c2708ddd1bee382c3bd823f1ba2152470382ab11b1254e09080e4929f1a044a2494d826e05824a4c173048d236639d88d88c4b32dc66581d285b705a452180990c4a0384072803500860e8c0a685c50b1a09540b981a3048e0b6c179436b844a086c1b5457194aa15c45298a4b10fe252438e86b9148d165650f85949297146c42a85551491252628d8a4310aa1554524492b95de1182458ca4301860a3435080e10746085c443487f90fe290c5268a4b0e3a1ae4523420f9486109c0b4828d0082175c07086a10132157452283a3061a15dc0a788870d66053410787d90ad1221e2c6856b097121fe5258a4d14a629542b8871d148e1464527866f0aaa2922365c6cb04f20dda337c725116205fa2aac66f10fd0a1e392855502fe1b2443f427d99c2338c143827c8ae3115c3f341f183e2324229bc2c71cda0aac73d85370ae1197e1d5865e89eb058c1258468854324ac15043cf879e291210cc4f50431203e40782188a0313d428042a3901e1402109c2a30425082615182088a23221c2884935910e3782445c8871bbd07360e6888a818b031444548119a0a2042444cc9d11110d661ac8a4c924b249452547e581961f9218ec291063910962128a4a914f10945254895913222523aec75d14ad04f6521803b027a03a22d9c0d50b651ee63dc8a44872f02bc1cb447f802211fa3dec455031e13cc33845ab85221ef2281c935149505ee2d4817a851f140c14741838b56294207cc0f9030518864538620838b0b840e249478076046c0f3804b00e5251649386aa91a329141d188d114c108be0ff8089045d24266088c0f1212180a4a1c0c30e7211aa375ca490c9e1baa4a0c57507a90b6616c844c8cbb091c087430d861a1972436c64d0b81108e066809f813e108a36ac18d031605320e9c6d503a519760c6886c885333dc46f42a188520a8432e493999d612fa328cde71be10dae16386508183291405c80c083db0dac0f6419d833a290a49bc57508c60f5243dc9551199021e522832310f6021a311c5750c4520a617483b2837b24ac3358828837706f453a81ba82bb057444447bf8f7e2222447cdb7111d21564df87250e4e208c42a49358cd21f1c21249338e0e18323c7c47108ae1e3a496c6810f4d24a65238c7f0c7608323e1c6b30cb504b6608812d181d126e24d8a9f092915b63e1846a852f1d840bf417b89fa15b4215829702f5249633a84248ec319243b049238e4a05fc411861a8fa31f440af491d82e61ffa48bc3b71999242600286da899f076426748d9858e14ac46c4037806e0382423c2c71cd9072602c81c89003118c1a944759b5636b4400884684a3094423a461398d6291c63f863b12110e2e447838b0c2524566cf83448b07056c27e85830925244e2be84c709291f8e2a7852d045d139628d896d09ca1c7440587e29223290c1a6803507ca175c487c5650b1d215619289b681fb010442a405381fa082c0298be28c5f290c26581a30c5d24366818810884b1d043d7846a851f16a4212828e893b115c184849c906b056c41a47e38fc6291a19ccc9b11110cde19b833887b7295c4b683da90d7115c43541f183e2324a31fc4ff09390d166da888e866f0d1419b43818c7e0e02485c6dd018a222c6628a491086049c66084dd12130d9417449038f8e125a47ec1fd03fe053226ec0ef09ba0abc5fd48fb808601041ff4359927a0d6247cc2e9198123de27289b705ee124a47ac2e908910f3e32183ce877f0d6c15ec3bf057923ce6c58d9e91e336d44478dda870736ac1c18dac8ca7194c44748ef8be6001426c486599822192476c71d149523ae00281d891d31c1c75788d891cf07b46608cff10cb332c34d8cd510c923966f8873c91c327f44f748df99fe07b246ec2e919823352211c0850845236e5f18a43148a2fe433684bc91b339b473d85718712183a147c28f0ae11916322888e91af15d40ad84ff08c6124a3f3c4ff10d5176e29587070bb6134a1acc25506b11206527824b0bc6058c12a8b110fce1202317c6a1148600ec31780e691ab2954525850f0e3a291a469c67f12b22332461c7ed137e230a468c29d021d17c61a6824c86df0dbc2f848cd924e2054490440b849a102a465c15f0c97) (q (ReplayFast.packedGroup 6 0x292c52b8a490eaa14b452a8a5307b6145c3a28a1b0d0a1ac42c5847112ee056c24d8583099613240bf81910aaa1934521828d0c72148c047822d04f60a142ea84970d8e1ce2384ca4317ca20c235ac0190d691be658b88248d6b005c00d86388d2736e428842679be2099a33ccbe3148629145fc88db0cda19be26083b70c49196631284bd0cb1197e1d88d808cb30edc26046438efa0ffa317c7ed1081180e5278d95076222fa2fbc61f03e31adc0f845f191f603a22b8c4570aea15c40cc4411883a10ec208416f8ffe05bc3fb45c1883a0f022dbc41d0ba90aa6526893d0bc20aa2296c52d1495165e526880b06b115e65278d9706fa24522b8c4a3093515ae189865e85830a3434942138c860b020fbc21303ed14b638e8a468a1319fc43d44f594921f143a0845289cb19241e644bf941e050a225c4bf122e07b20a1c6350895040e081814305c5030605b80c089c7381c11d44e185ce076226cc7711b4512ce48e87f6843714fc10d445394921be43c08452894f293c12a85e30bee10c2252caf50581120e6cb8a4f1b1604f46cf8d7f06fa0d12107c8d5041d0886526830b044108763a085cf0ed90826104821c84cf382c703877b04cd114e1608af50b6d113e4828274886b1a6c46f440398221b6c607419d948624f42f0819c87ef18d4323846887d32b6c1ea43e592de225210bc28d042e0e921c0c0ef06c90dae6d182fd9b72222a16dcde70a7d085672d8e691cfa0e241678209042a0872143cdd10a91083e63586dd018a002c525851b05fa0dac527880b0e3a31fc6438a470c760ce466284e90e4e215452985d11216295455385170a12253c22b83b11b2a139405282871d060b6c5f2820b0c26219440882190a16292438e8723029e291c39387510c9a083c67b88de841f083c06580c30192250c522824d0f3a25740cc838087a7030c2f8840c8703093c386420f8c9a379c7098eaf076a083c6bf86d31b4636e428885131b12367c1a289351bea382c3bd823d046e1cec7038df11bb637421b5ca550a32292c38e8a46866f010421380e085fb294c52582fd13fa25b43778a4885fb2924529828714960cdc527866f015a0bf452a80a50ea219340b48a4d0e461c7452385090a2e2a9c10780c90b2e053c2ce824d0d6611342598198841f0a3c1468169084e010407180e1041e02642ae8a4507460c342c6856b049a15dc0fe84b6866f0a1c5268427008213fc19b413f982204fc60742fd9496294c17e8a4d050e109c02084ff066d0bf6527866f0aaa292216dc51b10aa155452442879496290c529828714aa14644768a46850f293c5248555050e1c9402d429b847608f214bca450bfa1f4c14d42678e7608da052c4e30149090e72d8e691cfa0e24167821303ee085615e835b055639e209bcd7f027904c62a487b2814b029452440db8fea1882067cdf71c15029609b8ad30b52295409884571496294c05280db0a5a28043b5854f12ee126c14b84a5094e2914391871d02fe052452381690aaa290c06184c9051a18bc10a80cf122108561f2878a81b715d406d417985c20bca06dcc6b05fa2f94105839114863abc09b83b710fe099c52783b11016365467b8a5502620aac22b8e550ae235fc5258a53076a146c74180a50dba0314005849b0992399c26584cd0c061c94391871d148e31fc309863b0672331466084e919b61c24151890d0a161b4c6d18db90a22036c3e3817911a6257414b8e130fea090c13882db0d6a2fe410a8ceb11be36246cf8345126a14543b4852b0a72084c0fb84d5071239ec73687070ef6382c6fb8ddd09c2130c26084bd19950b6e43987c70e8215e423587b1073a0daa06dc63b08ae126c2658a43149e0ec46ca8cf70b520ed452281a305b6290c52280c30996132452783f707d625144a886fd0222039c3fa8065086a09c431c8565061221dc02c80db00e50b6e70982da86d70d5413a8a09142e120a17eca4b026e1c742818bfb01de184c523863b04ce293c52985991c2631fc43f8eaf0762365467b8a55026215c46bf83b51d06399c16dcc6b0dba03140058c870672331427482a30a16330466d8709121a1b4c6d18db90a220aac72a869b11be36246cf8345126a14543b4852b0a72084c0fb84d5071239ec73687070ef6382c6fb8ddb1ba1099e52a8a4b0a321c745234179943e220a09ec399068a223c1d88d97098504de56985a914aa04c415584571caa15c443f8a4b0a36294c0528cb710d6056c2ba82f70142244c24d84a50946129c2648e67099604dc52a8a4b0a321c745234137949e365439087270e461c740a78a4702f235fc67b8c6b0dba03140058cc309d20a8c1d8850b18fe321c523863b067232fc66d8709121a1b4c6d18db90a22202c1da893d0b32384c524855502fe06943f0826504ce03ec2208ccb0eae21bc66a84d919d6237c6c48d9f068a24d428a87690a5604dc30980ef04162fec5f186690f8e04f209bc5991c2624f41d8880b1afe0ed4741855502fe06943f08eaf01f6110429c8ccb10de084c22484d903ee130426a84c30712138473d8ddd026d05e6521828d0c72023c291822d04f6298420e80e7080611342ce413d8d4611aa09bce6d1bee1f2a098c57110fe292c529851b14aa029427289bf129616a439388550e3a02c452385190a12293c405845702621d24521862b0776) (ReplayFast.packedGroup 6 0x90c52a45b98e3a292a2b5c71d14950fbe4438a5687af295c1f78b1d07ad0bfe2dc8a4885630bfc15844a59492129425043bd877a29122aac3190bd906ce3ca81b288db11b42b544b1913a15521b8c89d0c950ae621682b8812712c423d40918122024c255423b9caa24ca041ca430232020c073402986e200a41b34137826e29320dcc1b914ad017602e823a8cf727dc33d485585a2126a3fec45d03f105563da81550ff9211602782569083291421f805700cd1d2657283f88a13225c28442ad8e92292a091c29d02460ab227ec43f09f906d6146815b05822aac0da428385062aac0eb4825904a295a3e7c9bf008229321e6ca4f0a32015c3e787ee82430f3409086cc9063295c45688258a6a2c8435842b185be0ac2410ce7b1cda1c1c3bd86511c1916be2d78a528fb3292c334882089630ce41e287be8737399c1638e6d0735093e1278a1b0961138632c84e109811a1e12381a30d0d1a4652a869102c10aee15d87d880fb0584164807c9037254413941dd948e15940b0816503b91ff622f8160805f00bc0a6471f8e3e291a1bcc67501960de45214235851208d23e7cac506d111ee1c78a4718fe321c23d47bb997e292466d862c8afb24fc3dd41419486293402085d7028113362be84cc8f970b4415447b384160e3c643833910c91e8e73d860f8712183a3ccca570aea115c1ea460b94921f1c3054793927e040a3c5c5d911291dfe43a877e8897098422541d3999a074a3bec0890c191d86221843b03d11a665228bfb0d1e0dfa301cd7f0c0510b621686988e07119c38141b78522056c0db41b98eaa0f72015c58f037200aa397ca5508b20bca094ca4506121754025829d0252043a386c81b0df914de5f28a43148a2fec34786248737399c72d8e691cfa0e6a174ce670a6e29520f6c20b071e321c19c836505d2219465b81ed19951bc600b801900360c9a371c7570b1116be15b843f0b5d0e5e411839702bd1b2e2948908800f1f04003469186121a1e16e84188d0b056426584948caf20244a2460d82b61b8a1c6c38d0cad02fe0a688fd017e027a10ec6f10439025e175809706cd18260b8825a8a9b0b7c47e428383c20a0a127c24f14a5120e047854c84e30934138410592aa041219bca43051a0cda1bdc2cb0a250dd61ba837b090507be15281ee8b6b0b741ba8372820b1a1c082412f825e12942da448384fe1b2a1c1c635043903461a28483070603442f984c0873b1f041ce45a78c7a0404348458391fa25022c0ca4d127a169c526457185ba05822b3ce070f9e100212cca570e9609621dec3bd15f2080a29aca570eaa1e4a21cc43902e914b602782ea89fb0f2420942d594ae1d2c3cc41a7834e0b5226ec59d0825133613f822c82fb1a040be439b8c1e0e6c200ca551cce0aac200413b8276092c49544a3848a232a245c60914990a0e0b8872f035109fe141827f02c112060fe858088f718ec19c42e585ca29321edc48b093e2c1c52442e586ce0dcc4048877088102060ff808085af023c07441a785ae0b920cbc7c7034d01de52280770cb9054e0cb81fd02d6054a1b5c36b14a90dbe04a809b06d10dae0b284cb01d909c621f886884cb015c21f87d510ee0dca107cceb102106ce3c887fd1079050e0ab8160826724f443140a1949602845298899113a05fa052c0ef04162fec2818be48143028405283da814314b438680a114aa146452784ff0b05028629680a10a322952050ca4b14a6028444e889902fd02866ca8a4f0a36159c38682f7149626dc2388a53076a3a0c342852d0c76292463586dd018a002c52a820f0a2e395427f8a9f055629346bf83b10266384c0508dd11bce15d4489849b1cce128c0d9856714aa146c38682f714961a141078a4f14a613fc52680a11bce37440998e13076235fc72a8d95076a3a0c296863b1996292463586dd018a002c1db814309de3abc67b82a30a160b2c28987690c1a1c1c3bd8e0b1bea222c6dc8da30da624346778cd9198a0ce4643871d18fd06ce65b8cc30366132c2648575075613f454f828d04ca155c0c886b508f5099625c81fd049a16740c680350c72163c047852304ca07a20d9ca4317c615541058391067232fc1388eaf19ee06cc173861f0b2d09c64bb817e84cb107407541d58da60daa0a1ca4f149a26dc2388a4913b214d4132814309360d543c084cd0862171407884808143146c52585670e1a0bdc5298685041e13fc0998e13149e29341d88d7f14aa0aac27e8a9f1caa14b428b8d95136e11c41da80a11d0618ec6658a4918d61b74062800b1bce15c42ba89130eaa399c4bb849b03221c74393817f0992132c63f84dd0aaa321c3098a4317ca0ce4432828d027e18e467b8cc51216204446f86b709d214043698d890a1607546cf8511068a144c49a87691bea14ac705877b0e0e39b473d8389059e082415e835b1cf239a472c873b1c0e37c46ee86030982112425e8cb70ec22fea132ca490e8226dc50d897702fe193443687a3092d04ce5268a4f136e16644a888d3124e290c4a7871d0e4e05fc3fa813304ca09c407d88fb038e0dbc0e4476d816e1bcc10e476b937e202c4db470d8e1a292c5298899113a05fa0ceca430ce606723a8c06d02c11d2633488a68e73010421380e2830f06340c3470d8d0a2954107886a8d0b295c1ed889b14a5160e4058a4c87b7))) (q (ReplayFast.packedGroup 6 0x29342f280f908e5172e52586690d590b6e16d8a428af318ec523438b8af20e2c1a245698eee295a118c81f04621d3449044c3868a223c42884c28a0f295c45a88248a0b290c0448336896f004c25b44eb83fe23f425bc2c311ad0abe3ad82ae890324f439c4477949a272c2ef430b861616c4275429394360a4c1ee446f8f222922223ca5711360b52210c3af11360f521f0cd97149e061c28588c70da50e76383847687271e6c526436582b606ea1afca15116d0d46527843f0dd50d3608c87fa862b291c63e83c510410b9e3dd890c858b293434484211126290a103c42d0b95081652484a50f920e720f5c16d1045009e34a8448804b009c01241c388de12020d4c57508ae12da0c3c5050a0e21446d1405380a62fe407787bf0e1a23b4309414b99de332c66c4139887e030c205405394aa1c8c029410984160d92029c569111a32dc0fe81ff00a6185c0c38a4e80a7223467b88df0ad203bc5fd8a4914961f1c1058be50cd2332c65b8be311861d5c0a588ed0ad2082c5f18be501de2fec4468a490eae292c33488b10d461a7435287ab0f6e07fc0fe8053029a0b7c67b88df19960a3465b8139148e057402b8519197e068466a8ceb19c2338c173861f0d6e08143cb81a903d6146402b82df0212070c37583730e3206ec1c68a4d101619820f5c1df06be07ac46087d50f8e17d4223884906a222043668a630ede0f820d4ccf711be332c65b8cbf19aa33ac35b8a470a32015c16f81a903b604240f381eb0aca1bac1b988c1072621aa0a5ca4f11621a9434e86a3058a2924525828d03fe07f45598ce105ce187c29486b7040a081c0a5834d10cd052e061814d049a052c21382bb06290b166758cd5197e05742fe82c50e6d061e1878cf711be03bc5fd820b17ca292c3348ccb14922f8c14681ff03fa2acc46187570d66293445886a50d462244523815d197e33546758ce105ce187c1028255029619840c388fc9123082c5f18be501de2fec5248757149619a4458869d0f8e17f452984378c9e2574366414b949a202c12a814b0cc210dc4df82d109252236524856904162f940778bfb0eae22345258669116122362b4820b17ca1ebc52547f98f5e18dc507876c8ad31efc525870d0e3a184a243c75708d510962d485ad14c1102e30b85550815043602b843f02190ee623e848703750ace33a84248273292452588c305661c740ae870d0c2603bc5fd820b17ca19a43e38be311fa291c3ab8cf7114e22c446f8cb705221edc3d586a50d3a1a8c65f8ccb19aa33ac6718ce10f2e187c17386690f8e00044ce89ab02fe1fe43248139008215a418382ba829729341dc83ff04aa0b442368a4e8273293409c83b902c6223444880f714c6052c36647378e6e1b322ecc6190bb10ace159871d14950ace0ae870d0c2603bc1058bfb17ca2f8c5298a4b148e1554527895d0c9e00d433487c70eae22c40db869d0d4a1a8c4ce84ff05661b32461c45714a9230665b8cbf19ee29246658cd511be23bc675456999c21adc10285689043321c19c44e5948a1f5c272815e8d3733dc48644298d3610a2386ccf711cd175e34086830e1a20822dbc42b0b6d00ae07185d7005509ce527895d04e6128a3d0ca51112e0b8a2f4ca4d0bd21e82458ca4b0f8e11aa44ac9510fea0fc2443ccd919dd220e4c9899514c521fe09688ee90f7293c6ca83b112290096012836688bf117c47741ed98fe291c63581ec8dd7293c16f87ee8bb305c437541a98352291a082ca450f8e193c082452d94921f1c3278116835314640d44241949e090428c852d0bb10f5e1eb8a5683db18ec0f640fd82b603f2131c93d04c5169645a85a4908b291c0f388448f7329243aa86ea85b30afc16c45e18c32286c25b44d78bc21e6a268ca45056e1cdc3dc430388ce0c0a174ca531bce0ed46f88e0b1c0e1dec39d823d05d1068e0d184d109ae0e8a1c9c8770726293243cc71b02bd05e60bc84328f47029430944779cda14bc3d1414588ee05142194875948a25740cb486f88ae175424c43f78b9e092c1fb8162905f1c54525481b9036293a410c15f0fea20ba40eca490df61f142e784a487af25b41eb47f394a61fcc228450d84ee1bba181c4f9060614321ebc9ff07ad178e2dd85e287870c8418f855902d60f0a354c32106990f0e0a683c310f1185652788750c29186e52689270c85176635481608a43176430d44d39bb637dc29087690a56208426942db81861a820e2c73b05b638220d3c08b034e07121f4ca1b10dd0f9640e83e48653295c1f4832890df226c4b688e090db05c41d4486b8bea111a434c27b02451d265268749088101160228a4c809301240a64671831e19c2367c80d157e1a121e5c3cb08d6291c0f08057032206a2357c61f149118ce3348633127a1b3c2f487b50d5d0a9e2ba82a714ad07360e68c91018a1b746358aad1925071e5218043038d05563d781548f27109c3c947b392de05fa225c44b03d904ee09d8a50837b225c0de46678916199a0fdc1fb0f6503460688a4e8b4f169c52845838b06295a432c93714ad04ce0998a4c8edb03543b64217842e290a431c89710f51e5606589428eff283c46140ad815a05fa381c70314a906de3da81b68e731dfc526412f824a04ba32bc8970cad192e39c8a42832f065c522415388de054a2f6c89d10d912fe25f8a508487) (q (ReplayFast.packedGroup 6 0xf5a1ddc75314990a6e47c8cf70869099e6bf813707321ce20fac92f0ab9052e351814b0d3503c63f8816301bb04bc3bf4007948603c452781f50aaa001c06e8a5114a61c94251800111f907d652180f1149e155452a8007148a005447e41c99bce134c6ed8df50536099a078c72501e2294c40f8a50838f14b42f140f194a2001c06e872d0e2a154c40589bf14a6291439283e5048a1fb40bf862b077603c45218041042d03c607881c90c0e07d40e383f907ca05fc25f8255149218ac50785ed0f3e1db22a9ca43148a29340208427042d084e3c1821289f31dec75785da873708941cd445397ca290c1c081f318fe114c48440079486001c23d8a4c89e30384126832885c723e41c8837f18d6154c63f42378a1e119c27c4007800e2952092c9270f4103de04b856481eb1f6c11340f181ee16d2003ca4914a6290c52880f5000e25c44b780f507560eb422b8a5314a203cc6f38dd11d5e0ed45f2838f1486016431d81490daa09342ce81670f8615542bf84f1064a128c6bf8a4f1b2a0fec741864d148a2fec33783b11c261df467b86870a160b2c2898be5071e1a8c521868f0e821a543d5882705fa37d4705877b047a08dc39d8e071be2376c1a28d9f1b1210d447c837f0aea31fc2f08124800f0ebc25f8059029209342aa84f1149e001c3bf80f0824b1cc43a640f594a629443cc80f392da1afa078c125132a264c3c087ed141e1d0409787c10f920d5c171855d0409001e4df880b04aa26dc4e689cf10b221741698901120a092c07980f501e218bc49d83570c021ea4003481f87ca207a27cc18f09f113c6190857e843b02dc06a821c8617143c278830a890312043f086c890cf0c3412644c38986376a3fecc870ef9033618b85b10ff9017e522843f0c2e033402f485b9ba60bf2085c3450e71017e02f810a8e1f19d4387485386d61a42428c565079221020f7c591088607ba426c4d90d2d212647c8434906f3624269481f8bf2128a2b3cdf10acd207647c882890230f9425145eb80e20d22269c7190bd511966e984d28403119410043fd8f620ff2387c8ad0c0508c638782308fb31f645f2855318d6082a3a1c26113dd0a6e5298de7076a37c47058e070535086e5298de7076a086a34bc2fd0d2e1d0a1cecdf50a2a382c3b4877b0739203e65b8790901316442c68a608c87290c08c82d6856b0ed46f48df081d3290c15a80e90bca010c32147ff90460e4a3fdc695196e1eea386cd890e191fde2ac87bc8c0724c430147bf9b160e622dac0f107f1107e52a841f15b6101a24fc51900ae10fc2da42ff803e00845278301087e0902141c49705fe0a0c24f47ab99ee24323d1ceaf0a863ab227cc4f90615152e52b8277104911d63fb8475149a0df452743498ffe0d242a5479b94ae22cc35846e18d260d44288456d8cd21eac2b6431584160c54635457998fa15e22f5c2fd0e860d464288d9e830306045648368867b29341bb833c802b293c00a80130c2e0d42115c853109a1102022c5eb0089082e105833911121b84084422794a6193c3b740e1844e08ac07042f585ea01f23cbc71d0e2a1ae4523479190521aac3a7478b948a2fe4336837e8efb18ec19c47718c7623d2160c8fb05811dbe529895d08a11d6e08488f48ea71fb449384408e9f332c47a474d94921f141d4474789322afc24a46f999aa083a030c78b02bd00de030803681df03bc19c88890dc20e022bcc6a5190e222418a8c6b0701060e0c18a50878b0e4447c8c6b078a15e20c1c7ed141e1be40c146cd8d4a0e3c5fd861317c90b9e27382e68d0f1a2435184e90d2a1b3232dc68714a90b1632d82c4807b1a9401e47439b76222a39ccdbb126914466dd85108e6f36e449a41878ee2061a38cc7711b491b4e36981868e1b1b4c6d2470599da2042355cced11bd07360e68cc28017073400540c5818a330a351c0c519891a26062800a87671d3c1d944498e9e11221c8c74f1981082e1058390871f082c1c740ef81de0e42082c10514a50f0e0c783c281f303e452142938526295a290c0b30a41112e3a3881c83f707ec225434b869629421afc35f14ad12062408a4c8c8b22ac44a410d821a2912159c2b3149506a60d48a5684c7098c52644d1887e13422aeca0b0e09034606886448293062c0a444698c8e11a2157c8a9055d12de00884b6834f19243a9855c815f02540d340ad815e02b2097c12f149117b63a185ec8c5b2554385892088f71c5435c862c812733dc105838f018a29145fd866f0d1e024c344880f121a1a8c23d874f0aa631aa316c5b9148d180e40486aa88f731fc5238a4517f61a3c42d40a599ee31fc0e68a491996180c052880f08f618b2374cc7f039a05743448cf7101e243452487a30d450c6e45a831a85cf13a417346cd921a203a173c2e7101d18b6316890c8d4b03bc1c746a3998a3304421469d92ee05fa34aca4919960edc443468980163314274462d998a3364316466f948a2fec347803c8cc3103c0d88a528c3f292c309c7c70559180e6658a49001613bc27483b7196e330a130c89b14a505260b5814883a709840e945ef8c06293211dce550a2a1da42f7823a8bcb0ad441b80e48507291c0f081710505177e0fe86e883a719bc0e944738026003447e877c868301ac1a081108697283c1a5422185a21fb411044698c6a1e0c483846881f3) (ReplayFast.packedGroup 6 0x2b240c887150e4a1c743938c6b18fe057412281090d4623e434a86730a021b4c07083710a121f1c40884a3064a0e5c7098d970fe203741708827080633dc21a8d890dc2367c0e480430b8a06bc02b834717f236ac32c834504ce22fc28a8ddd1bee0ba20e4ca0f061e29344df87ed01ba1e4c52a81c30976185a070cbe5071e1a2452483b7199613bc23d8d7f01d21c5438e815d0d461a54280863b18d631fc08488f90ce61b4c66a8a5314a203cc75783b51d0629145fd868f097a24e46c487190dc203842028cf71c26196413381370a2a37446ed8df70df103865f2838f0d1229241db8ccb09de11ec6bf80e90e2a1c740ae86a30d2a140431d8c6b18fe042447c86730da633545fd8a450d1e12f449c8d890e321b841878a5114a603cc7578a4d137e0ed47418cf70cb2099c09b851501c235fc6c480430c36384c6e881c881c3085c1f380e0842f294c5288a49148a00c42aa83d7018603cc10b8a54835f06841b482fb071906ae0618a4d0fda283c17c828d04b9068e52a81a30a32196c0b280ec81c336246e88e13039100c65288a53149e0f94018837102fd00c652980e914a20ed45278031149a0ec46ca8be5071e1a246658a49076e13bc31d866f06721a8c4438d7f0a02142c38e8c7f0d3223e433988270d26291467b84351b1221ec1a88515035e384c3478bfb01e63abc741871518d619642f78ddd1bee0ba2018ca45061a010421380c314a2294c52480f314aa0f5c10e85a915a616b40e1828d066e1cfc28280e105b6053401883c10452088c2bb86b30b1a068c15d81e90356058210eca45061a010421380c314a2294c52480f314aa0f5c10bc1c3042e13c20d7c17d035d086e1658514842718ec47c8cf7086906be39281ae840f29246658cf70b7231fc32c871518d50816635815d01de082c3e28bfb055a2f920fac72704ed05e6522864f077905161268582825f29346bf860081d3294c07485b107ad03a637380e8824b241c31a84bf0696227c10340e994a6293c5248a51020603a4522895d06e21f1c3278a0f0e8229541108237149a26fc40583cf000e080c07f8125149229143e3874114a61bcc09787b31321049612f81850db2084c30c8a1f142e05c438182e10866051413a835707f9040e52b8a1b088d03a60618a4f14a629445248a55044208dc5268183101626fc08181f5052205e423484bf120e18d4372889f069603a42ad887d038604920bcca4f14aa08dc5268a5314921d045288a0f0442060c4df8007043a07d43d8817910e21ea412a86f3040a26cc4c84205949204bc3e4888282f30a445278a55046e293440580c30b8a1104021855b07820e940718205023a293c52a8237149a202c354850f03de119c06184ed09ee068c40481790dfe0ae40b5824c840b08a42b741f594a2293c52a8221046e293440589bf0206294c0c180c3149207d45288a4f14aa088411b8a4d101626fc0818e131ba20ec46ca8a49076e332c529818317ca0e3c34484ef1afe0874635820b0d461a54280850b059618ec73383b50e8218f427a8c7f021233dc47c890d0e1607546c4851510f6376c6fb8e0b0ef608f429583e907ca1c9475785db1bce1cb46f885ef1c0e086c29f839a83eb07d423489070c6a1b941a581c3051a156c074812507a507d65278a55046e29344058a530306001c12a89ad086104960448558820729345078a490e82294c44b892702fa07d432b81250776040c341887306aa081437b85d0843b294c52a8237149a060c4df8a4f101629441108a0f14921eb437a825307060874395861a843b11dc3d68237149a26fc4058a510d52143c0f784670186283c524874114a605cc10e809903860a3412686c501d2104408c811d048e0fa40cc858d060a127415f858288ef1cac23b40ff81fe179a0c2ca4d149229143278a4f12ba16fc0c2825f0bcf179c2e24383817a0e0a398c731103506be39385d0835b06bc0d680de8e1733dc21a45d18e1617440af472d948a1a3c5fd8cf70cb11be65288dd11bb60ba21f8c64d07e11b9e52980cd07ad1b46361831b034900263e480088cef0dc439281bc886f17d436884368ce7292466583b70df118be258849f87ca05fa150ca4514a60c0421f8a51093e18dc50784b10c5e032c33982a10e4a1b2412286768c6712c40bf462f8ad6146452280570f5e229c1e581e1032205fc0b581df00022142232c8f91086243421a8a4f0762365441386931cce0aac72a8eaf1b1221ec1a88465076a379c11d462b8e4a0914491460785a212521acca4d0c660d620eacd7f149a293c6ca83b103a90f3e3e386690ff20f3c1ac46019b1221ea2f6c7d902b915fe21a883686a31cdc1a887388677290c526804109fe15fc18084270675120660886e7181d0946526893d090209421cec18709a60b2c1ce45db8fae22c2183c3070bd901f62ba85db00f9038652180c30082109c52b82170a0a03842bb84b889a7365452784d909a517b602084ff058622ea272c7c709c9012630b80488bc725dc0bf438b9b16367c1c545e18aea1b3a2edc575101916d632f884e84870b1c29f8e6d044a090a2bfca43084e010427f87df0b3a00aa2aec4ff0e8e1584184446f99c611bc67045538042007c1a440b7816a02dc23a40d5817a035423a4019802e00641a444d385fa197c41b4007800e294c1ebca570e96))))) (q (q (q (ReplayFast.packedGroup 6 0x242407085191ba20b2c28987690a56183c73d8e6d0e0e1dec7058df5106e0bf421a882705c6365c5fc876f0ec60f2c3fa87250fad03865248a53005e193c30c8a5106e2293c3b787f502fd03766f381451afe001c52a84570c7600bc52487c70e82294c52883b51c260374061879519ee184c3668bf90f5a31ac10286a30d0e1a5448686d3024a3abc0708a5514a6292432787c70e821d8c12440e19ba20b2c07080cd06d63a0c229823b11f215fa070cdd10596294c1da81d501c2063c0788e8281bb295406e8555024600bc5298a490f8e294407f82ad028a037430c8a53005e29243a087c70a5a001c5f280ed04161c5463540ed871e16ec23a8dd1019a3a0c6f38d7f14a20ed470980ed1b2e29240178a530c32193c52883710ede1fd40bf41238246070c1264123805e2944529812314aa115c0cc412586e2178c35f4123949203fe1b885930d7d03b67578a49076e332c34484ef0d461a54280850b059608ec17e8827029503766f381451afe293431d8a53005e29243e38a511c26001c527895d01fe05145268a4f1016294c017895d1bce35fc0038a550556399c0bd863b1492193c3e38741076e332c52883b51c26395430c85d90b1a1644124852d0b7611443f980dd0f0a1e1c17081250b9e146c4e789cd13a221640ab841f18d6000c0568c7f02ba132436e816117ca002c08486a309de23e434a86730a02061438581231ba203c43d180ec81ff03fc52483710e4e1dca07fcdd1031e227c07888031d0603fc1568be481ff293c40583b11b2a0ed41c780ff04160ce46358c870e2631fc2fe89d10b86112c139418f94aa115c0cc4185949a293c405895d1492193c0c281c10405048e20881e90baa0a2c091416d8e82031c3ca859d0daa0a443d687de828b20bc35c4125949a202c0b6816281ff3abc52483b719961a2427786a30d2a140428582cb04760bf4413814a81db3a0c1ce40ad8f8e19a421b402f805e293438a86b881031c7463f403d8f7a0c7c0e18144805f04946bf8ccb17f61a943448a49076e13bc5298a51076a384c0038e5514aa399c15580810b623a0c67b82a30e2a31ac102863b0d461a5448686d3011210d46c480ad0e321b8407f855514aa14645228057087e16b42d484570186294c35f854f0a7a00f40a4836b0cb60444087829d04d203b425585b705be00bc07340ff9d5e03fc28a87690a56183c73d8e6d0e0e1dec7058de71be902b66f380ac81ff35fc41b8dd0815b399c0038a55055639547098a4f076204946bf8ccb17f61a943448a49076e13bc0408cf705461c5410286a30d2a24343698d95104e1a4c5298a51076a31ac31d8089086a362443d83510a2a1da429585b11d0637d4705877b0e0e39b473d8389059e07dc6e882bd1bb6159c1ad408981fe23e2040c125148a030c003871501020334044841101e102265228a550a1e07bc00384f3031e05ec0ad85750111020652a8a45018602041d680ad087e070c2054089910a21ba040ca5514921d045228a53015a10fc1d383130aaa146402b84571492030c146815b0aea070c47e868b02720224040823904d61e1c14140ad99962fec352868914920edc27781251afe1c5463580ef0d461a542808a4f076236542858e83000e18ec52a82ab1cce294c52883b51c2639546f38cf7121a209c34985130ed214ac05687090426362443d83511bea382c3bd87071cda39ec1c482cf03ee0af41ad84011cb21cec7038df11bb63742056ccf71d061a9407786a314aa384c529856b015a12c463f87730702119201ec03d14a505e652a851910a505b612a85c6824b1c5435c40ff870215ac63f40f389fe01043f3828d02b615d4197834d0932251c18440f1875a295422b84f30ce2143c07483c302d614cc2a084ab015e0802074c4f30ab219c2070ceaf1c26379c11d407980f2055a06ec615038d00f605686d0806300f419c4007800e294452a8a5307ae29243a085030c5e293c1508a4d0305001e528847b149a1fb44df8a53141e29243a080e906e21f1c0038727064a03740188725104500c639282450f25001e52980e908f629345288371000e204c0bf400794a60f5c0038a4908f629340748a510e821f1c1b88727064a037456981ab0a12193c07089bf0062155452a817f0c5600043f881c30b3a13740a682b70af6022402180e70b8a1b6c2e983f6800f06ac074847b149a294c528850906e20384018855507ae001c07880e114a60f5c018847b149a2944074850914921f1c003855514aa032c0d883a703860932078c40d01e6292432787c7149a14241b88741137e0f5c207840d024a198415b889f049a19f40bc816d09460c9407f80f1072d03ce0f5824c81d3294c52883b517ca0e3c3448a49076e332c277847b1afe18ec33783390d461a5428080e9148a06bc67b890d0da62fec34782e3086a362438c86e10356374441b851507d6384c0798eaf1d06379c6fa86f9040e04da0d5ca5307ae06bc569803101c2294423d8a4d0fda26fc4198897124e205447d81aa835f00c40708a5514a60f5c0d780c3006210fc528847b149a03841e38a5300ae29243f689bf14aa146444b817d05ca0b843928727072d06be21f8555074e070c12640e181d229445298a4901e63abc5f2838f0d120edc66584ef0e8211ec52689bf1afe29540188519076a18ec1eb8e83061e) (ReplayFast.packedGroup 6 0x1eec5228a43041e1c140a88448822732dc5fd80ef197e33545228be30226206435580050be604b42244177996e20a40e7411381de32fc5f18a4319aa2064355846f02ed0196291811300d201941164097818a07aa02cc059012d04de09e8345026e093c312425997f6097452241379afe36246cf8259026d04ae437849902560c2212ec0b9041909661a285eb03a5083665b8be3148622fc10680d502e614a4267424f82e603540ec4239896602ec0ec420d996e22fc2a98019069217cc106423185fa1a5c2a980190be62062106c071041908565f1878b1485084e34986e106fa19920f4c2af117102e665b8be3021223d405c8a4282c707a452541018202058a0f4c71d148d073e3a7870481631fd4058419b8c5216920bec17d03350546240887e8173138405c8150833731f40cd8a4683470694149419b8cf207c4260417d8d5e1302083cd95149e16d410640b5817a02d45248a53143609dc323810716220a520bbc1d9089105d61558a5482db04b42f94151996e130443f81d28287332c66a8a49103217dc3c84141871e0c52090ca571436226c1ec402d805a060203cc07914a900be26c802e823f116c28c84590c2e1e2208ec849025d0436170810c80ef10fc04b8076821b294c50d83f081e707040fb40e78a620852069ce550a2a138c10880b681433a0c1c4409381a6243a044c39500e5020e289802b010500f643b817480571cdc0158350805f1a4c370802b87621d92003c02f14a2001c01e800700560334527403d93660962015ca51005e001c044802f000e00f4528867f005502264d982588057295422e802b14a500f6528802f14a629240be8745000e295444b878f148a033435485b1149e00ac3418773007900de3e485948057066c32b830b1499001e528802f14a6001c2848a4d084e255433f889714921d0438a87c70c9e064433b829909fe0104183885702da0cec32581410056293c090840507f61acc00282c914aa01642fa803701421e3c2e7824f0505020e2fd87690ef602da003c0071caa294c52883b5148a00bc04480830186292442081e105661c546e88cf717f61a943478be500621a8c34a890d01261d1408c843f0222019407383eb18d61c2410981870596109c6bf88370a2a379c2fd82111b1210741f1817b0c7605f4393877319960a9402b8e83112e29543c784af11a207a427d80b709c637c46ed81370cb231fc0e783648107001c5288a5314921d140bd8a45005e293c44b80c30b32022408c8a550f1e020c5298a51005e293c2cc8a45112e37445fd86a50d1e2f9401886a30d2a07ac31d8a4902fa195c341827318fe1a6447c8673043208a4165877314aa1e3c3a280c3076a379c289810d000e109c079410d9afe07541184083949a0c1c21384ff0c960c3404180e705160534032815102d60524088843b088621bc41c85270b7902de72a8a551cce0aac11c408994a629440448745149102265298a51076a2fec352871518d603bc351869503d6099c6bf8501148a001c017889714aa1e3c5248741023a293c061810d19ee24343698d97104e1a3c31d8089086a36243708d9f149a07844928be5016e1ce428a817d0e4e1dcc1558e671d0639546f38dd104b904765fd86a50e2a31ac07786a30d2a07ac1338d7f0a0229143478a5314a200bc2cc8be501ba19cc369800714aa292452684291b121c643708cf702fa195c341877319960aac733863b1d060ed472a8de71ba2144c41b85fb042214ac0d881f703560e2473d858509c637c46ed81370cb21c7463f410d94aa291428c8125087e015c0bd8a49021a043c135811b023a047c0d186190b1a202414181e909f61e1c0bb814284e7294c4a8881514921d0427a87c513a2129c3238783100a1cc425242678e2a1ae212fc4ff05e908c65288a53000e29541558e671d060ed472a8de7042617ec118425d9bb617ec6f882110a56138c474416f8a32068205bc0dd086a332c5248653068a196405b80d518fe173c27a87c508ea05bc25285bb099620fa118cd89042221ec2958ddb036237c40fb84e30461095623884570d61080e6f382028443145406782110441094e31d882084a306ac0fb4249925a0e843d340318c7600c211dc5130bf61da427c4239842e23a2118c5dd035508a66ca8a4f0a16197c3694135826a058a111c7f50ca9080e1028df10ed2080c110c52b0ef6071c2c281f71cf60e240e0421d858e14ba10bc7070a5d081e6fb8e0c840b37d428f42039bea3832100c68909dd07be27384ee83d71a24274400b801613a20e4c4e709d1071e756853883833ab426a41b19d5e14e20d7ceaf09b506ae75784d4831f02641e8418584a2290a006c00d0f85051633a8230824b16b40f740b181621482091c56d149503fe38e8a4a81e303741d940ed8c8a294a070c84d09a503761058390805f294c0178a490e8a2942017ca4901ba1b3467b8741005e20bc2f68687028a35fc3518695121a1b4c5298a51024a3abc2d88e831bce001c52a82ab08ae399c1da8e131caa03846e882cb0a261da4295860f1cf639b4383877b1c1637d441b80530aea12e2070ca4901ba1b3467b8741005e20bc2f68687028a35fc3518695121a1b4c5298a51024a3abc2818be50b623a0c6f3800714aa0aac733863b0c9e1f1c1da8e131caa18642ec82490a5a16ec3c3847502ae)) (q (ReplayFast.packedGroup 6 0x159401f804b0ae60a242ea812b011103be016806b14ae058c5228a5501d302e43cc40db8cd222c2069c30d09d5034609482f28173070c43340b58e2a292a035c00d148601ac5288a490107292c157808302fd021610a877080d7292452a806b1496294422b84710eaa0d0c50d8a5280d7294c524802d1ba22f8c1c78cb7012e01ac6c081631496290c0068a511136295467b82a3018a0214635820b0f76243436982cb197e166470984ff02b60db415583b50c762fec72a8755143603fc00482a718fe1b3c08487911b1220dc05a8e830172058c0168a4b14aa2914042815b0eaa286c15384ff09260b0c18681c311fa09340a683c9013e04b412f40b982421ac41af8e6713f21b0c110812d0e66376c0b0859f00e20d140e98398816b286c3aa889b046e198a042c7151495006600c827f0eb1020e529895d1166088a035ca53001a292c5288a431492036c258817e806f1d7c45a83dc805b00340b18a4314aa00b40358a4b14a2294c526893d1016056c3348a490f8e295c22b895d096200dc0418757024622c42c3819102fe1edc3f088990fea199c22782d2810729242588a570aea12e430c82270fea05fa035ca53005a292c52487c70eaa193c521800d015a182c4ae87270e4a292450d8277016a04d2016ca4314a6292c006806b14a216647098085149a29241da8be3071e32dc04b8d7f148a058c67b82a3199600b448686d31bce18ec7418bfb1caa1c7463f80830e2a292a041cc6b022602e46c4813d0e321b84041409d94921f1438d80d0810b294c5248a4d001a294406d8a43149612c40bf408184ea2022035ca5502c601ac037ca5702a611542d887bd01d20c7c19083ad0b0501ae5298a4b02c6290c0068a5114aa13cc22a8a4d01b601ac5248a4d01b6226c25886b1034614d44d187cb0e5101ae22a81530b6203a40b487ea80c713ec2498499013a137c0b0404983ca0a24434402d97f629145f1838f196e031452187bb110e0544018846f11d500360b18a43149e2954016804914ae15d422b8063149629240ad828f0e8e1314263800d0b5a09c438a812d04be01bc035806d051217541bb841b0871003652b857508ae056c3a381c3096e13fc527825d0f3206a41d6824d09521b5402a800d07da0212031ca55005a012452b857508ae1b3c5278163148a056c27f84b703860db4186843f07920c9c27583408093294c521816314aa00b4528804900c602045244085949e0c0428c8367023e01542d084928103292c50d87550e4e07a2031c4ff02b6115c1b68a490aea13fc0ad827102a901265278301149613fc0ad8519148a015c378830d002a10fc3f782eb14a60a2c4168239029a292450d82550eaa0a9c12f84930e8e01941a08085065a0cac256829100c6104c1bc83ca805b294c525804902c600b452b863b1afe29345288a4f17c60ed428480cd1c26332c741871518d6034c00c8d9719ee0e3c65b80c504161eec4868827012e0a8c1f08693197e33545258e551bce144c3b480b70ef617ec39b816d11ea020408440d39486292c5278a51149a034c21f816314aa292425880ef02ce0c640c687ef00a20b84022872502fe091412789a1124503be0b18a55005a295c06981c3049a06445258a4f14ae115c0e185750a32015c21f801511fa053421180d50e3a0682069ca4314a229340168a570092058c5278a4b019a365c6bf8cf717c60e3c65b80c50e2a31ac10587bb121a209c04b82a307c2332c65f8cd51d06142470983b50cda18ec5fc882b08921e440b68d8904260d4472a85150ed202dc3bd8de70bf501265298a4f005a295c0b18a4b019a3a0c6658a4914a20ed431d8be3071e32dc04b8d7f19ee0a8c6cb87150e3a31ac63f811301de012412c8d8907c2209c1a88ddd0dc2033c069828681ab0c24149816081a329240af81270df61292024cd971afe044c6c48d9f17f632dc5f180d101aa01c4224402d94a6058c52a802d149e1464024804f03ce292452580ff0eaa1f1c50d864f032221b40ed404994a2290c0b18a55005a293c52685191492226c525866902b612c43aa87c704aa286c2b1864f0e4e066c0d28923054e07a443682e10dbe107c2a28710805b058c5218a5514a229340c58a53149e1464522805703ce05ac00a828b0322293c522843f002a015c52585190092095c0b4871d02fe076c310826905c200b4088418b82c629545218a51149a0a54529416b831605aa14ac191149e14645258a4500ae0054145889b087e08e438e8727149212c43aa8255143605fc0d282a70c421e6c17087d50632185c47e824d013e0c240ee829386de126a11cc89b0472292a145c89b14960f2411cc1c314921ac4258869c81ab32dc5f1820b197e33546bf8a4d149e290c0b683450892035411c425781fe095a0b5c16b01fe076a141c42504eb13ec4374067949e291402b83cd00ce15c2139c5250ef10556525866905de158c0c8806d02a909c6525866909fe1d5c27588b1032200e40db426786020c34138425d89d600e412e423586ea08d212ec4ff0cd213ac12e818d036d098e3358862833719a4393817f053e066a106cbf91b2e293c33c820c84bb1d5c4588a48849f2934409826282db365c355864101a105461c78cb7018a1eec443816d006104b627f815b03221582077ccb717f603bc65f8ccb19aa29245f1838f018a) (q (ReplayFast.packedGroup 6 0x399c6f380ee822729445298a57008a293452581291491039e1eb8e5514aa399c155820281672fec5f18a4302120dfc0898c6a80b3211c29880590111025e04b817c808b0114529409797c6290c5228bf90cda1122044c1b107120942043c5cb17f5021631d880e80b305d473d40518c761d6a022c8ed14aa01145258a4d102a290c00689bf148e19d4498802500a207f40ff80591486293452580450cea180c45588af02fd0166527861700b2291400a805711fa0f2436a82c514a10166392808880a320c4524404591da2954523802500b229240ff81fd149600345268a430256293c30b8a51127a021400a88fd0daa01440228136810b2f8c1c78cb7012e35fc67b82a3148e31fc129802500b203143dd869b0da637441658a51076a04ac6cb8827149e332c65f8cd504621454521808714963a0c5248e130eae291433488b1010a1ed4733816d18d6376c31d80cf041a1dec2a4823d0e7a211c073854f0165039e1da80e7044a379c29f413789621c9409b412b801a29245258a4314a212c41f2817e810f2954523802500b207f40ff85b10fed016652b8a49001a292c41288b30a0e05fa01bca5702560f72012ca43004a292c02c8a531492295c0438a57143600dc3cd817e810f1b0c4bb831b02fd01660068a4b1492009439287270a96294a002ca450f8e19a40028323010e134402c413594ae286c4d98134826f1ffc526413594ae06e439281f482572c841ec40198aa60062077cd7f149a29446e88183076a20dc72a823a804b29340778a4b004a294c5248a510253290c0ce84b10ee503be525871d14a229340778a4f076236540948cf71afe2f8c1c78a4718fe094c35181eb0546142c0128695121a209c3498a431492292c2d88e8314a60ed409a812b1c26374472a81d50a2a1da405b877b1bce17ea095c06b148504a60778a4f149a202c0958a4b004a294c27a812b149a292c012812914a20674521863708ba294c3d780ef149e04dc38b8184826f2944125811f048a1084225858b107504ae0958a54826b19d432b412b825201bc523412994961c745f1838f148e31fc12986a303d6379c7418a53149629340778a4f076236540128d7f1486295473382ab14a237440c183b50b3239547098cf70546142c165823b03aa243434a411f94a218dc49e85b3149213d422584b102761f8443c40ef94862934528802501de292c0ce8a4914a612c43b940ef823e29245218a4d14a2009452587af0cea1d0438e8a5304c6195c2ba8a55148a10fc52384570a3212e40948519087e101407783ca82530ca41e583fb01dd047e08f845d0b620c5c52581f90e3a291a08fc0250ad602946bf8cf717c60e3c5238c7f04a61a8c3fd890d0da629445298e83023e048c6358a470c760e3c63f82530d461fec4868e131afe042447c84351b121c64370838f148e31fc12986a30ff624346bf83b51caa379c2898769016e1dec2fd88371ba1048e38a8a4a823f00945248a5101f329343f68a0f148624f431b8a4b0f5e294c0ce87f901f2092c47187250489044e2f481d881df12d43f740b38e7a211c29881b103ee06ac1c481751cf500965248025149e290c528800d1496294c035c3e5096205fa012ca531bce03bc525806b14a2290c006802502462b4c2d880b314a903be525871d148d02ce0e1811f149a291452484b10166204c0bf40b3949229344df87ed127a04a4392811280d729445218a4d127a00343f689bf004a16c45258123025204ac52a8dd117c60e3c65b80971afe29440128a4d19ee0a8c0628c7f04a61eec48686d3059632fc0e1800d1486292c0918ad30c76365c41380b3042a20a43c8823100d6204c0778a4880d729441da85fb0a26290c526802504c6384c3bd823d17f2365c00685b114961c9c7418cf7127a37442c082cd0e4a31ac122806b0b4e376c6f8873d043a290c52682631c260ed46bf8a4919960834733824282571c745254129949a08ac3b540ef81de292a059ca4d14962924258817f0166204c089412394a200e42588a48824315240e2411f8e3a292a089c7270e4629344df87ed096209143a4892305c2146402b87d502de060430b8423071903d6328820681df12c40bf40559bce0812012c00d1496290c524811314a6290c0068a4b1492293452887ed137e12c401c806114862934528800d1496295452480ef0f320ebc1d583ad096226fc08f81c30a32093436a861702ce015407a82c507da00941708725072d047e525871d148d044e5278a5314a229344df87ed055212c41f2872502bd0186154872500c103d65268a510962204c0bf40ef94a21d541f48a5281d329143e386690a1a19ec21740b589ca2912044c7270c5901ae6bf8d891b3e293465b8be3026e290a01cca4d127a25bc4b8815f1046135a016cc6b01ba32dc0a181ec801b290c0b1802d00d6295c27f84b70112292c334800d0eae07fc2758a490daa00e40db88b0801b29245218163001a00b403580b50112294c52b80e908ae2952074ca57149619a4074895d032e15d425c861914a212c439280f481d3295c25b815b0aea0c340748ad3025a295422b86cf038603bc36040e994ae03a452a40ef88460532044c06b14ae00b40b18a4501a6058c016806b14ae02d452284b709fe056c2ba828f061a03bc56985ad14aa115c0e184910e8e05341e4809f04be) (ReplayFast.packedGroup 6 0x7da08ec63b0c4900ae65b802a8203161410b810101f20942033ca4b07ca019a004ca4f001e290c004829714a50026523802514aa002411b80448013293c521800f00120a5c52941138b0a03e40d5401383f6074c6c5819e802300440098800820f0e3c1298140820715e435287fc814339f405041019cf606ba07cce7b014103de6c5871881df3a0c1df40e99d0606c2073ce83038d0376741844481a71a4c10240cd8a22081205cc6930a2502b62888514813f0374421408991f2210a042c58b131a181a015c02b0285016e015808480b31c5452540278ee2009a02ac1330049011e0c08a4e805f145c092402b80620f12004ca43001e291430f802b149e294c5258a43001a003c522866910ea17e400487c70eaa193c4ae896d05de1c940c480e90b4a016c2cd402b801e290c522861f001e00ac67b80328057003c04f8be3071e2fe45218a450cda00c43518c7f06fe0f14421802b0d3600ba015c04714a6003465b8e1317c60e3c0078bf91486291433680310d4631fc1bf83c51086291c7418d95149e00940448a4b19ee31ac056890d0c761364312838b0056015402c8dd307ca033202cca43001e2914523863b18d631fc3368bf91cce00945f18ddb01ea1dec11e8059024204b466588ef020d027e5f1838f17f2290c522866d00621a8c63f837f078a210c52381eb013e02e2066ca4b00cf12c403340b9843208a2052c90d05ce08a204fc63b02ed011e527800f148629445228a4b008e2294450817e813b065418140898e2a292a033c17f1495003e525800f0e3a291a007ca55008a003c0338025013a293c00a81c304cd019e0448a490e3a291c52a809d149e10fc02b819102de00943788a4f14861c7452383cd05be187c15981e1073e0f24033408991da2954523804514a229240068a53149602cc007802501720c34052400f808a290c5288a4914a6003c52a8025013a15ac52382ff15a616b42d486f10c3e022452780cd08ae027a066ca470a320acc0c8840903c221040ee400f91da011452a845714a2294c04e8a4f008a2924525800d016610fc00781ff008a15d404e8a4f148e015c0228a55004a16a42d6830107de09bc1bb815b0469027e5278a4700ae10fc180826f002a0bfc28c81c3061a0f2427e814d11fa027c195833306620cd41f782410aca0cf40b2829d03ad003e04e8a4714aa293c012843f079a0b7c02281c30daa003c0a6409d813a292a05bc10114a1027638a8a4914a2290c529809d001a0f9452584b102fd02ce130896d13fa1bba04eca53149229440228a55004a290c52584b1013a2b4c2b580b2813b027452940b381660f940bf40b3948e0c340e180d3096e115c2ba815b0792053404f87230ab9029622b858303320b0c1a984a90c7d02765218a51149202245258599096233dc1da8be3071e31ac10586a31ba201147338a55004a15ac5238c7f0dd218ec08488f91086243424f80d3046e3a0c1868e13055639540a4824d1bce10d40c382cb0476134c15882668113292c25887270ee501be12286c90fa10116022800d1496294c52b896d1492141c3cd817e808b2924529874514a100ce65b8a4717c60e3c63f8253197e0854042403180620502017ca4f1b2a00ba012ca4d14a6290c02281831caa292c52883b51ba229241db8be3071e332c1008033149e35fc09485991c26009427a8735148e31fc73382530d461fec0a585010da6075416585150ed214ac0448a53008a292c01284f500dd022674180891cf616143bd8de70bf500960198a4d14a6290c0228a4b14a206740128a4d14a2293c4058a490962170c08f824b048a2264225809d0ece20ea012ca4d14a6290c022818314aa0aac73380b71d0629445258033149e16647098a490252202c72a83b5127a374405283b717c60e3c6658201004a35fc5238c7f0c76094c35187fb0296140436981d5059614543b4852b011239ec2c2877b019e376c0978053053627141ac80b2816f15ac037ca4d14a6011452a8a4b14a22924094806f148d029607f8a4314a6292c0198a4f149a295c3878e13008a29241db8be3071e332c10083b11b2a35fc5238c7f04a61a8c3fd85010a1633dc081890d1ba60b2c0ea80a51d061c540738c6b1bb618ec084811c814b294c5258135149101465238c7f00a1017e4e285968067290c525802514a201143d78a53022600cc52488ed0962140c2d880f900be19d47098e551d0602946bf8be3071e0edc5238c7f04a6052c369854f076a048c0298d890e321b846e888370a2a1da405b877b1bce17ea02fca45148e14ec2a3848703c21c8c0bf800114aa14641cf8845079221040bc40338ad6044c012803306260c6447e403394aa290c525805f0cea384c5268a53008a294467b8d7f19962f8c1c78a49076e080415180250226291c63f825302961b4c6e882cb0196379c3f283ab075a1b542a08551019a3a0c30f8a4500ae18ec5fd8129055614640b7802517c60e3c0228a49076e044c0a58a531486399c07788fd053600cc1bf80710d21017e5218a4d004a01145288a4b14a6044c52487af0eae11ac09581e10c3e29145238057087e12c42cc819102fe000452a8519073e077c1e4805f108203da095cbe3071e0edc5238c7f04a6052c2d180531afe362438c8cf71996080415186d30dc204a452a8053148e033474182ab1c26)))) (q (q (ReplayFast.packedGroup 6 0xb7c16c8a4b14921f1c02c815b000a15d4146875500f20584036854509561824529407780b2293c0028a4500fa01dc523407d8aaa005409440778e3a292a02cca4b000e1c74523404b800a292c02587150d71012e4768a46808f379c1da88e4803b294400e8a52804300ec0da401d9496016434081070d0606943d28a5508ae15d40028919123e011c00e8021099605640928a49149a1bb438a861d010a0cfc1ff8a470e4615943ee40479496011c38e8a46808f016452586750196048c52281050aea00140238247009629f4146871500ee0f7c03e86a08097292c02c81230196011c0028a45048e292404686750136015c0258a4f02c202c400283df051a02d2058c6bb04d603b43f4409b949602340658a45021e045421f826b149e03b43f4407d816a181203bc00502b601943918638808f292c130804701ce2922023ca550992016448f8a4b0d02041c34181a50196115c0918261020a15d4002807d149a187419f851d0142126c0e187230fd2025404d80b1083e011c0e8807680fb007c00d807c80b3292c00280b7148e016438a86b880b301645278a4d0cae294a02cca5500b22934097812d0256048c522843f04c2233405b8a470dd62544529412f800a02dc2aa8a46825b04140028a55016e04a4523412b800a29540828319062602dc52381298142070c0a64059800a02dc52380590d71049652a8457149609842f080e71491048e5258123149a001409287150d71049638e8a468247142452941218942125c0b88649029e1842083c10714aa00142d88112823727f44b68742820329243aa808d14a622b4080404d84d60132089c00702a602843fb4107820e292a080ca53148a19fc08041078e3a291a082c09d000901360268a4482032924522852d020903de2ba868b149101762a4805c809b046c02640f585e216aa079c6810d060c9452987250bad039e4fe808d01cd02f64e080bc80bf073452687bb110e041c0ae846f0d5e017c5f240f1856e294c327824b07e503be119822d0b161d5c1ec4077948a293c28c80570c2e01da066c007196e2fe408185c90c760332060c6ab1032030422440e78eaa1a32019c57510ca00cc11740dd927a1792057c21f10c202bc24a40d9902a186a052c7bb0149033e52b8755011a228c01b407f8bb2101a003c007000901ee03d807e811b286c5294023800a29540da815b00461164046407f80fe08b2066cbf9148a32dc035881906fe030623786ca817b0a3417b87cf0add021e0838103010e2f92059c20b0b92237465b80b3021102ee061834c816f1c7452540b5811e046407240b3800e31f203ec4ff00f902b600080b4814315d4239409f8e461ad45234007800e292a04eca4b000e1c74523406786f6019a022c21b019e1da43bd852b0b0a03a407c81ab03ed00463b48010804f0dec41b87690bf61dec012ca551cce0aac012400d8216009c0068044812f0c2442a40898ef601ce06782b5040d002e0e6800a80d720743a786aa801b17ec07a83b50019013e3bd804e80cf17ec022404f847a048a008c5fb1be21dec39e8010808b1da43bd8024801f042c069800f0ed2374c29583b5022500fe3df84c2806711e424783d4805b02b440380cc804b161410b80e701f203ca008c585001318c473c8008800b001452440098a620284004400f821623c401380f5007d00366e988f0801303bc06e81f6800b290c002800d001e187c522400594a2001452580b314a50016033800514aa01140048025005a07fc181809d03260b7c008402d804a0024033800514aa011418181930f31009e6f380cc800b290c0078a45000a187c006400580b2290c0078a45000a19a452540059486003c522861f19ee32dc0078a45148629445298045000a379c1d583ad00e6384c01987d301822f8c1c7866d17f200c43518c6b013e07cc14b8d97076a3744033802500120df4733890d005a0b9c1f0837b00d613fc6658027012e130436a845e800b290c0078a450c3e2f8c1c78a43001e29143368bf900621a8c635809f03d600cc65b800900ce1f4c5298a51004a0c040608073011202dc0278219052e0f84022828f1c2607cc6cb83b51ba20df47338a55149633dc01680e10436332c0138de700d6130404b85290d6e001421e8240816f294405d80bd0b5e02dc2be8414811300cc5298a51113a226406c4073801e29145218a51023e294a035c0f705fa17ec3bd823d11e623c46f8873d108e14c40748121041100ce0078a45148603c40078c7f042a2f8c5218a450cda2fe4018838f0d46291c31d808914a201cc52983b51c2600246e8802506fa07ac7338a4b19ee140c486803300b208640c38c6b023a03dc17e821b1bce17ec3bd823d02461cf46f888f111e601ac6cb40f18c3e0032039ca4314a2003c522811f14a5013e0f980f1039e07c4107403f8ed21dec080400594aa14640128301001e29145218ce108de14a435b8375000a09040b0856509a2013c01f86d700e5019e02285b11ba22944012800906fa2f8c1c78a43001e29143368bf900621a8c7338a531bce0ed45258cf70a0632dc00680590f760b9c0338c6b121a365c0f983e1005a0dec07085fb023e384c3bd823f02461cf46f888f111e61c7408eca4718fe0472091c8470a6203a40fb8121835605d407c411f949612c439281bc822717ec074877b0226) (q (ReplayFast.packedGroup 6 0x142d881128053186424b400f80520012006c00d0006003a005c00b0009017e63f805e80cb1c5403240d180fa290a066c0070251028e04680a2816b02d4521405b81b6292a015c05b0055032604681b8816f05ec002407f80fe1062058c0b70756292c13680b1000902de05b8005149609b405840b7800a167452a81c30b72291a015cc7d148e0dfc01540af8b0a027e295809f01f202bc0fb40b19496030c52287c7011a032c058875d016e22c41ec81b90b12291c1488147010e05fc0038649034e063c34f815b01de0ea408b849703961e3407a8700818f07f412640b1875e15a204ec09d000902be0e08003035502b60808a56814709cc52b408d811a295a022c0030089013e001804e813f000c074409b8006160a04ac3f314ad024e35e8a568123000c0cc408b800612e2043c97714ad020e4598a5680ef22d452b404b9146295a023c97914ad008e01783a305b500760238a5280370afc18840038aea000c00f8017004625b44bb89dd13c6295400e8a4b000a006c146815b011e01b43f184cd045a155c13d883d00961c74525404b948e05fc0168a45018600a6017817b082209d4014402d94921f1c3248496805300bc2088a608037292c003871d148d000e5258003000e1c74523400394961c5400181ff0a8a008c4b684711496001400d828d14aa292c004800b00ca0c2200dc71d148d002e179849b0116025436a863880130a3452a84cb0d0a078c179808b02521b543134003996e332c5248a55020e008c4b682ab1caa27644f084711cce00a46ca804b149a000c1d88d7f003a292c67b8e13000a002c294868503de0b44151871d0a1631fc04181cd0ff617244868819104e190408580090e2a292a004cc6b0c1a1a9c5288dd1127a00b44788be50ed201cc028877b098216142f781310011002e65b8a4914aa041c011896d0556395473380291b2a012c5268003076235fc00e8a4b19ee384c38e8c7f039a002c151850b010e292c025802308e2295403b84c90e3a291c00d828d0009006e66580291b2a35fc00d802312da11c452a84c9012a126a00dc2f30b1a164404886411496012c526802308e225b452a84c90e3a31fc523801b13b2278467b800502f6056c306849b0386294403182d1057e1a9c094859d085a24f401a8be501c60e8c06640918096293400183b111e23742043c0830ff62434413801103aa3742041cc7f010e0572008cde70bfe034c0084077800a0a340b080051496019438a8a4a80cb1c7404f402394aa115c5258a490eaa023402580050e3a291c003828d14aa00a42ba8023099201943bb85570a8627bc30682f3015e20d2032c04b149a000c4058a4b0e2a1c745238005051a15d452a8023099218743918a4900ee00d42c781e502b615bc27d80c90a3a05ec3aa808d010602540328a50810729240468a55003a292c00282f3083e14f4404817114a610443dc8a4480ef29542648a4b0e3a291c00385750eaa0234002812914a20afc032c11b0935008e0258a4d1496000c38e8a47000e15d44058715000a02845248755011a0a3452a809314961c7452380070e2a056c2ba8a490eaa0234002828d14aa132c03b806d0a8a008c08d8a508047019428d8a55098e132c0258a4d003a292c001871d148e001c405871502b615d452481c3000a0a3439287270e46267435a8639011e148c03687e3045a155c41e827b14a20984011847d010629240468a4b000205fc04d809102e2294c32683da8137007400283a7089a0adc08640838252167401a807d01d61074051802f01062912011c00702b615d4050817b14aa070c52581b5004606ec0218035074e171409482b70ec2212c05640938c3a1c9c392851d0e461ad4049804b149a292c001871d148e202c52a80070aea187428e815b14920234002828d011e01b41168545050a0bcc20b8a5105c205c4130892307b61934529409382c215940ee815706c6163c522828103c200d40904077800a0a34391863880cb295426384cb0096293400e8a4b020e000c38e8a47000e202c38a815b0aea0014050817b14921d5404681c3051a1c8447b8723004206d401183b90c7200d40478129049a1f8c1168001074e20f40bf876114a619344818a4480532924014845714a900a60328a47000e00a400f801b003a292c3aa800514aa05e416e84c90a3214f42a1841f14a61764522843f074e0c4c18c812880cb1c745254029949601dc014828d000900a601480070aea056c03280290126001c0028555149602645288261034e2954094800102fd024e00e8a4b0f8e001c00280a10aaa118c0ad85750eaa000c2ef86230fc615142058a5306c20d742e6825a80cb291421f805700ca291402b801d087e001c00280a10aaa118c0bd8a550a3204a40e182df005e0c4c09c807906e614f40b0838501a101de38e8a46809b0594436804d02c100a6003857514961d54046800501961e5406180c9018e0a343ce8a4508c61c54392872702b61c8c0148121107a08b4047809280b307843e38a45087e030c02b865c8007000c52a4029800a1ab40c886b48007016400280a1149629243aa8a4f00ee000c014871d149500a6523855503861464094861705be00545288a530052291430580f080ef292c03b871d148d01f629182d680ef01dc22b8059000a0284527855503861464094824d0c2e) (ReplayFast.packedGroup 6 0x12144db851b0dbd000e3e38005011e18343ab828d02b6120c2528171045a01d413d864f092e29540148523002e007c26680a108ae177c52880031016205c527883f091211b42ce814d006a0344392806e800729443f689bf0eae02dc002828d004a29443f689bf14aa115c3e380051522032c05880f70b5a0fd4371801100421e5c52380df000616f40218a4f14c200f41fc40258146016c02a84270639008e38e8a470e2a0022010ca51096205fa00dc0050f2e293200cc00500820a3421380ba8027190447880e10089003e045854d0831003600680050aea115c0078a4f0006292c38e8a4680231c74525400f94a2003c526800d14961c7452380090fda294c0798656801f00143cb8a4a801b1c54525400b8012291a001ca4b0012001c050851903860a3400185550c2e2b4c06682df08fe0b6424684890042002a001c00314a1002e003815b0e5e01e429d87508007001c004815b017a1ae452680a103860a342aa8617019a093416f847f0006123424481b5008603640054003800a000c019400b8eae294c28c81c3027201fc522400994a2001c0128a4914a6292c00584b1000a1ae400483b51cce332c06d8d7f196e31ac36e80c503d633dc15182ab1caa003c38e859900be384c48686d3001a2924258800102fd003606685551b2a209c6e88de70019003e5278555019a00040bf400d85fa0dec03e400b800e009400286b914a2294c1da8e67199602dc06d8d7f196e31ac36e80c503d633dc1518a4b0556395431d8be5041602cc3dd890d0da6003c7098dd1001602a405380ab04fa206441b8045007e130438e80508017001c52580250aea115c00680131ba2003c70980050d7235fc65b8c6b0dba03140f58cf705462f9410587bb121a1b4c31d8ccb0166002473380b701b60284146815b05563954005800514960a34032400b8612018c0b0800b003616342c88809019a04fc20e8555006a008c6ca81d5148a2fe438e88270022030408e803e8027003c7098005000e1ae46bf8cb718d61b7406281eb19ee0a8c5f2820b0f762434369863b004a332c059800914a2294c1da8e6701b60aac72a852910321c346f380850ed2027c2c2877b0bf620dc6e84009801a009405b8005000e028422b8575070e0d3c1a4815704f22024004400f98d62f941058007004a115c00286b9149a15d4006809514a2294c1da8e671996036c67b8a4b0556395431d8cb7102a249c2848a4517f61c24017806b11ea003c34780070d7235fc65b8c6b0dba03140f582a317ca082c3dd890d0da602dc146815b0ade170427d8dd104fa20dc260821b007e01cc108809f0b0a017438e8928801f001401d809711f500365288a53076a399c00380251996292406d8575000a1ae46bf8cb718d61b7406281eb19ee0a8c5258a4d051a056c1558e550d6e01b44438053121a1b4c00680c7016237442aa8035106e293c6ca80d1076205143208e13012500360038005051a056c0128575011e08b413d8017003e20f4036875714a6292405b8a511496003429d859100ce29140408005083a001c146815b0aea023c116806904f6005c00f84cd0a46292406180b5001e10ec08f8110801b379c00280070d7235fc012815b051a15d4036805319ee332c65b8c6b0dba031435b8887121a1c34047822d00d209ec00b801f107a1d5c266852300e2294c7338a49016e036c0e1845714a2292c1558e550c7602442d68019005a32dc36e80c503d60a8c443890d0da6030c204859d148a2fe4709871d0e4a1c9c000864f18fe01bc5f28013001900b6023841d01d600d40668001005a07843e388bd0d75024e478804480cf1f1c3278028808f16b405b8282805b292425281710b7a109420e863301c90096525802504da2922012ca49149629440028e55015a019c046834300f6384c0238087000e1ae46bf828d02b61c7439389b3135e26840bf8c7f02ba024c1ec80ef004a00b40d381b31192233c07d4025800e32dc63586dd018a07ac67b82a30f7624343698dd10c7602bc035883714a60ed4258802480cf292c528808d068601ec7098047010e001400386b91afe32dc63586dd018a07ac67b82a31caa026438e8727136605fc0ae8093034e1eec057890d0da6019a057cbfb070203fc63f40679cce3744155863b000e32dc035883714a60ed46f38066815b292c002828d00c9009610d85370ed200fc01240a381ba17c204ac00505ee1874010830881130aac05740858172034c1da885a80fb1da43e6809e80f7021c02386fd0095015e08484b117c9012e5288005149209b4046804b051a033c1ec858b0e2a039c493815b01120d0c238805709260b4439189a10581015e5298a51149202341368343010e012c1ec8057119e0e840bf405785ee01ec5298a51149202341368343010e001402582d5051a033c1ec858b0e2a039c044892702b602b40718a4f087e11c452a88fb0e3a1c8c032817f148e06fc258851900ae0354146808f0a4601f454881ac80f729440028a4904da023402582d5051a033c1ec858b0e2a039c493815b0112294c1a1847114aa05cc26586cf010a187407d88fb0496118404c807b0e4606fa044ca53011a09b41a1804700960f6448d80a3049219344628094804b022401240e381c6294a073ca4d01fa1ae438f40e38e2a29440028657149a1ae438e8a4681b7))) (q (ReplayFast.packedGroup 4 0x4c525871d02b900565258a5500171c7438a800a80271c5452540118dba208467b8a4b1492015c035400d801a292c38e8a46801b2954006831f0642119c2d88153049a026a006ca550b621ef2003c00714aa1c7452387150011001e003800d14a9001e528804b0f4a217a001ca490e3a37440028003148a0464003808f14a60064526828d14a2005c06e8a550022379c5238c7f0386012401780130a32155412680bf002a0b7c236831310160b4413280d709160022009c5ff1afe32dc5fd86a5018a072467b82a302061eec48686d306f600145228119011e2934528801701ba399c52a8071149e36540ea880b076217ec0098a4d1cce295452884b10b32384c3bd823f003626fc3f6803900c1004e5f286c7016a190c34c842b008600ac17683931caa0034709801280373954044401781860012003c0070e3a291a008c09d1492294452987750006291400c80110abe395465b8bfb0d4a03140e48d7f0d6e379c03885ff019201ec0438ccb1c26221c2808cf7121a1b4c00b8a4b096205fa00bcbe5006237442e48819004d000e0018a5114a61dd438e8a55148e00442af8715001100461368a48800702742ba8a531492006c52a80230f8e0014047860d0eae0a340ad8483094a05c43278a550052115c52889bf0fda000c409889912de) (q (ReplayFast.packedGroup 3 0x40058a53000a001c0bf400981fe291c006800914a9003638a8a4a80030004046400b800200da003c001010500160008076800709b4000ca4b14aa002c0088a47001a294c5248013000e292c52a85190006001422b857503861554066824d00020c4c23682df024e0b64244841f00f201fc02c800f148a1864061843f0099004e3938a4a80231c74525400794a6293c5258a51002a0f941da809d196e005c63580050e3a291c63f863b02fe00443cb8a4f1ba2004c04e8cb719ee005c63586dd018a02943fd890d09a6086c6ca8a4b001a001c7098a51149a35fc1d8864111e2399c039801d009d005e38a8a4a8027) (ReplayFast.packedGroup 0 0x29240048a4b0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400084000000000000008000000000000000020085000000460200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400084000000000000008000000000000000020085000000460200000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400084000000000000008000000000000000020085000000460200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 54, 58, 84, 86, 91, 101, 171, 230, 235, 250] 0x400084000000000000008000000000000000020085000000460200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 27 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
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
  · change Q7.OrbitH7.ext p d 42 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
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
  · change Q7.OrbitH7.ext p d 85 ≠ false
    have hv : Q7.OrbitH7.ext p d 85 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mpr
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
    exact (j9.mp hpred)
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
    exact (j6.mp hpred)
