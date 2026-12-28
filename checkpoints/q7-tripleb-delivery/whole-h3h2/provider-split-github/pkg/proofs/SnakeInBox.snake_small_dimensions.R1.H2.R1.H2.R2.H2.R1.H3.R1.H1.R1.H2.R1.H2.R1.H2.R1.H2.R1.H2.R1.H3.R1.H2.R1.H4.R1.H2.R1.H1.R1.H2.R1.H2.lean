import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xba1542681d) (leaf 0xc4581300))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1ce39471863)) (.fork (leaf 0x16a2744a893) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1a233c66851)) (.fork (leaf 0xfe1bc3584f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x19222424809)) (.fork (leaf 0x15e2b45588b) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1d232462889)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1fe3bc738af)) (.fork (leaf 0x13e26c4b88f) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1b235c4c859)) (.fork (leaf 0x20220430841) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1762d4598a3) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1c634c61883)) (.fork (leaf 0xe619431843) (leaf 0x123816))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1762744d88b) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x105e04262))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x20230440841)) (.fork (leaf 0x17e2bc5388f) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1da3346288d)) (.fork (leaf 0xda1ac3184b) (leaf 0xeadce252))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x15629451883) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1c23746d89d)) (.fork (leaf 0x15e2444788b) (leaf 0x138840))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x11a804)) (leaf 0x1f62fc5e8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x17e2ec5789f)) (.fork (leaf 0xbe15c2781f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x10d197) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1b6354698c3)) (.fork (leaf 0xe618c29833) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xda14426845) (leaf 0x13e26c0f81b)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x19a32c6288d)) (.fork (leaf 0xe21a433865) (leaf 0x128820))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ea3945a875)) (.fork (leaf 0x1c22844f89d) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f637c6d85b)) (.fork (leaf 0x19623445883) (leaf 0x115623444))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1be35c678c7)) (leaf 0x3d05e0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1ca1b434865) (leaf 0x12589a))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1d239464869)) (.fork (leaf 0x17a2744d895) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ee35c69897)) (.fork (leaf 0x1021e43a869) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xde1ac33863)) (.fork (leaf 0x1622bc56891) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x19e31c4784f)) (.fork (leaf 0xda1ac3282d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x107147) (leaf 0x73066)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1a224446889) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xbcd722e2)) (leaf 0x1762cc5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(filled h 50 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(prev h 3 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x17a2d45683d)) (.fork (leaf 0xc217c2b81f) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1d2394628a5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1c2344668c9)) (.fork (leaf 0x10a16f) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1da2b45588d) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1b6334658c3)) (.fork (leaf 0x1ce1bc33827) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1b23544c859)) (.fork (leaf 0x15224444809) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1de39c578a7)) (leaf 0x1ea2d4598a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1aa334648c5)) (.fork (leaf 0xe61ac31843) (leaf 0x124818))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1be3646b897)) (.fork (leaf 0xee1cc33857) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xb215c2a853)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x4e01c)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1c23746689d)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xb7d68236)) (leaf 0x17e2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 2 2 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x2023045c8a1)) (.fork (leaf 0xd619c32863) (leaf 0x122814))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ce38c63867)) (.fork (leaf 0x1722844c889) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1aa34c62895)) (.fork (leaf 0xf21d439865) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x620bc1682b)) (.fork (leaf 0x17e2c45782f) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1da374688cd)) (.fork (leaf 0x1d21a433829) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1822844e899) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x19a2b44688b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1be36c6b8d3)) (leaf 0x1f22e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0xda19422825) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1da3946686d)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ee35c4b857)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x10de14426))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1e22c457891) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfa1b42682d) (leaf 0x12d82a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1722a452889) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1a625c49883) (leaf 0x128649276))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xc0d7a2f2)) (leaf 0x3e85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 4 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xc217c2d857) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1da39471865)) (.fork (leaf 0x1aa2744c895) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1c234467851)) (.fork (leaf 0x1de1bc3382f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1762b45582b) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1ce1bc33863) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1fe3bc678af)) (.fork (leaf 0x17e27c4b81f) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f23646a8c9)) (.fork (leaf 0x14624c41803) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1722d459895) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ca324628c3)) (.fork (leaf 0xd619c31823) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x104139) (leaf 0x1d239c728a9)) (.fork (leaf 0x1b62744d81b) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1be3646b8d3)) (.fork (leaf 0xf21dc39857) (leaf 0x107607262))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xee19c2b847)) (.fork (leaf 0x1de2fc5788f) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ba3344684d)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xae12423843) (leaf 0x5)) (.fork (leaf 0x16a2a4528a3) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x19e2bc4888f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xb5d64234)) (leaf 0x17a2ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 90 [89, 92, 74] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 1 5 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x10aa13) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1d239c638a7)) (.fork (leaf 0x1b22644b889) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1b635c69893)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x15a29416825)) (.fork (leaf 0x1de2c4578ab) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x19a32c4684d)) (.fork (leaf 0x1d21a433865) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023e47b8d9)) (.fork (leaf 0x14227c4c821) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f636c6985b)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11762726c))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x1ba36c668cb)) (leaf 0x2f05c0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1ca1a432825) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1e23b4668ad)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1ee37c6b897)) (.fork (leaf 0x102a03) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x2023fc4087f)) (.fork (leaf 0x1e22c4578a9) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1de33c4784f)) (.fork (leaf 0xda1ac2682d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xd212423809) (leaf 0x610a212422843084)) (.fork (leaf 0x1622a453889) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1be36c6789f)) (.fork (leaf 0x12e25449883) (leaf 0x126645274))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x11d88a)) (leaf 0x1762ac4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x17a2b44e83d)) (.fork (leaf 0xfe17c2d84f) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1ae2644b893) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xee1d439863) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xba13425845) (leaf 0x4207c0e81b)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1b633c6584b)) (.fork (leaf 0x398370680ce18823026) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1be36c6989b)) (.fork (leaf 0x1922a444809) (leaf 0x114621440))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x17a2ec5a8b3)) (leaf 0x1ea2e45a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1aa33462845)) (.fork (leaf 0x1ca19431845) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ee3646b897)) (.fork (leaf 0xfe1dc33837) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1b235c2c857)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xe21b43584d) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x5b036)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1ba3344e85d)) (.fork (leaf 0x16224447889) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xb9d6c236)) (leaf 0x17e2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 2 6 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1a631461883)) (.fork (leaf 0xe61ac32863) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1b627c4e89b) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ea3646a895)) (.fork (leaf 0xea1cc32855) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1622b41882d)) (.fork (leaf 0x15e2ac5382f) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1da3446684d)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x1298a2))) (.fork (.fork (leaf 0xca15426845) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1c22844e891) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x19a2b44e88d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xb1d5c2b6)) (leaf 0x1f22e45a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1b232463889)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1e23bc738cf)) (.fork (leaf 0x17e2844f88f) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f23646b8d5)) (.fork (leaf 0x2022043f841) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1ba3544e895)) (.fork (leaf 0x1622b454831) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1a233c668c9)) (.fork (leaf 0xfe1bc35867) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x18620c21803)) (.fork (leaf 0x1d22e454889) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x2023846c8a1)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xc2d7e23c)) (leaf 0x2f85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 0 4 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 5 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1ba1742a81d) (leaf 0x11f80e))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1d2394718a5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1a233c64851)) (.fork (leaf 0xde1ac2782f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xba1340e80d)) (.fork (leaf 0x1762b4558a3) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x1d234464889)) (.fork (leaf 0xde1a433827) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1de39c6786f)) (.fork (leaf 0x13e25c4781f) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1c23646a899)) (.fork (leaf 0x14622c41803) (leaf 0x11161b268))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1762d459833) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x19a324628c3)) (.fork (leaf 0xe61ac33863) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x10a175) (leaf 0x106605262))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xbe15c27847)) (.fork (leaf 0x15e29c4782f) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1da3746688d)) (.fork (leaf 0xde1ac3182b) (leaf 0x12a824))) (.fork (.fork (leaf 0x107145) (leaf 0x2023e478881)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x15e27c4888f) (leaf 0x11de34270))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xb4d62234)) (leaf 0x17a2ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 1 3 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1be17c2b81f) (leaf 0x121892))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1422644b889) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1b635469853)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x130830))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x14227c1081f)) (.fork (leaf 0x1622bc558a7) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1da3346588d)) (.fork (leaf 0xd219c32849) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1822844f899) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1f636c698cb)) (.fork (leaf 0x15623c45883) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1ee39c6b8c7)) (leaf 0x3d05e0b816a2c84a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1ce35c648c7)) (.fork (leaf 0xea1a432825) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1e23b4728cd)) (.fork (leaf 0x17a2844e895) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1ae34c4b857)) (.fork (leaf 0x1021e43a839) (leaf 0x10c611266))) (.fork (.fork (leaf 0xe615429813) (leaf 0x2023e440879)) (.fork (leaf 0x1622bc56831) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1de37c6784f)) (.fork (leaf 0xfa1b43584d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x79072)) (.fork (leaf 0x1ce2bc53827) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1a228448889) (leaf 0x125643484))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xbdd742e6)) (leaf 0x1762cc4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(prev h 3 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x17a2d44e83d)) (.fork (leaf 0xfe17c2d857) (leaf 0x120810))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x10e195) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1a233464851)) (.fork (leaf 0x1021c437869) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x10914b) (leaf 0x13e25c0f817)) (.fork (leaf 0x1da2f45682d) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b633c658c3)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1f63746d8d3)) (.fork (leaf 0x15226444809) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x17a2ec568ab)) (leaf 0x1ea2f45c8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ca354648c5)) (.fork (leaf 0x1c61cc35863) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1d239c64869)) (.fork (leaf 0x17627c4d81b) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1b235c63897)) (.fork (leaf 0xee1cc2b837) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xee1cc2b853)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12b826))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x5602c)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ba3546689d)) (.fork (leaf 0x12223c46889) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xb8d6a236)) (leaf 0x17e2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(bitC h 36 0 4 (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 2 4 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xce19431843) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1b22e44c889) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ba3646a895)) (.fork (leaf 0xfa1d439865) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xde17c27847) (leaf 0xda1ac1682b)) (.fork (leaf 0x1de2c45782f) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ba3446684d)) (.fork (leaf 0x1d21a432849) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1422744c821) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x19a2744888d) (leaf 0x1378be))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xb0d5a2b2)) (leaf 0x1f22e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x19231c62889)) (.fork (leaf 0x1ca1d432845) (leaf 0x12681c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1021fc3783f) (leaf 0x10e615428))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1de33c5788f)) (.fork (leaf 0x1e22c457831) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xe21bc3584f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x12620c09803)) (.fork (leaf 0x1722c454889) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x2023846f8d9)) (.fork (leaf 0x1a626c49883) (leaf 0x12964b276))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x11e80c)) (leaf 0x3e85f0bc1762c84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 0 2 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x17a2d45689d)) (.fork (leaf 0xc217c2d81f) (leaf 0xc758723e))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ca38c52865)) (.fork (leaf 0x1aa2d44e895) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1e234467851)) (.fork (leaf 0x10116f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xba1540e815)) (.fork (leaf 0x1762bc5588b) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x1b633c668cb)) (.fork (leaf 0xde19c23827) (leaf 0x12789e))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x2023c4778d1)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f23646a899)) (.fork (leaf 0x18628c41803) (leaf 0x13583a))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x1da394568a5)) (.fork (leaf 0x17a2d4598a5) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ca334628c3)) (.fork (leaf 0xe619c31843) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1e23a473869)) (.fork (leaf 0x1b627c4d893) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x109121) (leaf 0x1be3646b8c7)) (.fork (leaf 0xf21dc33857) (leaf 0x132834))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xde1ac2784b)) (.fork (leaf 0x1de2fc5782f) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ba36c6685d)) (.fork (leaf 0x19e27c4788b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xb6d66234)) (leaf 0x17a2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 4 (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 1 7 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x2023045f8a1)) (.fork (leaf 0x1021842e859) (leaf 0xced96242))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1de39c71867)) (.fork (leaf 0x1722644a889) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1b235469855)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xde14427847) (leaf 0xde19c17827)) (.fork (leaf 0x17e2c45788f) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1a23346288d)) (.fork (leaf 0x1d21e434867) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1c22844f891) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1f636c6585b)) (.fork (leaf 0x15a2744688b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x1b235c6a8d3)) (leaf 0x1822e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ce35c678c7)) (.fork (leaf 0xea1b432825) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1be35c4b857)) (.fork (leaf 0x1021f43a86d) (leaf 0x10d613424))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1822c457891) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xfa1b43282d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xb212422809) (leaf 0x640a813024043084)) (.fork (leaf 0x1d22a453889) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1be35c6789f)) (.fork (leaf 0x13625c49883) (leaf 0x13b846))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xbfd782ee)) (leaf 0x1f62ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 4 4 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1822fc5d89f)) (.fork (leaf 0xfe17c2d81f) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ae35469893)) (.fork (leaf 0xea1cc29833) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1a23346588d)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x14227c4e891) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x13623445883) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1da394668c5)) (leaf 0x1ea2f45a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ae324638c3)) (.fork (leaf 0xea1b434865) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ae34c63897)) (.fork (leaf 0xee19c2b837) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xae15429813) (leaf 0xda1ac32863)) (.fork (leaf 0x1622bc568a9) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1be3446788f)) (.fork (leaf 0xfa1b435865) (leaf 0xf15db256))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x6a054)) (.fork (leaf 0x1ca2d452825) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x14224446889) (leaf 0x13a844))) (.fork (.fork (leaf 0x108159) (leaf 0xbbd702de)) (leaf 0x1762cc5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(bitC h 43 0 3 (by decide)),(prev h 3 3 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1c631c61883)) (.fork (leaf 0xd619431823) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1762744d893) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1ea1d439855) (leaf 0x1318b2))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x7e0ec1b833)) (.fork (leaf 0x15e2ac4782f) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ba3346288d)) (.fork (leaf 0xde1b435863) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1822844e821) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1c23746d8d5)) (.fork (leaf 0x19a2744680d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xb2d5e2ba)) (leaf 0x10e1b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1a232462889)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x10813d) (leaf 0x1e23bc678af)) (.fork (leaf 0x17e2844f81f) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1b235c6a859)) (.fork (leaf 0x2022043c841) (leaf 0x110619268))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1be35c4f897)) (.fork (leaf 0x1e22c456891) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1e2344678cd)) (.fork (leaf 0xde1ac3382f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1322240c809)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ce394718c3)) (.fork (leaf 0x16a2644a893) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xc357f2fc)) (leaf 0x1822f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 0 6 (by decide))⟩,(bitC h 27 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 5 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xfa1742a81d) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ce38c51863)) (.fork (leaf 0x1aa2744a893) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1c2344678c9)) (.fork (leaf 0xfe1bc3582f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x7a0b40e80d)) (.fork (leaf 0x15e2b45582b) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1b234464889)) (.fork (leaf 0xde1a433847) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1de39c678af)) (.fork (leaf 0x1be27c4b88f) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1c23646a8c9)) (.fork (leaf 0x12622c41803) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1762d459893) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xe619431823) (leaf 0x123896))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1b62744d88b) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x102175) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xea1942a845)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x19a3144684d)) (.fork (leaf 0xde1ac3184b) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x102145) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1c629451883) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x19e2444788b) (leaf 0x1388c0))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xb4561234)) (leaf 0x17a2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 1 2 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xfe17c2b81f) (leaf 0x121812))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1de3a4738c7)) (.fork (leaf 0x13225c4a889) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b635469893)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1422741081d)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1da374668cb)) (.fork (leaf 0xf21a433865) (leaf 0x1288a0))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1ea3545a875)) (.fork (leaf 0x14227c4e821) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1be36c4d85b)) (.fork (leaf 0x13623c45883) (leaf 0x13683c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1de39c678c7)) (leaf 0x3d05c0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ce33c648c7)) (.fork (leaf 0xea1a432845) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1d239454869)) (.fork (leaf 0x1ba2744d895) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ee35c69857)) (.fork (leaf 0x1021e43a859) (leaf 0x1338b6))) (.fork (.fork (leaf 0xe615429843) (leaf 0x2023c440871)) (.fork (leaf 0x1e22c4578ad) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1de37c6788f)) (.fork (leaf 0x1da1b435865) (leaf 0x12c828))) (.fork (.fork (leaf 0x109147) (leaf 0x7506a)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x16228448889) (leaf 0x125643274))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xbd5732e4)) (leaf 0x1f62ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(filled h 52 (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 3 6 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xbe16c2b84f) (leaf 0xc8589310))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1e2344668c9)) (.fork (leaf 0x1021c43786d) (leaf 0x12f82e))) (.fork (.fork (leaf 0x10114b) (leaf 0xbe15c0f817)) (.fork (leaf 0x1da2b45282d) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1b63346588b)) (.fork (leaf 0x1ce19c23827) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f23d4728d5)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1f637c6e8db)) (.fork (leaf 0x19224444809) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1622bc568ab)) (leaf 0x17a2e45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ca334648c5)) (.fork (leaf 0xe61ac31823) (leaf 0x124898))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1f23a473869)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1be3646b857)) (.fork (leaf 0xee1cc33837) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xea1cc2a853)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x4f01e)) (.fork (leaf 0x16a2b4548a5) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x19e2bc4780f) (leaf 0x12163b272))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xb8569236)) (leaf 0x1f62fc5d8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 2 3 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x202304588a1)) (.fork (leaf 0xe619c32863) (leaf 0x122894))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ce38c53867)) (.fork (leaf 0x1b22844c889) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1aa34c4a855)) (.fork (leaf 0xf21d439855) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1622bc4782f) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ba3446688d)) (.fork (leaf 0xf21a432849) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1c22844e899) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x15a2744888d) (leaf 0x13783e))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1d239c728e3)) (leaf 0x1722d454839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x10d1c7)) (.fork (leaf 0xea19422825) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1da3945686d)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1021fc3785f) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1622bc48831) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xe21bc35867) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x11620c05803)) (.fork (leaf 0x1d22a452889) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1be33c4f85f)) (.fork (leaf 0x16626c49883) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xc157b2f4)) (leaf 0x3e85f0bc1762a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 4 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1822f45a89d)) (.fork (leaf 0xc217c2d84f) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ea39471865)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1e234467891)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1762bc558a3) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x19e334658c3)) (.fork (leaf 0x1ce1dc37867) (leaf 0x12781e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1de33c5786f)) (.fork (leaf 0x1be27c4b81f) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1b235464859)) (.fork (leaf 0x18624c41803) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1ea2e45a8b3) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1aa334628c3)) (.fork (leaf 0x1c61ac33863) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1d239c72869)) (.fork (leaf 0x17627c4d893) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x240280300400420780e018) (leaf 0x1ee3646b8d3)) (.fork (leaf 0xf21dc39837) (leaf 0x10760740c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xda1ac2684b)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1da3344684d)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x85)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ba36c6689d)) (.fork (leaf 0x15e27c4788b) (leaf 0x11f637270))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xb6565234)) (leaf 0x1f62f45d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 90 [89, 92, 122] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 14, 12, 32, 48, 80] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 1 6 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x2023045f8b9)) (.fork (leaf 0x1021842f85d) (leaf 0xce595242))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1d239c63867)) (.fork (leaf 0x1422644a889) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1b235469895)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x7e0dc17827)) (.fork (leaf 0x17e2c4578a7) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ba344668c5)) (.fork (leaf 0x1d21c434867) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xca12422843) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1822844f891) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1b634c4d85b)) (.fork (leaf 0x19a2444688b) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x1be36c678cb)) (leaf 0x1822e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ce35c638c3)) (.fork (leaf 0xea1b432845) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ee37c6b857)) (.fork (leaf 0x104a07) (leaf 0x10d613266))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1622bc54831) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfa1b43284d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2402803004003004)) (.fork (leaf 0x1722a453889) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1a625449883) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xbf57723a)) (leaf 0x1f62ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 4 3 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1822fc5d8af)) (.fork (leaf 0xbe16c2781f) (leaf 0xca58d240))) (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ae354698c3)) (.fork (leaf 0xea1cc31833) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1da344668cb)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x14227c4e899) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1be36c6985b)) (.fork (leaf 0x11e23445883) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1ba354668c5)) (leaf 0x17a2d452895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ca33462845)) (.fork (leaf 0x1ca19431825) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1e23a472869)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b235c4b857)) (.fork (leaf 0xfe1dc2b837) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x20238440861)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1a233c6384f)) (.fork (leaf 0xe21b43582d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x5d03a)) (.fork (leaf 0x16a2b452825) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1a224447889) (leaf 0x12363f272))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xba56d236)) (leaf 0x1f62fc5d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 31] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(inc h 2 7 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1a631c61883)) (.fork (leaf 0xd619431843) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x13e2744d81b) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1ea1d439865) (leaf 0x131832))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1622bc1882f)) (.fork (leaf 0x1de2bc5588f) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1a23344684d)) (.fork (leaf 0x102169) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x2023f47d8bd)) (.fork (leaf 0x14227448821) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x15a2744680d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xb255d2b8)) (leaf 0x3703e0600b916c2a04c038))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1d232463889)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x10313d) (leaf 0x1e23bc738af)) (.fork (leaf 0x14227c4781f) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1b235c6a899)) (.fork (leaf 0x2022043e841) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1ea3545a895)) (.fork (leaf 0x1822c456891) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1c2344678cd)) (.fork (leaf 0xde1ac3384f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x12222408809)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x13a2644a893) (leaf 0x13c848))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xc357f23c)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 0 5 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 1 (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 5 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x17a2ec5689d)) (.fork (leaf 0xfa1742681d) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1da394718a5)) (.fork (leaf 0x16a2744c895) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1c234467891)) (.fork (leaf 0xde19c2782f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x13a2340e80d)) (.fork (leaf 0x1762b45588b) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x1d236464889)) (.fork (leaf 0x1ce1bc34867) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1de39c5786f)) (.fork (leaf 0x1be2fc4f897) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1c23646a859)) (.fork (leaf 0x18622c41803) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1722d4598a5) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1aa324628c3)) (.fork (leaf 0xd619c31843) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x102139) (leaf 0x1d239c728c9)) (.fork (leaf 0x1762744d81b) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x10c175) (leaf 0x106e06262))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xde19c27847)) (.fork (leaf 0x1de2bc5382f) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1da3746684d)) (.fork (leaf 0xd618c2582b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x20238460881)) (.fork (leaf 0x15a2a4528a3) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x19e27c4888f) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xb5563234)) (leaf 0x1f62f45d8ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 1 4 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xfe17c2781f) (leaf 0xcd593242))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1de3a473867)) (.fork (leaf 0x1722644b889) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b635c698c3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1308b0))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xda19416825)) (.fork (leaf 0x1622bc5588f) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1da3346584d)) (.fork (leaf 0xd219c32829) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1c22844f899) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1f636c6989b)) (.fork (leaf 0x15626c45883) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x1a233c668cb)) (leaf 0x3d05e0b816a2c852034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1ca1d434865) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1ba2844e895) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1be35c63897)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1a61cc2a853) (leaf 0x2023f44087d)) (.fork (leaf 0x1822c4578a9) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1be33c4784f)) (.fork (leaf 0xfa1b43582d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2102202402803004)) (.fork (leaf 0x15229c52889) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1a22c448889) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x11d80a)) (leaf 0x1f62ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 105] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1fa2f45689d)) (.fork (leaf 0xbe16c2b81f) (leaf 0x120890))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x13e2644b893) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1a233448851)) (.fork (leaf 0x1021c437831) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0xee15c1b817)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1b633c6588b)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x19226444809) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x17e2ec578ab)) (leaf 0x1722d452895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ca354668c5)) (.fork (leaf 0x1ca1b432863) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1d239c54869)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1b235c63857)) (.fork (leaf 0x1ee1dc39837) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1b23542c855)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe21b435865) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x5a034)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ba3546685d)) (.fork (leaf 0x14224447889) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xb956b236)) (leaf 0x17e2ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 2 5 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x19631461883)) (.fork (leaf 0xce19431823) (leaf 0xd159b244))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x17627c4e89b) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1b235462895)) (.fork (leaf 0xfa1d439855) (leaf 0x103e00260))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xde1ac1782b)) (.fork (leaf 0x15e2ac5388f) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1da3446688d)) (.fork (leaf 0x1d21a432829) (leaf 0x129822))) (.fork (.fork (leaf 0xca15424845) (leaf 0x10ea1b)) (.fork (leaf 0x1822844e891) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x19a2b44888d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xb155b2b4)) (leaf 0x1722d44c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1a232463889)) (.fork (leaf 0x1ca1d432825) (leaf 0x12689c))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1da3345686d)) (.fork (leaf 0x14227c4d897) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x134838))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x17a2d44e895)) (.fork (leaf 0x1822c4568a9) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xe21bc3582f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x14620c11803)) (.fork (leaf 0x1d22c454889) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x2023846c8d1)) (.fork (leaf 0x1a62cc49883) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x11e88c)) (leaf 0x3e85f0bc1762c85503a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 0 3 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xc217c2b84f) (leaf 0xc758730c))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1da3a4728a5)) (.fork (leaf 0x16a2744a815) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1a233c48851)) (.fork (leaf 0x108a0f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x13a2540e815)) (.fork (leaf 0x1762bc5582b) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x19e3346588b)) (.fork (leaf 0x1ce1bc33847) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2023c4768d1)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1f23646a859)) (.fork (leaf 0x13224444809) (leaf 0x1358ba))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x16a2cc52895) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ca354628c3)) (.fork (leaf 0xe619c31823) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1f23a4738c9)) (.fork (leaf 0x17627c4d88b) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xfe1dc39837) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1a233c2884f)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x87)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fa3746d89d)) (.fork (leaf 0x19e2bc4788b) (leaf 0x139842))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x11b806)) (leaf 0x1f62f45d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x2023045e8a1)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xcf597242))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ee39c71867)) (.fork (leaf 0x1b22644a889) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ea354698c5)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xee19c1b827)) (.fork (leaf 0x1de2fc588af) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1a23346284d)) (.fork (leaf 0x1d21a433849) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xca13422843) (leaf 0x2023e46c8b9)) (.fork (leaf 0x14227c48821) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x19a2744688b) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x1ba36c6a8d3)) (leaf 0x1822e45a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ce33c63847)) (.fork (leaf 0x1ca1d436865) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1da394668ad)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1021f43a83d) (leaf 0x10de14266))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1da3345688d)) (.fork (leaf 0x1822c457831) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xda1942682d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xb214424809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1622a452889) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x16625c49883) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xc05792f0)) (leaf 0x3e85f0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 4 5 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1822fc5789f)) (.fork (leaf 0xfe17c2b84f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1ae35469853)) (.fork (leaf 0xee1cc31833) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ba334658c5)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1822844f89d) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1f637c6d89b)) (.fork (leaf 0x15623445883) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1ea3946a8c5)) (leaf 0x3d05e0b816a2904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ce324638c3)) (.fork (leaf 0xda1a432845) (leaf 0x12581a))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1f23a472869)) (.fork (leaf 0x1422744d895) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ae34c63857)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xea1cc32863)) (.fork (leaf 0x1822c4578ad) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1be33c6388f)) (.fork (leaf 0xda1ac3284d) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x101147) (leaf 0x72064)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1c237c6d89f)) (.fork (leaf 0x16224446889) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xbc5712e0)) (leaf 0x1f62ec598ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(filled h 49 (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(prev h 3 4 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1a632c61883)) (.fork (leaf 0x1c61ac32863) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1b62744d893) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1ea1d432855) (leaf 0x105603262))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xee1cc1b833)) (.fork (leaf 0x1de2bc5582f) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ba3346284d)) (.fork (leaf 0xde1b43584b) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1c22844e821) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1c23746d8cd)) (.fork (leaf 0x19a2b44680d) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xb355f2bc)) (leaf 0x17e2f45d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1b232462889)) (.fork (leaf 0x390360680ca18822024) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1be2844f81f) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1b235c64859)) (.fork (leaf 0x20220438841) (leaf 0x110619430))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x14227c4e89b)) (.fork (leaf 0x1622b448831) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1a233c66891)) (.fork (leaf 0x1de1bc35867) (leaf 0x12e82c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x15222414809)) (.fork (leaf 0x1762bc568ab) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ce394718a3)) (.fork (leaf 0x1aa2644a893) (leaf 0x12be50278))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xc3d802fe)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 0 7 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 5 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2b6c107825a858b18e4161c9e913650b064068ad6857f29bc56f8438857b03d4085815285731d445c98752856f23ec47e8af0856b19ac5bf8668856321bc57042af95aa1c645c98716855b23b45d388ea85572b4440382a684bf097c56d429385262b7212dc25b15b50aa641087f2854f2b444e586450cd50a9617d82f50299020e041861115b909a6180826885471b8c3a842a1878a0f040a8429f8f560a6a14ec8ef174623ca14dc8ff11f2054a14cc66f15a10a5e4ed89e315e10a464bb8290852b2b845528865149e28da149c13512820a464bd8152850319cc568426f84aa2b84222426985fa053211cc6070c1608e456e42558eb62e443aa4131888a2b8421c845515be2a7c126412f825e04c40a8425195b2155404c8228849b21545238a188497246c48e814e848f0dc41b7814c826b2b7449e81351281090e29e87a0847f2b44200823b80fe03fa11ccad10802020c07f423786ca0d8c0a642359efe3e3a0d3c1a71bb508ce0d38dd88463069c6eb422b834e3752113c1a71ba505b60b68cee844b05b4676422382da33aa110c16d19d108160b68ce68307060c67042018306337a0fec18319b907ee0c18cda83f3060c66c41898312330a0fbc189198107d60c48cbe83e7062465e41f1831232ea0f6c00b196507860c68c5a83bf063462c41dd831a315a0edc18d18a907660bc8c38830b061461441d3830a309a0c3c1871835063e0c38c1882e7302c0c7817317f9070e0c78bf883832b3416e417f959a05fa0dfc6e10eb106f635586ad15e106ee56f8853148e286a0dac853148e22220d7c1570c0a248c2fc41ad9bda21bc6f741a79b9e00046e8419f998a1b6c663419780fe01f20cacc311866064e3078ad6813b027456c4189996e056465c418399aa335c0bec6e515b205f4570417b998a2ca4663417799e233cc0b8c1a70e062b520b6cce302ba33920b4cca3194231d45918c76821f322c087400b80163274645816b0016062c0c68c9d02d2312c62d8c6d001606340bc8c9d02d2327c6418c8518ea31dc6348c59032631220b5cc5f164231820b4cc8b18822c54621400b832a05b40c68c5d0316313c0c48c3f030a30bc0c1816b02e205dc0bd816900163e347c58bbe8017002c5e6416982d22f6a0bdc17b17c905de0bb8bf282e305c4601416b82d6304a0c1c183184105b60c6818b02f206140c38c7118e6318462d8c4b189a310c61d8c291836065c0b9816d17f62ff45fb8beb011e2fa20cbcc0b180e1a020cac18d031605e46438c8918ea31dc0c88c6d18b631340c9cc3918622c3c619419198ee31d462f8b1d18c1063e0c78be702aa2fa20c7c16d17d50636628815b18a5062e0bc8189187905e60c5818d02f205cc0b68c0d181e301c5fd8bfd17ee2fac0468be8831b061c60e418b830a30aa0c4c189030e060c60f4189830a30b20c3cc150006305a0c2cc2302ae30920c1c16b02f230420b5c17102d630020b8c17702e22fc20bbc17b02ee2f8a0bdc17b03063e2c7c48bbc8307002c5e5417b82d22f620bcc16b02e62ffa0b5c17102d62fba0b8c17702e22f820bbc17702f23e247c38bba82f3002c5e4417782d22f5a0b9c16b02da2fb20b5c17102d62f7a0b8c17102e63e1c7c28bb882e7002c5e3417182d22f520b6c16b17ba05b40b88f831f022ed20b8c00b178505b60b48bd082d705ac0b68f851f062eda0b6c00b178905ae5e98169959a2f3a005cac9178100260048b690015059e0048b670015058e0048b65001505860048b630015057e0048b5b0015001e0048b41001500160028b01000d05760028aff000d056e0028afd000d000e0028afb000d00060008af9000505660008af70005055e0008af5000505560008af30005054e5678acb15d905465668ac915d5053e5658acf15d105365648acd15cd052e55c800a828f2aac00541439552002a0a0ca8d001504fe4438006827b2214003413b9106001a09cc881000d04d643f8006826721f4003412b90f2001a094c877000d049e4208002824b20ec00141239072000a090c8330015047637c800682271bd4003410d8de6001a085c6f1000d0416377800682071bac00340fd8dd2001a07dc6e7000d03e631a800681ef18cc00340f58c62001a079c62f000d03c6316800681df18ac00340ed8c52001a073c627000d038e312800681bf188c00340dd8bea000a069c5f1000502c62f58002815f17a400140ad8bce001a055c5e5000d02a62f18006814f178400340a58bbe001a051c5dd000d02862eb8006813f1754003408f8b3a000a046c59b0005022e00385990009022600385970009021e0038595000902160038593000901ee0038591000901e6003858f000901de001858d000101d6001858b000101ce0018587000101c60018585000101be0018583000101b62b9800880d7158c004406985da0012033c2eb00090196173800480b70b94002405185420002025c297001101260c58004806f0614002403582b20002019c0af000900c60518004805f01ec000402d80f20002015c077000100a60188000804f00bc000402580560002011c027000100860028023000d007e0028021000d0076002801f000d006e002801d000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x2c4c1da44ab93622e1c4dc44a98f4a2b5a253c7a315ad12963908ad487370e6c56e44a38002210a250ca1915bd127e51b8ae0893b28fc570449b94722b8224cc0051111125e51a8ae0892b28f4570416782ce15c2249c66b15a112463348ad0891f19b4568448d8fea2b6a245c94315b9122649f8adc873b0e7456e439f873e2b721d1c3a315b9121e0ae86fa890b055c03e4107820e2b4207fc0ff15a104060808ad08907055401c42f3800a0bca0e7c1cf15a907260e48ad4838b071456a41cb83962b520e6c1cd15a912062668ae288ff0564362422d845a2b62117c22f15b111f650d8ade88f7287456f44798e3a2b5223bc71715a911d638f8ad488e71c6456a4471943e2b7a237c167157900260048ac288db1fdc56d446b8f422b5a234ca1515bd09861308ada84c7098c56d446782ae17e2232c7f915b5111e3f98ada83eb1fbc56d41dd801215da0c3cadf14de0df41a9404f809e16fc56a40bb83ea02ec6558cad194632840b48187017632ac6508ca30d45061e56881371916324463d818702d7317c32b8c608177111c0ee8c8b02d607746458465088e02ec0c38c7d18c6076c1f0819503a6063c21581c317ea2c1c5fb446583ba322c2238ad118ee31ec05d818682d731d463d816b030d02ee62f80bb18c1118e142826488c32b6c3f88b970fe9071e0e38ad4860b0c14185814c8197033c065814c88bf2b44400860d053111764d78ba91369116e69287651a4d115e004857688ab055444785cf0b5106fe3ae81be889f095407e876102a511364c2898d15e110ae2158c0883bb077464a43f987f23d4a224c3f91ea1111e0ee8c96832b065461a43e187c23112221cad901360a3c114444195ba215c4eb893c869b38fc1a68e40887b3a444be8e928877235c46a8a6f0b7a2b540278ad0886f1dcc1038153086b00140a844319b6a08246d9442f9b0e358c6b5442d9c7e240472043d990421fba1a8c6530fdd0a2654284ff15c1097614d83d902a5085e4bc897515e108264128adb05122b620f6cadb04d60c620eccadb04d609740d5c219042e05320c8cad509b608240e4418d95be10e20c5c1550b51062656b87a9171e1e920c1c6d10f4105ee4918921029d05e61e183bf15dd05b671f83511c81043e4d98baf135d002e0bd842d02da060c0c28cd3031207640d5800b02f2062c0c68cb3194232d462f8191021e318462f8ca3194230c461980d90cbe2b42087cc39189a043c6308ca3188619da087cc5b189231646378c83021e32620d5c1ab18d207b40b48c7e83b307b40b481d91906326c0058cb4885b05dc67e417b9a22343c2168cff02f63402216c185199e080411281f782ee33ea0c2c1f7085a077464d818503b23212216ccb103ba32546458caf19462c9465041dd830a320463f8191030f05cc632418582e606ac635417383ba10b42178185030e10ac0b9442f832a30da216c3e1188d10ae60285d3180d109e6e080071b8510966fd80051bf9107670488991c15103676089f31d85101e2038adf1e4e29c479244079e4a0ca479343f995ca3d3c1c68f4c83c33dbc0b38f7083bf3ddc0048f7883b306ac63781e107c2062c62541ab83be06ac0ca81d883570f84624419598622b5c619819501062b420bbccf1035633c40bb8adb0e1233ca0d5cad519e606ac57141ad9bde06b457082db1bd908a61148ad887c71b643d043e19882027462143df8b5a19aa1eec9cb0b72224446743db8dc21d5a1ecc85111ad0f4e48183ca87a31e9c56b43cf8db21e9a1e5c90702a50f2656f813d026628621d7c17d013a08a2056c75501fa02b40a943ad95be286c5cf8a1c87570e843d682b6875324ec56e43a78f3e2b5a1d2c20915dd03f63a880fd0ea90e863d887b505350e66049815082ff2b641178229006e05fa1c6c53b06fa2b7a1c3c52915c90e16329838390421a32032c3b100ca0eda1bfcad5034a13a40e441718e362b52082c1710e122b6a07dc0fb020a1d4a1becaa115ad0dee348835906ef1a740a9437589b2139457743738ce22b421b7c0bd018205321b4c45308a205321b3c4db09ce2bba1b1c915122e054a1acc69101c61a321aac93d15b90d4e50b8ade86971adc35c8af0868329245228a43148e054c35886b315e10cd67848a4b1e150cce4c5899102a50cbe4db8b8913710cb64c589871322054c3b68af08653138c571431b93ba279c57843138efa1dec57842c19122053a020cf550abe3d5a01fcad10d360c4c338403d9a56350201dc03d15aa00fc01d8ad100822b9415f82c1055e0c6c3698ad6864b2b6c37f87f886372b4456a8ae505820afc18d432395c61112190c94515b90c7e4368a8305590c76571844486372b444e58ad1111a18e4468866d0d360a6a18cc25d15b50c5e5718b5d09990c5606f80ef0d25058679c81611e750c4e06f80ef0d310c4659e825c86072b6c14182c685fb0d841b382fb911a26da17ace91078e3a4a178c15310a22512177c35b0a510afe15f8ae285db398c73c42eb9d9a057c76742e99eb20ba2170c50f05c1058e0b18f6285d3058c7b042e7948a290c57842e5904220a41638ad885bf28ec57042dd8d262dc434a42bb8576216c56f42d78f021b1216acf0909523c2a169c8f516ea23ca167c8cf174e23320b1cf5d02c63d7a166c8a3116223ba15ac2b515a10b2631f866a858f)) (q (ReplayFast.packedGroup 6 0x16a636c8ad48b4f09ac56a8271079e2b5a0a4c605029d05166518ca1028a05240a8410d821a0f422d2ce891d39168e0d8825a8b43018428a459f850a0b1a2cec473014a11d22cdc4ff1dc2165c77785999e023c422cbc50b0466058c21281f705d2077a2cacd571ad5164e4688b9b11a516462e8831e8b1f182c4a340ab95a216d4468857501562ddc1b9458d8c02119a2c5c353021a11c2130cadb04b62ccc13045898b56062a2c3c69716fa1a42178c857014f233c05388d685272b7414982910c160bc22c2c5b50d3a0dca2c1c69b0c361a4a2c0cadd10ae2a7c1aa457f8b7229bc467457d8c3a119a2bdcad113aa16e4568860d101a124a2bccadf10ae1b640c3437d95460df456e453995ba182c29c4577915e22e423845758156029c247457388d603c41e8457195a21a6c30382988adf2b7c291852e88832b7454f84408adb1ffc192456b817e030c0a64569851212021e5c3cb0f661edc2b443cb8f5e1edc3dc87b307962bc22b4c90b02a5159e56f847b0a46028c0548476845b08b4595822e8acb053c2a9818a8ac71ffc37f87fa8ac30a242404559953e2b5a2abc5af0315154e386870b029d06860d0814c8aa3027404d868c8a9b105c05c83ec8a93207441382e68a8f0d6434880ab0a4502b647588ef025202b22a2c7070e0a053a2a1c5b10315150656e8605153e14e229fc65315a2200434d860713960a62265c0cb099514f607380f50d2514ee56f8a9f10ae128229ccadd10ae041a29acad10c121a6c14c453182a60a6c43188f48a5f2b7c238847b10a614b636b8152827311ec09c83528a5726fc4e482e68a5327f44ff814e8a4f213425145258362067456a87ff020a1192000c84b0001145e4fe85168a47291c52481528a3b2134000419383262b4228bc84f0001145602180c30336120a219c43315c9144e10a82130299144640e87fd0919079e0f381eb054107160e28b31038d143e0f381eb02a1143606884cb882e0fb2264c28304d60664132437d86fa14fc56f41b3808a06cc24144c78c96119a202c40513ae2b7225fc30d061e053221bce9d1d3e0bd47428e671ce1041e56e89c306a904065688107161a0402218ce451cb510ae70d8e2e884f386c71a441d884e1072214cd7d1b2510366be8d98880f354c6b343e19aa635b2102c2051a8105de0bb8d1c844f341468e41fb82ee345a0e9cd051a2d06b60d681d303f6089c6f241ad835a38720e9c2e303a6132c6d542e3854a13246ca42a5854a131c6bf42a5854a12fc6b442a5854a10ac6aa42a5840a101c6a1420583f2081469641f982ee07e468c419782ae004c11b819682ef07c40bb8d068073003c006815500be0a9401c407d82ae02f403f820d00f90b5e3b581ff086d092638589ff02b21b8c36882d6846b10a417142018ad609220b9c173040106560b98c91032a0f8465441f182e607c411a8c9287f310341fc416182c210c2285c40d086114267838f168a0f3c1c78a44ff9e0a3c5227ccee31de913ce7718ef289df3ac411844ed9d1e3a8a275ce8d1d4513967478ea089c73a3475044e19cc639ea26ece3b1ca1136671e8e5089af38f472944d58446389a0d3cd9f034d134e6d081a689a335cc6c444cf9aea362a266cd491abd002e0058d38844b002c69b4201992207c20b9c20102e6319a100cc6318f9077e7b281de83ef3d947b540bb817634820e1c0bb1a3d002e05d800b1a4506160e18d08817713340fb8225040202ec0c28cd0899b070c68644498386342a0efcf6903bd058e7ad816287f33d2c1fc44319e920fe2212cf45089105867918160881b3c840b042339e3a08ca118cebf046108ae75e822a85d73aec175840d1d8d0bae1758ed2844737ac11142219bd208820fecde703f910766f181fa835b089c20e84251bc206b46f84425884a37fa20ec41d1c19069e6d881a683e736bc0f941db9b5a076a213cda903a5089e2658227084e369c2188db6884f109c6e244cb9b2213266bd84c79aca12fe6a8842b9a7e101e69482059a2a07e60bb8d0283e3329c0ca417787c205dc10281f9199232940f8417782ee33d21f0cc8f046b318c63c418f97ee063a0f0cbf5031d077e11a81df03c23dd20efc1df1ef908d611a83e103c23dca1f0c1df1ef505860b08f37080e3cb20b0c1611e8108ce1198f35080e3caa119c1611e7d08c6118840d1d9508c61758ed6845708ac2068ec884570bac76a4223844608ac0d68df8845710947034223883a3852110c221044606b46fb4223884a3812110c41d1c2507f60fe8221035a37d2110c4251c0507f620e8e1083f707ec0fe81ad1be507f62128e0083f7107470741a7834e07ec2188dbe83f7109c6e641f3846607cc2188dbc83e7109c6e541db8462076c2188dba83b7109c6e441d38456074c2188db883a7109c6e341c38386088c05d8ccd03f9070e0bb8cf8832b065411081fb03e6332a0cac17719ed063e0ed83e1032a074c0c781c30855112e36e8ad6887f112c570843f14022b7a25dcf2f05123cc2196c98f06590006000889510d2210a25ccadb034a07b21edc75d07b50d4656d882106a112de0ab80b3012a01f225acae508710d2e0ab809900f90d065218a4506960d02259c15700fe0d7403e41b5800a06d2258c44515c912be3b581ff1946328435486a3086e051456841af8cb21e0c0d744ad8776) (q (ReplayFast.packedGroup 6 0x2b5c40a827715a11bde56a881115ad192625f86488dcf01ec37346cd93aa1bda26fc4e909bd07ee56d882103f518ae380862a8cc301ec330460f816a183a1a4c34915c509c613582710b5211ca2b6c56d15b514462888ada8d971e0c30284c680032484000451d93fa14720d9c301036509361268ade832f00340cb462580ba1b2a2bec9290af911562d8845486db0304312420d841a03541b6834a88ff1e04366870508fd1bee3c186170bfa131a28bc9210a2d0e361c68386844f107411346f98192121237bc60d0de51bd62da88d48de7215c54f89468de3111457046499132270c4db40c7936e0cbc12f8649018e2b42377cead04551bb62e887508dcf1b9c56f46eb80c2120a374c0d702991b9e29186d709411b96368847e8dc71d843ab46dd88360fb236dc0c9019a0532224c44909e51b2e05a819b0bfd199e0fc8669007a07bc68942eb8cce3aa4175422d845a2b622f3c7610bcd1b2600f801d028a2b4432846c79c7e2d3c72046c5924a0d6c56e46c386b62b7233dc67b0583224c16046c193d21afe2e888ee8d7b27a4346437d86fa2b5a35dcd6b1b0118c656a85b90c6104de5688c77026d17d62fa8adc8d731b845418753172e1d5a35bc9271252053a022c1b9001a0c0402286b28d5b2b4440686ac8d6705341b784828d63173c38085ad0315115638084548d5b2b444e585b9091d1aae4e389b0840b081456d46a79aee197c6bc416582ca1b6c56a46a5812e1212059c0b3016a0532350c6651ddd1a7e04d83a288df200c535846e8d331a0c291468f8cb619640a74689856212b21d1c3b7168a0ed21cecadd07462c341ce45d990d61762340c68115bd1a1e15882d909372b8424e8b9109351a1604d83b68327200430684928107020c0c9468380060542340c4a1171a11c233fc86b094519f64f0831e8cf719144e589b08897112c2b946799122149a33bc6ff040919ce37f847485572b442dc82aa8ce32b540b281ca88971ffc40281c882cb05942258ade8c9b10b472440a791ae029c09d81528afb19342be421184222b62103c357018a104c30941ff9a4a349c0ff820702a119be210809b07610dde34d83768c7722344e589b28c67174434844df95aa137c56f86d914e611ca2eec8210ac512ce04c84b28b2f2b9421c44ed95a218ec14c44bb8346071a09bc16903e204dc64542d58c9e1c1c2e6854285532b7c4268186840b194c15441e1840a078416a420595be078478185090c66165a0fdc63708c9067e0cf8d1315a2177463b81fb007a18a4102440583c2101425d8e4f1cc2392427644ef83c2165a1fcc1e107f1112620284ee85d71014175441d833e11220d6c5bf0839063e0cf85bf031e06b471a41fd8b7e07f2152c19f031e0a946cc42218b7e088226ac5bf09a9070e0cf81c2830b067c0c24177831e067c0bb40bb833e02ea336c18f033e07ea171c19f031e0b8a335c18f033e0a946c94669833e063c10241f9833e063c0fc41f1833e063c0f84169833e063c0b444cd80161332285c1e10a1505860f081608467078411944f9897613e2279c4bb09e508ae202822a8463101475982308ccf12ec76f466589763b8231ec63d0c82053a15dc85905762b721ecc3d915b506de0db81b90299198e2178d4d1aad198604285c506f5197e3db87b302a5197657081530a46218c16f42db95aa09ac0d281c685630b6c158417195aa12945c681708beb271c2fa46558ba22a0c475408381062b5a328cca30d4632822f0cadd1cd20bd42f0464795b606c431ac28304c518ce7888f13066a3be477e4631901a11ca317c18f033e07e422d803c869313a40d28b6109010d1e1a3834915dd18b64f089ba844b222c447814e8017067c112862f1a26170c316800a8c5f070c00545c383de33fa25dcae3087e3b6a0cfccc50976331466385c3033e2b5a2e1c16515a912ee56f844b198d078625d8ae2831f063c2ee8ad10b7a07822dfc5bf0b862b72202ceb71d6a10144ec8ad08c5b061405d462b8ca2172c2a140ff95a20304135804301fd18a622d8d008c4f09c42d4846a8c4b068c2ff40dd95ba182c4c883a881a70374069868c80af015c01d8482881310241f6462393e627941dd46218ca2172c0c5461f908a185642f84a2826f328c09b8ca08c270fdc1f646118c9a19440a7460f80be17fe0218482811f023c046868c8a5f2b7c0a9852f10a604f446b45fb95a21a742da85850bf32ddc24745f78d3e1a8457845858b0a2b422fac60d06a917ce0a985c706f517c601d805509050ca65388328855f2b5453786d9055d0ca61948ade8bdf16f42dc848303462b52085c46b021612a22f6c0470905040e081875289db397c73b8e8909d917ae14d815310a6235a1a7c34f02a1168e56d82830b4517a607380f50d1d179e3ae81528bcb027411442d59e0614242cb8f111e260b5477b8efc8bc7211c25140df81de037c34745e19ce2177e7428e98832b2b5c2538b8b095105ce14d88f482d305cc0b481948b5309ac2d48ad68bbb0784027818e83df34940f78d268bb734943b98d268bb321bc1dd43339d220ccc74940f3864203cc1aa420b841608340a645d78b8e23ba2eacd250ed6349a2e1cddd0576377a202ceb5080a3ada2dfcddd10b2377a2ddcd770f6635e22cdc6c708fd13b6276843709de3ab4279822b0b3516ae36b8a4908d1) (ReplayFast.packedGroup 6 0xfec06283ec8d97170438e461f8c3a1b2a1ecc82107b22e642234431885610c20a4c84b0cfd04d630f81490269208e572843887c72b5c54f83e2903335dc40c8d788013208c004473d8e7a2b622f1c85f0bc5113e1b583fb0a9906fe0df81530b8a113a439cadb0f4a1e4a438c85707511c0e1b5870281a303442cf486f89622b8241ccd13107121862e2875090bb27a44db40a381460a6242dc60d03072a7c0c14859938e124a41cc66d10b103a6306883881cb03a40724859807a18a40b5484993de00222f9c0850be5039607281c6900b2b7c42a88048ed71dac35c4355909e0d523b9c76b0ee6054a423c3770cc21714422cb7d0d2d20de4f289ba8eab35dc6c041138a461b8416f40a1814202a43aa40fb81f60e9c081c11302050eae1d5815284c7098c56d403b807620da131c26704fe098a2f7c5ef0925190e32185af09251d8e14d8762902b04ac16f466791e22dcc47a462f8b7a19c22fac7730391109642785f485d310941744509938e24641afc63913ca26da020c0410a1105ae40a816b0ccd069e1af8041034d078602081e0880b0d7c0208404833f05ac40a819e8b7f20540b5862e89df0104277443186be10c20c7c81502d616fc0c742a582d6205415244e186be1382176c35f05d905de0b581768cdb05ac33642e382d62054171466b82d62054335466982d6205433441f982d607e20b4c16b02d100f640a803c899b2054266400b902a002c6a48d6082c701040b142e980820ba2421c35f1cbd210640a8d46907f20546a2483d86be398241dc9d50b7a124a41cc9d50b010eae431853116e623c214fc3ab053e0ada41bc053090519d631b83770ce920d609a82bc90672b843708a49092920c6108820f08c120be0238038905b1e942b640ad8ba20d6405645dd8f4a1772206c40d03b520ae4f48610883f27a431941dd883e07720b3c35902cd1b1e3638e2a8083010456c442f9ae210ba414c607104b0af408e481f8aa620843fd411d85322db4140410d823a043240cc24115b10af623582bd0951205669d82111a79198e6b18d6f0cc5204e572836b0aaa1e9a408cadb088e20823d3cae50f4d203e168814c90171a847804809912a225c0a747e995ca10e23c3cad70f0e1fa2402cadf148e11c20d0c1a903410d7621481ac80fb02641ae807c90072b6c14286db04c11fe60a6836f048e0d2a3fbc6431396224c4d946b18c86225c35847f59506218c44b85cf11e11fce56f8a470d010ee643188f0827b0ee458b83ba825304a409e849a8fe335dc11e8d788fdf09043f4cd4d1af2355c35d47d995b60a1406882608fa30a140d2826b016e099209fc12b027e126a3e6c32909011f0e57184388f7f053c35b84a283e305ac645865103f104de0b581f1026d1c5e6ac8d6b0e910846108871715b51ef62e889ed11ed0bbe2aa82ee8957270c0bd84aa8f7727a447b473d81361cf23dac6f71c6d1eb656e89d50c1a0ea23d5cd8f0fce36323d4c09907611e9e5af83868f4b1e043c1814e89132b741d48baf09111e8e3cb8ae283e307c4328479f95c610e23cccadd13860c82315c8930c551db637484130ed91e5e0d2879589d2120224ac2df174a125225dcad5008612ea3c9cadb100211823c4c2b111e11e1604d83b28eff1a9c3bec1db1b02365a1d9c3b116a20eca388c165038d07ce4e3860d128d076e2df81da834f16fc2678d71034e361426a8d9b09ba07cc17686f709c638dc2248e4d09fe398438884ee835b16fc0d6477b8b7e07ca269c5bf09a51de62df81a68eef18e44e589ba8eeb0edc1da89f3056223d2284cef715c2088c78081e10a123bac2778ee7066a3c420b3c9e9015900be29b8166805b00b401782288edb0fcc1ab83ec8ec70a742e485308b2718dc40087fa887b10f473e425d853609742db8592887f10fc571475f8b96155a371c5c90dc51d6e32f8ad68eb31b843b387588b472b6c3238b1b0b451d5e692877f1a4d1d362dd8ad68e97174441080fc8e93360c6a68406893f225c2e788ea892f2b8424b8bb3093d18464e1888d065d0d3e4f2861082db38fc720816d069d1d1e57184448c2318440a78893136d12962528b6f08e905960b28ad68e87270c39d42978ebe1d8c14b403795b20a14117803704511d0630e868c8e7b0a14114473b93c20bea1b1ce3f06c6390239ac09b082e0ec22dfcda504ee368a05dc5bf01761cb468d40bb817634ca396cd251a4e2cec689435f9cae39541af892515b9155e32085568e532b7c36c88570e4311a45d983528d5f02a40a946a98d521abc0a943f187da0ff41f88aee84772b440a6856b04751c7e57284448e3b224c2c4471b8352183a38cc0b3032d128656f84a1173a11ea38bc78515ad192e325864f029d1c5630184668e2706c413247119cea3c447448f011d3a1bbc35047099a02089c56a8d2f1a6207bc68981d286232b6c062826b04bf2b6c188825e8d5705ec355470386b61b143558adc8b3f167c56d4701909605ec251466595aa1d7436a84748047008c0a6454995b60c6458f8262899f133c6b18d6e81df123c077849289f315242a344f395be0b9c5788a95094108c611884f883fb08c427941db83b607f20e1c1c31a6516fe05d8d3489f3199427c42238cca3bc2110c2210b7e088c71446fd8442389237bc2211c4508ae757822a8dd3035437442778dee)))) (q (q (ReplayFast.packedGroup 6 0x53c36582930dc21d4209ac55506d6104c21f845108a610e426284bd0dce15ac1f683fd0ca6208436e8155008617fc09a814f092e174c2ec86a504e60f323a9c88d0fde1d4c3fa88210d8227a42e888ff06b214c44dd81670dae040c3e387df07a11d4e28e82490a8214e42a9814f0d961d4c3a547f586c20fdc2a684c282cf20844f481668fb306bc24b475190421d42188cadb034a0c423d4cae315b204cc4e18ad5111a0b9419789e88ea70a6c3fa81528dbb114c21f855506d2091c04c87a907460ac44288679092e054c2a986ca8d4b071c0e481650ee614ec51487528bdf1bf471b416d82da0d8a2c7cae316c112de10a84b686f7172447842e595b60694135825f0622252a085c60d1002042a13ac275005d08362298369048e1a9209dc97b0b1d04ce4e1885715c60a2456881330c8a0dec56b8a9f01d21b3447e893f08be064c1b080f70b6a2b6442d871f15c2148c09d8ae10d9a244417281af0a5104ee2aa820d025604ec24b81af013a22343ba420d82a61b8410644978a5219e40a7420d95c210fc21c86e704190fae06586dc872707f44894007800e2bc21bdcad11386223442e414993fa0522172cae1052225544ac8496841b20540a941ab85da210448a413395c62b441448ad515b606944a6888d15ae2a7c366860d16c204cc5a6830d061e0fac0d586390632098413b8209105e03dc4af413395c22b4456b80e906c2183447e8a9f15c6223456a8adb034a270c42b828902662b543ec8ad8826718e42fd843f08a2114c21c86e712221ba4172813315b61ba4568860d08260fb41c98ad9027a097c106833704ee17ba099c9e90ba204cc1bd45ef8bde05324afc6c10ba203ec14d46858aaa1a124a5c65712952536568894c92b7053c29486d106a525364e1888d10bb18e442e494b93d226da4a2c9e90539125e3708496909f196c32c868f0a52213c33f4943829e05541b441df81aa035c1b4416382c6077a4a0c5d30bfd244e11589128ed315543d4475595c220cc4f28495010a160c291424184821d52050c0a102a51aa665186a919411d9e3b3876915e124fe56889d50b5e064a42dcad70f02200442d493d826e31dc49dc80103f524e60b481d2926f38dc49ace4d1081025604a84848c6b2b6c0cc863483072b5c3c0818292671bcc498c09d078e0e8a497ce170e911fbe12487ee9257278430847ef8a2e1a3a3ccce8b1d39080e69282031a4d1d26213842d117d122e4e1879916f6122a120cd6315b209043f787489183197c1d3483d9182349238ccd250ee6349a243c6d7090d1c0600980150e31134e44880770e010116008800f0089088626982208ef31de411044d589a613520fbc77909a9058e0b181f689c320f42704929907a39da420c83d1ce9070e0e18840817702ec420477b9b3a1dea41fcd31107d157e2af8ad8904b2094568476d85ee1db23fcc20b0ff11dd61d18774923f0da45724905920a2b6a428c85115b90f661ec8ada8c87190c56847d1841e1f4241dc83b15a1241e21c8ae485df0bbc57247978f2e2b8a3afc70d0ebd1b9e04386e684f309dc13c40e981d22b72417c11d15a1125624a8ae085ab223c16a41a3834620ba0d6c907035911061fb8440923727b42e887bd0e96245e1ac829a9037270c316475990361d622e0c5c50d2116262e0858891d3328c65088e90289211e56889d5032616bc3d2418383062b5a335c66b0359002655380088e2f360420645df9ac61c5a152c2910a46177c0a94085810a211a0edc2a503b5064e0c98ad0908b0ddc422837a922b138c74484491d3a1bbc489cef715c22b7c772833509dd2446419890f85221b32486c03d07c1242e54f81f292132b6c142820f04c1241e6a6866a8ea3172c3a847d995b6083c3ec45df90ca215424c41cd8bbe08aa0e5c1cd1606072a384c709107d210e7258842920b18dc1ec49038a1e19c2480c29b0d8123f60748b570d991fbe01e80050fde07fa46ec03d11ba349a45acca3194222d40a2485190a2262c3cc482f819a20ba476c87905bd1e9e572836b0f4d05b60ae816c91bb340446e8ad491d30014354413390c6199c09d8133128d239e63a8ad11a022b54645865102d51a0e5708a4710c61272296c52d0759124e572820f0f4d08f611e86828853022c04280890cb909066b18d810e92124c35341e9835a10a46bb8d790d4e090411e8434836707a40d9471d88260bdc38e426784ce0992472c20f05dd238e43486548927176c01e40a38146124a1d9c2b1076507b656d836f03d91936326884291c338cc45f48a3882e228a1eace911d260f361e683d515dd1016715842d0809237601e816b095e3492469cd9b0ef52336697883e91830b5c69347a986e21ea245fce49108522d60ae86a89167291452188210ba21a441ac88af837a148a456c1d300790d16018803307450bce1a282f29147025c1d8489f81ee251a44ec0cb0d49222601e8d58910f01941d881c185620702376c8210dd9221601e840691070a841cc48819c4238ca43fce49108639c243ec52305bd056e6928d2703fe056c3b944059c6610121ccc3bb076e0b2c1cc487b9b2e076a2ccc03d1ab235aa01bc09b006d0b8e17181ac89df13fc350859909dd21e615883b090ef16d446848758db211ea0d9c2730391017602e80b503650e862e6818a853f0e8414f471d86d6) (q (ReplayFast.packedGroup 6 0x180441749cd8b1a053a4e2c2b110da04f2109c213042a0c1241cc137107116fe2df816b15a9270604480870d5126f631c89e505b9266614d829c92db053c2e58564922709dc40083188387070c69280bb030a340467f8b391a4d213e3c0884e8a33146c28c42f785ee244a4adc95b15bd076e33481da823b047456846698cd225b24c0c6691301163e4e1858e86f701ec1bd498788722b8a293c9fd0a4d24ee4fe8986925724ac571481b9232206a48ec44515c50c36386830c8f2b24ec56d45ab8f2a2b8a201c4e915c509d62018274826b04d456f45a18b562b7a004ca81001107d60fa8ada86cb0d944cc43098612168238dc30b0e35187e48e861e89a701cc26946df8dbe1c224dccadb041e098a00cc01b003207fa00ec021003a07fa3e5c3590bd21f2c3f184a88c5f000c56f8ad1055614fc4e5880115aa148c15a81eb0c5e128243cc2a10279122e2458adc87d32b8c187830707ca0fa444c8ae5096215541b48ae1013227a4262865f90f2195218dc2b706360a72122c65f048926d674488bf072520d60518834838b071456a43939dca0e4a4d7ca670bed20e641c881691db125447643939cfa10dc2f083928f1b1e3c3c6882e8c9f22dc14d88b101dd0e0e2e5864f070526ae0ce8ad49347194c223c9e9021d07d62238b9903e90a66400848f053216d43038522873f0f141cf451995ae0df428c83a70f6e08ba4cfcae30871266603f84b689272b941b58492932306742404017802e004412385550761263656d86370f252626466845b0e1124060d2870f15b522b64468900902f344c56a8cff08b622b2189cad50b6611e4239881706250d3e039806f00e20d3a4c3c84d0cfd261656889cb0bf5260e158886d076926064b6887a92ff27cc4f083b68c470f04165862292970c144a5497b80d2016c311470185e2054a04bc0970e010d4656d855306a104362b9810d02a519be2aa866e84bb223412e497782fa08a2048c01d0032024415083b692e72b4430689c7053125b609b841d1a3623342ef41b383662b520b0cf1104660582348c5b914de1c8a233c78308cd171e04e809b070911a656f8ad7021a11a21e6c523115e171c3484007930e0f344c78006913f2b8c0ce84f709b7136c24044059c561bf420246f591fe1bd2304cad10c12227c14c49698bbe1dea335cd630cd5072e0e58ad48863385c218416182c20ba40b14967888a2b8a2a0cadd12461502293c8690a4d07fe0ff845b15a9110e56c816f0885132e1ab84ca92cb0a841ce4963876e27cc47541718b6e05c24afcae1127b24f456f449195a227542dc84909037223440d492b836212023bbc2c10eed20de48c88368a9f246449544198832153c22b4959816a120a4aac2ed09c5244e209836b122525360ce850f03c9252e38d814c8e532b942228ae115ae10e456f8a9f0e5111d63ff86d908e924fe48c89e5114524f654f872887c718341f1472995be29bc39441dd8ab6077249bc69106b222ba167c9d50b720b3a48bc9190275244e2b583fb07d924464f2865308b9196e78c82328cb3196c32c849691bb2b7c36a8a4908f915fe160857e915f290c52288ae8f2b06743ca48cf953e256a451c9c3113b0b044db485d9aae1aec43d46df844e116c466459b8dbe166a428c41307d9213e54f86d10c1a20043d048159b021dea3fac6f7126d101671b8e7d080919065688641127d1f4e1be83868ee32b444ea87708f83200463b428985122b8a3d6cbad0f591ea672684e0880b385c2168e1f1c9a138420247898bee0b722eac857119d163e13b826b0b1e190a172c5d50bb60b923b8c64302f510c6715842d08611d4e17f844e824b04940a747358716037210bc2910ee2085a36ec5d10d791b2e64588dc8d4b212c0834613811e2b7c21c4591927a2b6a2c7c60d15a1042e0858ad686f70a6c1bd45579042223432989e90d82174448b44698dae11a2099c36b026513f62d78528898b27b42c8448590da27b432a44419ac6076a1d0c77b04410c862e88358862320040c4430d8b9e155a181c2b110da1cd2172c29b075505ce1588957077504ce20b8684818703cc0538320810b01ec042409f861a227425f408f90ae2b8c1448ad51386030c28284fd15c2223428e8133087e10e456c82e506222b5c54f86e7011e0a2428284c30622215c27e8ae1153e10fc21c86e702e60dac2aa89c30fea026c20b809f10a20eda047c65313d209cc4dd860b06061bcc3d287df0fa603b404783a082e722344e189e110da04ec0b9431193862234172861113d1027e1b5845108a615ac44684170c4a1534227861306d2110429c80970106054c14d848511aa147c04f878911450c0e54f888d138614e430587f50de603dc07680f90ca627a434984a90f8226ea139c29b0a62171c14e422b9d3208aa099cae30186141444684fd15c22b540ce89c310ae0a24568813315ae2a7c3668ad90c7210fc228845308721b9c0a4845f032603dc2da829b0755052656d86e9060504d65328a4308e104ce568888d13862172061c9c315c60a2456a813315b2163c5708ad7153e1ea4188875315c604cc3d48b4d026a0d842098613018602fc1b4413595c62d3428084f515ae163c5708ad502662b643d4831104922a7c4e188570512122c2a08539058204d44e18ae1062209242a082c1153e0a240a4884f0aa6) (ReplayFast.packedGroup 6 0xaec28f8521087e08445718445096a2b8456f81a1069e291c2958a4714922b5c4f98d0117122ad455983111492290c5228ad7049205541858a830ba22acc55a8ad7053a0ab418d829f053621a43fe814f0bfa0622188c33f0166322c41086a90b7e170429e8c77062a0c42295c52b00122b646b1820f1ad6363443d8d811aee206410f8743047914ae56a81a1096a2b7c2228ae1006a05344f98d010ea21f4c1f28653136614ac3fe883115b11f4e56a804312b2047a3a8ca471492322c32986a90b7e2b643e088308e87016c4c84625853e062219fcad50bfe174c4f98d01067e2a0c475886d1166189401d86891a260a840e9801d00790d3e1a78ade8e43085456c47118bbe21ec56c820f1b191b3e4f38ada806f00dc56c467795ca0d841c34635887e111424d46038cee2b6a2f2c3e90a990ace010801b056516ee107863486070dac18143af87760ed44f9855115b1039e07380f505b90eb642c8ad0864b09fc1438aee85e71c8456f425995b6208419240d181a22b6a12bcd6f1b09094e63b8137083a344c68d898915a236042ef85bb0fe223a40cf424f9c5610b447040338cae24643a14031806200cc1db41258bca1a5a063cae315ca114c228836f0ea22b9422984510db60dbc5688657104219844178adf088a2b8421f825904ae093c2918ad90aaa031c1298153024a2b5a129cae5088a2b8443183ae818f2b9456c845308a21b6c1b78ad1088a2b8432b88210cc220bc56f85230dd210fc1d7825904ae094c1278ad115be0aac53782f315ba180c1d686cf018d04965728adf0e221b5c56e84a106b61f4a063c9cb05821d7c09280c6903b2b7c2a0895a881f103c1df813c8fef0d5c43c47a395ba39a417a81aa8be701e42f946939c2e1bdc0d54679903a1a4a1d7c3af15c22b942228ae2875f2b8c1d780c1017a0da457243af8cf22b8c4178adf04ae094c32b83af15a11b963728ae28ea32b4432b869b09be2b5a1d7c8210cc210fc1d7844515c90ebe2e883590a462a0c1d782de8be701ec2f9471195a2271c56f88010a7e18342fd8a9f0a4620ec2508a130e211a363468ae28e9f39a473e8e17085a387c7268e33108226d21c9ce8907251d161bb84de83573b94715842d1c6e13740d546e585f21e8a346c50505f216aa33ccae3019a03241b48ae48abf0be43cb42f395be0bbc56b837d10e90ace15082b305e50ebe56c83590d1a148c1d7855f093518862228ae488bf2b7456b8ad113ba117a2e0c523115e17022d7c09d070507160b281c488d7201c56b87a50db2180423545ad9126188209fc80113961bfc36c85b905561a4407786010bce214c2bf412995c2219409f81290369137e4008630893b1b843a84495829e0b04487448f8e9e1d1424a43cd813a0e12016c02d15ad0d7e4ae849a805b00b4571434f88e22e3c23e402d805a2b943c187810fce195c22984510dd20dbc56889e50109050636c8722810b272c502402d805a2b4406080bd15c60da4572402d8cae200450a840d005a1fac0428927103d02163f58910805b2b8c572845308a21b6c206836f088a28541af843f105e2b7c12c8657010a272c01640858dca12741a789e50fb6160c55a8ab315c2200456f89950d6e26940428ae105120f3424a40858902021419480ab0b5e148c509848f11a2125454a81410bed0d3e5708adf09be272c1a744df829e21ac33c449d95be1b9420689e50eee1fdc35b408595c612043cb84df0b5a2b52016cae3081a1114570802d15c61114570882f04922b7a016cb9115c605f4229845106de200432b86db0ae21114570843f105e2b7c0168ae110d621940a7882110662112016c02d010a148a016c44515c210fc4178adf04a612742af802d06d2055435b8496810b208404248458b96211250bcd4d0881285606b80d515ca0da45714a13865215ba508c61d0b190d7e571835f088a2b921afcae115c620bc5088ae111322b7c4e5835f04921d7c35b4a1191320c1c24241ab9c9a06aa507c7f111d110d63f884350d4d20be571843915c9059e2e881668c63181c417457d95aa151453786d90c611036300857c8587223416141db8b7e353420381370dbe177c56b840d03b62064353800503fd283656a87ff055d02863a580a09417027404d86dd9042194c36e47b7829e0894186439f9a4e34946bb8d7910321edc16b408195ba02041cf4a09973a2342503c6d913b1141e40c823c82c33c04283816088ef2e5423b48f391d605044794a05858226ca501c35b05420ef2500c1a9060217b24fdca8310de2b8a4fcc65313d20d62248cad10af620343068b7f092127de56a85b9055d08f63538ad900061fc40a841a79aae13340d38d771af21a9c11e8ad893eb01bc160854293e317143b0825488330a1c280841893df083c56c40db8ba6017c33e40d981b603641cd49e7841e2b62433c14f10ce1efa4c8c3c107691a0623886810652264456a490f8d6e24ea125c24b121d115e4f38ad88847108c22b48d5973a23524f3c9e7041e2b924f3c657099218e456844f789ee140c57745d791fe175a383c2b10559150e383854281d731dc0758c7493bb216c0bd49db8c8a2ad44f3863a93b32b542a2847293af2b8c222483595c616ac3948ad488bf2b745688645138e2004306883508bd0a8e2e88a830545274e17f85aa93a30a3c03181e4939f))) (q (ReplayFast.packedGroup 6 0xa40668adb016a2b8c21c8adf15a2045408b8657002200d406581550a3e148410889cb15ae09244c680390d1627944cb83b10b1a0c6a01cc0390d6e103444e403980b600a405a8ad1019a2b6c63a81370e121c44571843915be045c08a844500722b5c10888010492272c008851f0a4200d41d883b700ca0ac401f86010a8213b404882a103fe057401e840306ed00fe222805b00220b04029403998ea04dc5688adb0a3e148421f8d010422000c00c803d03a6344c56b853f0f2a148c39f873911d900a6028865300b600a456a843f15c606a4290851f008e17fc56884830b7a2084222843915be00e40368ad10b7a272c54185d113d2223401f80db11fe236c089829a81b7282421d406d95a2272c3298a830ba227a444682ad15ae21a4124880112da180415a40478ba6047c08c89e900be036c1d88a830e0d00e60d48047140200e408f811913d2036c446865e8053016c006803500520c14571402995ae226402d84c515061b044f4865500da2b8c21c8adf066a0c0470b8f19001a00d425f8ea51dca111477b88690a42147c34488f91cfa10b47158029002205547a18d01030a02ec1248d4d029e03946ad85411cd20bd41e083c515b2083c6c681a70e1204dc63b821d18e901b656a890915b101a656c8d63041e35346c6885c80cf090443d40618dea23fc2da8a0880b70cec2288ae2803b223400e405586820a62028c9e715b5007600e844515c5007600e820f15b1007602881eb191605a4384833b0e223404570806d0576147c2908ad515b6363443d801d15c2147c290805500b6019c0348485067e01841a1850515c5015664581690e12239c56c8d4d1aae2b5c56a819b087e34041088d63035635ac6c08d7710321fc411e821b0a1e05140a885bf00aa31dc0f2879505121ce4571843908522b7a00ecd1303a600f43658d251a4e006400e8c7702b618dc410801f00d20b5c4bd858282b7056c0ff808905ca2b6c0aa8ae1087e2b8c21c8adf073208444328ad7049210343df439987322b62172ca8305c90e6628f852111060e6456b8add07ae09240bd890a83d72b8403680510a3e148401a8ad515b2085428981eb15b2083c6c6887b1a9a2b5c02885131ac601b415d851f0a4200d46808ad50422001403483bb0e12355c6b582411b02074c6bb8d791a26116456d80b30cae2b443c98ab515662a0c43683cb0f7911660cd8d6315aa355c6b58d810d4e121419f805f0c1e17b456889cb0de907ae0298709026e0eec63a8ae30136252c1d882b113d21952029cad9041e363443d8adb1a9a2b5c2898d6315c2147c29080351a022b541088d571ad606ac10f82411b0235dc40c87f1043608f40a8805308b2014c6808ad50776074c689819b03d607945718505090911661d882b1080604b40978ad118ea1e5409b870f03a62b8c01d8d1309862532201cae1087e34040598ad118ea2b8c09b843903a62b7c6898795148e1ce439f82de87cf0cfc24243bb826e31d4242871b15c501a602d806907750cfe1858ae28677144c56c431b8562125a036c051063601b409b8c7700a21b3c0b48c8b022e047c63a89f3043a2b8a18dc51315b10c4668d88cc843b2b540aa800d15ae200431b80350422111421c81a112962b8456f85ff097e18ec4ed8ab31396067c19741ab95b2358c10e833a833f2b5c32a8249150621a40a786bf016302c4312406d8e121c44680818501763574367851f0a423d0c01a86630e4202040cf803500a22b5c39086cf00da2b8c222843915c22b7c1248add029a05542a08517029d067e5718051087e111421c8ae115ae2b7c1248f1915c62b4468081850176002c3848d5d099e198c110814d02aa27cc0cf84bf06160c047528645139603944db8add1cd21adc17a833e833f2b8456b8adf04922b5457181a11e323404473811715a2061405d800b0e1235742678663044205340aa89f30576272c0cf81ab15a220040aa86b701b619fc241814f0b7a0c420d5ce7d05ea105c2108ea5065e06ac5718ad509d2280418d8480835705ec0d543cd9916292452385230d5219841e643e58982071a1e6cc770b7d0cfe73e86928623180415341ab9cd21a4a0cfcad115ae2b740bd80e880db0cfc1e6831115aa00d40288ad70e1235346ab8721029a1c44367851f0a36148421f845915c60ca422281a1033e09d4182806c833f2b5402886cf0e121c440cf840304ea2b5c22c80351a9a355c390814d0a3e146c290843f088a0684134806c833f1c2438880510d9e2b5c1248459062234040c280bb001635742678d4d0cc6020411080351aae1c840a6815513e6147c28d85211e8610fc56a8e1715c60ca437b844503423c6413a806d07ca3a9417a80e51cd206ac73e86b710da067c19743cd95be10e4571433f95c21114571419f91620b4a072c17b0c21020646989e71b1901b6571824915aa010c0aa89f31a021204036831b06da17fc4ac8d8d07ce322c43d8ad9043e020414480050e86121441986b70a0a1aa419789cb033d020604081d31a2606cc44f850502f2260c32a408195aa00f4365815b03fe31dc07580e5010205942ac824c843f087c6b1833b9aee1aea18dc28913e6340456a85d30676078c4758d130562218c43681d3007a006400e815b05421d0c25683cc86232b5401a805115ae1c246a68d570e42053438886cf13e6) (q (ReplayFast.packedGroup 6 0x2b5467f818501d62b8c05d8239102e04dc63b89f715be2b9421c423987ca100c4b4822081b72b8c5728439007a021456a87cf0fd61fb45728adf0db229bc18e8473073222a445d823904e22b5456f8a6f15c606c43f387cf0fd60be419187290a0a1bac21f836915c22b74240825306fa2b5c36c859d01b611ea129c40100fe094a138c1d30d81094e193839a847327a417e844e837f04dc63b89cb045d06661ac80a0807b0664135804d010a1f9c3e787eb0fb62b94571803d037e021457181990fd61fb4572889905f2074c0b387d115b106fe1a48797057e2b8421f8439051200e456f893d0db22b7456c820f037e08e412182ee83a72b8c54186f0807b2b8c572803d02d2322c3e88ad8807b34040cc8d1303861c240e983e51aba35346ab86630742177c01e839f1b02358c6b54241881a12520cccae50332083c56c4199833209ac132828315b102161208435010a2b9456c820f04a61322042c08518ee04dc20e80bb19fe1b7c6ae83e515aa1ffc21a824115ca112c3f087e515b2358c33183a10f0e0c7413882c2863b2324463847284e32b8c3c38283042203143e187131a9a2b7c15f831d04e2355c57088c31ad60bcc6c0878b1af1113e18e895f15b9112e56a88210ca6158a21ac08518ee04dc21a87090ffe1bfc10244359b1a021463b8137083a02ec1f28d5d0ef2198c4694241810a31dc09b841d0176344c68d898907ca35741208d8d0ef2198c469425393d2031a120c08518ee04dc20e80bb1a26346c4c48d5d07ca35346ab866307422b642ef881704822b943e88ae28483322c1298d631ad5021604289cb0c8a0b0a0ebc6b7122106ee0bc83a2810b2b9457181bb010a1d4c120408583762b8c0428ad504d601341bf84e905fe075c49542419a02061405d8c8b02d21c246ae83e51a26074c56a8d630cc60e841208d6b1a9a355a1afc6ff0bce05020ddc5b915ca2b8c4e58801087e111421c8ae115be1b6453781bb0dfe05043ae84350bcd048e56f8a6f0db206ec2dc880102460d7c46e843505350d7e448835e886b181c33a43fb9122249c49d4379911a18b2042c64515ca02146c68379017606142258d0086f30f9421a40859002112c384890508c205a4385878319162b8c4f480850eee0fec1bc82ff0a99112e37f890488872b543ff8a0681cf133c07344358ef210d4469411584d6045221dc8d30ef1039e0738778886b3574331442b82d21072201cd5d1ab210ba00cc81900321d5c21a43e7813a1a8c4de43e58016357426742d185a22b521ebc72913550a8e385882105450f3e2528ad4822713a408943cd95061b8a15bc2b715e229e447a428f8b8a09520aec8a1117a0cba097c3f70bc90166010815c80632b6404d828f088600c4097805902a10f2e54f88708787279419743bb9cfa17821cec65304b10e66027804d08e50dce2228ae486bf272c2dc88d8868711b45c4846486831d34507433f95ae19c4225433b8b9620842c340ef95a216e407740c38b16030a18dc6c515c90c56572836b070d004e007801315ca0da217dc8bf10861b1c21542e58e16164a012cad5035200941f242d793aa1bd2168c47708f10aee429849913160f1c56e42ad909a053a11ec29b053a2a0c2e4853083c33b9477581e0845f27a417d421f814e214210ecad10c0e0aaa10dc5f906e5082e108879515ad07ce44c8307090907ae56f86d10a7507964b0835e83570d941b441a795aa01cc0378a6f0b6227620cdcae305fe0d220b5c08b0eb5058656b880d079d0256105809482bb006c1658a0282b71a840b0412d90422ad4553812c828b13d426d412d9502212202cc0590259046656e8612822f224c3af4115834a097a089c1a1090103ae689845b0621039e33188d281c30fa422740db8ae6148a06cc839080d00c656c8093006208ba05ac2f90901029e06389e88123005c289408f90da2a0c24f406d84da13c4017406989ae13643638e3680b71744541870b008e154a028c35b0d8a03a2023c9e910d2202447540178842026c1688016807f04dc0e94035853621dc2f5401d803a2b842228ae280532b740bd80e8803b016c00e851b0a4210fc6808ad5042200a464581690e121c4402888e71042194c0218ad7006a27bc4f28ae3088a10e40d48adf014e00fc64581691a020a2426285051a26074c365803d18ee349c3aa87250f2900fe24083290072131402380b503a6344c37580d9194205ac63b80eb01b500d601a820f15b100d656b8ad500b600a464581690e121c44473804300a2194c68081850176002c6ae84cf02aa003400e851f0a3614847a18035087e08446c68ae310f6111421c81a915be092456c8d4d0cc6355c040821f044201a456f82490ca6239c002806513e600fc0bd80470c26192424040699e32023c03684e9065200e445a816b18ee20044c689cb00d22a7c0bd804710ae18340f985a109522674048406995ba0e741e2823d00d1036e070839a816b1b2c01e8c770b061c62053c89907cd024607c80a680db12046808ad500a62b741ce8275078a0f0c1df81ff007a074c0368d12811f39f40aa800d067e12fc1808ea51c2e27a407286f70f4501b60d984f680a705ec047404795be2a7c4108c8b1a022b541948857069e1b9c1e686a901ce0c540b587c1095100fe010801b12ca2b7201ccadf10a6291c1a7402980b6) (ReplayFast.packedGroup 6 0x10fc01c42eb9e322b8c7a184b50d25089670b892f084e1102111c7c70f8a26ea0f0c9c9044901067a183bb05d6088c0f08040886718642fe846683c310cc0f0408187c6198c040452f86b60a841d144ef8dde3d0c27744a78c0a1e82187c07d008a247a07cc5410a2e215c54f85d306d60c3c2e680130f4a053c22883690ad61b440f5834b0a46020c07c84a685e327cc2ec41418ffe29bc0a040bf860e02fc428413b953e215c2c589c312320bc409d852e821b128409c810c861f0c3c28a42d785ae212c31e45e38f661b4c1d344c382f6130a25fc369097e14520f5cadf13fe07aa2f0c3f70ad60c1c42845df921a0ffa17dc2fb1ce1122668d84888a63200429844df8112137a016c20f005a13222dfcab3156a272c32280548a63151429845bb86ca252a2c9c07b010e15ba278cd6309e10586228845302ae28040a64147952a05842b981470f621a0c0a941ab86b6155425282430b26020c2b4834b04d1017602e81aa8b2715cc509459195aa1ccc339455b9112156a2c3cae5088907a644281e88497216c085824a8327232c0c94583917e11022afcadf10ae233a2adcd631ad6156c20140198efa00641ff44d19c3e1342278c88909e11576444890c85231b9c14844d1883a134223ec529109a11f22adcd4d1109143617f83f30a190de635b83788ab32b8c21c454d863626dc1b58ae48a7b2b940cf83688a631b64348452b9e86198c48388d30d25149e57284448a431b5c25041c59b1e029c6c6419595ae2a7c0c48195038a129a1efc8210c6501c6038807307bd147e22c84ad9a26322c5688c750ca219b4256451b8872111443e8ade89eb1e3c3c8810689e335ac1ff415b9d12139474e84490dde056a0b8cad514de19942f3817102a513b64f984170c21138656d865307b1101e70f840685a32b542f381530b6e0b4226fc74515a100ae56880830056244c15a437993960de226dce21084d13661f984ca88971ca41848ad4872739a473e84270e92112c1c944af87422214364883c8473156c11c4105820a240456a41998ba2066431944ad9112349c6928c8b095e12b226bc7a9099a10d2075c13701d6340216cc2d90aba10843c244599a261162268c935089613363638e3289870b042f1814e863309dc3ff831884b70824410825a876f15541b583b689272b942aa8492895b22243148226831b1b640c64137826e233441f872d007d12a64e0866a87ff35341ff8d631109071613b81c4894b0df41c3449f95be214c3f94499991619443364489919a170c0b4401b8826006c16587f6890b277c4df89ba890722142e183a0842f25e43b3821688872b54537844287bf18f440383de88eb11d456a447787c6198a239cadb0e1a0f62237c80d13ed03e607880f90911110e2d8844288db215c4e188d688d718fc38a4167950621b447b40858ca6059a01ec03d1b1a11ac689800b08da021468081851a3611bc466839f1ac613443bc88d304ae353405d446f807a11ac6898d8d07ca3534073443b849200a2042c46b1a26002c01e8d8d087611ac01e8ad90ffe2b940428ae31a2611b40758459073a322c63b82d50e361e04237811700520d941b4446f95be10e221dc3e5087511b66c68ad519fe116c0c28311089d11ae56c8ae315ca02143468cff08d605a4645805d05f2141441a8add06ca0da20b4c169119a20fc396893888d702143468cff030a00f46c683e31a9a039a05fc0bf06d111662158d1b107e03ac680893888ab2b7442b8a9f0f5a03a2073c4cd01cd113e1f083e30877133c331843a82ef10ac0bb444b9c9e2102220ce4f125110d672784e08847393449440698dfa01a220ec6fd1c71103637b8068880f1bdc71c44039b061dea1ffcd8310f5070e0e18d5a87cb070c6ae400b8386002a05dc0bb1ab50f8e05d8d5c87c302ec00543cb8b7e0f821d0c5bf080d089e2df8d58826f04dc113439d826e10720b4c169044d04fe09f8ad085330a64568439b8cd2285a172c0df0f95044e0898ae2812b1e04172400d801a0252023c077008d0c0e2aa8302873301bc235437b9012219a1a4c82d15b50c9e325896c863b19a4220430d87c62b5a17ec3cb15b90b561ce8ada840f0c1c10342bf860e2b8a0a2c14515c5082e107820a856710e4571428d8abe2b8a138c5bb15b504be1ab812e84a7137c5684239851a108a112ca9b08dd086e4e98ae2842b01c44fa41df80f20dea0dfc1df15c5067e5728555042a0dc41c3411b8412027408d869682d7086c568406d87fe01b2093c2cb0565048e445852681c3223c18640db80f605aa042c03d010a2e2444680db01c22b8422a822481c32b8c572844481b7036c01e8d8d1a02061405d83e51aba1de433188d281b702140708b89156a2acc4468ae3024e02140708ae3171200f45728123010a2b9401e8b8901b6275c570819f15b22b8c02e836506d1067e56e893d130d048e07586ff083a04dc0df859118ee2654091886e824f1c2409b81bf18ee265c08b8801024e2b8c5728444824f2b8447187a5096a067c56f412385aa1e940938439024508964f487ff073a238c3d240db911a322c4f4816901b5038601e808515ca2b6407082390f061e043f182251342036a11cc0e10e121ffc1ce40e195ca05a40708c8a81b71c244108455105a275c4718ae0807b00f44f480c6807b00f404287cf01b6))))) (q (q (q (ReplayFast.packedGroup 6 0xa7447f88f90d4e043c570888d13d20a7447f88f90d4e2b7417a8e7d1cd210b47158d8d1c2e06141f080bb099e07dc26e82ed09c604bc64581690cc6355c46987b51ac635ac3be8f190e9d043e7528d6304ae234c175408d95660782032ce1715c605b45728ad500622b7457082ab0ba20d6c7348d01030a3d0c6c68ad90aaa01946b18d4d191602ec0b480e708ee355c4698d6b081a0bb40468ea5111a3c641dd84d10efa208450589fb01b627e41d1829b07821eec4318506811b2b940b6808d15c502fe273827480cb15541ad869f002e079c032408d86b60c241fb80be80cb14140ce85bb02ea2742018c2ab15c22b8c56a816d006213a403285d1011a2b7c28b89e90ca62b540268a9f10ae270c446861105860a744918ab5156622e447f88bb11f2157c14f85a102a6062c30587df032902361558ad515c605b456f885715c200c417f843f00ca0674274856915ca1d4c2e889e90ca62b7c54f86e7026a2b6444688ef04e615dc47d80f903c213e2032c0310d1a2b52024c43f0dcd00c61558adf10ae2a7c57083351dca3bdc680818515c62b540ce816d13862b6402489e9111a145c018810f009222344f482ab15be2b8428b8ad9066a3b9477b8d01030a0fa4752882b124601942e8829d11fe23e4353808c821f10fc09a86e7039601e404486a701f23a94415892300ca023207cc60b15662ad44e1865310ae2a7c4d480f30de604bc22680f701da19e2046c42d1c56363470b83e107c6133c0fb84dd1e323d0c6b1847711a610146a6885c80cb340409b82490f6e31da018c9c30092223432989e90a9a0aac56f8ae10a2e2b6442b8a9f15c62b540ce8ae502da043c00983e9087e1144373856b039600c414484bd00ca055428a80430f4a075419f406580f22b8c228888d0aaa270c56f8857153e0da42898099096603e406e858a80632b8c228843f15be145c4e189e90ca622344dd8923021e0fa40f0854d0aaa215c54f816d0f9a1a0423685d512b623ec0aa808d06d2144c27c8099082e019401841cb85b20a24139404995ca2b642aa89c305562b7c42b8a9f15c22b8c56a819d0a0a012444c889111261f342af881d0c0a248c0d7835b12650126571850515ca2b644e182ab15be215c54f8ae115aa06740b6830d08a60c5c1558adf10ae2b8454f8ae315b22b942aa843f02da2b544e18453033a0c2c10984c1060a091c29e8099074608b41c5834501ba0124198806480932b7c56a850f0396059402486990a750c5e16c87cd05e61b4418b89c30ca605540bd89e9136d0c5e1238ae50aaa0da429e80990e6a0e8a186c36b08262b8c2828adf10ae2a7c0ce844b060e02fc16c836907ee037404c83b685b32b7c42b8a9f0f9a0c5c2d0870085572b8c5728438842b2b7c54f88050a4614b2020cf190081081642a83a882db05b45708ae515c611120b6cae502da2b4410282d90ba2085415542d99002180a102cae3087105b6568864510020b641c9816d05b22b7c1248ad11b1a0c342e882050c020c8a102cd6318ea340409b8ad91a9a355c6b5839d08ee234c5058555089e2a0c56886450ba23c645598ab515be38ac40089cb085a22342df82a7014613741d988bb11f21dfc102430d82da2b4432288010f261e0c186439395ba271c4b9860d01460a62191c80915061edc434851d132e23aa186c81100b50b665718438842b2b44300860715be19143568a6f042a0b6429480770f021c1401c859b0d5e14c216fc30d00e21e9216ccadf0db22b443228a6f042a16fc23e814e85332b4456e860d13962b7c26682fd01ee148a102c5d11e860d6c17a842d1c562b8c73e8e170f6a1ea42718ad90aaa08143a78444840b2b7c4468ad10c8a2004320860d0a2e07ac1028847029e06240d7829f013a25fc14e420595a22004306885b0ee223f20b6cad115c605b432285b9096a2b7c124813f0d1a28320b6cad11e862b9457185050c8a31d41ce83e11002363456a8d0103de067409b83e3099e081434685d10566385c56f85bf03ee0924266835b15b2358c23b855511a6024c6a6840d1042194408b89850a7e05b414c8ad515a22b9410288010c8a2b8c282819d05662b7c2df853f130a2b642aa84cd06b6108434282d9013619bc0f382b1087e27440be816f05be14bc39f820b03f60e342508a130f1e18ba14ccc8b03e2109c2788e1f083a135c14c8ad10c8a2004306877111fa0e8c1d7809d05621f6214cce69126a0c8c17a8e7d09c63c641c983bb06ba3a943538307062d08165688ae50c8a1e4c56c85550f061e04108880105821c0c1c3837d09be2b44322879304222b8c5728ad90aaa1e043c182c10e060e1c1be89cb15aa0674400843901262b7c14c8205022e261429f85530a52148c42684a114261b9c3c78377054e00142de890285332b7c3c18ad10f1a0a640b584fd0941137e56e860d108e1dc435242ad95a2191415589cb042a1804156857e899b2b7c5688add01d218340f5877089072b4431b808709bd10de73e843708463a22220ce7d09d6138c74482f51cce1342213c1f90905108e21184cd08810b5e4ea82d70145056e03483c505da056a1dcc29b0772054a1e2ce2b0bde109a049c093078a0e8a2c5c98312c50ece14e88f113e60eca233ce211c66193206dcd7901b635da213c42d12690eee7728e7d05ea245218bc7cd062e) (q (ReplayFast.packedGroup 6 0x2ae2da80ab0aea2352113c46f15a908765688601059101de03b89210cf5086e17a8798842f0bd427241d98b4a08ac0ec420193d203920f3c75d0daa1bfc34841e395a219446458c751aae00c428f41e18a12226c15241dd851220ca0ecc1fd02dd075e56d86db0b3d017604e805c83ab02ec0a341d38b12054a0e5c61b05b9070663a849915a105be5708ef702dd06d62338e708367215c53782ce83570d5c28641a7910a18a41d040eb873a03aa0cfc45108a62b6c1b781d883170014571818b15b1015e02b877c832b14dc1c3416982d204da0c5cadb041e168a0b7c80b066a13fc0b7400595ca001456f8ae3087105a62e18310806305a42e1803082ef19141bc417589c6169422484ee82df05047888163046604ea0aece2b085a13720a8ce8909d505367448e9e828f0f84267400b8016133a0a0cf430a1504ee7a182e8824f0b5c56841258746162a07cc43f0a35031e3ff835e812b25d410b406f8a020772010c06f0885006e010801a80eb208404a400d81920032023c075008d01c603a839880c70d0c56d405d924611aa02bc04b079501460828560809704dc1134005800a2b8a018c177119900ae15487a4803f385c02e4005800600ac018843f000a007c42b8a9f060e14141eb87cd06a61b4430f804b0e521a3456a404b858204ea018c43915c9007e572843f088a2b840158a9f000a215c37380030ba227b456c8653026a007c07c881a805b23fc0cf402b95ca1144002845315ba0d842f0802b00061312015cae1088a2b92002cae3000a000c015824907f62b943478ad9005a00c423981d68063000c01583fb04921a3c572808d156a1744159844513ca20840188385126e18741608565087e07941e1803782ba23141a74031800600ac2e8867d15b20fec124868f15ca001438d845108a60da42dd8157127e2b72015cae115ca111200fc9e1111a2662002cad50ffe1b6400180050dfe0f3c398802b15aa1ffc36c81a704920fec3d2801e80572b945718ae10889007e3478562800b2b8c56a87ff0db2069c537800317122b9415786ff0b22013c1e787650e6200ac002824907f6053c3d2834902ae2b64292801f15c6141403189d102ea0c1422886b280572b944f0831f15c2111200fc9e50e8100165728ae315c21112001cae300061114572400380062b8400f803100062b8c572843915be2b6414181b1041e1144229836f04ca16a413b84c90aaa2b8421f835b00fa0bbc252836902aa001200fcadd00622b8c572845108a60dbc56c820f09922b5421c893c800b2b5456f8a6f0552127c2c987a50ae60b42001cae315ca10e456f802b0db22b444008ae100e200c40638ae315ca10e456f802b087e00c457085d115b2083c2aa835b094a05041778ad10c8a1b644008283000627a4028800502ae094404c834b02fa08b4041838908fe178c28c8243074e260c40487e10f5e1ee414e858b11e60f241e98a7f15e2054c5368312800b2b84572802b15b200c41078ae305de2b44322843915be10fc0d885d10aaa0d6c252814100a227a414182650a6e14cc36c880108a60da413485f1000a0d6c56c8555041e06c40c5809b006e08b4150804b0d0a10441ba8056800b00142f987d714de1672002cae115ca2b440158ae315b200c410782ef00060a0c0d882650a6e14cc1ad8555087217442288453087e04941168229009605bc13c82a104fa09ec1da82e10402070400f8005048901c656e8a9f0a2e271c30680710f4a129c427814e818f27a4063412595be083c2aa835b094a1b644008ae1013a154434a87d5104e1a6c0d58567028e29b44d7405789ee1202028cae308722b7c0188ad9041e10fc2e8855506b612940a08ad10c8a06ca001cae308722b7c0188ad9041e15541ad84a50db2200414181b10ba21144229843f05f229bc049813908f629245258377024e000c56c8283006e05bc41081248007054400180570a46053430380990a3100ae5728ad915c200c45718ad508ae2b444008555041e10e456f85d108a610fc4e58051130a14fc25281950a46284c25086d702a600140da8ad515a22b8c01881b10a0a029c04984810a1e0c14338834b0b7a00aa0dac9e9111a067c14e41b395be14fc4c285230ade1a342bb88a71289067e56f85230a420a6a0a0cad10c8a0ab453785b9043a1ab42b78705015205020cec57915b9043e08786c2832b2b7414c897282d717dc0b5418b8a0608e20b6c86311f206d20adce171c5610b43fa403180622b8c5728444821f0dac492882a80cb270c12e403195b2056c0b6810f15c200c45728add06b61554329806482db00c43ff82d482b700c4087893d15c1043e57184b480cb2b7c53786d90ffe08443c08783070e0b041be82f3109a1e942a285430b621ccc391405d9c3e093a018cae515c600c4222403d915622c41a7403195ca2b64680818515c600c40328add02da353405d803d15c20aac56f82f51cd20cd47728ef71e86363473e810f03163a9478c805d191605a43318d5711a6056c0e98d631ad61df406d855680bb2b9402e418b95ca2b645718ad5033a00c403284e915ba0d6c0b6804d0366100405f82ff0026086c228856b081213dc299819f03c612fa087cad50d1a019615585d1006205b40328ad915ba0bd473e8e691b1a385c680818507c2353405d84cf03ee2b847a189e9111a) (ReplayFast.packedGroup 6 0x135c21184e3006a3a1473880531cd103a60748483104217ec1148153173a26b44d481170c2a1e940a784650c02131c10f809d07020eda074cad115be26a4074405580aa2b42066cad100522b7a064c21d05810126571843915ae2b444e5804915aa203456c8ae315be29bc36c86390af61ab40778add06e62b842aa835b087e0e342b3404995c6012456d8ad912120334064836881ab2a543b3404980922b8c21c404995be2b4456b804908aa3b9431c89850ca2322c5718d8f15b6385c63a839d088a0d6c5708ad90466155421f845308a20e340ca8d4d017607540f181f7085e234c20681a71b1e385c63a839d15be2b4456b804908aa2b8c56c8d4d03aa07dc05d81e3085e234c206835b0aaa0e3456d845108a61114570843f13ca3b9431c8985139606940f78647029209dc75285710a4615bc78c84a114de1b5c68081e103e239a42ef82ed09a2085c224816f0dde086c738801f01aa2264247802d02cd069e68984c50382015c70f841d09ae3c640d3835b034a07cc20c86e903b1069e75281df1cd2134410b844902de1bbc10d8e710e92358c0d3835d073e1a9c335849f1a01077e56f891910ae0a4436640499dca2b7c568865119162b8c6c78ad71c2e31d41ce8e7d03be3a9478c844515c23bdc19a804906b60bd456c855505de353405d81d503c607dc21788d3081a07ac6c78e1718ea0e740248ae315b235340ea81f70176078c21788d3081a0d6c2aa838d15a22b5c56f844515c210fc17a83351dee3c640ef8ea51cfa3b9431c8985139607bc32382770ae2148c2b784a114de1b5c680815303e2177c70f841d09ae05d42688e6902da24b411741eb9a26070402b8e1f083a135c0ba8423003e024c70b8c75073a07540fb80bb03c610bc469840d05ea2b7c19a8e7d1dca2b4431c86511916387c20e84d702ea13441128e69127a0e2c68083a30cd6027441e81ff0d36188c16e404995a22b5c571844515c23bdc78c81df1d4a18e44c286511916363c70b8c75073a2b74733893d1a0204dc0f8804b07c610bc0a384d511a61034176804903d6363c0f784f083d7344c4c0839f0efa358c6b5404995be2b7454f88571cce0cd473e8ee51c2e13440ba80490665077e56f8ad715a218e44c289cb15b62b8c0d2802f135226844d6836b01d218845708ad907d208cc2aa8013087e11441c681950dd2098448982870ae2148c2b784a10f9a1b5c144876303b30514122885080ef385c70f8adf15a21944645801f084601dc742803483670d741cf81ac82ef07ac56d40578bbe116c1cf8d0100ad01de63a8ad11ce239cc734843103660d7468083a080c32b4447c829b06ee18c2017cad1005e22344e582c4805f00bc4098ad8805f01840178adf15a22b5c03b80e1049205da093ca8310da077c12480e1047a054c093816d13fa14a44a889490f4a18f42c64127950621b40ef823d0a46054c24d894f02d90186571862115c100d677281d915bd00be017881315b100be4468ad715a201dc0178ae30c42093c0938add005e01dc56b800315be2b4457189cb104217445688ad70c422b84541880100c200d412e86d70e96040c1be87e107a1093e5708a8301c218dc2e8804710e5049e4468077005e2b8c5688ad71002183456f862115c20924093885713aa2a0c127803484bb0bbc56c403595a2200431b84830756193c01a424f95be2a7c373843e80ef2b8c21c8077111a2b444e582c483d71b6c145826080ef2b7c56b8ad1044e2b6c0178ad700ee2b8c0d28ad915ba2b6c1b98ae106c22b442aa8013087e129422886e91226272c31c888d13d215c44fd802d0d7d073673e82f5039901de0178ae315a22b7c56d81a510ae2b5c54f89d50c42004c21f845115c21ba4373891313f618e429a88ac805f00bc56b81eb0c822b44127807704ba2b642aa87a684bb1d1c570802f15be215c56b8a9f049e07ac3208ad11002275430682a70c8a10fc12485b50f261b9c3c1825d15a21904490887284bb1824261815280ef19143c988730f0601da127c79f005e2b5c0f5825d005e2b7c56b81eb0c822b441278ad884bb2b443208ae30c1a2754400864501460a9c56f8857153e188457082490d5605ec21f88a50c1215ba127c55506d60c5457184b1057e2b8410f8391087507ae0178ad703d62b5424841eb805e2b444ea8ad90c722b5c1618ad115b62b8c0d286390f3e2b7c2aa89d507d20c541b58747002611444c28ae10dd2097c48988510b1e14d41c8852303d600a206bcca319421b2435a883c81ab141432387cd04ee15c4114402f95a200bc4e58639058502ae0558ad080eb05141154051860e04cc00b801305de0e04265402f95b22b8c1838add06c22b5c568859715be089c119805115b610640d28263028a00bc1f7840b07da035406b8368805f2bbc1b3802e80a32b74571836115b208cc5688ad70b2e2b7c113830700a210640d280a7028a155410f81950489014656b8ad100ea120c5718add0c8a20042cb8adf15b20d842588ae1060e24144c684730f061e94294884d00a22b7c24a8ae080a3272c2098555045217ec25283290a461b9c250805102a61e3c42f82b501f2229445b873709460aec4cd85c7076d09161f7822a84730fec35b84950f4a2842119c5330a960e1a115c32504ce2bba017c3f504da00ba114cad1139615542fd84a50add))) (q (ReplayFast.packedGroup 6 0x1da07cce2b110203e2095c863138a0f0428341298d36072a040c4db05f501ce039843d0101049e00b8802821738ac0da401d83f20074278839b1b1e000c6894029873a00741f186631ac607e4014855b073e205207cc42d0b0503be17a807281d31bbc11884ff019203a40b1404980922b42074c80b019a04ea070c31d0cd638840c740d7873a05a407540cf88b210ac24440cd9e22196a065ce210839032678c814081573c641fc409f8f520542040c43502a101ee176815080ef1ea42714073886a139202ec889085d015627d81dc80430654572401580e60082006c01500190146073815c80972b7454f835480832b7454f8921084900be6a68c751a0204dc6ab8ad5005e2b5a01acae115ca2b8c222403180022b444ea8192803f349469382030749007601880ea80032b8c00e801f10da2b94000808700f62a0c37080f8803f2b8c5728ae108890006571888d15ae012c00f8ad1006a007400084b515be20041088041024e181c0c480f50c8a094a020cae50889007e5728ae115c6111200ecae5013e00045728035085a385c63a839d15ae012c00180eb07c6051c028866309aa02042068e2b0f6a1ea456888010422079c00e8e1f003e110421b805d15ba39a473881cd04620104568800104222b5c025805100ba2b74572800115b22b4456b80350096000c028820f1c2e38ac2168c75073a03ac06d808107c6051c33184d5081a1ed43d4880103ce007402a8ae3096a1b8454182f5088235346c6808700f639f478c852701f2358c181807680833a94020409f95be2b8c21c405d953e042a02acae115c61112028cae5000201544468ad9041e014202acae515c22b8c222405180962b4431b803515062b4456b804b10020004108848303f6018433383ab10d21a744e785528097000456d8ae5041e2b6201acae5006a2b8c21c403580a200d456b804b0c822b44400860d13aa00041088adf0c8a028c54f824a80a32b94159804b15ae2b4440080010422191457280350c1a2754051864115be2a7c56c8b3f0e8e209422f818315c20d6c0bd86cd078e04ac1d1805d092d012e0008adb15b2083c572403b95a218e42c2403595c600d45728438806b00d404f8adb15be2b4456a85b915ae20044e5804b043a15f201acae50872027c572803515a22b6c3228ad70e8e2b8456f8050806b2b940008907006a084c56c403595ca2b5c04f8adb00062b4440080010c8a1d1c77b8ae115ba0bd473e8e691b1a385c63a839d01d60f8c0a381f706b6198c469840d05da138c0558d131e322b7c77283350492015409f8d01003a00fc70f84d1006a05d47428ea51ce21d2456c8d63167e024400d80931a9a06a4067803b03fe07a2055c00115ca027c1088ad715b6000c56888010c6e096400e8e171cd2363463a839d01d60f8c256842f11a6134456e814703ee103417682170566340417a8f190e8e2b4456b8e1718ea0e7400180eb07c612b421788d309a2387c3288c8b1a2639f401a8e851ce21d246b181b31a9a01ba04fcae50002083c56c40759cfa0bd42d2406f98ea2b4464586510741015e0ed85db0735012e537884d07b900060008ae4809318341d6402f98ea2b4402b80d70bbd00a60258d6a80030004571843880032b5c0008adf0dae0124571844515c229240658029094210fa014c37d05de2b62000c00115c610e2000c00100522b8456f8ad700922b440178b8900a1015656889cb0b6a0324055402995c61112000cadf009200bc0148f1915c62ad45598b8915a2272c7528ad71002385c63a839d1cfa000c22280eb15c20f8c02a814701960d6c33182f509aa01bc44680e1015609741be8ad90aaa282c21f8075013e1eac3d2852b000239a203aca83053608f41dc81530eea237c15d406f9c2e31d41ce8ad70092000c07583e3028e00bc0148adf15a22b8c2228ae101960d6c33184d505ea344c5c48249027e340401f8335044e3bdc73e8ee51e323a9456c855505de08cc04985371a9a114c6ab80cd0cde026c34f82cb07160e241df81ff1cd2156c20682ed02ea13442ef8d8d038a0a140d286f900de0c1403a40cd9c2e31d41ce800301d60f8c0a384d51a2600fc73e8ea515a2322c3288483022e0d8c41e831d0ab6387c206841d09ae05d449a82011cd1032e5688add0c8210ea014c02910262b6204fcad100f2022441440298052027c57184b115c2131204fcadf15ae012456c8ae3005e2b44014845506c212c45708249060e027c20d89cb0c8a114c22883eb01962acc55a89a907f6015421f855505de026c1c0838f077a0834343815512e21e944e640518492014204fc04915a22b5c014802f15c6191456c848315be2b4422a836109622b844e5843f0bf608a40a9814b14ca04a4553897112d62a943c44051822e08e2014cadf15ae01240668ae104922b4402880e106d62b642aa8ae300260e1c22880e9026600a41c08389013e132a014c02915a103a65418556819b12c4571405195be2b5c024802f15c62b641b58ad10e8e2b8412483070c8a104c4e5855510020e1c21f80e915c62b6421f855506d62b7c56b8049000600bc568874715c2092470b8c75073a03ac1f1814708ee135418386451a2639f43f581050dfe1c3478c8d8d1a02234c01f840d019a0bd400d809300a207fc6458d4d09e2194424182290cd6387c3e6892f083a) (q (ReplayFast.packedGroup 6 0x7e5688ad70c72008c1ad801f15be1b6401a8ad90aaa10fc2528a6f027211ec52483770d59008e00f8ad7006a24f456e401f803e155456c401f803e2b8c21c401f802e2b54000868d15c62b5456b801700062b6c2228ef7006a2b7c56c801f041e0bd419a8ee503622b446c78c75073a353405d8d01026e198c46980e71cfa05740118ad7002e000c56a8001006a2b6421f827104ee2b4431c89c70c1a0124051853511960852011ce6912aa114422981770292322c0f88ea5005e0f1403a80e8803f2b7c5718ad7002e000c56d8ad515b209c413b81b105062b4431c820f000213a401a8add138e183454f8049014616f400f83011506188421f891f04a202640be81d1045a10a433888c0803f005c56a8ad900021a3456b80170006363c5688d0118ea2b6c1078ae30362000456a8adf08a2114c0bb81f1191600bc0a48ea5088a3bdc01a8e67066a3b94138826d13720e746a680bb026e198c46980e71cfa05742d5889f078a140c1ea807b00371694074401795c6005c56f8438802f2b4400d8ad9002e2b6c37f820b15a2005c358803500362b8c56b8ad90aaa2b6c00f84b506b6092436c82ef094a10fc03882a9029d007e56b8ad1101a2b7402089c70c1a0b7a00dcae300462b8c56c801b0fd2083c56b855506b6129401a843f002e1b64568801f0c0e00a45688639130900a629184a080472b7c21c401f802e2b4431c8ae315b2006c3f4820f15ae15541ad84a5006a10fc36c880d003e008c29184a080470e9c568863901ea047200fcad10b66050200dcad7002e2b742484017803e2b5400087471dee2b5c56880291002191456c802315ba0d6c2aa809315c60be41a682f51cd2353463a80eb1ac616546898d01007e0e7405d86631cfa00d400b802915b2007c5718ad500021b94280802315ba0be40d2814500da083c053835b11ca14cc1158339081d005e6c680e711a6019c25a806915be3b944aa83350036108400b809b0d3e01641e381ff110a00c4752844909fe03240b1813b019a202c37785a5126a032c1ae89cb0bf605b4353401b9cfa0bd463a80eb073a353405d80e70cc6234c034895515a21944000834d1a022b546898ad7006a322c03781b3019624d403a81fd09fe03240b1813b019a202c37781cd1d4a21fc209801b03fe038454189e90ba2223406d812b00c223da018cae30002004c26c402980022b8c00f834d00462b7417a8e691a9a31d40758d630b2a2b646898d01007e2b541ce80bb0cc62b5c73e803515a22b6c6c784450fd2039c46980671dee2b7c7728069066a25540148adb041e049c2294029991601bc32881b30196114422989350eda01d475280e8803f008c56e82f51cd2353463a80eb1ac616546898d01007e2b541ce80bb0cc62b5c73e8ae3006a0004568801f1b1a234c0338051096a0f144aa8adf1dca01d419a81fd08a2114c2228ef709fe03240b1813b019a202c37781cd1d4a042c17f84d9191601bc32881b2803f2b640188a0b00462b741ad855515aa2b8c107801f08a2114c22280290e7a0a1436d817d02fe060411a8887006a2a0c57180010dda047c0b0805a80532b8c2228ef71d4a00d40118add0fd22b7c19a8ee515ae2b4417a8e691ac6340456a8c75073a353405d80eb0cc6344c0ea8e7d191619440148057044205741e2895500ea03a200fcad9041e2b5c2aa802315ba0d6c57187e915be00d419a8ee500022b540368ad100622a0c7158e691ac6340463a839d1a9a02ec07586631a26075417f819b037e06ac1f98ef70ca20fb42048c8b00ae105401485ef078a08840ae807700ea07f427f8677019214cc0b1801f0276033440581cd02160b8c06d8556806300d40118add05ea39a46a68c7501d6358c2ca8ad91a26340401f8ad5073a02ec3318ad71cfa2b8c5688adb1b1e06943f488d300ce014456f8ee5078a255419a807503fa1144229844503ae3bdc645806f09fe19440d9810b039a202c06680ab0276058a011cae3087210fc0118ad7006a2b444e386450c1a2004051853500620852011c07315aa2b8c0008adb00460d6c49281190dc9008e63a80eb1a26340401f8ad515ae35346b185951b1e019c1ce80bb0cc6234c0738069000201cc5718adb15a22b6431c820f0c1a271c01a843f08a610e40938c8b00de19440d980cb013e2b8c56a8adb00021b9428081a505f205141078ad709d22b44229843908a210fc2228ef713720d342aa8913037e3a941c3803b1cce01b40bc8533072a008a04fc3ad014614d4465821480772b4456b8adf153e00d419a8ee50c1a271c73e8935013e03a401d88570b4a1b9c199402387220d1c1d1832b0132008a039cad700e62b8c21c8adf153e2b444e3864515ae18344008035150620842e8853501f600d454188ac80e72b8c21c8ad10ca22b5456d8ad715be2a7c0398ad115b22b8c0d28639041e00d45418ad70c1a271c0df85d11226096c29a80fb115901ce7528035066a3b9463a839d1a9a02ec07586631b1e234c7158d131a0200fc6b1859500ce17bc0288ad915c6069473e84b108a2114c77b81d7191601bc0d980f9110201cc074814d00ea3a14733810a8017035c005414b8386002a0a3c3e50015035e06b83e4819f033c1f241418d3a0a0209fc55d07fd01de73e82f500ed00264f1800882672b7454f8204811f27840474077885a) (ReplayFast.packedGroup 6 0x2bc3d0401995ca006457184448033006456e893d15c1006e5728ae315be10e200ccae515c610e2006c00d15c5005e1f38108801f086404b400d801a2b540d28ae515b20454060819e801b003456e8ad900161fa456f8ae5041e063403e88e5087e11442298019036e061c1b7831911860aba006cae515b2003c572800d127a2b844b3400f95aa045405e80c106d100365728438801722340058add001a003c4d1400d95ca2b8c0058add001a2b64107800f111a007c25c8ad5127a2b84222400d95c610e2005cae300722b64019803f002e002c0078adf00360fec124868f011a2b5400a86ff0ffe29bc35b87a500c211d4006845d0ac605c414b872b052900fe570803315c5003656a801508ea1ffc3d2872f0ff5002e00587e915c5002e56f8ae3002e2b6400d8adf00aa2b945718ad9066a3b947528ad5127a39a400580bd01820da2005ccff0046344c1138c77007e061456a845b0622363c0058d4d027d002e0118d131c2e33fc56a845b044e31dc6c7800b03ee061418880d7007e0174469840d00663bdc20384d1001a015c57283650b3e06e41b440579916008c1138c7715aa116c67f8d1300923534254405595c200cc57140398fd22b8a00bc01715be1fa45714017802e2b92017ca830aad005e0118d1315b22b8c02a87d11916033c22c87e91dca0d6c01c843f0aaa083c19a807d05ea39f40078e171d4a0dcc48f8019070e198c77b81550ca6358c00b86d90552177200bcd01002e272c161401798ee005c7348391072e03fa00bc4591a9a1654689814709aa00bc20180170e2e0d0402b405586b600e456c8ae3087e083c2aa84a50fd20cd473e8e171d4a008c6898ad519fe089c22d893d0db229bc0c28c77062239a417980d7001600fc426805d09aa29bc36c845b1dca1294571807d05ea385c1b9891f00923bdc0aa80c1037201e42ad8319021a005c3d28d8f09e100e65708ae300672b94222402f9a2624e406c89c1095d006608a80c1123d003e56c801915aa003c0178add15c6153c0198114805f0064017800f15aa2b8c00d8ad8806312540ac824908a207b2014c9e502ae065c2d78494804b187c49f401d8492045c120401b95ca1f444f2837315c2131410781a500fa247c228845302aa0c2c0f6836d0492174c24a861d0709003e00c8ad515b2003c00e808b010e2b8c0d2802315ca083c3e889e91506006c08a825b17121fac05083de803b2b845718620803702f4060891e801f0094017801915aa2b64571800f003a006a012cae115c62b94222401d95ba270c54f85390c16265c4d382fd15ca03b407b87d105b9006e00d8ad515c62b942aa8add10ae270c54f854100460acc00e8ab30fb61fac55a8249004a10fc228845306d204d43fc82470132020c1d1858105fa05ec19685cb04a900961608add13862b540d2826b02aa010c185843f098605ec1b680c302a6174c19485f504dd00765718115017a030448f400f80322b8c56c800f005d00464f48320801f01f456a81a504d6008c572820f0fa2155447287e9017e0d6c310891f094a14cc5708155001e00440608043087e096c0f6801d04ca1f3c5c48ab30fd62ad4143827f004a09245c48853173a21340a7802900f2185c37d85fd132e0af416e4025806215cc0b282db039e0094194836706da11c40af85d305ce1dbc12a403195aa010c0d2826b004600c419484bb039205942508a470a461dcc1474031807200a60a985c504aa0294054819100aa046c0dd401d84221f9c25c401995b200640438ae3005e29bc36c804915ba2a7c42b801d06a610fa00ecae315ca10e200ccad9005e3a94014801915ca2b8c21c40199dca00740208add1cd2006200ecae3005e3a940328e7d1dca022403c86a713822b941078ae30db2008c22d8e171a2623941b9807d05ea10fc228845306fa2b8477b8d4d0af206dc1b783350386052c73483190ae61f9c3d581150b3e07dc6b18cff044e322c12b8c77003a00c2032cadd127a188457040618d6e018200ccae315ca083c1b98ae1066a3bdc04480790d4e270436c8e170046344c472807d08a2114c1be8d4d036e0dbc0e1814b063215cc3f387ab022a167c0fb8d6319fe089c645825718ee015c469806900310186219849480532b64030802e8033116c70b8d1319fe089c014893918ee00640d6840709a20032030cae314de01240328adc80932b941078a6f0db223941b987e9087e1144229837d15c215bc09c836f0b6e1d84063804880b3270c302894680ab223414d823d13262342024ca6f0db212e41578479020a0c62020ca9f1386215c48b403b802a1252018c8d3002f103400b402f95c62b7c3f4402988b2344c56a8cff08b624e42cc402383162b9200fc657088d006e54188ac80032b9457180010fd1005e4aa84d1003500060008ad115ae089c56f400d8102136c014400195b2083c571845308a2008c01a8adf002e2b5c001800115a2069401781d7003e068c1248369046e055c00680831396190c24a402f80460004571828d087e2b7c001805515a218e401a8ad713ca04a40178ad10c72261456b402f8a46054c4328635154e2a944e5803911962994535816a8053086c07780e88047000c01a84c4803f09dc4008548802f2b94571801715be10e200bcad10006115456b400395ca267c56b801f002e000c56d820f15b1)))) (q (q (ReplayFast.packedGroup 6 0x21b4386891a801b10e400489e9111a002c56d8653000a003c3c1844513f62b8402d800c801f2b7c004800b15b600142e886dd13d222343298821087e1114570802f11c62a0c14e85470e96040c2a9803d01a602bc11181888013002c56d8009001e1c3438586ff15aa005410887830fbe1f743d282c10fd22b7c00d871b0046270c0bd8017009626c404180b90419008e0058adb0dfe2b5438d8add06ca0da200dc00b15b6003c00a8783088a2b8402d401585660054004800b15b6003c37f8ad50e361c2c3868adf003605ec00b85410aa61bc4434849680372b74007800b15b61bfc56a80150e360d941b4401781220d6c00b40158ab2002c56d800f0e161c340048adf002a05ec42b8a9f09da006c28b85530a8201641ad83c70d09006e5708444802b002c56d8adf011a2234007800515ba04bc00a8b89156a1f1c00d8a830046016c05886c080472a0c56f808d111a048c2a989e9045e17442eb86c10df626fc16683b9115611a406a86b880372b84222401580162b6c002800915ba003c6a6812f1d4a0d947348ee515be1bfc56a8d8d002a0cd41b98ef708a2114c1b480b30086008c2308652802b2b84222400f8872003c013800b15b6001456f8249002a002400d802d171200aa016c00b0036003c0138adb15be1fbc0fa402b95be15041608a9f10ae270c04d85551506145c0a781550b12173c07e802b0a72037418d812480570ee4291829b02a6108443182bb0d0a0dc41b4402795c2111200ac00f013615540058adb06ca0d6c0978015120e2b7c42b8a9f0492145c1b4815502f603940a7897f078e016200acae10889003e4468add06b6155400d800b001e005401384b5001e2b7c19a800b15b63b9400d80090aaa2b741ad8015025e3a941b28e69000a36340158d4d08a2114c48e836901663bdc0aa80430046018c3d2812310d2265c32a402b80161382013c3650e360da2011cd1303860bd473e8277100231dc08080eb0cc6234c0288955089213fc06481630276033440586ef00ea056c5008110803f2b7c36c856d069208441548386802b2b6c56a87ff00c608443c187e9070e2b7c00a86d90a5200aa007cae1088900260048adf0871002600f800915ba246442b848b12a6255c04d855512fa270c2c080830a82002c56d82490042003c32c82c102aa10842a68013096e203c1de401f95c21112007c08f00410026016800b15b60014011812f06ca007c004871b06d1002612483fb0d1e0234004808f111a278443686b705a60cbc455829f096a003c013402d896a2b7a011cae10889003e33e85c90e4e1cdc43689e1111a1c2c38686b7001e196421980230479009e44689e110da0b4c47d8a83011e002456f824900c21adc11e873b0eb21b5c45888ab056e2a5417940238a46121a010c2490929007e0058adb15aa1bfc00d87ff00c61e0c3c088230e3e2b7c01d8ae08037002c56d882080132ad4004401994160cf419c83b0802f2b9404d855507460e2c1c3400f811e14a41bd400d904202b2005c00b15c603140118ad9001a2b94107800f002e09ac0d2826504fe0a1c00c83070f3e051456f82490036007c56e841306d6155421f854100420fc418a806b027a0e8c158809909a6250a010cadd0c3e2b7c54f824907f6194c48c89c3008200c4160855305b21624144849d0525007e103800a80372b9400c871d001500665728559001e00345718ae515b2005c3e8820f04d6002c06281a504ca08241b58555087e12942e88a830ca627a41ac802d111a1afa00bc00f15c62b5400b8add0fd224f200bc00b15c6081c56a800d001e2b64005801715ba124c49e401795b22b54011800b150604bc37f80850ca6225c44a89ad0bb9003e5728ae315c21112006c00b15c62b9456c800f01a2174406282c70412083c08a8ad5063227a4249836b0aaa2b7c21f8387094a1b6400680490339003e0078add15c62b64005858715c2031408a8ad5092624f2007cae303722b64572807d06d1003606f85e9074d002e571803315ca2b8c00c800d00162b8400780a70072092456c820f002e2b64570800d0046002c00c8ae30072208432986ff13e2007c00d89e50041005e56a806d0fa2069400b88e5061e14cc01f4017814e2b8c200826b009a005c4f28155008a174c0138384802f0da403f8197002e08fa013c61d09290086572830f0ba60e141ac897112de148c31a401b801a2b94005801915c6063456c820f001e00e4053835b00361554472807d087e0c3c010891f0a66009c01f8a0d1186061a01fc35b041e2b8c17c826b0dca05141328337081e0c9200fcae5001600645718ad9001e0d9400f83688073006c56f400f95c22b8c011800d1042194c572800b0ba227a4541801b15be2b6401c8ae115b2008c54185d1008e003415189e915ca208432980190dfe1ffc0c6803f001e2b6201fc0ad0d7a225c40480af11ca1e94121403995aa09ac02687d106fe0d643b588ac803f017c022400f95ca0064007835b00462b8454180b7001a002c10782850fa21554505843f094a0c3c56a8977123e174c37f83cd004e0f6c15c84630cba1f5431380f10b4d006e5728ae3087100665728ae3088a2b845418ae1004600345718ad915ca006456a87d1001613a402681a504d6071c0b28add003604c44108653153e145c20f86dd002202843f087c90aa6) (q (ReplayFast.packedGroup 5 0x208438f8ae1092a170419d85cb04aa048404a86f30f1e14ec21f400f80162b6c002800915ba003c1ad85551dca2b7c6c6800d06e62b8477b843f08a2114c2f08ea500222b6c32988210c56007a007c00913ca002c56d8adf011a001c3c087830582194c1b98ae1025a1254386833b070616b407188af001e002c56d80070f022b7c3c18add04220dcc570849502aa0024228845306d215ac014400f887e079401b89b6800f10e40058adb000a0024006800f002a006400d8555005a002c56d8adf0012003400780190492006c2a082c10aaa2a7c42b808d13862084329856d15aa0c1c209801306d610fc228813505ee15ac42883fd00462ad44d089a90916041c07985c1002e018c387870d0aa6051416c84970a02001a016c43f021e2b7c42b8a9f0dce04d456d8653049215041608027156a02344e18821005a265c490817b0aa616241c185cb00c60274172893704aa0e8c0a98017065a04ca016cadf10ae2a7c373813515b6194c12485410582009c55a808d13862084245810701e6228c4f9802b0e1a16240318523002d00ae261814f092e054c15885d90b8a0ec44c7809d037a1a5a013c4730955001e00385d880472b7c54f8857026a2b6c1248541058202344e18653104211cc288848d06a205ec025848513761e6c4f584f2803700541ad800b15b62b7c004800d001e00641248555153e215c4e188210ca615b456a8445087e114422985e100462ad4012801b004e1ff456f8a9f10ae04d4124808d1386194c00d88a313e6277c1738af1002e251c1e381730286126a013c8a30582018c4f9870f0e1a154c24b82b10bb21da41e383050de6014c305811305b100961ad8555132e05ec0aa83830a260274177838b0745008e56d865308e612ac0bd82c1003706bc498805880332b842224015801e2b7c42b800b15b6023400280091042194c006861f12321d1c570812d003a09241fd8021004a0d442a985cb00c609543fe809509160052007c43900162b6c00280091042194c2b68add001a363456f8ee50aaa0d6c007801b088a3bdc22884530bc23a94008cd131916033c22c8add1a9a198c46980e7066a024c73e82f51cd2340449c8ad50ca6208444689e90ba2004450580191506049441e83c7027e05b4034819912aa1c3c22484ff0192058c09d80cd10161bbc03a84d11c2e13a405a401b888a2b82007c00b15b60014004800f15bd005e3ce879b09410056229845113ca002c56d88210ca615b456a89ad060e15ac00a81570c3a0da40d08941070900561fb800b15b620842a9814f064e018c0aa804f04ee08ea007cadb1042194c44686dd0c3a11145708a830042) (ReplayFast.packedGroup 3 0xda40128155136e1e9417884968027004c00a855515be2a7c42b8adb011a1e0c3c0865310420dac209843f026a1b9c00b8ab5134226a429c84f50b8214ea00bca9f10ae270c56d808d0582194c410847302f626ec29c848b13d600aa00ac0270fbe10fc22986e7002a0c6c123853909ea0554126853b092e054c5118a2910c1005656f8857153e1b9c09a87df156a270c04687830f02194c4108015132e05ec1c185cb013a24dc12a83a30a760cb43c782fc802b2b7c42b8a9f0dce04d44e182c1136e14e424584f513e600ac12681d280272b8431040118f021e0c1608653138620dc3ef8ab513ca2b7c0208919011a))) (q (ReplayFast.packedGroup 2 0x1f7c00e400995a21e543c18003006a2b4408b8020800f2b8c56f8438800b2b6457187e900162b6c0028009001a001c00780110aaa2b7c54f88570f021e0c16086531042004c0058adb000a00240068007001e00442aa89c315be1e043c182c10422194c1b9835b05de2b841c5845108a60e8c2f08099004e) (q (ReplayFast.packedGroup 1 0x2b942ac8adf006a1c345688645000e0fec43940098002001c568864507b1001e00580070011002e0008ada800f2b940034009800200d40018ad10012) (ReplayFast.packedGroup 0 0xae515ae0014001800115b5000e00480010006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x404000800a000004080008000000004000008008000000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x404000800a000004080008000000004000008008000000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x404000800a000004080008000000004000008008000000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 87, 99, 122, 159, 175, 182, 205, 207, 219, 234, 242] 0x404000800a000004080008000000004000008008000000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 49 ≠ false
    have hv : Q7.OrbitH7.ext p d 49 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 121 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
