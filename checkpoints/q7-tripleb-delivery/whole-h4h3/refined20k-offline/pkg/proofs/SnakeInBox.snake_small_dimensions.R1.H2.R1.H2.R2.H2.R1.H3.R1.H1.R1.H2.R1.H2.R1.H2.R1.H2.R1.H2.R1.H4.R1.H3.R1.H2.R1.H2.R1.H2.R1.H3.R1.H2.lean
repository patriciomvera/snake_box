import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1c23746689d)) (.fork (leaf 0xfa1d439865) (leaf 0x10de14266))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1be33c4f88f)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1b62744d88b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xdcdb2362)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1d239c728c9)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xae15429813) (leaf 0xc05792f0)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x5a034)) (.fork (leaf 0x15629451883) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x12d82a)) (leaf 0x1a233c66891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1d639c718a3)) (.fork (leaf 0x1021f43d83d) (leaf 0x11862926c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1da3ac728e3)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1ee39c5b877)) (.fork (leaf 0x13e26c4b88f) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xe75c738c)) (leaf 0x1ba3344684d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1aa2744c895) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xcf597242)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1d62b4558a3) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x102dfe260)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(prev h 12 6 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 4 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 15 6 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 8 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 23 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x116a2b)) (.fork (leaf 0x106a0b) (leaf 0x1358ba))) (.fork (.fork (leaf 0x109147) (leaf 0x17e2ec5b8b3)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ba2844e81d) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xe2dbe24e)) (leaf 0x1ba3346584d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1a224447889) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xc758730c)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x12222408809)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0xfcdf23e2)) (leaf 0x1b635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x18624c41803) (leaf 0x139842))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x11b806)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1822844f89d) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xee5d53a8)) (leaf 0x1be33c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1de39c6786f)) (.fork (leaf 0x13225c4a889) (leaf 0x13be70280))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xd65a5348)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1a233c2884f)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x2b5))) (.fork (.fork (leaf 0xf61d439833) (leaf 0x1328b4)) (leaf 0x3e86f0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(conC h 10 (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 14 4 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(prev h 6 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(prev h 21 7 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(prev h 17 6 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 10 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 25] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x2e83d03e0780ea1c832034) (leaf 0x110619430))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x17e2ec4f89b)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x146685508))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xdfdb836e)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1f23a473869)) (.fork (leaf 0x10d18f) (leaf 0x12be50278))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xc3d802fe)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x2402803004003004)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x12e8ac)) (leaf 0x1b635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ea39471865)) (.fork (leaf 0x1021fc3785f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0xb355f2bc)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x149862))) (.fork (.fork (leaf 0xea19431825) (leaf 0xeadce252)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x140850))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xd2d9e33a)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xde1ac1782b)) (.fork (leaf 0x1622b4558a5) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1021c437869) (leaf 0x105603262)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 26, 122] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 13 5 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 5 5 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(prev h 0 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(inc h 16 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 9 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(inc h 24 3 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ce394718a3)) (.fork (leaf 0xfe1ec3986b) (leaf 0x11562326a))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1ba36c668cb)) (leaf 0x1ee2e45b837))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1f23dc738b7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14d693524))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x128820)) (leaf 0x1da3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xcb58f240)) (leaf 0x2023045f8b1))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0xde13c1780f)) (.fork (leaf 0x1622a452889) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0xffdf825e)) (leaf 0x3a43c86b0d41a630849052))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x13623445883) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xbc5712e0)) (leaf 0x17e2ec598ab))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x2023c470881)) (.fork (leaf 0x1822844e891) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xf25dd256)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1b22e44c889) (leaf 0x142854))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x12581a)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xf61cc35863)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10ae0e41a)) (leaf 0x1c23746d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 7 6 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 22 6 (by decide))⟩,(low h 105 [106, 107, 97, 121, 73, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 3 4 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 18 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 25 7 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1ea1d439855) (leaf 0x134838))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x17e2dc4f897)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x17627c4d893) (leaf 0x145683504))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xdedb624c)) (leaf 0x1d636c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1e23a4738a9)) (.fork (leaf 0x19e27c4888f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xb615429813) (leaf 0x11e88c)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x72064)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xde1b43584b) (leaf 0xf85e925a)) (leaf 0x1e234467851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ce38c51863)) (.fork (leaf 0x1021f42e83d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xb155b2b4)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x112a23)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1488e0))) (.fork (.fork (leaf 0xe619431823) (leaf 0x1298a2)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1e23b4668ad)) (.fork (leaf 0x16e2644b893) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xd159b244)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xda19416825)) (.fork (leaf 0x1d62b45588b) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x10616f) (leaf 0x103e00260)) (leaf 0x1ee35c69857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 13 3 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(inc h 20 5 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 0 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(conC h 8 (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 9 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(bitC h 54 0 2 (by decide)),(inc h 23 7 (by decide))⟩,(up h 107 [105, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1021e434859) (leaf 0x11462126a))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ea3946a8c5)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14c691520))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xe3dc024e)) (leaf 0x1a23346288d)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1a228448889) (leaf 0x13e84c))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x120890)) (leaf 0x1141bf))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x7a0b40e80d)) (.fork (leaf 0x15229c52889) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xfedf625e)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x15226444809) (leaf 0x12263d272))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xb956b236)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x2023fc7e881)) (.fork (leaf 0x1c22844f891) (leaf 0x14b866))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xf05d9256)) (leaf 0x1be33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x2023c4768d1)) (.fork (leaf 0x1422644a889) (leaf 0x13de74282))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xd85a9248)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xf61cc2d853)) (.fork (leaf 0x1e22c456891) (leaf 0x2bd))) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0x109e0c264)) (leaf 0x3786e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 14 6 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(pinD h 7 1 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 22 4 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 18 3 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 11 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(inc h 25 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xfe1dc39857) (leaf 0x11161b434))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1ee39c5b8a7)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1f23d4728b5)) (.fork (leaf 0x13a26c4681d) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xe0dba372)) (leaf 0x1d633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1de3b47586b)) (.fork (leaf 0x11518f) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x11f88e)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x11620c05803)) (.fork (leaf 0x10e1a5) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0xfbdf025c)) (leaf 0x1b635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1da3a4728c5)) (.fork (leaf 0x12622c41803) (leaf 0x11e635270))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xb5563234)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x10ea1b)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xea1b432845) (leaf 0xecdd2254)) (leaf 0x1be3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x10d197) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xd4da2246)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x20230440841)) (.fork (leaf 0x1da2b45288d) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xf61dc3a873) (leaf 0x106e06262)) (leaf 0x1ba36c6985b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 13 7 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 21 5 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 1 4 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(inc h 17 3 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 10 4 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 61] (by decide)),(inc h 24 6 (by decide))⟩,(up h 109 [110, 105, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1e6394718c3)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ba36c6a8d3)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1be2844f897) (leaf 0x15069928c))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xe65c5388)) (leaf 0x1ba3346284d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x16a2744a893) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xcd593242)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xbe15c0f817)) (.fork (leaf 0x1d22c454889) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x1308b0)) (leaf 0x3d06e0d81aa3104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x15a2744688b) (leaf 0x125e44274))) (.fork (.fork (leaf 0x109151) (leaf 0x11d80a)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x87)) (.fork (leaf 0x1c22844e821) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xf21a432829) (leaf 0xf45e1258)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1b627c4e89b) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xdbdb035e)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0xa612c21803) (leaf 0x2023fc4087f)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10ce12266)) (leaf 0x1fa3746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(prev h 15 4 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 8 3 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(pinD h 4 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 19 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(prev h 12 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 26 4 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1fa3746a89d)) (.fork (leaf 0xea1cc32855) (leaf 0x10e615266))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ba3544e895)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1762744d81b) (leaf 0x144e82286))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0xdd5b3364)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1d239c72869)) (.fork (leaf 0x19a2744680d) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xb615429843) (leaf 0xc157b2f4)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x5d03a)) (.fork (leaf 0x16a2a4528a3) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xde1b435863) (leaf 0xf75e725a)) (leaf 0x1a233c64851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1e639c718c3)) (.fork (leaf 0x1021f43a83d) (leaf 0x13783e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ee3cc738e3)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x10d1f7)) (.fork (leaf 0x1be2fc4f897) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xd619431823) (leaf 0xe7dc838e)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13766727e))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x122894)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1422741081d)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1558fa))) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x1035ff260)) (leaf 0x3d06e0d81aa34862094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(prev h 12 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 4 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(inc h 20 3 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(bitC h 58 1 0 (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 15 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 23 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x2023846f8a1)) (.fork (leaf 0x1021e43a869) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ba354668c5)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ea3945a875)) (.fork (leaf 0x13a2544681d) (leaf 0x14585a))) (.fork (.fork (leaf 0x2b83703e0600ba1682601c) (leaf 0xe35bf24e)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1d638c5586b)) (.fork (leaf 0x1a224446889) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xb215422815) (leaf 0xc8589310)) (leaf 0x37c3f8600bf16c2b84f03e))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x15222414809)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1d61ec3584b) (leaf 0x12f8ae)) (leaf 0x1b635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x15224444809) (leaf 0x12163b272))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xb8569236)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x14227c4e821) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12b826)) (leaf 0x1de37c6788f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x2023c4778b1)) (.fork (leaf 0x1722644b889) (leaf 0x141852))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x124898)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xea1cc2a853)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x2b9))) (.fork (.fork (leaf 0x1e61d439863) (leaf 0x10960b264)) (leaf 0x3e86f0dc1b63284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 38, 62, 14, 110] (by decide)),(inc h 14 5 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 6 7 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(inc h 25 4 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xf21dc39857) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xae12423843) (leaf 0x17a2d4568a5)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1448d8))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xe05b9370)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1d239c54869)) (.fork (leaf 0x11218f) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xc4d82302)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ca2d452825) (leaf 0x14f86e))) (.fork (.fork (leaf 0xf61bc3584b) (leaf 0xfb5ef25c)) (leaf 0x1b6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1ca38c52865)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1388c0))) (.fork (.fork (leaf 0xda13425845) (leaf 0xb4561234)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x2023e4748b9)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x12a824)) (leaf 0x1be344678c7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1e23bc758cf)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x123896)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xee1cc1b833)) (.fork (leaf 0x15a2ac4682d) (leaf 0x15787e))) (.fork (.fork (leaf 0x1021c434851) (leaf 0x105e04406)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 13 6 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 5 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 37] (by decide)),(inc h 21 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(inc h 1 2 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 56 [52, 64, 40] (by decide)),(prev h 24 4 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1d6394718c3)) (.fork (leaf 0xfe1ec3585b) (leaf 0x13683c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1be36c678cb)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x14227c4d897) (leaf 0x1468dc))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xe5dc4250)) (leaf 0x1a23344684d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e23b4758e5)) (.fork (leaf 0x16a2644a893) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x121812)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x13a2540e815)) (.fork (leaf 0x1d22a452889) (leaf 0x1538f6))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x1005f93f0)) (leaf 0x1ea354698c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x15623c45883) (leaf 0x125643274))) (.fork (.fork (leaf 0x2a0340380600a213826048) (leaf 0xbd5732e4)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x85)) (.fork (leaf 0x14227448821) (leaf 0x14c868))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x12c8a8)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ea3cc71873)) (.fork (leaf 0x13e2744d88b) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xdb5af24a)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x9611421803) (leaf 0x2023e440879)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1338b6)) (leaf 0x1fa3746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 15 3 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 22 7 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 48, 56, 104] (by decide)),(prev h 3 6 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 12 3 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1c237c6d89f)) (.fork (leaf 0xfa1d432855) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xca15424845) (leaf 0x17a2ec4e89b)) (leaf 0x17a2d4598a5))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x17627c4d88b) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xdf5b736c)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1f23a4738c9)) (.fork (leaf 0x19e27c4780f) (leaf 0x13c848))) (.fork (.fork (leaf 0xe615429813) (leaf 0xc357f23c)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x2102202402803004)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14e86c))) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0xf95eb25a)) (leaf 0x1a233464851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1021fc3d86f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xb255d2b8)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xe9dcc252)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x16e27c4b893) (leaf 0x13866927e))) (.fork (.fork (leaf 0xee15c23817) (leaf 0xd1d9c336)) (leaf 0x1ca31461845))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x7e0dc17827)) (.fork (leaf 0x1d62ec5588b) (leaf 0x15687c))) (.fork (.fork (leaf 0x10c16f) (leaf 0x131832)) (leaf 0x1ae31c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 13 4 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 5 4 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 20 7 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 0 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 16 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(prev h 9 5 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(bitC h 54 0 5 (by decide)),(pinD h 24 0 (by decide))⟩,(up h 107 [99, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1e639c728e3)) (.fork (leaf 0xfa1ec3986b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ee39c6b8c7)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x10f1f5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xe45c124e)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1a625c49883) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xca58d240)) (leaf 0x2023045f8bd))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xda1341680d)) (.fork (leaf 0x1722a453889) (leaf 0x1528f4))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0xff5f725e)) (leaf 0x1e636c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1922a444809) (leaf 0x12363f272))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xba56d236)) (leaf 0x10e1b9))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x2023fc70881)) (.fork (leaf 0x1c22844e899) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xf15db256)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x2023c4748b1)) (.fork (leaf 0x1722844c889) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xd95ab248)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x1021041e839) (leaf 0x20238440861)) (.fork (leaf 0x10e1b1) (leaf 0x63e))) (.fork (.fork (leaf 0xe618c29833) (leaf 0x10a60d264)) (leaf 0x3e86f0dc1b63486509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(bitC h 57 1 1 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 14 7 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 7 4 (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 22 5 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 2 7 (by decide))⟩,(bitC h 27 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 18 5 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 11 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(finish h)⟩⟩,⟨⟨(up h 57 [49, 41, 25] (by decide)),(inc h 25 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1fe37c6789f)) (.fork (leaf 0xfe1dc2b837) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x105147) (leaf 0x1722dc5a8b3)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1422744a88d) (leaf 0x14968b288))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x12789e)) (leaf 0x1d636c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1da3ac7186b)) (.fork (leaf 0x14224447889) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xc6d8623e)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x14620c11803)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x150870))) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0xfc5f13e0)) (leaf 0x1e6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ea3a472865)) (.fork (leaf 0x18622c41803) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xb6565234)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x14227c4e899) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0xeddd4254)) (leaf 0x19e32c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1de3ac7386f)) (.fork (leaf 0x114197) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xd5da4246)) (leaf 0x10f1c5))) (.fork (.fork (.fork (leaf 0x10b13d) (leaf 0xea1942a845)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xee1d439833) (leaf 0x10760740c)) (leaf 0x1be36c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 6 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(prev h 21 6 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 1 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(inc h 17 5 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 10 6 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 5 (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 25] (by decide)),(prev h 24 7 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1e63ac738e3)) (.fork (leaf 0x10817b) (leaf 0x11762744c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1be36c6b8d3)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1be2fc5089f) (leaf 0x14785e))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xe6dc638a)) (leaf 0x19a3144684d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13f84e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xce595242)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xee15c1b817)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1548f8))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x1025fd260)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1e23a4738e5)) (.fork (leaf 0x19a2b44688b) (leaf 0x126e46274))) (.fork (.fork (leaf 0xae15429843) (leaf 0xbf57723a)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x5602c)) (.fork (leaf 0x10e1a1) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xf55e3258)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1e634c59873)) (.fork (leaf 0x1b62744d893) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xdc5b1360)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ba3344e88d)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x10d613266)) (leaf 0x1ba36c6685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(prev h 15 5 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 8 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 23 4 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 4 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(filled h 21 (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 19 6 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(prev h 12 5 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 26 5 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ba3546689d)) (.fork (leaf 0xfa1d439855) (leaf 0x10de14426))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x17a2d44e895)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xdd5b324a)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1d239c728a9)) (.fork (leaf 0x15a2744680d) (leaf 0x128649276))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xc0d7a2f2)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x5b036)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14d86a))) (.fork (.fork (leaf 0x107169) (leaf 0x12d8aa)) (leaf 0x1a233c66851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1d639c71863)) (.fork (leaf 0x1021f43a85d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1de3ac738e3)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x3ec3f87c0f71e43585b076)) (.fork (leaf 0x17e27c4b88f) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xd619431843) (leaf 0xe7dc8250)) (leaf 0x1da3344684d)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1aa2d44c895) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x122814)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1762b45588b) (leaf 0x15587a))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x102dfe3fa)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 12 7 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 4 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(bitC h 51 0 3 (by decide)),(pinD h 20 1 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(low h 123 [124, 121, 127, 107, 91, 59] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 15 7 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(prev h 23 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x2023846f8d1)) (.fork (leaf 0x1021e43b869) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x10c147) (leaf 0x1ee3cc5b8b3)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ba2744a88d) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xe2dbe37a)) (leaf 0x19a32c4684d)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1d638c658ab)) (.fork (leaf 0x14224446889) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xc7d8830e)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1322240c809)) (.fork (leaf 0x1ce2dc53827) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x12f82e)) (leaf 0x1e636c6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x18628c41803) (leaf 0x1398c2))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xb7d68236)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1c22844f89d) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xeedd63aa)) (leaf 0x1be33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x114a27)) (.fork (leaf 0x1422644b889) (leaf 0x13be704de))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x124818)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xb215c2a853)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x2b7))) (.fork (.fork (leaf 0xea1cc31833) (leaf 0x108e0a264)) (leaf 0x3e86e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 14 4 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 6 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 2 2 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(prev h 17 7 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 25] (by decide)),(inc h 25 3 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1be36c6b89f)) (.fork (leaf 0x10c175) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1be36c4f89b)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x144858))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xe05b924c)) (leaf 0x1d636c678cb)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1d239c64869)) (.fork (leaf 0x11018f) (leaf 0x12c651278))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xc4581300)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x640a813024043084)) (.fork (leaf 0x16a2b452825) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0xfadee25c)) (leaf 0x1ae354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1021fc3783f) (leaf 0x138840))) (.fork (.fork (leaf 0x10614b) (leaf 0x11a804)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x2023e47a8b9)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1498e2))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xeb5cf252)) (leaf 0x1a233c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1e23bc758e7)) (.fork (leaf 0x16e27c4b817) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x123816)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1622b41882d)) (.fork (leaf 0x15a2ac5282d) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1021c437851) (leaf 0x105e04262)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 13 6 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 5 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 21 3 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(bitC h 36 0 2 (by decide)),(pinD h 1 0 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 16 7 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(inc h 24 4 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e63ac728e3)) (.fork (leaf 0xfe1ec3985b) (leaf 0x115623444))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1da3ac668cb)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14685c))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x1288a0)) (leaf 0x1da3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x13a2644a893) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xcbd9031e)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0xba1540e815)) (.fork (leaf 0x1722a452889) (leaf 0x153876))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xffdf83ee)) (leaf 0x1111d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x15623445883) (leaf 0x124e42274))) (.fork (.fork (leaf 0xe214426811) (leaf 0xbcd722e2)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x5)) (.fork (leaf 0x1c22844e891) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xe21a432829) (leaf 0x12c828)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ee3d479873)) (.fork (leaf 0x13e2744d893) (leaf 0x1428d4))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0x12589a)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0x2023c440871)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x133836)) (leaf 0x1ba36c6a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 7 7 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 22 6 (by decide))⟩,(bitC h 40 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 3 5 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xf21d432855) (leaf 0x1348b8))) (.fork (.fork (leaf 0xca13424845) (leaf 0x14227c4e89b)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1b627c4d893) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xdf5b724c)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1e23a473869)) (.fork (leaf 0x19e27c4788b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xe615429843) (leaf 0xc2d7e23c)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x79072)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0xf8dea25a)) (leaf 0x1a233c48851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1e63ac718c3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xb1d5c2b6)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x2023e47b8f5)) (.fork (leaf 0x17e27c4781f) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xe95cb252)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x16e27c4c897) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xd1d9c244)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x15a29416825)) (.fork (leaf 0x1d62ec558a3) (leaf 0x185703604))) (.fork (.fork (leaf 0x108a0f) (leaf 0x103e003fe)) (leaf 0x1ee35c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 13 4 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 5 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 20 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 0 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 16 3 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(inc h 9 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(prev h 23 7 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1d639c728e3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x114621440))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1de39c678c7)) (leaf 0x17e2e45b837))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x10e1f5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xe3dc037e)) (leaf 0x1a23346284d)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x340580a012223846010) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xc9d8c240)) (leaf 0x1161bf))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x13a2340e80d)) (.fork (leaf 0x1622a453889) (leaf 0x152874))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xfedf63ea)) (leaf 0x1e636c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x19226444809) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xb9d6c236)) (leaf 0x3703e0600b916c2a04c038))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x2023fc78881)) (.fork (leaf 0x1822844e899) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xf0dda256)) (leaf 0x1de33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x2023c4768b1)) (.fork (leaf 0x1722644a889) (leaf 0x13e675282))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xd8daa248)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x1b23542c855)) (.fork (leaf 0x3603c0600b115c2b048030) (leaf 0x2bf))) (.fork (.fork (leaf 0xf61cc31833) (leaf 0x109e0c416)) (leaf 0x3e86f0dc1b63486505a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(prev h 14 6 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(inc h 7 3 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(prev h 22 4 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 2 6 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 18 4 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 11 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(low h 88 [87, 86, 96, 72, 120, 24] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 57 [61, 49, 25] (by decide)),(prev h 25 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1be36c4f85f)) (.fork (leaf 0xee1cc2b837) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1da3ac568ab)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ba2744d81d) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x12781e)) (leaf 0x1d636c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1da3ac718ab)) (.fork (leaf 0x12223c46889) (leaf 0x13d84a))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xc658523e)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x12620c09803)) (.fork (leaf 0x10f1a5) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0xfbdf03de)) (leaf 0x1b635469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1da3a4728a5)) (.fork (leaf 0x14622c41803) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xb5d64234)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x110a1f)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14a864))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xed5d3254)) (leaf 0x1a233c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1de3ac738cf)) (.fork (leaf 0x111197) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xd55a3246)) (leaf 0x3883906a0c818a30842044))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0e81a01c) (leaf 0xba15426845)) (.fork (leaf 0x15a2944682d) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xee1d439863) (leaf 0x107607262)) (leaf 0x1be36c6985b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 6 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(prev h 21 5 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 1 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 17 4 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 10 5 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(low h 30 [29, 32, 26, 14, 62, 94] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 49] (by decide)),(inc h 24 7 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1e6394718a3)) (.fork (leaf 0x104a07) (leaf 0x11762726c))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ea3cc6a8d3)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x17e2844f88f) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xe6dc6250)) (leaf 0x1da3346288d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1aa2744a893) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xcdd94242)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x13e25c0f817)) (.fork (leaf 0x1d22e454889) (leaf 0x154878))) (.fork (.fork (leaf 0xda1942682d) (leaf 0x101dfc260)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x19a2744688b) (leaf 0x126645274))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x11d88a)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x4f01e)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xf4de2258)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e638c69873)) (.fork (leaf 0x1762744d893) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xdc5b124a)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0x17a2b44e88d)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10ce12422)) (leaf 0x1ba36c6689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 15 5 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 8 4 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 23 3 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 19 5 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 12 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 26 4 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1fa3746689d)) (.fork (leaf 0x1ea1d439865) (leaf 0x10e615428))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ea3545a895)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1b62744d81b) (leaf 0x145683286))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x12681c)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1e23a4738c9)) (.fork (leaf 0x19a2b44680d) (leaf 0x12964b276))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x11e80c)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x6a054)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x168eca592))) (.fork (.fork (leaf 0xf61bc3686b) (leaf 0xf7de825a)) (leaf 0x1c234467851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1e639c718a3)) (.fork (leaf 0x1021f43685d) (leaf 0x1378be))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xb0d5a2b2)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1111f7)) (.fork (leaf 0x17e27c4b81f) (leaf 0x148860))) (.fork (.fork (leaf 0xe619431843) (leaf 0x129822)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1e23b4728ad)) (.fork (leaf 0x16a2744a815) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xd0d9a244)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x14227c1081f)) (.fork (leaf 0x1762b45582b) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x1035ff3fc)) (leaf 0x1b235c69857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 61] (by decide)),(inc h 20 4 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 0 2 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(bitC h 58 1 2 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(inc h 9 3 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(prev h 23 6 (by decide))⟩,(up h 107 [108, 105, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x202384688a1)) (.fork (leaf 0x1021e43a839) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1da394668c5)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ea3545a875)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x10615d) (leaf 0xe35bf37c)) (leaf 0x1da344668c5)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1d632c5586b)) (.fork (leaf 0x16228448889) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x120810)) (leaf 0x1121bf))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x19222424809)) (.fork (leaf 0x1131a7) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xfe5f525e)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x19224444809) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xb8d6a236)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1822844f891) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x12b8a6)) (leaf 0x1de37c6784f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x2023c4768e9)) (.fork (leaf 0x1b22644b889) (leaf 0x1418d2))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xd7da8248)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xee1cc2b853)) (.fork (leaf 0x1622b454831) (leaf 0x2bb))) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x10960b414)) (leaf 0x3e86f0dc1b63484d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(prev h 14 5 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(pinD h 7 0 (by decide))⟩,(bitC h 30 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 22 3 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 11 3 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(prev h 25 4 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1be36c6789f)) (.fork (leaf 0xf21dc2b837) (leaf 0x11161b268))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ea3945a8a5)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1422744d895) (leaf 0x148689288))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xe0dba24c)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1de3b4758ab)) (.fork (leaf 0x11318f) (leaf 0x12d653278))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x11f80e)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0xfb5ef3dc)) (leaf 0x1e636c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x2022043f871) (leaf 0x11de34270))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xb4d62234)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xd219422825) (leaf 0x12a8a4)) (leaf 0x1a233c6388f)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1e23bc738cf)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xd45a1246)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1722dc1c837)) (.fork (leaf 0x1da2b45582d) (leaf 0x1578fe))) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x106605262)) (leaf 0x1be3746d8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 13 7 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(prev h 21 4 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 1 3 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 10 3 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 24 5 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1d6394718a3)) (.fork (leaf 0xf61cc3585b) (leaf 0x1368bc))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1de3ac678cb)) (leaf 0x1ee2fc5b897))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17e2844f897) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xe65c5250)) (leaf 0x1da374668c5)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1aa2644a893) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x121892)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1722c454889) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x130830)) (leaf 0x1ea3746a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x125643484))) (.fork (.fork (leaf 0x107151) (leaf 0xbdd742e6)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x7)) (.fork (leaf 0x1822844e821) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xf3de0258)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ea3cc69873)) (.fork (leaf 0x17627c4e89b) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xdbdb024a)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x9611c21803) (leaf 0x2023f44087d)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10c611266)) (leaf 0x1ba36c6a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 15 4 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 106 [110, 98, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(prev h 3 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 19 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 12 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 26 3 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1c237c6789f)) (.fork (leaf 0x1ea1d432855) (leaf 0x110619268))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ba36c4e89b)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1b627c4d88b) (leaf 0x146685286))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xdfdb824c)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1f23a4738a9)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xc357f2fc)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x610a212422843084)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x12e82c)) (leaf 0x1a233448851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ea394718c5)) (.fork (leaf 0x1021fc3b86f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xb2d5e2ba)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x2023e47b8b9)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xda19431845) (leaf 0xea5cd252)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1da394668ad)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xd259d338)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x620bc1682b)) (.fork (leaf 0x1d62ec5582b) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1021c43786d) (leaf 0x1318b2)) (leaf 0x1ee35c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 13 5 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 5 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 0 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(inc h 16 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(prev h 9 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 107 [123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ce394718c3)) (.fork (leaf 0xfa1ec3985b) (leaf 0x114e22442))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1a233c668cb)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xe45c1380)) (leaf 0x1ba3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1a626c49883) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xea15422815) (leaf 0xcad8e240)) (leaf 0x2023045f8b9))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1d22a453889) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0xff5f73ec)) (leaf 0x1e636c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x11e23445883) (leaf 0x13a844))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xbbd702de)) (leaf 0x17e2f45d8ab))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x2023fc60881)) (.fork (leaf 0x1422744c821) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xf1ddc256)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1b22844c889) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xd9dac248)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0x1021041e821) (leaf 0xea1cc32863)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10a60d418)) (leaf 0x1c23746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(prev h 14 7 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 7 5 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 22 5 (by decide))⟩,(up h 105 [109, 121, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 3 3 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 18 6 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 11 7 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 25 6 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13583a))) (.fork (.fork (leaf 0x107147) (leaf 0x17a2ec5a8b3)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ba2844e895) (leaf 0x14968b514))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xe25bd24e)) (leaf 0x1d636c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1da3ac5586b)) (.fork (leaf 0x16224447889) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xc758723e)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x18620c21803)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1508f0))) (.fork (.fork (leaf 0xd618c2582b) (leaf 0xfcdf225c)) (leaf 0x1e635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x14624c41803) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xb6d66234)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x14227c4e891) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xea19422825) (leaf 0xee5d5254)) (leaf 0x1be33c6584f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x115197) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xd5da4346)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xbe15c27847)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x2b3))) (.fork (.fork (leaf 0x1e61dc3a873) (leaf 0x132834)) (leaf 0x1b634c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 14 3 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 6 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 21 7 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 1 7 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(inc h 17 6 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 10 6 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1d639c718c3)) (.fork (leaf 0x1021f43d85d) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1d239c728e3)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x17e2844f81f) (leaf 0x1478de))) (.fork (.fork (leaf 0x10aa13) (leaf 0xe75c7250)) (leaf 0x1da3746684d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x16a2744c895) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xced96242)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x4207c0e81b)) (.fork (leaf 0x1762b4558a3) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x1025fd3f8)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1f23a4738e5)) (.fork (leaf 0x19a2744888d) (leaf 0x13b846))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xbfd782ee)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x5702e)) (.fork (leaf 0x1141a1) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xf5de4258)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1762744d88b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xdcdb224a)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0x1da3345688d)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x10d613424)) (leaf 0x1fa3746d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 15 6 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 8 6 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(prev h 23 4 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 4 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(filled h 22 (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 19 7 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 12 6 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(prev h 26 5 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x25fa220c00911be24cc4b3443f9316242c497842e887b196c21344398ee228ac3ba442f920e262a214c845108e09da213c7810ef60a6211dc23b04e5109607f81010515102620d83ee852b0a5c14a82728473261c3dd82390f7d0a262048618850b0a241428272884737746f6437586ea31b2210c37518d5103e1ba8c68881b0dd4633440b86ea3192179c2f316fd101e1798b7c88030bcc5bd43fd85e62de21f5c2f316ed0c461888b7087d30c445b743d586222db21e9c31116d50f461888b68864b0c945a943cf864a2d421e6c325169d0f2e1928b4c87930c945a543c780162d0a1dfc36715d90eee1b38aea87730d9c57443b786ce2b9a1d7c32715950d561aa8aba875b0d5455c435986b22ab21b5c35915550c6e54e836b06362a3a1d4c36b15150e564bc848e843725dc10d413192e604c202ac97700a90e0e3f18a350fcd0e064bd809506ff0ce40784293852609ca1bec5670ad2265a1bdc2a3097a1e64258437981ea25ea1bbcc7f0dde32021bacc610002318a1b9c18b12fd05064bb813f02810dbe4bd80f1004203da1b4c2a30f2e1ebc4c3807900e50d7e425884d04ed0d3e5618ac50657131c4c0409989a602644c14325968e0a945a4431196ca2d9c09fc97f027e168c4c1430596aa272c5ab42f396e60aac5ba42e98a0a2612077cb331662271458340ed963603b458e400b80162cb458d8b1d02b2002c1b28367165a03bc56e8aed15fe002c1b38327165a03bc5978b13162a2c1c57d8aeb06de2b6a0accaf113862bca077cb1d16362b4c4dd8ad480170dcc077836715de0d94570835f15a20d54560815905e60c14188832505d2002c6f58de914a1002e0058a5e85d30ba45364325865629da188c32515090c161888a9485e70bcc5524159869e2aca077c36706ca0c9c1aa835916062c145788af315da2b7456f8ad315aa2b3455d8aad01de0c6c1828a8d151e2a2453e815914f503be54e8a97153203bc1b4437386ce0d941938b1716322c1c1b68aff15da2b7c1b7cacb158626d4562436d960e2bc44e08af286d70dac53c829d14f50dae1828a7c86d315044bd436795c60a9c5724365864e0d7c567432786ca0d9c193831b060a2a7c5508a99151a2a3c5448a7d02ae29ea1b3c359155d0d961aa8abc86bf0d7c1ac834f15610d7e1aa8abe86b32a9c0018aa886ab2ad41518ab6869f0bcc1938aa285e70c441798a9286230c941888a82864b0cac1928a7486570cac1a78de91bce293a1a7c00b14b90cae1748a6a864f0bcc18d8a9085e70c441798a8086230c941888a72864b0c941938de71bca2932193c00b14b50c961748a6886370bcc1828a7e85e70c441798a7086230c4418d8de51bc6292a18dc00b14b10c461748a66860b0bcc5378305062237846ef8a468623002c52a430585d2298a179c2f3060a378c6f08a48860b002c52b42f394ca0ba64bb8a60801725cc5294009801227e400542cf801227dc00542cd801227d400542c7801227cc00542c1801227b40054007801227640054005800a269c00342ab800a269400342a7800a268c0034003800a268400340018002267c00142a58002267400142a38002266c001429d80022664001429992f225d44c9428b92ee25cc4c8427792ea25e44c7427392e625dc4c64271801625c4004426f801625bc004426d801625b40044269801625ac0044267801625a4004426592ca002a131c963001509864b0800a84bf2544005425b929e002a12cc94d0015095e476800a84ab23ac005425391ca002a128c8250015090e37c800684731bdc00342378dea001a119c6f3000d08c635f8002845b1ad4005422b8d66002a114c6b10015089e357800a844b1ab4005421f8b76001a10ec5b7000d084e2da8006842316cc003420b8b62001a102c5ad000d08062d4800683f7160400141f989e2001a0fbc4ef000d07d6276800683e713ac00341ef89d2001a0f6c4e7000d0786272800683bb138c00341db89c2001a0e8c4af000506fe2568002837b12a400341b9894e001a0c4c4a5000d061e2518006830b12840034183893e001a0b8c49d000d057e24d800682bb11d4001415b88e6000a0acc4710005055e237800282ab001c236800482a7001c235800482a3001c2348004829f001c2338004829b001c23280048297000c2308000828f000c22f8000828b000c22e8000825f000c22d80008253000c22c80008247002422b800a8243114c004411f88a2002208ec4490011046e223800882331114004411788860022089c4270011041e1e9800881fb08ac00240e18452001206bc227000903061128004815b07ec00040ab83e60002054c1ef0011029e0f68008814b057400240a382b20012050c1550009027e0a98004813b0544002409b829e0012043c14d000902160a580048107048c00040818242000203fc11d000101f608d800080eb04640004071822e0002037c0ad000901b6055800480d702a40024069814e0012032c0a50009018e051800480c3027c002405f813a001202ec09b0009016e038800080af01bc000404380da0002020c063000900fe03080048047017c002402180ba001200fc05b00090076002801f000d006e002801d000d0066002801b000d005e0028019000d00560028017000d004e00080150005004600080130005003e000801100050036000800f0005) (ReplayFast.packedGroup 6 0x8be002822e87af0b1c1eb418d831a25fa0bec17d12f905de0bb897c80cf000c033417382e625f20bcc17912f905ee0bd897c8b070a942c141c5838a260a0e3c1c71305070e0e1898283e3001c0f841c98392260a2eec5dd12f9177e2ef897c8cd30b3c4ae46619206262a32fc9071315196e00489668cb323fc4c546578cfe261232ac6191301183e482898a8aaf24044c540f381e625ea078c0f112f50fc61f8898a8aab15544bd4553854612c22a7c54f12f515462ab897a890f15444bd44558aa625ea1e6c67b13090ee633b898486b3002422a4159919e15c4430403b8076121c4be40b7879a02dc59d80ef16622ccc59e8565163a2c84585835915e20ba457940b78c1e0ee458e8b1b02b20ee458d860f016e0d645868af5076e16d41a783ad06d617cc1d48a8713562a220accb07161605641ac40b795e202dc579417582ea25f2125c7f70a060e0a122c245049609ca329c0bf017a09ca323c689098a14b231cc97f02d604f41b944a18902128231bc97f027606640ca42bf84f6111c15f462b868a09ca07bc0f712f5185e4578a33115117ce2f98a9a87730ee459245cf8b9e36c2308c5cf1b5d183e1dc8b26869f0d3c56345b58b6a2b5a306c983012a078c0e0460b9302193430e46099b2a23746cb46079812194460546039a261f4468a460183d20cf42a680f28b5f0dbc1454535988e07a46224517982e30646048c0b17fa275c5fa448d99a21e0c66944778a2219da1e3c6870cf1014e029848d12f50eee21385af0531064e0c9897e875f2434485899686db0f0c0b283a683d326141b681e912fd0db6351897a86cf172c2e6827686cb0a7423b43278e0222ec3a743259302188450b861c815b2604488858b0c31020e04180ad04e50c464c1859f0c961902182c7990f2a09da07dc97b06f226e407d42f385c20b744ca40ed8fca28e43f0400b860a1804179831106aa2d8c19283bb075e002c193836506ce2d0c5988b4515e20db40768af31666145c56240ed95962b7c0768af315e22ccc5988ad315aa03ac29a897a81db2bb456d8aeb16022c4c0768b28875f0ebc57d83c701de2c3a1ddc3c701de0eec5898b2b00162d12300c5bb17190c165d08b9f0c022e3c1828b908c030d545af83e9080e0f3e2dd8b8a86ab0f3c30083b916560d541dd8b148c032d041dc8b2516362c7459f8b33138e2cc21dcc35516222c3c1b6835986362bda1aac31b075e2bf218dc3b90c02180c1aa83590be60c6a301c34f159118062da8ad88be717cc4bd8a97091a2a622f9ca9700a62a622f4cc53000e31522f2cc8d000a323a2f1cc9b0e3e32722f0c5e112f634fc19e8d3c8bc334f440f8d3e8ba336344618d8e8b9f36b42b88daa8b8f37341678dce877f37540048dd687770ebc58083bf0b6a0d9456e43af8776171c1a783ae8b8f16d456d45bb970226142e78b82838307044c145b9930224442c886188b6f25fc0ce8047088516d6569809715a916ce5988b330aea15bc14c418f8e161fec23d8746831725fc0c58087031d16c610c824503f916be367874e8b5b15c447983f88b57193432584268b53187c4c045a38b22187a2cdc79f097612c22ccc8651452219a2cbc5870cba117a2c9c7b9130d163630b89808b0f1984332842685270234145428f851e0a4a0e5c1cb13050fd61fa898a8b030b4406b82d68af320d441b82768ae7171c4c24571924a26022b5c55f053115a6388871704ed014e029897e8acf0d341a582728ab30eac1d989948a8b261c3df8a290f8115064bd855303ba153a29fc7bb130d14de202834107f5149e2b88573132d1486441887f10fa220414c856b0ada265a28ecd75110a35da1f9c27f07e514164058815132d114e3d6845289eb1c1413b44f18f5613c2279cdb3083e36d2278c7050fc513be27e87ad0fc513b6347867889d727340c844e98dca126c443888d132d139e420883f04ed1396383874689c72ef45e944e1902e1fb226fca010ab103e607c897a89671f0c4c344578966115a26cc1f503e6149a269c875145621e20edc1db03de1552268cd9d058e367a257c7fb095d133e1a083f889531bfc3f4449d9a260b9468a44699aea35dc4498895053103d613f83f4813325ec4db80f4812f025c04c897a805b33bc67f402b9a8e0b046a440299b6e12a2013c027005600a4016800308d226144be88c10ff61c043a4877b0d1e127414c81ef0a0614aa263c647130512d61a083f088d311a44be44af8dfe1192256c9850a0619f223ac4751b8112a623a8dbe8927124c4c344a790fe21f44cb44a5926624bc4cb44a38e121d1a250c68f09ee14aa24ec97d0d1e171424e449f92661a844b3449d92fa178410585de893721cc522887687e710141f944938572277415d448f92fe0f0c22144759b760b346de44738ff613e440d846c88e31fec232446f8c16182413b446d8e121f92233c7a908cd11ae41e8871126e02544c14469930a1a3c22744678f4e09da0cac19512fd119627c8463902e1f92230c1f504220a6222fc77d0efe265a22ec5291416149a22dc76f145e1db222cc68f089d08764be85dd0e92087421344578f5a181c27e84b088a71eac13b442b859a10aa226c97d0d1e1714226445187e6262a227c7fb0a0614a2226c97d090223042ef423b848208ea224c9131201111e17182df051511164708443831e)) (q (ReplayFast.packedGroup 6 0x132e2658982903f1f0c168481b87de106c4c1472d8e5a1c94434480f817202ec13947ff8fe21ffc25347f591c20f0c3b646cd8d9a00020e2c1c5139a071a3f4c1ad03561bda322c59f0c891d1620287448fa325f40bb89c902f91f2e4c3820d05be0af23e2c47b06c91f0e04b80950a9d1f064cb84a7118e21923dfc333016a0c323dec69b0d42129a3ddc54108aa06f43c345c38b8616fc13b47b988fa0d9225ec987097a248c35847b78a221a242ae84bf0ff614b2388c6530e211ece0f081f50aa91ebe49186d510c51ac64c386d50d611ea6260855d0a591e7e14c84270dca1dda3cec86910ce1b442c782988487219c12188608f271fbc3fc84a68f1f163c30d478d905e20c413b47898d9219f2261c987098618740fc86728997132c32684c7898e286432146cb8d8e00020d3c82f0d95068e0d181a7088d1e1e440888305311dbe48885568ebf07a433d41cb930607244de81ca89d725fc27584428e8b15c42ab473f8b8a22f445946cb8d960002315c3430c551cee20d8937130501f601780bb02c6009203ac07d00ea0fba39bc98b08360fbc394c1ad035609ca393c20703f91c8e34d86830cf51c660cc819d088d07660ec867a8cdb04f4336417382e6273c0ba471783320674145471186660c3237dc349080a0fea37cc97d006e06740bc416d9316243c4198556806300c40b680248def093412782728deb20e441d82768d6b20e4373867c8d67347468f849d1a0e33c467b46b1930e1fcc29f45ff99ea34122f9ccd519d117b66568cc08bc732b466345358a6a178a2e8cc0f1849173e6078c2a8b8f13245fc45bb97ca2fe2205cbe517fd0fae1f58bd287a72e545d743c987922ea21d6cb9517510dde1bb83ad07a6102c63b437786ee32ba1d6c5bb075a1ad461e45bb8b6a1acc61345b58b4e1ac460845a7899217fc5fd44c9899217cc5f344c987d617445ea43eb87d616ec5df43eb87920fac5d543c987a20f245cb43c7930a05940b783c712f9115e15184c908ad126641084988afb238c2d3449791c6125a26dc949128d10ee4a487b2880f252426d433f92b217b20f5c9590af904de0f5813680b307ac02c4279867e09e2110c33f0441050e21d814286370c6c203436b86362c841b585c716710f4618d83d10b6a2c8a268c4d10b9d17962f285ce8de735c46bf46f19ab2359236ecd2f081d1b6e6878d208daf33bc68046cf999a3382361cccf19c11b066678ce28d7f100465c437598620dd235ecc3306e91aee6038c1a8d73301c60e400b80162f2a35bc00b1791101e59083d08637101c18d8af8880f2bd458643bf9b8a0efa1f4cdc3077d0f3e6e18dc8816f02dc5d943a9816e2ec2005c0b700162ed21aac3a9173102de35b83cf080e0fa405b835516c11ade1d48b9c8c230ea45cd43bf9b8e0efa23acdb908e9173e6d485ce8bd3369c30844d19b1613422f2cd8909a110866c384208bc33614210440f9a76103a206cd39081900ae69b802b0bc23502015c02b1a95100663e840087fb31ec1fe43d598f20f522f1cc7507a50dde20585e30bca31cc1bb8c828bcb179464845e38bc6327a1bacc4306e90f2e62083ca876f30fc1db453598760eb2205c6b5081617a461c8535189117a62f48c568d6b308c359cc0d0d632fdc2ffcbe30be72f442e8cbbb0b772e9c1f5c3c917250f4659b836a8793171c2dd83eb07a22d6459a83c88b7716ec5c245c7963e16d657a8b08869f2a241a74423950e0d3a1dfc423077e171c6e943bf877e376a211c4230b6a171c6e845b5877e3762268c4d11b3617446c944d189a2368a210c4211b3217446c8442189a23682207c40f0bc23512207c02b1a9d103620685e11a8510360158d4c880310042068377191510362f28c988803178c65343fd87fa10041bb8c888803179464b43fd8bc632921eac3d507fa0ddc64343fd8bca32521eac5e319450f4e1e983d506ee32121eac5e519250f4e2f18ca086eb0dd41e9853518a10f4e2f48c5e879710841e58535189d0f2e2f48c5c876f103c1db853518990ede2f48c5a875b10341d6853518950eb62f48c5887530ea420080b716ba0f521d4c5bb17110dae1b583fd07a60f2c5ad436b8b762e1a1a7c3b70b6a0d3c1d6836b075217ca2cac595130112de41d858b0bfe160a19ec81f067a25ea092c2a502d604f4092400180021c3c37486c089630a8c25b84b08d5f18a431288708b630b3c4ae459b800216c2039c2a30162023c03945278546166a267c98b080a133a1f9c3f31315148643e887f0a4e148224fc2a300f20a0403940098012127a352c1e90d491ab628985f906f51a8e16d89b905a91a162958a050a6118863f18a130fd5187e4c08621140e187a04cc09901f1076e0ed897a815f0a9c05743f787ee262a1f7c3ef13150fe61fc898a8c8b19144c146418c82260a30ec61d1301186e30d89808cff18844c046438c86260a31fc63f13050ad615a89868cfb000436042c7858e23ba166c2cd12ad112e167844a8cf719f44c246798cf2261233bc7c1130d19d63de89868883205422045a5827e25e42d241fd800207f226ac09712f2135226bc09712f2135a339c7bf130d12ae00184aa8cdf0b04414466d854a0492159c2b3130d0ade15b898685730ae44c342bd857a261a15dc2bb130d16f615585bc8cd70a8c0394025853a00920c8c19112fd) (ReplayFast.packedGroup 6 0x260245ec14d1179269e12282730c56269a330c34d0cc1130e261898092d31e5c4b4458d8b1a260237ec29113650136059804c8ceb1bf433a478f8f1e260240dc4f70d36158422a46cd905e1b323d3c5fb131617f42f7881a8e471c8c4c246b58f4e1ad2365c7950d9527962fd89808063090401844118ae2104241cc7ab1071166e1a1827d040e166a339c673130d240e481897e8b7f17dc2c485bf0b05069e3ca81a687a714d41e94691894e1484348852c93c31c7438d827693bf244c30749dd8bf6155a4edc47f0e992766695840c935f1c9c13948bd8f0e163c431447992fa11e445e49218b16160a334c9210cd116362c2864b0cfd0d1e1a3834904e50cd64c0858d0ca903e619a830c81ef25ec07b89af01f1184630886f093a320ac46d873e93972494693802a8217042c2b2897a838b07144c149c98a5a27ec29749c796662cc408588fd12f5271638988170fc1270e34e897a93830f345108678937f33444f08cd2937725ec19c805101f126e63cd827f130d1c2e38d836689eb1c2c27a43f793160fc44f383f68bc320442f049b792f6205c2a749b5902e1fdc3f6458d943a16324d9c27f130e1e6c125495b93062fcc3038bfd182517a64be84810bd1141e283895a935b1fac50787e08f4b1e843d282768a2f306428b8bf317f914de13f841b0a6d26ae3c38878934f086413e8726877f1e5c1df425d840609724d2c33d102e0dba4d1c7fb090214aa4d0c797133f1fdc3f1499d9812198c6054951885225424cdc0b1016609ca48ec91d1ac1266604a897693270f0c1b949918d16232c334498f93b60ae24c6c69f0ffd262628a851304ed08364c3820d12e925e607889bf01e524e6302893912111a8e37786a292ef0b5c4ef82d492eb261c15e89b3056d25ce4bd8971812a0b5a4b7c09512f525b634484c50a51258e4be83b512c525ae19e82d092d317ec489890892cf181449b890892cb1f543c3800305da0a2a4b1c03902e92586375867c8e5b1e4c396495f9222242241cc8390e0906464bf8191135e064a4aec50312b71fec3f149598d1a07ca382c7050f11255e46088b292ab14444bd4459890211624a9c82d12a324d4484494f8cf607a40ca494d8b2a05e2346c6870d1a05da4a5c09501e5252625681e908850de61bc805f01e124b6496836f0b020a2a233c93508ce24224a3c48d19b1251649b8658925b25ec07f808b01ed15ae2ae856a925705d404f8176925325ec22a8a090aa1249e37f88f78ff61f92082c103020a265245ec97d0b2222f42ef48078e26200224fc093093d12d64c584050969056636481588567261c15989e30569200640b85110fc11b763fe833d05e21faa304c2ab0531108e4008807132d0d562118ba512fe25f45c888ab06aa2eb45e043cf8c120f3a308c8f70db900ae47b802a8a6b108c3084377911a14d21a7c423111a0d3c1bb8cc687ab22341ea45b588460d3c2da8c2a87fb22341fe46bf911a1afa1d4c423075123e62118354816f108c05b45c788460d3c2e345a788460d3c2d343c9869e108c1e443eb88460d3c1f543d188460d3c1e840ef88460d3c07744c988460d3c2648bfe89a3182426844218c121082378c8f90de1103647b840c881f23dc698840e924b23e46aa491d91f2355a27dc4fb09fe09da48bc8070cd1142e28587ad0fc124564c3820f062609ec15a49078a2e2f7c5f44667916a22e44cb46638cce198c14c4905930217bc32683248d8f0a643c386e510ed19d637486c68ce719d451286728cc324dc4878660920706344e881949203229433c48ff930e0c5c24948fd96661594598431b930e33cc24e831a8e0720b43c388668bd31a4c2ef447590221fb21dfc7f30fc500a623a85e900520efa12bc6fd0e0609da129c25304ae21e247ac8bb11611ade34389808017108c35b88fd174623ec47a800a91fb0ea400548fb91562e3a47ccd511086354a211cb550b2a2d5a1a7c34f090a108a47bcd35101234ca1dfcdcb077d23d61aa80b683a323ec47c8870837f07440df854e91e70ca418648ef8ffa0c5c31048ed915e1f2c1454233846621e2287c50b0a1e09da026c04d005d23ae4198908805f00bc01248e98656131415d48378abe11fc41b8a030a55239e266884491c70cac26284928f1f238c501878e804f009c02280248f3b26040a681510b1e1e7410f85a891cb1d343a78485118605d23c7c9810c961e3a471c9810c96163c2d445b1917e16c211bc749046e1d1a108c65504221872470c033004923763748276846708cc43848d5884e0a64368874e8cc320b4330488b91161d3a1b5cba507590c6e67b8d071a3103be18d80ef06d5234603d87169193000c22348c7914a155a457c98700f60b8c24948ab976e06845dc48a39a260bbc68a489b92fa0a2c38b80350fa122664bd809501e122465f08be8911f230445546c78d8e19f2429c8530ca9223663786d918e11b8e32486e2911727fc3a646459306192c322486d842616a21ebc1a907ad1b8e32789968bcb013c03e45e18dc61dda1f4cd6d1af50f3e2f285e108ea17a41e7802907d12136326829890971d24512874a909311fc3a48189037a280c29748458972154a41bc47f0abe14ba414c8bb10562082413c3b106d920964c386d5124614fa411c481119e1d1a0c4c1bd031214aa0f9c65503e616a2410c7870f39))) (q (q (ReplayFast.packedGroup 6 0x3452412c8bb0e0222ca39dc14f02a614fa065c0cb02e91c0e28287ec8da70a9c38b41a99ada357c014cd7b1ad606a401445b1829a054429f4575829a05442c787028a5f1b4c24143f7930a0fdc2fd898087ef14341c983970a5e15c41fb452f930a0e5c1c9852f0f361e9c4c0452f8a5e13144c0453f8f0e21ec26986e50b3e0a62297c98b07260e5c4c288030daa14fc14387a71301149e425847f077514064e4852f090a05d226fc4df05310396072898489e7140423d852889bb1dcc500877688cf12144a64261893a33c2072c50301ca260434484c50bf60c9433c81e18f2e200c38487ed067a244c34485b1077e13142fd88db114a1734463846712d225fc12d873b04c20f0c1488967136a19d421e898312f60d9c3af89ff012a149c37781e109aa1dcc26e8053092e25e407983950aea296211bc80307160e6c44f85c502ea13cc2428237109614cc3c08a5288cf22942e685cb08cd13ce0ba896314990f3e27983ce8be727dc2f9434f94a228fc4fc834e8b6b28fc52885b48daf27dc36b402d93ee00b22e3ca3f14a2171a2d3ca3f14a2169a1e4ca3f07910fae51f8a5107d503be51f80ee89c7294427144c994a228fc264400b94a2002c5ed8bf08c9f27dc675464994a22f62316ca5117ad189e4fb8cec8b2f0d9c459455590062092072c9810aaa039226fc6e509be1e7a2aac79b07260e5c3d386890985137e500877289871e64281879509570d9c33c425392f61a742b584df0aa9039653480e51306260434484c50bde0c9428182530bde1a24473869d06ce1a02129c24b12f60ccc2f786890cf2200c38087ed0b56193c324864d0c9617bc34488db114a227c1b3866912fe12ec28280970c5a189c3178253141e08cc43880f705321d842ba847f095503964c5839307160e641cd83970836260434484c50b2e092c14884b50f4e0fc42b882110caa16544018673098608e414c800308fe29bc4bd8333012a160416b844f05de1efc14580e701ca25fc0cc817e8b2f1c4c533443d8b2e10f422f43f193160fe44ea83f094df13dc2b5853294db08e4529484d8c962132535c7f70a061f8a044c08901e529a641f8674941f0ba433d40338066283a533c7f70a0611d2532c5030d01134634487f70a061182014c4f309a200a2531c8170e261f922e7c5cf076d27764c5891113b90d76121879705750cde19b835886b70d6c1ae82b493bf262c3cb89de937f26fc65e44f389e636cc4a08db489e713cc4c145179806145a530c9810ef61e0421384bf14bf294c52c4a5d83d219ea0d2c98b107a197a0d1c1a3034a0bca52dc405131615c43a28a450c1d296629689fd0a6121b610f886c94af19440e9898288c3184c3238529030e118252ac16712fd294e32a84610c3919b6095866c94a32f342868bce920f260c5fa8c01120d27be4c582910836262c4f783ee949f043c0794715883a0d62387c70f0e2a09da2e8c98b06820fce4c5841b07e5120e440886886ef17441bb403d890600f44be4a4d807a14a24dec2d9137a0b6a525c5fb1309292609681788ef31c4c3bc467d84ee1e9433e4a47883618321e8c3d1147f2bc41748af2940b2fac5fe8a048a1b14344c240f5883603d2310c3050c411de640b87789477249466444b5880a0d0425a89d507f11c1e383870d04ed28de139809305a128d645d886893df27bc1fa4a3385420b6a516c5f70bf209da1e8c3d101de23f458e44b3930e1fcc259473f8e361cfa237c46f1309160e2e585828fa721dc51688788c130bb43e9860894630edc6098c288147028c14549e385a2278c16949d78c16275a1dbc9f9076d0dde4fc8376879727e41e546bd93f21af21bac9f906e926d627c89b4945f261c145844704120aea515c4f90ff61fb2514c58f0ad51826304828a944b2894331864b0395289614c86630c9a072a50ec21503f9286e46d88b0942b0b5c16a833d0dde1dda509c087010a05ea507c0bf00960092468c2bd057208244684a0d87fe100c4f5444b8806112a121c2830f36261a02dc5fd0486087c14c405780ae016c0e045898b122532224c98b0f2e1122505c4f70d121a02448cc170a2e181c4484a0987ea0e74228478b99a21e2c6694a05982a2f7c2dd4a0390e228fc43947eb8fe61bfc3f5409b838e026c0e044a9902212a21dfc709077d27fe04a833305a127ee4c189310c9e19024fccc370d2e30d205bc0b7174a2eb24fbcce719ca0a0c3cd898693eb260448886548f8b13fc3e2437b89fa0dea4f9c5910daa27b642f8a3f10c10f7e2b883df0cbd035e06080d7057501360b4804c8bfb218c51388668a1b17f44c045098a12143413b49eb833e066c4ca44bb8976154a48dc9970c9e246c30e436f92f60ccc1b7499f860a267a4f4c27f1372267c4c3465b927a196a2fac9370bea244447549d784220a62446c69d09ee1552301cd191a36180c68185fe88430a0c3cb8986835335e421041a5834a06a4223481f8d3a0ee235dc91905991ae635d86b91812302c6008bf513ae2fca3dec91110c11eee3f987970fd91bc64c0891103e507be29581ef0a5116be4bd87bd0f75103e4bd828f066616042d744018836207a1eac40f0de10ede1db83d487530ea45e240b7816e2f1a015c02b1a2e34a21fec3fd111a100465d49b387fa32da492c3fd196900ae0158924881b34b420646978d2e) (ReplayFast.packedGroup 6 0x13342a743b78b9e11e41db49398d120c92487c6ef0dda27fa270c51109c12346213879f091210e207cc0b501f120ee4d98cc880e706b4039444b83ae112a32dc8190cb51ad648786ff0daa1ad449c883b11a10f3e1ea83ce942b1e1c3c6887892e3106c4b84a0f8b162182503c9830e77106c0d5873a940b253432a4237846e053a1e7c40d079d256e4ad85f288f7200c23d896c8f1703bc1d6464f99ba19222f6c8050c9e1e2c2f6899d06ed178e65485e293f320b44b349f7927e1bb450148d1931208fa420c09501ed178e2f1848d100919de09084dc89671fcc2598a070ced1af64c3832111a1051e0948146898721042fb84c287fb1af41fe437586ea0ff235fc6bd0d7d1b5e1ba86be8c4f189c36b49ef8c4e33f2324c62719f50ea61d48648816f02dc32443cb985e0f2a316cbc30c5925064a0841f1305207e40f898492f325e44c249a992ee2852304c60913090fa61f4897a88ef11dc4c248bd8c122612454c5fb13090e6e46d839a911b291c4c144b5896a262a07ac0f5131513de446897a82a3054445e434989ee2612040c34901011556418855482db05b44c3481b85d22972260c81b12f50156029805482631654098426184c20c6a11fc7f308e9058e290878709822962019c23f006505860b1816104e500ce0b18032811325ec08580888d2b1c4c45441c9838201840e445b593de28121dbc5b5076d0f3e6b48d5b0a3a0f3a334c803117e19a2271c4e3081519a634a8668907f0d9c50547078e0e20fa463c17b135205e21aac3550c59193e66d864e8e0f22ec2e585cd0e0e231a27bc4f70d3a18224f7c479182527a645f8695122d2756599810f166109ae1948994828f051c13549c985a224b437782ab084e1dca40fc5ef103d19b60b0866c903f142440f49b58202067403349798a0618224b5c571080a29b2119c84d0c521894119461789ce185a4b4c8b71235191626586450531246e48d89809113222414c4381870225ea23cc60717e905560aa897a887b11e44bd408182c210f203ac80f010201d4065495783c603c24a3c98b052227bc39b81ad0105055604a81e312f1053e0aa814f02a61b1a2f8c713107d11de34e8476872b014c1ca45558be215520adc15b0a51061e0c38528927b1bbc4f144fd972225f44bf8ba5115613f2484c9470c9d239e66288048497092c4bd48c78af222c245cc7f30e121f8a456c27b05e60b6a451cc2d079518262f786890cf50bbe177860890972f04316483f915a2904454428f851e28da402ccd90c9d0e060f18380877f0ba41df479b8fe626241c1437d86fa1e1a27ec3ad09c500ee01d80390e8d09ae27e899e845f09ac11745279006149a39fc7010af91cee09e860c8b3f167c441858f0c9616f2354c4e317d51a9e2c082d104371bbc10d45bb89c616ea347c27b0d03111c14946098faa182233ac4a5121118be36a8a348c071e1c43b429385b60b5c10b82928be730a41db45a584320b422d0cb0712f62c6c47e85c68b3b20ac47a45879056286449e88b90cce129c498887887d302f404880f0879f1bcc48e83e9079d149e21385268b0b11fc3a4457d9056236c47a426199f2341c30182611a311576288881708c115562d089208167022c07b4031809602cc01843658a1209dc2458364873720f41cd44d1907e19d21cdc5c50735130e2c2859d0b0510f60d5866c8243161c21e41058dde25aa04cc97b012a026407d811f020902664bd8099024225e223cc09512f10486090810488c31fcc38487ec881317b42f943f792f225ea1f7c98b050e12d211cc23905310c6614883190f7d0e6e380895687170a4420443358daa164a156c9850b8a19e212dc29113d1092e08280fa81cb2614072897d0d1e171446d8981098a248c2c884790caa28b441a873e83c3143433c40e581ca140c4c240e5930a03943ca87990f360782072c0e50496261211bca190e7507864c08393072e0d9c3d386890cf1061e0c3852c81cb261428182371302131434483251302039441988db03c2209211bc0e50bf62602072c0e50a062612072c0e5130907f63fb852881cb262c14881fd01ca260426289230d12182c415832511b61fdc38981a7046e14fc45d86d50b56096a072c98103fa0e4c1cb898301ca0fc212dc47f0ea108de34486290c5e1a041bd836681cb1a240728399072e130c11b82ad02d908de1868713067a1fdc3f641a98de624740d441fd93160a444c08393072e1e9c4c2416d898a1552072c3f701ca07f4210829102d907f60728291131503961fb82e901ca2604262892303fa20cc11b897b016a261434489f5064a19e444f852f09a108de4c083f705d226143448679114e260426283f701ca248c34486550b2a084441582e9113e14bc2b58a59019e08da0fec98112460fdc41581fd1302131417488db130a0cd434486e50cf61abc19241fd81ca0fdc1f7838b07260e641cd882b1316260449184c505d2236c4c189d503562614344867b064a084432a85950b22032c52c855d12f6194c0fe86ef04b621ec44084d084b7162c113868904c6096c35286a90d4e15f426d85a512861f4c4408521100a11822aec9810abe157441440cb819e032a1f7c393072e20ac4c589811246236c1f7841b1306250439d83359302131417489850d120cd433d83250d3a25ec05a84d085db228c1458d1305da)) (q (ReplayFast.packedGroup 6 0x1fec07b808f0042014c4bd82a313ca260434484f30ac6204440a87db0aee02b413b86e911b61dca2b1c7fb09e61fb422980ac8ac3109c3ba441d9282106c4ef4417883a105c4f543af8546205c28887bb130e127c4f289810ff628ac41b86890f56296427982770ac6158450586a10a7610e43bd877f075e294a505c9810b96282a3d0c447137915de3c0877f0ef61df404a89810bf615dc19584bf098a109c4c382ab088e0b5c4b882b9128215c430745779302296452f8577075d12ce259898685530afc0d387a1130e0aa416b4675875e19d2533c45f0a0a10e2525c45314550dbe4bd809506dd0f3e6858805079d28ce4c588a91066090a511c83313b9287e0c38a6c82e705cc4be4821905a244441045ad928216b238ac71505e5080e1018986879f356c1e74a13930228b4454865493b726142e28a66879f340c359831b079d028e0c9802301452686523898a931f19cc413c341104d00a66ad802880cb019402e81c28053357c014495f8bf6244432f40299ad21474014420384060ad2305c60b1301255e02484428f8b27f43a5460b897e182a386c70d06ce1f124a9c4eb0326012453940238326008c1b949498a22205c07643b9879a287c1dc4945944206364e7818c92571a24295852d08fe12fc3c348f785c60ae2378c9810bf626042c886870de101ce03c8072918f1a7446f865a8c63288c31885a8917f260c37185ef098d223e2e2888e801f004c007829508360b42454c57112220fc2342c6850a6214ac19588090569224619e83330fc920de3fd883685ab1bbc37682d490db0cf440882d68d6f0cac35b8654807f17ec4af401f807e007c079409f810a027c481483f89a621c412f88d7132d201e4bd899b04e6012c07d46738ce62602289c5150a2600023dec6a1088112be40385cb0b9a114a214ca13088d0006214827708a60002122c065095d0136122804c8f1306643c4418f831e1ef42c584528f73114c2fa47898276064a388c367148119ce4c285fb148219cc3d587ad06cd19ce21b89850a061fec1c1417b8b2a16440bd45b98bf61a3432a85b91299188648886058f46254a2dac9850d061a6433d45a78d3e11022b4c97f02ca0f0c53d45478dfe1eea287c1f310da0a62251c8bb094501a6034805d05ad01b6036805f05ad13e64f086208993261c4c782b6895f261c037898f095d0dae29a897f174a2eb41b544c197d2241c6018890897b1c2447b401b80360054045844705ad12c626287f70a5912be0378065056d0a6e14d8a3288df1a5c286867888db09dc28787b881ff0b8c04580ff015d0d962b4836488130f4429a8bad10962fac26485b513010ede1b389c081f30c5c07c43a3865601e4339437d92f61e1c1be848908a90e763c089da86a7169c1db40b392f603fc059408f92f6023c4ab40dd918e25f206cc0d901ba05d21a8c1dd09610d1665484088687261c3cc84bc861b0b5437788db10ed0afe37487888487262c2298556814b025c2a380f0813b029404e81c281d3260c09d860c8197262c3028944808324dc4a08983012a1602017c34113160e8c1c7802f01be037406a80410e12032c4bd8101130a140c4ae89a10842124c540892b088d032e2578041868201044c5839b1309010601780d501ba037c1d1838f0fa205d4495804106a60d4415f402f87420d041d1834506860e741c78a81005e25ec06583bf130a03a41a0898b130222a438487fb09de1eac4c28367148103a6384895c819726044be8843062e039c3e881750e120d4c1a8898b115211240658975048625744c240cb8e3225fa017c38f07462a041a0898b068a0d0c065802f150a0d141d08343073a0efc4c0834113162a0c27c87fb0e1213bc278846d0a9a20fc4c2402f950a12bc1ce83a1150213e41a0898b0e120e8c4c0897d0726210c13d830d14ba0cf451587bb0f561304029848b005e25fc237862b00f223fc07487190d2e2522260c98b0e1228ac3d587ad11b61dc4525843f130a236c1b384c1001222cc45f845e877f09ec38840cb901e031c06583bf01a20d4c1a882b2950b0c5c2574a838bf62612540c34113160e6c4c24a7f888e25d253ec2d7067a1db253dc19d009213aa524c97d088e1c64524461b9302244430d4a798f2e200a53bc6ff047d29d627a8a2a944307a45104a7382760a2a026c04d04e529c60f283369423262c2fd844893e7233c4f94803931617ec4898a468aa311542a0837c811325ec0448802890f1544508848694cb131422c4a21827e0dca1b5c36b11f723ec425476792f601440f18a648ec71d9c3b1887a8c7f18fc3208a211305208e27a882293a31c4c4e84a69883226521bec87d10fe0df219bc419066d299e3438a2d0cf10db61da836c86d70f4c1b5862c94cb25ec19c843c94bb0cbc1864a518bf61a1c32b4597917620ac2cb4a4d8a22298a523c60f148a155a32bc6791422195a520c6890a0619e230bc3670c2d28fe461882b116128660778349163921ee43d8a1910ed28e6415823688f713fc23d4803821e0a2a2f8c3670be1131e26389828b9f200c2e74a3788fe14aa51ac017002a006444d49ff99ba189a2e3c9810b8e181c1bb415b9472056c182485b90b621da2e7c4f30609102665e848d08110c6611e831889f713ec45e42138e02149a105c21304160b1a2a7c68914c906e60dc82c688f3) (q (ReplayFast.packedGroup 6 0x7a428181d8858b26ec048804c849f143412783f3130503de2e2897d14aa14440ec81e90d3a110c4c1839707e1034e4c380c51336081c159407992fe011c257897a80d317144be8a55076225fc1be88ed033a03740958981006a25344c3802f146a07540eb8697113e2284453836f05e60ef41ab832b00f2031406986f7074e009c17e843704e6269c4c587270bf616e437782c50cfe243407b80690ced0df64be812d033203721b7c31711fe0af403c80c5040e1bdc013827286af0c5c48a82b30db20d5c1eb87830e9e27f43a541ed8cf219ec4bf81e900a20dcc2b9816712f907360fb81ed03990db61d48bb7016e23e45c88b8f13a62ee213ac78304e90da64a0894286cb261c14187b086bb254c4bf435389ea11b21a6c353130102262b280888647222c472430786ce0d92180c3eb08110afe1db8984856313ec4c242a982521c32020c93500810a3e53d897e851b1e244bf426b905e0afa127c5ef130909265288984847f1e4453b423594822612112c23506d9088e1da8a3e843b0c8c22541f38d42196a0edc3b9130901ce146807281ff01ec07f40a583d202920e6c48712f506ee4e08984836309242f241a58cae26120c8c90d13d105ae13588ac81471eb44224015802a1c7c2be408f8a221edc41b882880d3206446c800880b3038c0ba40558a5a1a5c28040438fde19d2011c3050ab9005e420897a802b2614123824f049a25fc17d830706020c2438f801512fe0bec180808f0a1a1fa44c08023036e06d409d8017011e008c4bf813d0dee0a8c0da89cd13021434184871f0106269428886890cf228ac3d58366802f29e44c384470c420b5a00ac98b0e6e251c20d87e910860e7c1c683910ace0fd4049866b0ae20aa41958043002a005c04189810146127c4c386b10fe627cc36a879112fa164c16b819d006a25940b540439316106c1fa8981012619ac19582a30836010c195857112fe1fcc4f986d5056225f42c986b10f8e01a42c086a705161c5c111813b032213ac02c80548087261c24f87fb0d1213cc13b8a2d008505ae4a685fc8147000c22c87b70ff61a244be878708ba067423385fc8087162c1444023811e2604286897f0612010c041851100461a243af4023811e25fc0218309010614442868981078e0e64011408392f6078c1b74043811e26043f4850d05f60c0405181f3011e028c38f8511102e1eec4c0850d0e461fa404189410f7a010c0d240838e3e144440b87bb011e0c0417d87e91302028c2868987088e24440ed81bb0362093c047898106020c1c3f4850d02d6070c04986f701060a9441981cd039507ce0f98797100507ce4888987088e291c4bd80950f460b5c4a081a48087261c2238247102e0bd4180871f0ae2242c48682b908be010c21c86f709160a9452541db85ae1e8c49a860e8397236c412416b8a221434344875e8147091c047897f073625f40b289810fd2143417d830106121c7c15581991222028c40b85110e4605ac0f481e30396014c1cc84ea83971504213843882d7205c488897f02ca18dc46d80530ee21ef44168a47087e1f644c8845e814725fc4bd809503c606440788053105a291c32f87db083e243c3fa408f811e26042fd86208143078c4aa875e811f023c152897f048e08f438f830906020bec0508987060e26042fd891101461bc43438591119e16a40ed897f011e0a94123823f131226042fd80a30d0e1d7c48885910e3e0c2418082fb049e02844c386b7119e05ac09e801105ea20b40f98391069a18ac011878913ba218422381ca83b7076c3ec845308fa08720edc82d0d0e17ec48885910b5225fc46786f1027a1c7c01f89dd0c6214dc446879d00b625ec2138489102e10e20e5c6d906b9028e4c089110bf61c7c184830105f625fc123808f0142261c0b5813d05ea25f40ed882d03e60e441a680230f1218e44ee865f088e014c3ed8933083e24bc49b82db0872089416b81cb0c1a1dec3bf8781011a028c4bd8a2501ae1a6c1958a670d160c92112c1db12fa260448885fb011e0a944bf8247047e262438f830906020bec050898702d604f4147812510860e441a680230f1218e432f844700a6107c3e182d683e725fc41689110bf60a94092866d0b2a049c2fe887d110221fc0f987db08a60a3c11286a109161a6c21c8a670f021a2c287422592f60dbc04a844712e20b5c4a0865e83e725fc416866d122204942ca85fd110617ec01f81f3122225fc09e89dd12ce22320f9c93310d625ec40b88d109c20a3c0f982250f250a3e48882a5047e26242ca8127025620b42fe8881051e20b448885fb0dde21bc4de803f085e111c229840109160dba147c8db0b2a24442fd87770f021a2428741db92fe023c4be8981122217ec152823f131207a40f1875f12f61a2c40b83a1024a19b42ca81db12f6205c416844106fa17f20edc7b303b6186a0e6c5cd146502863cb87f309c225ec04a81e301ee0dbc4c08797027a17ec20e81cd038201ac330812501420a2c2c086b4847f1ba441c408f849e0934123897f05f60bd418083090e3e1bdc15180930cd60cac1d7897b01ee023c0f1806300a6158c24f8369130e26042fd89130746107411f85150fba2544147840f05ae1bbc15587d50ac108fe4bf897b03c61eec11f886d0faa236c4e44563812619ac19583af12fe024c335832b0a06) (ReplayFast.packedGroup 6 0x14de22f85050eed09262e28248866b248c19a4515930e09fc53f44cb930225344ac4449922220b44108299144e054221ac4350ed90d7e4c5835f089110864c185ef0d3a132a1fcc6730a6d09ae4c58291086e0fe2009c6ff0f5609aa008c9b90842262a006c013001a00444c585670a290b1e43e82c68b871b2413b45b9847a10dc1d345a58e421cbc3b845a380a2123a2cec50312d916664c58a11148a277a2cbc58b0f5d1326039856687db260434985a286e70fb41f184c8831b06341b940299ad21bcc01445938e26286a0fec50303f9139645d86c909c911461fa89f108a116160b2899289df1fec277457d867a205c1fb445588aa0cda2bbc4b906cd0cde20d8576838f0f1419b40619306023403081c68aef09fc340457388aa25fa01bc03712f900fe416803e8ad71b0436189bf1991159613982950b49003e19c80950432003a1d6c3d10759158e06f80fa8aab192c2d585548ac3140c3044557884e15562c288d48aa31b444408414871b0e743c0847f07191426290892a88f31ba44bd850908f209da2a3c4b9089d150618287ea871710dc1c5452f802a1efa296c69f0dc508be488882d08b9007600e8019045d14962198a7089c31bfc2704515931610dc394838a8a2721d452188728a0f261434e867a8a031b7c362867c8827300460b4137997a1234473406f826e104a030c06100de0b5a27ec12913021a2451684b90b1e195227dc58f0d8d13de2b3822489eb09ec3d044f3898a14ca276c9810bf624e21e7ccf31a0632a42468cb119ba331432483ce895f15ac1eb44a981da1fdc38e83050fcd121e04b808d09ee260a23ec78710f511b6384859c88cf15444bd41c183821c5a231c7090b2d08be2238209045d11764a0841b0cbd115609d819900d507064c1808d038226044a0841b12bd065e2448196806f00dc0ce817687af1a241eb444b8ff612a21d0c3a112f911063f88996886b06143bb442f92fa12042ee441f930217ec2d4441d8342179c4be42e98e120ba220ac869142e2192207c7e5147a1f8a17ec7fb05f90d365ef834c8817172c2aa4409924614bc51485988803236c34a43f3865e1a3a1efc94107bd034e4c089870f2e244c06943eb930e111c26443d7897e29621e3c4bf05310ee64be85c3119e16442f443af92f6011c52742e98ff60ba41d78a3d0fc90ede229895c875f1c2428343a983460d720bac03d0bb205d21d2c97f033a255a1d1c6ff08c50e8624085de840b1c4c4a44201840208121cfc9850b8a13b21cdc98707231014476407b930e01ec47b438d944e1d22102c2050b5106f62a08455037a0a621b7c6d9041e1e1c41688628193331440280c919a50d5e5ef898117fa102c5fa8331943213f2014cd6d00510bf627a87e484830c143cd416982d209044704193931620b44ee406b92fe064c4d8819480bf017c03581c2858b09dc373867c8227131430e40a7814e044c08c89948547205c37f8a2a851b213c429428784fe155a142c981064a048448f88cb122d0a0e02380fa85030cac192427d944e1d32127c3bd07822652121c981097e24120cbc781087104ae14384371151048e3058298819320142f6878519a1030e06180c90569041e4bd841b012a078c2c080f300da0a2a07bc10b015d039e4a08a0281b7140c40a892681a7261c28187f70d12131450f86468013237c00440b3902e151a03cc1e300a2065a034c28d088d012625c8a5880132074004403b8f8a1d3a01ac6ef0dda26f2017c33106b100864c380210a1a26042f785fb0ba2260a010c8a7130e0084141827b12b900862e2897f12fa29541d8837d130e008422388a5113e229c2e685cb006a17144bf897d14aa0ec41be89870042229445385cd0b9600bc229898b080a039c476402f930e111c3a288ed041a23bc06686dd005d00d601a88ed041a25d43fe83170642226c36c8747007605cc2ca8049130203fc52b86890a4a19fa024ca4d12f5011620a8a68806b15c42028242805f02cc14540218b8a25f41d88987114a29544bf85cd0b96067451a80dd03ae07544c0812b005e17ec2298745004201140238079050a25ec18b836f0a220d2403481d91306048c21a83c1066207a438a4021806a22944c385c512fe260401785fb0b9a172c229874512fa295451a819d0042140c06d804903b209ec03481e90782110a024c1010a0627144bd40358b8a25fc4c0802f0bf625f452a83b1033a03740958987146a229445385cd0b9600d413e827b04fe0a0402485cd0b96114c45285fb12fe1a5c05080cb130501262578806806b00d44bf819d00ce261c229874503aa075c02481e903b2262428986c88093114c4c3897f0886041c1e082f312ea0dbc36c8207100200041518806805f17144bf8981130e25f401a802f14aa28d40ce898b049e09fc20280490042040407b897a8093261c4c5840504fe17144be8035005e25fc4c0824f14aa0ec40ce80dd025628d434b80d30b36012424780f710360b144bd40d3930e262c202827f0b8a25f401a802f12fe26041278a550762067406e812b146a228445380d300a60114023897b0a22205c0ec876d0d3a1bbc4c185d107e206b41d289ae81a717144be897f14aa28d407385c512fa261c01a802f1302093c4c3898b080a09fc2e2897d14aa0ec44bf819d01ba04ac01a802f146a03dc4bd80d301f6))))) (q (q (q (ReplayFast.packedGroup 6 0x18dc422823502ba1e343e9814f11060c9419584bf0532000c21a83eb0e1e15c40fd85a881cf07ec22940018002236c23640078ff6140c0f480530656113c29980c701aa14ec07d40018002261c28180070e32128c3214007800208d40b381e900a61bfc46d8903027e1fec0ae85030d120c940a6841f097e12e413e878d0b1e220c26985a910ee25042b8876104d61f92000c00111b611b2000c0530d1207a4281823502ba001c00083411086261c192832b097e12e4073819d0332066c38c8a2f07d6190c1b9857107b6100c1ff86d90b5205440fd81390302093c0e4869d12f60cb4036413982ce140c0f48053144204e44bb889f012e0234045848304a6260a09cc15d04ee014c38788a10d8e122432e862081cf014c0f4823502ba1a24003800102ce0e4c22140079316064c22981fb0c8d00060f4823502ba140c1da8167130e1a24192832b097e12e4324878d01ce014c0f4823502ba140c344832509721e341958649097e0ed40b3898705c21c64481848f088604fc46d83c1077a001c10182b30db20004112800302e21224223897b013e18dc09c89830d321a7c1f6817f0fe21ffc269858710c905fe2958039133605fc0eb824a844b1e340a78a1505321e1c4a082630b1e054443b85bd10ca09ac48c891f0eba1d84114825508821f92073c64305721b6410485710b5205440fd865b0e2e057413b898707fe100c3c683b502ce140c38780e7078608943b587690eb616e41ec87e51352147c22840e78dd2066c0b3805301ce236c12786610d3a11f44bd86210116042430040e783d2014c51088a10d8e039c21a84890cb919864c1841b011a109c4d4465d867a01b232dc59502ba1e340298903091e04fc46d86c702e20fb62e981fb01ba09dc387852b0d9a1f5c31040018c8e07ec000400782ba0c9425c878d097e15c420185a907da0bcc2ca81fb0b1e001c06e82770e1e1b1c3748171086a21dc29582650ffd128e3fd86d90945195e14082b8888b0cec1968a0c829b0c9425f832b0ff6210c4c381e900a61bfc13e814d0b1e16a42b882b505721b6438c874d120611143ab813f0c0519264c3820f080a0ad220fc9110d1213b420f84bf0b1e09f2323c41f1221190e344861b11d215c430e463992f6029445e44bb86ce19c425d40fd818203f41694631848e263a270c7fb08a61382316c7a305f918ae21b83ee8c4f2ff429a443d92f60ccc21e46218dd210d230dc2bd12ea0adc19588090d1214a21bec97d07620df2306c33d102e20444b7858080931a2402442fb8e3e0cf417d87e08227262c31f85ad02262602279c68909e5182613b87a50dd61c12169c2d313ce0b62136c1e904d90e464be898707620df41c842fd8ff60bf22f9c6e91071021e39d83be810b021c04281788bdb1dbc4c5416f82de25fa2f4c64306b219022c2c9ff0bce16122e0c64f0b82179e4df8cc48743164448f88cd13d90a0e4be88cf074104064bd8101050515164c383050a8917960ea817c87a30f443168ba5075917263288324831b06344bf453597be260451885350c0e2fd42dd43f58d1a28121d4c57112220fd21bfc37f12fd00661978019042e13d21bfc2e305be0ea2175c97b03c6252a173c19d03320fca137c71705ce0bac4f541ed83da270c33d426d80a20dfa134c6d50fe61d3a133c26d04d2099c13784a5007d03be077862d174a1e2a2e2c3d30a5e1ae420985ec88ab11544bf41f98cba07d40fc8665132e141433745558c9a15522e0ccdf0c91168e66f89ee8b0b337c313456b99ba27ba2b0c9b30ad5155e4d98cca8a9b24942b543cb982a0f2a29acc150be50db61b68bee80170db400540b7816e2fb2297c0b717dd0f4e05b800a87a30f441e9450187a214d2077c0ef07a50d36280827686030c041a642c58e1e0b120f3c33b03cd0cd619a89868a4b16144bf44fd8b4625fa1fcc3f90ba1052e0a584fc87170e2c4c544878ac226121e2c3c50a4911d613d852e88a3022c24341758b2a05d21cfc95f13150dd628184bc86d7247c4c841cb9056072a1aaca231315032e065898a849309244c242979316106c0d6829708a10d4e228898a803b085c00e42a9828a0aa2198c8130f4a1fb217ec6ff08e90a8e2818c1f0546262c17e8355163a03bc29a80b706a617bc1cf833086ab307c1a48353174a0db21a9c5e50c110bf62ab83550d120dac0778b1b0b820dd41cf85c50bee19c42a5854d05fa1f7c1a982310632223a2e2c5c5079917061b580ef16360e7c2fc86890b8217dc2a68a748b8317141e64557963a03bc1b54319886e0c621bac1290296276a151c83d06620dd42e485c10b8a0a8c2ab43758662230438488db11650cc65d2836d06aa179460f8375114617a419885e6876f1c241db42a388a60a8a2abcc21174a0db458e855701de0dd41b588a317de2f7c260460986ea17a445145ed91460dd22f4cbef120d179e5f78beb0a2d104e4c18bf30c0e104a2f2c00b17de1ae2065c83d0195155e00586b917be2fb222ec82d08b9026e4bd80b50666260c20d80950fd2026c496406d92f6022c03680f2834b1a5c0d244338ff6140c207441988be265c46b877686b325fc0f4813f1289079e0f3841908660d62106c20d130d10961be842484fb109c13e8556841b0b7c10645df87820cec1ac45d987820d62297c3170a5d0e064bd80510701) (ReplayFast.packedGroup 6 0x1934426897b0f0e001438b84d300ba018c42186010b72249a05dc0ad0c4a094a056c9830836019203bc5710c3a0ed44e78983027a02b44c1841b011a295c03b81c504760f841f183a6815b1c5c002825514b101664c3820f080a0af201fc987000e1c64000815f02ae1a24488803f1342114c2c5805904121b4c1b7405991d202b201fc6890002055c4c380070e320164488815f106600fc46d818101761b641048717054e1e1c3a188688177261c38c81e9057a23a41f384ed144a08cc00281c0807f00044c380070e321a240ab89cf106624440298605033206740af8503144202ec1048717054e1e1c1b7858b08a600fc4fc89411306023418640bb9222181433983b5057a23a41f280ad074e16e422987b905f62714083898280b324444c3820f11c60af432a8405015a215422985ec800f001c46d846c800f00040af848502ae261c0f4805302ca0ed4481813f00b2262c0c98911105a114c152858b0b7e02141fa84cb06560dbc15d8007056501660f4805302ca110c46d8903027e0ed4000815f090a1a2402c832b046a17544a68a050cfe094c4c1809f87260e5c454406f90a2217431588770ec2249a02cc1e900a6236c481813f0002057c0ab823500b212fc25c87870f1a21dc374836680b307a4029890302ca0ed4000848502fe016411a85d502f201c40428649026204cc0a18141083604d4110894d027e261c2818689059619fc15c8203052e0d4c11382df043609cc0da80f505a205a419e82ff124d01660f4805302ca240c09f83b5000212140ab85f3122201642ea83f509720d9a02cc689045209dc25c8a050b22186201bc32b0ae2296c0738654800300044c58911046a26843d587ad06cd009e4c5839f0c1e1eb437a400785c2111c01b86f902320d84098806f0821000600088db08d9000e01c8058800300043448003000e000c0008227130e03d438c809f0ae2101411a80270c2623a436c80f6804f05744c385710e3206640ce83b502ca089c2818689051216542e9811501b1001e013800700fe15c405d40d9930e28bc52b80d881eb140c0f48053120604fc46d88110dda280c3e4893b0f9e211411a815d0f1a1f4c3ff870b0fd9000e000898701ea05940008227130e140c3448003013e15c411a815d029e0cac14485950ba604520a7c235130e000c04f84050ae21c640cc819d076a05940008503145e0aec52b86d901b2184c07b40f5804e15c420280bb8d121fec28186ff017612fc25c861304fa087c2fe878d02ba08d205dc2110a6607d413e40278d12001c3fd8165130e140c0f4805305720ad438c86d9120604fc46d86ff0e9a0e742d587570eb2260c49387ed0c6e10dc00a81d1088e075c1f880f5114a0d2c301872909b202ec013411581c614a429887f102e214ec0fa8a53072a0014248871703d6018c2bd40e381c6258a081c199033a25ec222810681ef227c4f640d981ba1a2414485310b2a174c07f80d912f602bc2a4845081bb14ec07b808b12f5027e4c387190002089c281868905720af435e832b041214a429887170fe205c429d81f5021615ec2bf8235092e05741ca4003874208d40ae816503d2014c46d8903027e0ed400089870a061a2432480030ae20b2c25f84b90c261e3404f88db027e05743c6814f130e15c40b2868900a6092c3748366813f23a436c815110c61b1c0c2848912f60c2c4c1841b012a1c4c4d440038c9208d40ae816503d2014c46d8903027e0ed40008227130e140c34482b505721b6408184bf0972184c30a878d13da053c0a888630bae0a64001817107d6027c31b80dd13062634295410382ba05940f4805308860ef41e085030d1206bc21682f30592040c0b28637039e111c0f88115089d040e4c1869d0ca225ec0f88103022214c20d7c16503d2014c46d8903027e140c34481af076a0b0c452814e835f19544fa8919114a05740b281e900a6110c1de83c111b6240c09f83b50a061a240a7836905ca1b640ae816503d2014c46d8903027e0ed42818689059200dc112890302ca18dc07a81af088e07c408a844e86d30bcc10e853102e214ec0fa884d072a26ac24a826309b60da21d0c689000d0c2e11385030d3e1abc18587ff0eba1d8418c87e48617089c28186890d3e18a4119887902e21ffc29542cb91b60a24161882b029d08964c1869f0742089c0a7884d0d5e1f040b881850ec20892164c2270152075429485310fe205c429d81f50af60e5424b857e858716542c88a1701ba296412ac17114a500de01b842884a718a442686e51405092e0f486af10ee260c2878637119108a64188920844b1fc433741d783c203d2000c68900021fec27283250aee08d20bfc165091d0536481813f11b60bf437681398f92280a03fc7fb130e140c0f48053080a124c15a82c305960b2438c82070e1210cc11a816702ba172c0ca833112f603c4329830b00fe1bea000c1390002261c28181e90d12014c0bf816702ba172c3d2882b029a1c6432186d9064a12e4385896106cd05364158503032a236c09f87d3029a12e42a987cd0f9e21c20bfc139105610020a6c82b0e160d9c458885912c104e6344898702721c6428186430cae15c436c8001064a16a425c858b046a05743d282770f1a1c2c4b04139800205940f48053091e204437688db120604fc281868913ee280c4c187c90f9e)) (q (ReplayFast.packedGroup 6 0x5aa03bc7090e0e23d425c814b051a0c9c1428a6101b61a8421e405f9306023452b805f015d01c63448503007e006c0c089870e32236c3fd800102be00bc15c82bd0e2e0cac00281ff08da01bc426832480df260c20d8005065607a402986ff0c1a1f9421b8015010e25ec29d8a5900fa0c943948a24807f006c46d80070002000c24087fb02be12140ab89870a0607a43448053032a04fc01f8571080a11b437f8067064a01bc1de83ff080615c4344828907ea08442ca88c3070e0e240be88d502a6297c0ea80cf049e0264479846480df094c4c1403f807e236c2364067897e12e43c3878d09f617f202ec94d0cfd0166029853b12f6224408782ea807f07a40298007032a04fc00d88db0002000c24087fb02be12140ab868902fe1bfc1b580670d3a1a6434f8253072a124419f805d0002057c02981e9000e065409f801b11b6055c24280030902140c03382530d3a1a243fd802f07621f2c02c8085129a0a2c2d4867f007e238a02ec05d142e246422f806f0dfe231442b807112fe25f40d085ea80e3141412185bd0f3d01be01d86d9056a0cac192405d8d120174195832480bb1a2415986d900ba0c92033c0070a06260c02c809f0782001c4c385030d12019c36c86c90da20af415a82e105ba0cac1fa8385070e15645098a5f0b2a1792033c8db00ba1bfc003868907ea230c1c2838700760fc441e8285031e099a02ec4bf09721e340a886c680b3236c4c38689076225340bc8363056a0cac1fa89f500dd00fe0f48053000e06540008003090212141d8817900e202140a0814904f2057c0ab8395092a101c4bd834100360ef41e0817f027e261c281868905ba09d403389b5021a043c17983d714b20124216832b0c2a16b403f84d70c8100be4c382e3007e0ae200dc73f0d1207a40298007088600040af805d0ae2006c38b800500ee07a402980070886006c38b8005130e01742b880030ff61a24281818b00aa0dac38c818d0002057c09e802f0db207fc02c402f857623a452f80d5018e03ec01783a280ef260c3c78122805f106c21b802f002a23cc506401b930e01740f48053000e110c00d800080c7100c0cd819f12f6038c50680450862177a02ec6890a06000c0f48053000e110c0c58055130e1c643fd800102be0ae415e832b0db200fc38b800503fe018c3fd836b03d2014c0c685030d12106c09e860d124e10dc00a83bf12f614ec02c83a900ba2962031c983109a0c9202ec07d0e51016620d860d0a06249c21b8015077e25ec34d86a10dfe1fec19388bb10561d6c3ab877d10d221fc20c403f865607a4029807b00ba018c52c853b007d01564c38719033a1fec0f480530926238c202839b0f96296438b853b0216017401fc97b01e61bfc448400782ce08d2001c03f11b601dc0038055030200fc4c389cf03320674000815f03d21a2402c8571000615c446d815f0a061a2415380a70f1e28e414c40a7854e15c40c088db0e32273c0cf815f02ae07a40298983083602340e181c903a607842d4832503f6163c25c8523053215e44f0834d1162040c16b88c302ea152408f80a706521f92001c717145e001419582550512084430e89d70b2a176c14c8227144a198c4c1866507ba070c04a897b0d42000a02cc987000e1c6402a818103d21a2415c82bd00b2082438b86570c4a02b203bc98b06aa1eac3d685f080ab001c4e7800102ae014c510805513160d543d587ad08a60d9c25b405580a6001c4e78a21007e261c38c8199033a00040af868900b215c400d8717145e001419582550512084430e89d70b2a176c14c82271306199402a809512f61a8400140559306106c41582d511b6216c2c9400390560cac281871311b6164c111866700061fc402a401b880607a402989cf14421c640cd819f00ee260c34e897b01c6283402281e70676006c174837880ef0a9c0af841b011a1e1c415830d11b61f4a02cc987000e1c6402c800102be140c0f4868900a60ae415e86d904121c5c153824500ba018c03b869d12f603cc3008333124d01de4c1841b038a1e1c41581e1082a0c3444b87d2807f261c00387190002057c0ab81e90d12014c01f898b00ee1b64104871701b2236c0c083c10176283407185710d3a0a9c28186891306106c04681c30392074c0f085a9064a1c4c0fd858f0972198445282c481b3001c4c3807704121c5c15386d90e3200fc4c58059139e00040af85030d12014c510878701b215c432b80dd1316106c1a981e11056227c20a40dd930618a441584d281b3001c4c3807704121c5c153800102be1c6401f898b00b2273c3c3805314421b640ab850301ce0abc06c84b90f1a054443182990b1609dc37088db10ed03664c381e900a606341da86890c3a295c06e80d90d3a25ec07f8a5881cf001c4c3807704121c5c153800102be1c6401f898b00b2273c3c3805314421b6428186890572195c19582110532039c4c5841b06a60784415889f0905039e4c186291056134a071c97b0116042419680f2817707a415c80bb0cad03664c1841b027a02340e283e1035a0dcc11d83a680ef261c0038719007e262c4e7800102be140c0f48689057a0aec4748571051218742ca85db01c601dc46d818101b2001452f40d981761c5a03bc9cf0d120a242ed859501c615c430e83b502be140c0f480531442063403b869d0c52) (q (ReplayFast.packedGroup 6 0x180408584b0800700e401e81fc8003261c000801104f61c244ae40018e121a2428180011012261c001831700be0be4178801b00a6001400f853b0a56055c19885cb046900165d2800b1156261c0008003062e2c1c2808bad10960db435c86890a062024189805f19520c5417c82f7061e0bd4178801b0e32273c0cd819f0332067424e8cf300a6340c00286890a06017c029802f0e32273c0cc819d0a061a24029853b0d3a152451580490a56260c3d58157090a13d420b8277004a0b5c152808d012600d438b40059316369402282d705b600142a588fd0a761a742a484a116360f24295898317ea241c2288b910d5212141f980930d7e1c5c24685a106022ff40128cbd0d9e08541e58273005a28ec040800d0db6360c1e74005930e1c64178819b033e0c54187898b008a0b6c17c82f703d20de444c871713060014060884d006e1cfa00fc1e912f60de444c80fb014a1c5c4c18005127e007a01bc98b130e0c3c2ec8a0d05020ada01ac21504e500be0f4897b06f2226407d80a50e2e0014020801f8622007c14c40038e12000c39f401f8ade0f5a001c02f1316006c0cc819d000220242818053081e1f9419e854904ca041c4c1869900060b043b28761006d000e00d819d00a6140c00088090fca0cf4017898b081e06642a4810713061a6434481e9003e017c132803f059e046c08e800309720124294845904a212140b985950ec2016433f40038002014c0f488090036000c017898b0a06103c3f2854904ca007c0ce833d0332041c4c18699007e047408b811b059e261c344805f12ba1c644e780350db2140c3f28689004e1d943b0880b00760c8c45b889d0b2a1b8c4cb887b04be16a202cc84d0c52189429688870a2500fe19e8987033206744bd810713061c640cd819f008a1a8c46d880b006f0dac41584a710f500d634c82650a921a2415b861b006a0cac0ab8485090229641ca817304a212542ca843b0cfe0d94314862504621ba441f402f8002202428184f109de00ba01ac689056e186c1958485090205cc2ca8654805f0d9c11a4003930e006c00088090a061a2418e831f000600bc46d846c805f066c0cf898b008a261c38c8199033a07a4029840f0fca00bc19e854913060b6c036871701c200dc21889eb141a00d41f540378336067c4c58045130e1c640cc819d0bb227ac50683eb006b10ac19585c8800700040018986805f103c3f2833d0a9225ca00dc01b11b611b200fc0d10ac5006e0f4805302ca110c1cb803f0002261c00d86890a06202418b805f05f20bd4178805303d205fc37f816508860ef41e088db120604fc00f86890a06202418b805f05f20bc402981e911b6240c09f883d005e1a242818809062e017c17c82f103d2014c46d8903027e226401b83b1107a0be418b82f100a607a40bf86ff02ca236c481813f1012140c344863700b6140c31682f9062e0bc437f813f10121a24377803509ea0a7c150808300b21a1424584e1090a16242c1405b893621c412c826311321a6c29d85491456137429588f108be1cc448b40378a76122c52c891100cd00be4c1869d126e08cc02d897a803f018c4c1869d0d321a7c4bd80fb014a27ec0a6836b04a6117c31f894100ca1ddc29b87db118a21f4422874900de21ea00dc03f0002261c281805303d205fc481813f11b600dc06d86ff10121a24493802706d61d844058a03128200bc4c584cf00e207a4493833d10120e8c4bd86ff02ca110c1de83c10c6e0254175810702aa006c3068089003e0ecc08e89a302ed01c64c186991262129c29b887b118a210c01d87490b5a0a340ab815f00cd01be0ab878c80cb0c5418b82f10dde1a8c14d88ad04d6044408680a9070a268c21440639316017c0f48053096a226429d848b0a56296403384850ae204ac01282970acd017e0b88a36805f249c3b08a03067a0e8c029882d126e00bc0aa898280b7029431f403f8002261c190831300a607a446d8903027e2024281882b005d00de3768139089500be06d892706d61d842848876803707a431b801a804f1d4c3ac87e4803711943f2897b012a18044368447021a0bca001c3130a0620241c187ad0f560d9c11a40018002055c0af801b000615c44c586891342114c423802f130e014c0008157090a057c240801b0006009c38c898b0d12124c01b8234805f162c2fe88810a1d009e2b8898b000e1fec0f48689032a236c09f89a108a61eac3d688470c2e197c131836b0b1600fc195806706b60d840bc40038036262c00187fb130e140c344802f004e1c6438b82bd0f961b6445d83551066063a013c8db08da07a40298007032a04fc46d801b1316000424087fb02be12140ab868906d624444168193004e114c131858b007e0cac03382b306b60d8c0bc4055931620b41cf403f87ea188c46183b10242016c433887d03f1006e000815f130e07a4344805311b600fc038857100361a74305878f0532001438b806308d9006e03885710d12140c001803f0036236c3fd800102be055c0f48053130601dc4c189870ae2066402a818111b61fec0f4805307860f0437f805f0dfe260c20d818103d20abc032871700de18341a58a1d049a1f9202fc05f097e019c1008299084e137c2f0810280bf260c20d898707fe100c14483250b16260c4c387190336067c02f871701ae18343f287ed0f4a) (ReplayFast.packedGroup 6 0x21241198299054e0f5c0ee87170bd2085c4a082da80af25ec19c80510d3e07a428183790c721c5c10b82db128218fc43c8233110a1ffc00e8848809f01c44c185030e7e0204027829504b60a7438d806c809f1cfc03289830ad205941e185030d12015c06789870ba2166c25a850d0e5210c421680a1009e0dfc045852480e31cfc4c185690836140c344825b00ae0384281825b105625f439f8689113e03644c38071065e11ca038c73f130615a420d81650a061a2422a81e900e228242b8808e81c307845048571011d037638d871d00d903663fb84b10f52157c3c3840881af09cc2b38127024901b64538a2d0469015e4c1841b12f60e04028833903c6003c036805681ab0ce459889c701d61c5c10b82d281a320343f787e4818f340c06340c9883606b40d9856480d715cc035819d0191033e288868909621fdc05e84a90a7a14e40ed86ad0b9a13e2064c26f0525015e4bd809503c6106c2c081070e2e04ec07480570a1a05844a740c78d66342c2b585e70b45031609781450b9a207a060c7130181002e00588bc81872fd465e8d03007e16ec65880c9198a168c68586b280c3018405ec5f70b9608d204ec09503c6106c074809d025a06b41a3837080c3140c3448713040a1fdc05e80ed12f6224428685ef0c1a078c04a806101d20a2c02383af02aa12c2060c2350b9602f205fc7010c3e246c45b877f0416149a05ec23514d6173418240bb930e248c26286890a0608d43fb84b10b9617340c3854503ee056c11c409f997a20ec04f408d917617342e58713060a09042a08269106a1d543824083811a0b8c4bb407b8b96173422985730a0617ec22a8083067a025c4d680a30e15006618b827b05ce06740cc83df00f60062057c2d514f902b621c8773067a24f2021c967121624342fd85a700861c0a008c011050d02a66598cc51211029e364857680330064145408b811606dc4bb40a58566030c06287d0813f1234327409991f60f42049c3450bfd022e0d981b5031902263fc836a810f14442834085805600a2041c27f088e25da03ec237109a1a742f78421098e11f426688dc80ef234c45a82c6804b00ac0124075806213da037c8db08c5019e3c9836b094d018e03f840b02521ee202dc24701f1000e281800280b320c42cb40038006000434483cd0cf605742fc8a2d09ce1b2a01ec30508c1000e2818003131617ec00086890cf500d66ba8d77007a11a2001c5030005006e18b880f048e2972001c0031306000445e4003806a106c02c85fb130e1cfc001843704fe17e4043848b0f1a14341a98083145a1b2437487a7069617dc12b83a91402006c02987fb002a018c411808f071e01f403a806680b30004344867a806b1cfc00184370d12261c13f800100a625ec03b80bd017e159c3d3867a80071fec5318002805f138c29a40038d121cfc0438003130e09fc4bd81e3012a1fec029803500b20dd419e857d005e016a00dc0890836261c13f873f086e021c34480010006022c3fd83c300a613ac00d82e7091620ac03780850bee1822045c43712f60e0405e80bf0ace1e9c33d40898ed20dd2043c73f130e0004344807107f101de4bd833300ed00f64498895095d000e0b781650005006e344897d0902233c2c8842f007a107404386d11102154400d885e810f1a241e38a6e810b1a2433d406f8bf20004037408392fa0ee42c8815880ff072c2f9836680df140c037854f02ba0012026c073009901de4bd81e3113100fe5fa803e80e3143433d406f8bee172c2a74001800219c40e54067893e159a032c247086e209a031c8430d1208f446d84350eee1dec39987350e5610544418787097e07bc537807d099225ea02fc92b045600da02dc82b11761544344805f0a560f5c024892b02ae0a6420a84c30b8501663848432808b0fc411783fa808332c400f403f8d52189a01ec18302be177201bc87d10fe1484211836a806b25f42c8844c805f25ec04a8637075e041a013c9d91396009648e8028803f155c2e04001800225f428186890559000e001897c8037210c454400b8c7618d4501400785d610c4216897b04fe25c417082dd0346110c0ca824f0276043408340058f4a0bf2001c5910505000638480010fee140c02980250006004400f825b0fc60cf42a4830312f602941bd835e8007000400185490a860dec00d40038002166439f80010a060094001802f0006009c21b80010fee140c4bd889100a607a4334800b004a0e5424c86ab000e1a241a083b1006a099400286990eca1d643b0880b006e0e6400a830906b20294078846b00b2044a01bc4c5074e039436c8969007500d63fb85030fda1e543cc8367046900be36a88bb007600bc3ac8460805f248c3cc83050af2283a013c0010cd2140c3fb800b098a00941ca84990d5625ec448868900a622e43f2899f04ca001434c858d004e202c48d88b7077600ec3da860a804b057411a400593061a940aa822b0961000e00087f70a0625ec4488007001613140f4868900a6000c1da8669005e00cc1f48319086e08f42b3847b096229941d3839501ca125411f8407046a24042e586cb060a0d9c23084bb06a200141288761012e135407e8059004900be28188b9028e1e541b38234804b1c5c02e401f80221fb200dc7f70a061fb43ca8710801705c40af84f2800b25ec0f4808b07ee)))) (q (q (ReplayFast.packedGroup 6 0x34741cb88db13b22e9448e878b0052272c18d80a906ee16ec5f9800b0836078c00f86a2804f04dc2ab831b018e009a01ec5ef002e030201dc4a70ec500ce39f8007006617bc0108234806f2e4458e80ef17be2fa460f8357146100d607786a9174a1e2a019c5ef002e0302012c9010d9612aa00bc73f12f6262c0038319066602d421b829100060aa400b840b006a102c2f788bb0d121c2434c869f0066236c45d882b0dd21b2443d803b10fa21fc012403384ee12e43fd8032806b22f4158851b0a32139200bc983002e078c06f809b0f7d00ce2aa8324804b108c1b5845e804709ec19785690ae61a02003c007131617ec11a81930f5a1eac1b3401f8b6e01a2003c9d10a061a243fd8023000e000c05e82a909c201244c18062800f009400f86ff0a06001c019873f000e009400f86ff0ff6140c44880370ff6140c39f8007004a1a240dd84870d3e017c01a40379306106c04a89e300061bbc04486ff0ff6140c46d81cb006a1db401b892a806725ec41b87b7102e1e1c001803e8047261c25884c5030e00cc01185fb01a5008e39f834100861fec4c3859d0e7a1cd400f86fd0d12140c262818708f612c437f873f017a236c011803d133e173c19e843709a212cc00187a704ee1dcc33d86ad0dde07a404b82d9075e0bba021c73f130e010c39f850308f61bfc21b80bd133d010e344850309620d0437e87a70cf608ac11a88db0ff613140c3847b017a227c4528669007a173c365880b102a12ec4b581dd07e2084c4c1864b017d00ce4c384c50ff600cc19a81f70f0d00be5ef802e807f20ac21c87330e56105201bc8150a4100d644f88a5082a1a24364873d0a8e0d9a003c6ff0e7e001c1a484710c56260a003c73f12fa25ec3fd801f0dfe140c4488007090e17bc2da8689037600941da827f02ca227c45280350e7e1a2428181bb114a007c46d897d0ff61bfc24381e900021a7c2f785b5004a0ed413f8165086e0e5c3f285b710160224033887b0dd20d9c25c844f030e12141198a4900a21a8a01ac4cf011200d423f8189030e029c3a8403591b6000434f823300a1009624e801f197a2c1c2808ba5175a0264297897d11562e441d686a90a2e0f4c35c8c1f11460ff424686cf0dfe1cfc6818ca9147627fc36d80250692205c01f8cb10006331421c88050efa1dfc06380350be6002402340358a0620dc00f86ff102e1cfc2388437000610e43bd899d0692260c5fa849d183e340c1f78d5b17be0f542dd8377068a0984206891d1b4a140c41b8035017a0aa40118cf30bfe0212012c025006e1cfc00185f311b6169c2fd85030b6a24dc11a8689095a1bfc3fd80bd03220aa444f88a5057e114c42480430146115c138863309d2222443c40378092260a012c7fb003e1bfc281897b11221274681848d197a2c1c2808ba5175a0264297897d11562e441d686a90a2e0f4c35c8c1f11460ff43678ca9147627fc36d86890e7e369401287fb0dfe140c4bd8891090e00dc31a863b00b900de39f897d0ff6007c37f8503090e1a7c6d2849d1a06123465e8b070a022e945d680990a5e22ac5c883ad0d52145c1e986b9183e228c1fe86cf195228ec4ff86db04fe2fcc4ad8cb1198a201406380370e7e25f41d884050682121c34f800103d217bc28185b50d1206ec4bd827f003e1bfc3fd81651202236c44f88490112155402884cf00960e5c2db404b8e7e25f41d887fb0dfe140c0b2826b0fca202c033887b0d461d540278a48806f356c044838d07aa14746ad85ef0b6a2c744bd849d0d122c1c60f8d031202236c11b805719e60c6c206891d005200ac2ff83450b8e2ccc2d98037055616c443d894100b21a8a012c98317ea00fc20d809519622f7c4f18cc50006030c2dd86ef100a001c6ad808907aa1bfc3fd838d0a3a356c46d81cb113e22943b68551102a267402b837719e60c6c1a2840d0bfe0092024c41b0ff6007c37f850312f6224404a89e30dde1cfc00185f311b6116c056880b102a1dfc023c5fb046a1a242568503017a064415488a506ce114c024822b0ce9001e4c1841b12f602544f1827f12e2078c0b284050762174425a8007008e012c22387290156027202ec41b12f602544f186ef11b6280a02cc9d5088d015e49181630c5d014646d85ef0dfe1fec4be85030d12250429f84bf03de0f5c0fb856d0d22121435d805d14ce117c0d08076809f12143a4401f93a21cfc1e1868912fa059400f898b0bf612b40f483a5131617ec2cc89870d1212b40f48235017a20f42e68453019619644c189410ae60fcc1db4033930e05b426280590b9d007e39f897d02ca0f0c34480bd01ba007c2fd84ad046a07a42e6889f074a114c0198631076d00ce48885f511d615d44c18941017615cc1f9807a803f25f46d2804f017a2c1c2808ba5175a0264297897d11562e441d686a90a2e0f4c35c8c1f11460ff439f81650786140c3448d030c0e17bc04381bb117a16d448081ed12f62c7445085cd113e229c0f4813f00a20ce427e85b704b6062c0d082ed020e2fcc4ad8561003e25f439f869f00ca140c25e87631016019a00fcd5b0a3a167c05d844700ae03542e38cb30aae161436d806d003e25ec19c8051086e00cc1f484f6803f34944cf861119e6007c6858d1d13b2247401489cb063624245ef834e80db06842cf85ef0e7e0f0c28187fb0aa2) (ReplayFast.packedGroup 5 0x6e4be8027130e00bc0058029001a205c1ba400d800e1cfc4c5841b04fe059419781b1001a008c00d80c9006100ae1d9821c801f106c13f8999001e1c64015403186960e2a014c983001600bc4c58027130e1cfc28880170006022437f802904fe001c39f88c7102e1a74288800300b6119c41588db0816031423c887a80530e8c06889830bde14442da88c700ce205c23b80890d3a20ac46d840b018a22ec014807d0d921c941b384cd117e06e42ad402f801600bc39f402b87860594015804c805f262c21b8511102e249a015c13d00f100a641588a1082a07cc03340278016069c3f988170a221bfc3f6879900dd00960d681ab083603242b281c7036606d40354017802e1cfc003800b004e262c00b898704fe001c202820d0e7e25f40b2837d001610dc28883a30ffa22bc44d802513060fe4010846e804f262c4c3827f096a260c1a087a7004211da012c5ef0d3a076200bc00b040a1cfc4c5800b002e0d0414887a70e7e14442ae87990d12009200fc5bb00560ddc0494017886e1bfc4a4400b8e7e25f44c5800712f6002c4c18a070ece106c04a801f130e01cc00b803100720ed4190823b04e6097437f878311b6000c05640178e7e001c4c5897b0016281c4c181e3003e261c039802917222c743b38c1f002e34944be88ab004d00a64c3827f12f625f40b283b106fa10141068425100e081c28a8a35033a040406680a4803f001c005898312f6262c20d8a07002e1cfc00f8031052a018200fc08d0395002e01a8033002e34945c88b1d000e25ec4be88ab183e002c00b80350066007c6928b9111f22c74077852f12f61cfc4be88ab1316001c60f8d030ece2fcc2e28413114600a403a80b1012209b44bc40298a3a356c4c3849d19e6181c58e80ef1b4a307c654854d174a00b43c586db0d5200bc3088cb10082342c68e89d9123a00a44e5831b0bc60ddc5ef85ba8017009c1518c1f172223e4077852f17be13044518be911b632f428e8d5b1316261c13f849d19e6181c6928da51a0612345d283570d9e1e2c518802d013e1b6c68586111a3a276448e802913960c6c05483770b762fcc281800b124e106c04a8104804f32f428e8d5b130e127467988f907a603bc29786b91b4a340c654848d0dae2e94367878b005a1aa401786db0a2e32c430888a3004d00d62f7873f000e00cc0108234806717bc00b80c0803f140c4c5803d130e09fc24e8cf3006614746ad8607002e34945c888f907a62c74077852f0d7225ec39f897d02ca22ac6d28c1f1a0600d428b88a307fa00dc2b0802d0db618445ef801f002e17bc2da882b01120dd406d880b0075007e65e809f1a16)) (q (ReplayFast.packedGroup 4 0x17ec39f8007002e006c00681930f5a1eac037400d930e144413f801d001a00840d2401d8ffa0c5c1d1401b8a2202ca00bc01700160d0c03f40178016004c00b800f000e002c39f897b0dfe19cc23a84ef00fd005e0c987ad00dd003e0058983122227e43d587ad00dd002e00589d0801b25f40b28a350721002e007800b001a205c288801b0006236c2d28a62801f002c00688170a22262c00d8007002e1cfc415831900061c4c21c88bb01121cac3be85af0829003600585111316007c20d873f12fa0594013801b130e09fc003802f002e000c1e18083001e0034415881711b6271453188bb0e721d0439781cb082a1de42e588850dd20c1c00e81bf0e2e07a41ae401f80160d244c1401b92fa005c0178003004e002c4558007003600c44c38b9117be262c20d827f1b4a205c1ba86ff102e10e43c0877b133a261c24e8d0319e6123465e8c1f195223e41e980b70d721b5c367802d0db614746ad8d6908ea2c6c07784c117d2228c51d864f1a1634741ea802917ea2ff45188cb1026e0c6c2068ba503521e2c00f40318036260c005869d0bde000c40b86ff118e10e43c0877d0efe1dec32289310112265c34180868053144437f881708721df404485af0ef61dfc34e88c70b5624a43e181bd136e167c31e822d14ce1aec46d82e5015d) (q (ReplayFast.packedGroup 3 0x205c00680110a1601ba001c197001e000c00384390e5a0e8a007c6ff102e0024044882d122217ec0c98055087e117c21c848b08a6162c2fe887d10d621bc29b40078016244400780070e7e19cc001847508721df43bd877f08be04842d78449094a073416640118e7e0f0c00589110bf620b400380170a22006c4c38011001e11740448165003200540c980550fb624cc01184eb03d2078c0ef81e500a607643e1846712ee17f416e82e10ab205ea00ac007062e06c4197800f002a002c48885fb08ba020c39f83c302ca19cc01583c514ba02e4012828f0046159c022833703be0e9c1ff80d7075608640b5400d8016) (ReplayFast.packedGroup 2 0x626144c0897f0002001c00240018d1213fc2e682a900020f32001c9851302000c4bf40058a060012003c0bd1309000e00b800b0492005c00585fb0a221c8c488882d0112006c4c3800d0012205c37f80030016004c00b897d0dfe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008a00800a000000040002000000000000040008000000410000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008a00800a000000040002000000000000040008000000410000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008a00800a000000040002000000000000040008000000410000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 58, 87, 102, 157, 174, 205, 207, 219, 229, 231, 235, 250] 0x40008a00800a000000040002000000000000040008000000410000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j3.mp hpred)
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j9.mp hpred)
