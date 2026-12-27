import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ba3546685d)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xcbd9031e)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x19222424809)) (.fork (leaf 0x1762744d81b) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xffdf83ee)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1de3ac678af)) (.fork (leaf 0x19e27c4888f) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x128820)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x17e2dc578a7)) (leaf 0x14227448821)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x11562326a)) (leaf 0x1e234467851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ca31452865)) (.fork (leaf 0x14624c41803) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xb613425843) (leaf 0x12589a)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xde19c27847)) (.fork (leaf 0x17e2844f81f) (leaf 0x1578fe))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x10ae0e41a)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x2023fc70881)) (.fork (leaf 0x1aa2d44c895) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xf25dd256)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0xbcd722e2)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x13a8c4)) (leaf 0x1ee35c698c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(prev h 7 7 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 22 6 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 28 7 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 25 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 18 7 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(prev h 3 5 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e63ac728e3)) (.fork (leaf 0xfe1dc33837) (leaf 0x140850))) (.fork (.fork (leaf 0xce12423843) (leaf 0x123816)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ba2844e81d) (leaf 0x153876))) (.fork (.fork (leaf 0x10915f) (leaf 0x105e04262)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16224446889) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xeadce252)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x11a804)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x11c63126e)) (leaf 0x1ba35469855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1f63ac7186b)) (.fork (leaf 0x15a2744688b) (leaf 0x145e84506))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xdfdb836e)) (leaf 0x1722dc4b837))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1ba3344e88d)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x110619430)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x6b056)) (.fork (leaf 0x1722644b889) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xfadee25c)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0xc4581300)) (leaf 0x17e2c45782f)) (.fork (.fork (leaf 0x10a16f) (leaf 0x12be50278)) (leaf 0x1f23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(inc h 24 4 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 16 6 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 30 7 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(prev h 13 5 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 27 4 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 21 3 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(prev h 5 6 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩,⟨⟨(bitC h 54 0 4 (by decide)),(inc h 35 3 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1be36c6789f)) (.fork (leaf 0x1ea1d432855) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xca12422843) (leaf 0x122814)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0xba1540e815)) (.fork (leaf 0x1422744d81d) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x102dfe3fa)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1f63cc69873)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xe75c738c)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1b235c6a8d3)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x11862926c)) (leaf 0x1e635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1922a444809) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xdd5b324a)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x20238440861)) (.fork (leaf 0x17e27c4781f) (leaf 0x2bb))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x10de14266)) (leaf 0x19e32c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x4e01c)) (.fork (leaf 0x16e27c4b893) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x12d8aa)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0xc0d7a2f2)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x13b8c6)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 23 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(prev h 15 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 29 6 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 12 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 26 6 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(prev h 4 6 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ea39471865)) (.fork (leaf 0x1f61ec3985b) (leaf 0x13be70280))) (.fork (.fork (leaf 0xd212422809) (leaf 0x124818)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x620bc1682b)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x15587a))) (.fork (.fork (leaf 0xce19431843) (leaf 0x108e0a264)) (leaf 0x1d633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xb615429813) (leaf 0xee5d53a8)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xb7d68236)) (leaf 0x34c398570a814e28843026)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x139842)) (leaf 0x3706c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1da3ac728ad)) (.fork (leaf 0x19a2744680d) (leaf 0x14968b288))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xe2dbe24e)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1be35c4f897)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0xee1a433847) (leaf 0x1358ba)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14e86c))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x12f82e)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x10b13d) (leaf 0xc7d8830e)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xe618c29833) (leaf 0x12fe5827a)) (leaf 0x1ba36c6a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 25 3 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 17 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(inc h 2 2 (by decide))⟩,(low h 83 [84, 81, 87, 67, 115, 19] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 32 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 14 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 5 (by decide)),(prev h 6 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 57 [49, 41, 25] (by decide)),(inc h 36 4 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ba3344e85d)) (.fork (leaf 0xfa1d439855) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xcdd94242)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0xda1341680d)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x101dfc260)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x2023c4688b1)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1468dc))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xe65c5388)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1ea3946a8c5)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x116e2626c)) (leaf 0x1c234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1f23a4728c9)) (.fork (leaf 0x15224444809) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xdc5b124a)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1a233c2884f)) (.fork (leaf 0x17e27c4b88f) (leaf 0x2b3))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x10ce12266)) (leaf 0x1be3446788f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x5)) (.fork (leaf 0x1ae2644b893) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xf45e1258)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x11d88a)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x125e44274)) (leaf 0x3d86c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 8 4 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 23 3 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(prev h 15 4 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 29 3 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 12 5 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 26 4 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 19 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(inc h 33 5 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1e6394718a3)) (.fork (leaf 0xfa1ec3985b) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0xd55a3246)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x15a29416825)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x154878))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x107607262)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1a22c448889) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x106151) (leaf 0xecdd2254)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xb5d64234)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x11e635270)) (leaf 0x3d06e0d81aa3104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1e23b4758cd)) (.fork (leaf 0x19a2744888d) (leaf 0x1448d8))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xe0dba372)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1de33c5788f)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x11161b434)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x610a212422843084)) (.fork (leaf 0x1b22644a889) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xfbdf03de)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xc658523e)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0xee1d439853) (leaf 0x12de54278)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(inc h 10 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 24 7 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(bitC h 39 0 2 (by decide)),(inc h 17 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(inc h 1 5 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 31 4 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(prev h 13 7 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 27 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 21 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 6 3 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(up h 57 [58, 59, 41] (by decide)),(inc h 35 7 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xfe1dc39837) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xca13424845) (leaf 0xd1d9c244)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x4207c0e81b)) (.fork (leaf 0x1ba2744d81d) (leaf 0x152874))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x103e003fe)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x14224447889) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1298a2)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xb1d5c2b6)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x11a62d26e)) (leaf 0x1b635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1da3ac6586b)) (.fork (leaf 0x13623c45883) (leaf 0x144e82286))) (.fork (.fork (leaf 0xda1442684b) (leaf 0xdedb624c)) (leaf 0x17e2e45b837))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x2023e440879)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x134838)) (leaf 0x1be33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x5a034)) (.fork (leaf 0x1ae27c4b817) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xf8dea25a)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xc2d7e23c)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x129e4c276)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 9 5 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(prev h 23 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(prev h 0 4 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 30 3 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(inc h 13 3 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 20 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 5 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(inc h 34 6 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ea3b472865)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13de74282))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xd8daa248)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1722dc1c837)) (.fork (leaf 0x1be2844f89b) (leaf 0x1568fc))) (.fork (.fork (leaf 0xd619431823) (leaf 0x109e0c416)) (leaf 0x1ba3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x10ea1b)) (.fork (leaf 0x1aa2744a893) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xf05d9256)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xb9d6c236)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x12263d272)) (leaf 0x1b235c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e23bc758cf)) (.fork (leaf 0x13e2444788b) (leaf 0x1458da))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xe3dc024e)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1f636c5d89b)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x11462126a)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x18620c21803)) (.fork (leaf 0x1b627c4e89b) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xfedf63ea)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xc9d8c240)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13e8cc)) (leaf 0x1c23746a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 11 5 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 25 5 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 18 3 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(inc h 2 6 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(inc h 32 5 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 14 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 28 5 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 22 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 7 3 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ba3544e85d)) (.fork (leaf 0xf21d439855) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x121892)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0xba1340e80d)) (.fork (leaf 0x17627c4d88b) (leaf 0x150870))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x130830)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x2023c4778e9)) (.fork (leaf 0x15e27c4788b) (leaf 0x14d693524))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xe5dc4250)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1f63cc5d8b3)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x13683c)) (leaf 0x1c2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1e23a4728c9)) (.fork (leaf 0x18628c41803) (leaf 0x1428d4))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xdbdb024a)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xba16c2684b)) (.fork (leaf 0x13e26c4b81f) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x1338b6)) (leaf 0x1a233c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x2023c470881)) (.fork (leaf 0x16a2744a815) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x12c8a8)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0xbdd742e6)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x125643274)) (leaf 0x3d86f0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(inc h 15 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 12 4 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(prev h 3 7 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 33 4 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1d6394718a3)) (.fork (leaf 0x106a0b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xd45a1246)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x14227c1081f)) (.fork (leaf 0x1ba2744681d) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x10c15f) (leaf 0x106605262)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x16228448889) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x12a824)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xb4d62234)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x1388c0)) (leaf 0x1aa34c4a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x19a2b44688b) (leaf 0x146685508))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xe05b9370)) (leaf 0x16e2cc53837))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x17e2bc4f88f)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x110e1a432)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x79072)) (.fork (leaf 0x1422644a889) (leaf 0x14d86a))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xfb5ef3dc)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x11f80e)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0x1021c437851) (leaf 0x12ce52278)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 10 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(inc h 24 5 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 1 3 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(prev h 13 6 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 27 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 21 4 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(inc h 35 5 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1be35c6789f)) (.fork (leaf 0xf21dc39837) (leaf 0x13766727e))) (.fork (.fork (leaf 0xca13422843) (leaf 0xd0d9a244)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ba2744d88d) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x1035ff3fc)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x11218f) (leaf 0x1478de))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xe7dc838e)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xb0d5a2b2)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x13783e)) (leaf 0x1ae35469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1f63b4758cb)) (.fork (leaf 0x13623445883) (leaf 0x143856))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x12681c)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xee1cc33863)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x2bf))) (.fork (.fork (leaf 0xd219422825) (leaf 0x10e615266)) (leaf 0x19e31c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x5602c)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xf7de825a)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x11e80c)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x128e4a276)) (leaf 0x1f23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 9 3 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(prev h 23 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 15 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(prev h 0 2 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 26 7 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(inc h 20 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(inc h 34 4 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ca38c52865)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x141852))) (.fork (.fork (leaf 0xd214424809) (leaf 0xd7da8248)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1622bc1882f)) (.fork (leaf 0x14227c4d897) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x10960b414)) (leaf 0x1a23346284d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1aa2644a893) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xe615429843) (leaf 0x12b826)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xb8d6a236)) (leaf 0x1101a7)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x12163b272)) (leaf 0x3d06e0d81aa34862094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1da3ac668ad)) (.fork (leaf 0x10e18d) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xe35bf24e)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x14227c4e89b)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x113e2026a)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x12620c09803)) (.fork (leaf 0x13e2744d88b) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xfe5f525e)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x120810)) (leaf 0x3b85f0b015e2a85308e)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x130e5a27a)) (leaf 0x1ba36c6689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 11 3 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 25 4 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(inc h 2 4 (by decide))⟩,(bitC h 18 1 1 (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 32 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 14 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 28 4 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 22 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 36 6 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1ea1d439865) (leaf 0x13f84e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xced96242)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1422744d895) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1025fd3f8)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ee3d479873)) (.fork (leaf 0x19e27c4780f) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xde17c27847) (leaf 0xe6dc638a)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1a233c668cb)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x11762744c)) (leaf 0x1b635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1d239464869)) (.fork (leaf 0x15226444809) (leaf 0x14267d284))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xdcdb224a)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xea1cc2a853)) (.fork (leaf 0x17e27c4b81f) (leaf 0x2b7))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x10d613266)) (leaf 0x19e32c6388f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xf55e3258)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xbfd782ee)) (leaf 0x1622b44682d)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x126e46274)) (leaf 0x3786c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 8 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 23 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(prev h 15 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 29 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 12 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 26 5 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 19 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(prev h 4 4 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 33 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1d2394718a5)) (.fork (leaf 0xfe1ec3585b) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xd212423809) (leaf 0xd5da4346)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xde19c17827)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x132834)) (leaf 0x1d636c678cb)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x112a23)) (.fork (leaf 0x13625449883) (leaf 0x1498e2))) (.fork (.fork (leaf 0xb615429843) (leaf 0xeddd4254)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xb6d66234)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x11f637270)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x19a2b44e88d) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x12789e)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1ba3544e895)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0xde1a433847) (leaf 0x111e1c436)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x640a813024043084)) (.fork (leaf 0x1b22844c889) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xfcdf225c)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xc758723e)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x13d8ca)) (leaf 0x1b634c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 10 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 17 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 1 7 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 31 6 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(prev h 27 7 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 21 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(inc h 6 5 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x2023846f8a1)) (.fork (leaf 0x1ee1dc39867) (leaf 0x13866927e))) (.fork (.fork (leaf 0xca15426845) (leaf 0xd259d338)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ba2844e88d) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x1318b2)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1a224447889) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xe9dcc252)) (leaf 0x1f62f45d89b))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xb2d5e2ba)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0x105169) (leaf 0x11b62f26e)) (leaf 0x1ba3646a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1f63bc7586b)) (.fork (leaf 0x13a2444688b) (leaf 0x145683504))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xdf5b736c)) (leaf 0x1ee2e45b8a7))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x2023fc4087f)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x10fe18268)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x5d03a)) (.fork (leaf 0x13225c4a889) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x12e82c)) (leaf 0x2023045e8a1))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xc357f2fc)) (leaf 0x1622bc5382f)) (.fork (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x13c848)) (leaf 0x1c23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 9 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 16 4 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(prev h 0 6 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(bitC h 51 0 2 (by decide)),(inc h 30 5 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(prev h 13 4 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 27 3 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 5 4 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩,⟨⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1da39462865)) (.fork (leaf 0x14622c41803) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xd9dac248)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xda19426845)) (.fork (leaf 0x17e2844f897) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xe619431823) (leaf 0x10a60d418)) (leaf 0x19a3144684d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x2023f47d8bd)) (.fork (leaf 0x16a2744c895) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xf15db256)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xbbd702de)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x12363f272)) (leaf 0x1ee37c6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1e23bc678af)) (.fork (leaf 0x19e2444788b) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xe45c124e)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1da394568a5)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x114e2226a)) (leaf 0x1c234467851)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1322240c809)) (.fork (leaf 0x1762744d88b) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xff5f73ec)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xcad8e240)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13365f27c)) (leaf 0x1fa3746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 11 7 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 25 6 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 18 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(prev h 3 3 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 32 7 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 14 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 28 6 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 22 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 7 5 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 37 4 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fa3746a89d)) (.fork (leaf 0xf21d439865) (leaf 0x133e604be))) (.fork (.fork (leaf 0x10ca17) (leaf 0x121812)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17627c4d893) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1005f93f0)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1de33c5786f)) (.fork (leaf 0x19e2bc4888f) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1288a0)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1722dc5a8b3)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x115623444)) (leaf 0x1a233c48851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x18624c41803) (leaf 0x142854))) (.fork (.fork (leaf 0xd613425843) (leaf 0xdb5af24a)) (leaf 0x1ea2d452895))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xa213c2684b)) (.fork (leaf 0x13e26c4b88f) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x133836)) (leaf 0x1de344678cb)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x2023e470881)) (.fork (leaf 0x1aa2d44e895) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x12c828)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x7e0e41b833) (leaf 0xbd5732e4)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x124e42274)) (leaf 0x1ae34c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(pinD h 8 0 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 22 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 28 7 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 12 3 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 103 [104, 101, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 31] (by decide)),(prev h 3 6 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 33 3 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1d6394718c3)) (.fork (leaf 0x1ee1dc33837) (leaf 0x1408d0))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x123896)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1422741081d)) (.fork (leaf 0x13a2544681d) (leaf 0x1538f6))) (.fork (.fork (leaf 0x10aa13) (leaf 0x105e04406)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ea3545a875)) (.fork (leaf 0x1a224446889) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xeb5cf252)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xb4561234)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0x138840)) (leaf 0x1ea35469855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1f63ac6586b)) (.fork (leaf 0x19a2744688b) (leaf 0x146685286))) (.fork (.fork (leaf 0xba14426845) (leaf 0xe05b924c)) (leaf 0x1ee2e45b837))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1da3345688d)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x110e1a268)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x73066)) (.fork (leaf 0x1b22644b889) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xfb5ef25c)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xc4d82302)) (leaf 0x1622bc4782f)) (.fork (.fork (leaf 0x1021c437869) (leaf 0x12c651278)) (leaf 0x1b235c4c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 24 4 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 16 7 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 1 2 (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 106 [105, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 13 6 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 27 5 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 21 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(prev h 5 7 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(inc h 35 4 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xf21dc39867) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x122894)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x13a2540e815)) (.fork (leaf 0x13a26c4a81d) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1035ff260)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x11018f) (leaf 0x14785e))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xe7dc8250)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1f63cc758e3)) (leaf 0x1ca2a4528a3)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x118e2a26c)) (leaf 0x1ae35469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1de3b47586b)) (.fork (leaf 0x11e23445883) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xdd5b3364)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xea1cc32863)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x2bd))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x10de14426)) (leaf 0x1de33c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x4f01e)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xf75e725a)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xc157b2f4)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x128649276)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 23 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 15 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 29 7 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 12 7 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(prev h 26 6 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 20 3 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 4 7 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 34 3 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1f61ec3585b) (leaf 0x13be704de))) (.fork (.fork (leaf 0xb214424809) (leaf 0x124898)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1622b41882d)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xce19431823) (leaf 0x10960b264)) (leaf 0x1ba3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x13a2644a893) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xeedd63aa)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xb8569236)) (leaf 0x10d1a7)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x1398c2)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x14968b514))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xe2dbe37a)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ee35c5b897)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0xee1a433827) (leaf 0x11361f26a)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x11620c05803)) (.fork (leaf 0x13e2744d893) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x12f8ae)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xc8589310)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x13065927a)) (leaf 0x1ba36c6a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 25 4 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 17 7 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(inc h 2 3 (by decide))⟩,(bitC h 18 1 0 (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 32 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 14 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(inc h 28 3 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(prev h 6 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(inc h 36 5 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1c237c6b8cf)) (.fork (leaf 0xea1cc32855) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xce595242)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x10f19b) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1025fd260)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xe6dc6250)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1be35c678c7)) (leaf 0x16629c51883)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x11762726c)) (leaf 0x1e234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1f23a4728a9)) (.fork (leaf 0x19224444809) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xdc5b1360)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xba16c2a853)) (.fork (leaf 0x13e25c4781f) (leaf 0x2b5))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x10ce12422)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x85)) (.fork (leaf 0x16e27c4c897) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xf4de2258)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xbf57723a)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x126645274)) (leaf 0x3d86f0d81ae3484b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 8 5 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 23 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 15 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 29 4 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 12 5 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(prev h 26 4 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 19 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(inc h 4 3 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 33 6 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e63ac71863)) (.fork (leaf 0xfe1ec3985b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x107147) (leaf 0xd5da4246)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x7e0dc17827)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1548f8))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x10760740c)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ee35c5b877)) (.fork (leaf 0x340580a012223846010) (leaf 0x149862))) (.fork (.fork (leaf 0x10c151) (leaf 0xed5d3254)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xb6565234)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x11ee36270)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1e23b4758ad)) (.fork (leaf 0x19a2b44888d) (leaf 0x148689288))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x12781e)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x17a2d44e895)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x111e1c268)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x2402803004003004)) (.fork (leaf 0x1722844c889) (leaf 0x168eca592))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xfc5f13e0)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xc6d8623e)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0xea1cc29833) (leaf 0x13d84a)) (leaf 0x1be36c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(inc h 10 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 24 7 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(bitC h 39 0 5 (by decide)),(inc h 17 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(inc h 1 6 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 31 5 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 27 7 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 21 6 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 6 4 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 57 [58, 41, 25] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1be35c4f85f)) (.fork (leaf 0xee1cc33837) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xca15424845) (leaf 0xd1d9c336)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xba16c0e81b)) (.fork (leaf 0x1422744a81d) (leaf 0x1528f4))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x131832)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1f23d4728b5)) (.fork (leaf 0x16224447889) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xe95cb252)) (leaf 0x1f62fc5e8bb))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xb255d2b8)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x11ae2e26e)) (leaf 0x1e635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1f63bc758e3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x145683286))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0xdf5b724c)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x2023f44087d)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0xea19422825) (leaf 0x1348b8)) (leaf 0x1de33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x5b036)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xf95eb25a)) (leaf 0x2023045f8b9))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xc357f23c)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x12a64d276)) (leaf 0x1c23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 9 5 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 16 3 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(prev h 0 5 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 30 4 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(inc h 13 4 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 20 7 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 5 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 34 7 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1da394628a5)) (.fork (leaf 0x12622c41803) (leaf 0x13e675282))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xd95ab248)) (leaf 0x1ea2d4598a5))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x20230440841)) (.fork (leaf 0x14227c4d81f) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xe619431843) (leaf 0x10a60d264)) (leaf 0x1a23344684d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x110a1f)) (.fork (leaf 0x1aa2d44a893) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xf0dda256)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xba56d236)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x122e3e272)) (leaf 0x1be35c698c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e23bc758af)) (.fork (leaf 0x15e2444788b) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xe3dc037e)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x17a2d4568a5)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x114621440)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x12222408809)) (.fork (leaf 0x1762744d893) (leaf 0x14f86e))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xff5f725e)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xca58d240)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x132e5e27c)) (leaf 0x1c23746689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 11 6 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 25 6 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 18 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 2 7 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(inc h 32 6 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 14 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 28 5 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 22 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 7 4 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 37 3 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1fa3746689d)) (.fork (leaf 0xfa1d439865) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xcd593242)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x13a2340e80d)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1308b0)) (leaf 0x1ae33c63847)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x2023c4748b1)) (.fork (leaf 0x19e27c4788b) (leaf 0x14685c))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xe65c5250)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1ba354668c5)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x1368bc)) (leaf 0x1e2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e23a4728a9)) (.fork (leaf 0x13224444809) (leaf 0x14167b284))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xdbdb035e)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xbe16c2784b)) (.fork (leaf 0x13e26c4781f) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x10c611266)) (leaf 0x1a233c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x20238460881)) (.fork (leaf 0x1aa2d44a815) (leaf 0x14b866))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xf3de0258)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x11d80a)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x125643484)) (leaf 0x3d86f0d81ae3184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(inc h 8 3 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 15 4 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 12 4 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 26 3 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 19 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(prev h 33 4 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1e6394718c3)) (.fork (leaf 0x1021e43a869) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0xd4da2246)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xda19416825)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x106e06262)) (leaf 0x1d636c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1a228448889) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x12a8a4)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xb5563234)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x11de34270)) (leaf 0x1ea3646a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1e23b4758e5)) (.fork (leaf 0x15a2744888d) (leaf 0x144858))) (.fork (.fork (leaf 0xda17426845) (leaf 0xe0dba24c)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1be33c4f88f)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x11161b268)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x2102202402803004)) (.fork (leaf 0x1722644a889) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xfbdf025c)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x11f88e)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12d653278)) (leaf 0x1f23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(inc h 10 4 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 24 6 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 1 4 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 31 3 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(inc h 13 7 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 27 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 21 5 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 35 6 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1be35c6785f)) (.fork (leaf 0xfe1dc39867) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xd159b244)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x13e25c0f817)) (.fork (leaf 0x13a26c4681d) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x103e00260)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x12223c46889) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x129822)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xb155b2b4)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x1378be)) (leaf 0x1b635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x1f63b47586b)) (.fork (leaf 0x19623445883) (leaf 0x1438d6))) (.fork (.fork (leaf 0xba1442684b) (leaf 0x12689c)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x2023c440871)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x63e))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x10e615428)) (leaf 0x1de37c6788f)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x5702e)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14c868))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xf85e925a)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x11e88c)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x12964b276)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 9 4 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 23 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(prev h 0 3 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(finish h)⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(prev h 26 7 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 20 5 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 34 5 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1d239452865)) (.fork (leaf 0x1021fc3785f) (leaf 0x1418d2))) (.fork (.fork (leaf 0xd216424809) (leaf 0xd85a9248)) (leaf 0x1722d4598a5))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xee1cc1b833)) (.fork (leaf 0x14227c4d88f) (leaf 0x15687c))) (.fork (.fork (leaf 0xd619431843) (leaf 0x109e0c264)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x16a2744a893) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xe615429813) (leaf 0x12b8a6)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xb956b236)) (leaf 0x1111a7)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x121e3c272)) (leaf 0x1be3646b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1da394668ad)) (.fork (leaf 0x10f18d) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xe35bf37c)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x17e2ec4f89b)) (leaf 0x1c22844f821)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x113e2043e)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x14620c11803)) (.fork (leaf 0x17627c4e89b) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xfedf625e)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0x120890)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13165b27a)) (leaf 0x1c23746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 11 4 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 25 5 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(inc h 2 5 (by decide))⟩,(bitC h 18 1 2 (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 32 4 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 14 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 28 4 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 22 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 36 7 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xfa1d432855) (leaf 0x13666527e))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xcf597242)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x420740c815)) (.fork (leaf 0x1ba2844e89b) (leaf 0x1518f2))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x102dfe260)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ea3cc69873)) (.fork (leaf 0x19e2bc4780f) (leaf 0x15069928c))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xe75c7250)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1de3ac678cb)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x117e2826c)) (leaf 0x1ae354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1d239454869)) (.fork (leaf 0x19226444809) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xdcdb2362)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xf61cc2d853)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x2b9))) (.fork (.fork (leaf 0xea1a432845) (leaf 0x10d613424)) (leaf 0x1be33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x87)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xf5de4258)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xc05792f0)) (leaf 0x15a2944682d)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x13b846)) (leaf 0x3d86f0d81ae34863056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 8 7 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 23 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(inc h 15 6 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 29 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 12 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(prev h 26 5 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 19 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(prev h 4 5 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 34 0 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1d239471865)) (.fork (leaf 0xf61cc3585b) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xa212422809) (leaf 0xd65a5348)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xee19c1b827)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1328b4)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16626c49883) (leaf 0x159eac292))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xee5d5254)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x11b806)) (leaf 0x34c3985b0ae15029c43026)) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x11fe38270)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1da3ac728cd)) (.fork (leaf 0x15a2744680d) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xe25bd24e)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ea3545a895)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0xde1a433827) (leaf 0x13583a)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1b22e44c889) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xfcdf23e2)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0e81a01c) (leaf 0xc758730c)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0xee1cc29833) (leaf 0x12f65727a)) (leaf 0x1f636c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 10 7 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 17 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 83 [84, 87, 91, 67, 115, 19] (by decide))⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 31 7 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 14 3 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 21 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(low h 30 [29, 32, 26, 14, 62, 94] (by decide)),(prev h 6 5 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 57 [59, 41, 25] (by decide)),(inc h 36 3 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ee1dc39837) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xd2d9e33a)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1422744681d) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x10815f) (leaf 0x105603262)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x14224446889) (leaf 0x148860))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xea5cd252)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xb355f2bc)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xde1b43584b) (leaf 0x11be3026e)) (leaf 0x1ea3746a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1f63ac718cb)) (.fork (leaf 0x19a2444688b) (leaf 0x145e84286))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xdfdb824c)) (leaf 0x1722dc53837))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x17a2b44e88d)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x110619268)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x6a054)) (.fork (leaf 0x1422644b889) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x12e8ac)) (leaf 0x2023045c8b1))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xc3d802fe)) (leaf 0x17e2c45788f)) (.fork (.fork (leaf 0x108a0f) (leaf 0x13c8c8)) (leaf 0x1b235c64859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(prev h 9 7 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(inc h 24 3 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 16 5 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(prev h 0 7 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(inc h 30 6 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(inc h 13 5 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 27 4 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(prev h 5 5 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(pinD h 35 1 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1da39452865)) (.fork (leaf 0x18622c41803) (leaf 0x13f677282))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x12581a)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xea1942a845)) (.fork (leaf 0x17e2844f88f) (leaf 0x15787e))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x10ae0e264)) (leaf 0x1ba3344684d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1aa2744c895) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xf1ddc256)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0xbc5712e0)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x13a844)) (leaf 0x1be35c69897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x15e27c4888f) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xe45c1380)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ea3945a8a5)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x114e22442)) (leaf 0x1e234467891)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x15222414809)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xffdf825e)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xcb58f240)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13365f4bc)) (leaf 0x1ba3546689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 25 7 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 18 6 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(prev h 3 4 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(prev h 14 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 28 6 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 22 6 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 7 6 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 37 4 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3b2c5da4e999d322b3a785ce9915993c2674c8aca9e0f3a645644f059d322b1a752cea515813c0e7528abe9e033a9455e4eff9d4a2aea77ecea515713a5e74b8aa29df73a5c5504ef99d2e2a7a77bce9715393bd674b8a9a9de73aec5494ef19d4628ea777cea314713bb67518a369dd73a8c51a4ee99d5e2862754cea914113b9e7548a069d573aac4fd4e9f9d5627e275ac9eb1d6a3a7c4ee4ee59d6a2762771c8cf0b613b8646784909dbf232c2394edd919a08a276dc8c9023d3b6646680569da7131c2618ed29daf0bd41714ed591ae17cc4b485f09da7234401e80b89da317dc2cc85d69d9f15c42b988f09d9b03844694ecb976239fc5d94ec9954a16845534ec78cfa19fc34086831cee1e243c588f09d8b064446b4ec380f201d2760c2711afe09e275fc8d50bae257c2ea4ebd9422284c74dc4c511b13a5626c88e09d2f2a5c73e8a989d4b2ad455b8ea19d4216b446d813711c53a8646b813511c53a765528929154d3a665618e8515893a9e28088dc9d732a0c5408a551246295a759ca6b018e29b275dcebb14fa29ac5368ead1d763ac47518a7d1d6628ac51d8a4d1d763a8c7578a7d1d6629fc5318a6514aa295c5248a391d7228a2756ca3f12422902759ca6d14d6288448b8a229d773aec7598ea3147a3ac45178ead143e3aa45078ea71d323a747508ea51d2e3a546aa8d53133d3a5674a89ac9d2f3a5c4dd4ea59d4a2712750cea113a53a7674e89e29d333a644f94ea79d4e2802759cea31d623abc7548eab14a2294c51f8a41147628ac5168a211446286c50489fb1d663a7c74d89db13ba275c4e58deb13913ace4f589e513ce034c7594ebb9d463ac47578a6714d2295452b8eb7149a28ec5168eb9943228444898a129d6f295c52a8a3f123a290275aceb5138e39e44e44eb59d36272a759c54311a53a8e5188e8314653ac67578ead14393abe7578eb11d463a7c74d89ed13de279c4ed89dd13ae272c6f489c89d633aac4fe4eaf9d52282a756cead1d563a9c4ff4ead9d522832755c9f51d0227da754ca031cf62812753ce991d4627c274cce9d1d32278274ecea11d3a2742750cea51d42270a752cea51d4e354c6a8899c9d4f3a544d54ea59d2e26e2751ce991d3e277a74cce9d1d32273a74ecea11d3a2702750cea11d4635446a7899a9d473a544d44ea19d2e26da74fce991d36273274cce9d1d3226fa74ece9d1d3e353c6a689989d3f3a544d34e9d9d2e26d274dce99137a3a6c74e8d4b1a92265274ece9513453a6e74b89b09d333a6474d8d4d1a96265a74dce9513493a664d98e97919a26ba74ac8c913413a4e004895d00153a46004895b00153a3e004895900153a36004895700153a2e004895100153a26004893b00153a1e0028901000d3a1600288ff000d3a0e00288fd000d3a0600288fb000d39fe00088f9000539f600088f7000539ee00088f5000539e600088f3000539de46788cb11d939d646688c911d539ce46588cf11d139c646488cd11cd39be00588c7001139b600588c5001139ae00588c3001139a600588c10011399e45f800a9ccb22f40054e639112002a730c8870015397e442800a9cbb20740054e5b8e36001a72cc719000d395e38b80069cab1c540034e538e26001a728c711000d393e38780069c9b1c340034e4b8e16001a724c709000d391e37580029c8b1ba40014e438dce000a720c6e5000538fe370800a9c7b1b7c0054e3b8dba002a71cc6db001538de2e580069c6b17240034e338b8e001a718c5c5000d38be2e180069c5b17040034e2b8b7e001a714c5bd000d389e2dd80069c4b16e40034e238b1a000a710c58b0005387e2c480029c3b161c0014e1b89de001a70cc4ed000d385e27580069c2b13a40034e1389ce001a708c4e5000d383e27180069c1b13840034e0b89be001a704c4dd000d381e25780029c0b12b40014e038952001a700c4a7000d37fe25280069bfb128c0034dfb8942001a6fcc49f000d37de24e80069beb126c0034df38932001a6f8c497000d37be22c80029bdb115c0014deb88aa000a6f4c4530005379e003845100093796003844f0009378e003844d00093786003844b0009377e00384490009377600384470009376e00184450001376600184430001375e001844100013756001843f0001374e001843d00013746001843b0001373e21b80089b9b109c0044dcb87ca00226e4c3e30011371e19480089b8b0c9c0044dc3846e00126e0c235000936fe11980049b7b08c40024dbb845e00126dcc22d000936de10580009b6b081c0044db3840a00226d8c149000936be0a380049b5b05140024dab828600126d4c1410009369e09f80049b4b04f40024da3827600126d0c1390009367e08880009b3b043c0004d9b812200126ccc08f0009365e04680049b2b022c0024d93811200126c8c0870009363e04280049b1b01cc0004d8b80e200026c4c06f0001361e03680009b0b01a40024d8380ce00126c0c065000935fe03180049afb01840024d7b80be00126bcc05d000935de02d80049aeb00a40004d73804e00026b8c025000135be0028023000d35b60028021000d35ae002801f000d35a6002801d000d359e002801b000d35960028019000d358e00080170005358600080150005357e00080130005357600080110005356e000800f00053566000800d0005) (ReplayFast.packedGroup 6 0x235a843ceb10d921b2c46b88d307ae014c7625085826204bc46d90838d92235a840c2e7128a0b8283fc7d50fa223c283ec8e10f9a1c1c74b507b8f221e547a1cf4311c93ad610c838906c53bce46880c1120a02f2759c21d08160d7a75bc3d302a20ec2751c8b908e93ac646e8eb104021b4c46b4eb18dae234a757c313062a234c75dc4d70aa53bbe16787d911bd3bc619a83b306bd3a5e1bd88e29d4b39e422d4e9991b2193c4bf864a9d3b165c3235077a0ee3a7474c8ea51df62acc74b8ef11dde3aec7578eb11d462a4c5408a95147e3adc7598a41147e2a0c5408a111426029428688d09d6728645168eb3148228fc5418a811442288c062853511a53ace51d8a291472293c5318eb314f13bbe7778a491de63ae452f4ef19de63ae47788a6314f63aec54a4e9d95a22b6a83bcaef15da41dc56e8e9d15bd41de77d8aaf1e063c2c755cad115b13bee77d8eab1d5229ec83b8ef114c93aae5488ea914ea29ac5368a8f150624945404ea9a0ee298452f8eb720f33bb452250779dda3bbc5254eed9dda41dc83c8ea91d5641d475a50799d7a285a83bd05f144d41d683a88d313ca12344f3507593ca400c4f3507397463a245d2507197ba3a1c5ef506f97d609245f64fa59f4a234c649831919293e966498fa5192941b667883c119e53e3e7c78d1b081a34627c7cf8f11c93ba669b8e911a7141ae69f8e931a813bc67778a4f1de2417c7588a2a9ddf3bbc8358ebd1dd141ae82f8a289d7b284446c8a131d7a3d64468506991c22f3c3838bd0a0cf074c46d5065865a3d5a831c8d9112a41862cf8646a0bf28847b38a22a0bb2a04541905b8b0215f473b5059983630b46178c21184630544a48c0ca0af118429450559cee3a0c73a505388ce1762828c7fd0fee23c2827c40d111a0ffa826c6810cfe3d22820ce7f04824102825c75d0ece12048228e770eee23c2824c7670ec2393c823c4811ced41163ba903ca08721e44358864a0830854106503f8c9a236281ec77b1ced40ee4388864a0730bf4819503789ea118422d50358e4221bc43250338e5a1cc4171503199ae0e3c66c502f91ae17b48128e031ced38664698e0f1c321552816d0230d1a3dda815c7a911bd40a632288d8a04f06e4477502591ae3fb471385eca0471a4434a8f48a0430a941508e74a03f235c36c85ab1fd940765ac8b5b0d32236280dc3fb11c940663678552a02f208c4128e72a02b174c46a501391a6155c7fd90118ac639da807c2791d820d9c1af8dc11b5639d2806c6af0d5a1acc46888d5007602ea805c52f11a1402609881d2a00f1cac3978e72a00b025c4695003891e015446b500187120e2c73a4fff86920d1c7384ffd91be1ebc4c487b09ff7234c2ab8e0b0aa5368e4718da31b620df27fccf1704e53fde3d588de9feb102c19a84009fe71f943f48e769fe33ce43d84fef8c0e23c27b8c11b1ee13fb62f588d69fd70e2c08d83629fd30e2c08d83649fcf0e04496837a9fcb236c09581e503a93f8e2c1858511e13f8625c85289fbf186c30b88f09fbb186430f88f09fb3237435a8fd89f1f346468d8f8f1132237a7edc7e30fbe39da7ecc8dd09ee1b3c7c24fd78f9223827eacb0b16413f4e26586749fa3259c2ae4fcf81ca234a7e6c6a711b93f2e3d988de9f470cbc7d14fc98f9e25cc3e64fc791a2385c70985269f8b235c7bd892d1e9d3f0e6828e8d1a0d3f0646981f901cd3efe07388d29f7b1ad446e4fbb9cee1be43d94fb991a624540704fb7930a224a74ac2e512960b827b3cf671d2a234a7dacc3f18a13ece64f8e8b19413e9e6928fa69f630cfc1fa4faf929a0ff27d6c67911b53eae19a83f69f530f7c1154f8b9f1634ba7d3cf8b1a593e9640d88e09f47102c1ff4fa18ab225942ad4f9f91aa1ad47cec8d50ba638b42e84f9b89e612c27ccc7030f993e5e38287cc9f2b1b142fc85f09f2717e42fe88f09f23335c1c68cd89f1f34642088d1a9f1b1d9c4b487649f1734a47478d2a9f13253c1744f839f06234a7c3c8750ba53e06469848b1f013e164c286a69f07154c4ba85549f03234c36784f70aa53dfe3828e729edf1fd47b74f7d9c3a17427bdc19b11ad3de670b8e2f1ced3dde3b6876f11e13dd62e888d49ee71c143ae4f7186c624fc1b24f6f8ffe202446f82af05c53db65ac81e316b53dae3af898d0eb93da645a88dc9e773cec46f4f678106236c26d88e09ecb235435a8f609ec70fe44724f6191aa11b443a85d09ebf08fc11c8e709ebb39dc7a48f5b8e061d927acc07d098e237a7abc35f06ce36ac1c48e749e67092c7994f55879e0f442f54f5382660dda7a8ce7d0b2a163a7a7c19511ad3d363458f489e971adc35e88f09e931dc43b58e769e8f14b44684f45867e3d0e20d83f49e83107c45588da9e731f4c79c4f3f85fa0b8c79ec2b9057639c279dcf230f5e3ce63eb8e769e6f14c44684f3591ae214c2f64f33848639c2798c8db08363cbe04081d29e5b106c20e86749e5703ac0768e749e53228c44b83fc9e4f1e3c3c98e729e4b236c0ee892f03b13b4e2618ed305fa2342791c8df0f56394c3d74f2185620ab47384f1f91a20c1478ec07901713c6e1228ed69e330adc15a8e709e2f0a5c14e8e749b0739ec469807500ee39d46bd8d8301cd3c566a38d569d973b2c5de4f139d962eea788cecb17713c3e7658bb69e1b)) (q (ReplayFast.packedGroup 6 0x46be77b8c089d972e0476551ad97063b2a8d5cb5716d546a65aa8b6aa34f2d5c5b651a596522cfa77dcb2b168141de83b8b189df341dc58b4eed94e23c12781cf031dda291a781ca4314b93c566988f149e1734c469a51a3a3462c02755d1a315fd41de8d1907716053c1e7838ae6a347468c7558f0b1e063be477d8ab0a3473c1c57551a19e0e2ba278acd331e293e2e6938f8a9f1f345c7c7519f9a2a3e3a85dcd132175467668890ba9f8733bc7e1519b99da3f0a83acceb20e93e9667490749dcb339c7724e9f99223a7a773cc8f1dcd3ece6468fb31f4a32627d9cfb3194942866079069a0de2fea77bcbcd1ded3bfe5e58efe9e032f247805071978a3c22837cf0d20de41c45e1906917a541c68388be0a0df41bc5f74ecb97263b2a789cb911e253c465c78f10a0e72e2c7874f0da3323c348398b8921422e62839d073174d46665b9919796ba46565a391939662464658f918f96123bd657a8efda31a2b82782ca8720bd4636836918d1e0a3bf45548a851de946365688ad2a0db29bc774ca4314b13bae4eb8eeaa0d727547754f159e2a41ac7748d3ca0d741ac6a24f159e2a41b47748d3aa0db41ac6a14fc39f86340c8368cf89f873f0c6865075a0ea34048368cf6a0eb3f0c6854ee59dca33fc8368cf49dcb3f0c6844e9f9d3e3e9464e4e9f9f6632a2773cee71f4a326a773cfb3194d3af675e8fa5192d3af67d98ca29def3bdc75e906917b53af68388be89def41bc5fb4eff9dfe3bdc8348bd89def41c45f34effa0de2fd2780cf011dfe41a45eb4effa0e22f92780d06f17e53c267848f0120d22f52780d07117c53c268378bf09d973b2c78490a117413c268398bae9e273c4c78490a1173d3c268398bac9e233c4478490a117393c268398baa9e1f3c3c78490a117353c268398ba89e0f3c1c7848ef9155a3c02783cad115ad417e82f8f071dfe3bdc555505f95a22b52775ceeb20be3af47738e9f1dca41d28c5c5a311b14626237803d11a1461e64482ff190d461640b88e0a307234401d80bb017209bc4879020a06f401c7398487206d3fbe3ea87d11fde3ce28c0ce7d02ae04b4089517f9cf612d4258517d9cfa0ccc08c8112a0a723542fd9052a2f739ec049808100e945e673c90369ee30e2c7b851779cfe0854198820ca2eb012c46b804f110217aa7f0c8d109f63f827cdce7b1f353b4676888d49e8b3d1447251738c0a06bc5418a810ade15a4852810311a145c6468852b12da3cda8b7c8d90c9e25bc326516d9d0a0e2c094819f0236052a8b5c4c11d061a543f384f09f9f23941fe894f07f13df67be88d49f733ee47e74f959f2a235a7c2cf8511b945a62f688d6a2cf17cc46b516587fa23928b1c3f511c945861ff88e4a2bf0ddc471515d8cee236a8adc67311b5456632588d8a2af192446c51558c9e23628a9c67511b5454674486e2a29f17bc46b514d8be2235a8a5c5d911a9452616288dea28f39fc37651459d1a222a747ce8f115d450e743871c9d233a4421a5141817a234289fc52911a144f629388d0a27714ac46851399d0613c289bc7b111bd44d63e688e0a2671f1c47051318f9e2382897c7ad11bd3b8e7508ee2a25b39fc106512b8f5e237a894ce8109553a2e745881ea24f39f40895125858e237a891ce8b0655448673d8074a23f0304468511d8172234288dc0bb11a1446605f88d0a22f39e40155115832e235a889c37911c544461c088e2a21f0dfc471510d86fa238a885ce850295442674683e6a20f064c46b510582f22352881c17311a94406740806aa1ff05bc46a50fd82ea235287dc17711a943e675088cf0b5d43de73e858ea1eb075c46d50f383b2236a878c1d511b543be7448208a1db076c46d50eb8baa2352874c5d711a9439e2e888d4a1cb1f2c47050e38f8a2382870c89311c9437e32388d8a1bb037c46950db81ba234a86cc3f711c9435e2ac88d2a1ab39ec25850d38aba234a867c55311a543462ad88d29d5b155446950798d4e2372754c55711a53a4e7498438a173235443a85d49df33be485c8a8b151a2a0c5408eb91d5242e45458eb915022a0c546856914da29c452d9079147e3a9c5204ea991a203cc5358a7114b641e451f809f148142e685c8ea914da29ac7568ea914d6434485c90cf20f229745218eeb20be3af47738e9f20ea3b944ea890713ad43467548a6b2172234452b8a5b219e41e2756ca5514b63ab483c50cf947e02645204fdb98ce3f6c63450cd82e22352865c0a3014239c2864c8d10d5e130c7a350c786061fc417250c58c3a3ce27bdc8d7024e067c7bd50c3960a17fc58350c1867239c285fc0e311a542f673c87230912116a83ad07513d13aa67548a749f1f3e3c68f50bb9f1e347285ccea914ed3af675e8a14a0bf417c51250b78072361413950b591be1bf440087aaa167236426090b191b21a0432550af98420a7c61150ad96b21a145ad50ab91b219fc2cc864ea153236446d867f0c9e389433b50a798ce1f646344dbb84e236ec13950a58c1a06dc73b90a39d0e39d2850cb971d622e5284fcb6716d22d645ad8b4d12722d1284ecc210ee6308a84dc67111b54266170891b05d5425e46880b9123202da84ac3d111c5424e099837ea12309e44828274a11f3cf4200508d91b6076c833837f1b264002801d003091a234a845c76506fa1c1c47050898332) (q (ReplayFast.packedGroup 6 0x201446f533791a6120499753358066445a999cdc305a239d2998ce011bfa44f2997c8d309ae3e0a996c5eb11ad4cae2b6856b11e14ca625d90dea64f235c2fb85a91da94c9684a8760a647106c2004e0f91aa17dc2cc8ed112c6452a706ce0d1c2e3ab2898c5f71ced4ab687192ad2262383c73b53219ece419a98fd00106c54c7673e8e72a3a333448e8929519ba337c7c88cc719954c6e37791469c1338447048eaca633332c66d5317960a06b4583531596b21a1c5ad5313961e2c44988d0c315e63c3a987c8d90d02130475c530d91b21adc33e916ea617103c748505f9892316c6364eb991b2455c4bd91589fa7236c7a4904d1fa53c0e7818eb920bd4c26835803d1dd54c1e6008c14a60b2c1430a8b06a607335c4278cd8a6032c140d38b06a5ff37fc80a52fda5524bee3b89282a5f3238c74b8941221d4bde46a85990c2a43a297ac8d70916238440a923125e71f5c26690e4a5e332ec66552ef9e163c52976cb050c1a2c1a975cb2f166d4ba646b88db0b5245347198faca5cf235c46d85a922ba38cc8a652e5897612247394e1396b21a245ad4ff398ce3fcc6344e1b9c36384c89552e387724422970d1531c52426a70acfcb1c2a3fda96fc6f3228d4b761ec88d6a5b709441268e70a5b3362473852d78ec2262c3b152d589021d82969c5951ce54b465828605160d4b3e0229106a59b238c6648f912396333c66e9294a5574aac47052cb977e087c5e05293870e4a4a964c6fd10854b1e5ac869316b54b16795911a9ccb264c87052bb8cfa4aea71dce3b1cca23c2961cf5909864472960ca831502040c0848e74a57f43dc7394e319c6240fa95ed01720694aee34188f0a573317c63852b798e231fa95acde11bba37dc81752b38626234a958c05124314abe6fc8df11d594ab647087032262395c3b352aba54a3ce48724dc99b9223ba954cf491cee4a9e3818766a54b23844b984cf24e14a8e17c82e2a543439c6fd90e8a53f21ac43988f0a17342e44bd9014a53b32fc94dcccf19b94a6618990989ddf3bbc73a529799f60f6467e5295a3a63e947c5919d1e163e9c78a5293870a23ba948cdf71c023ab2947c7050dea208c8a3528d8d0239da945cea122bd4a263409138a4eb49d4471528785ce251c1715285966e2d32941d27f13164a0624188810ec549fe24188810ec149f625d90d49cb7396c89a527b8d02454a93cc59921bd49de2328e72a4eb0e141e4910ea4e71a042679152a4df234c40a926ea4e3238479c8e770e0644c2937c8d309ae122c867526d896e4352935c45f1d4949a646d85a90cfe4572933ce371c564572932d0d312e23aa27ddc8df1e763ce42608fbaa4c711a42b1900aa4c33ce473b86f9226d497e4698561099a435a92ec3b51d6d496e46f86fd11423fda92cc8d10ffe11b446884c30d7644fa92bc4bb22ad495646f8e771e72130489b52539146104446f5251a1be384c81f524f8f021df4478524d91be228485a524b8d5a3f32924c09b013a39c281ed03d0d261a5c924503d8d1e1a5c34c8693207a23c2924c77f1ced365e6cd8d972231491e1db803b04e1491687a892b21e5490e04d809d241d49067528e72a47f06f40dd91faa47b067c82a523b91a200d4084911aa20b23548818927220948e6086810b11dd48de2318ea4a46b054c73852338de21bfc8a352318eba1d84725902ea45f1194752522d86660cc4738522b905623941a288e2a4530534893522784e624f413b522591a212fc2b08f46a44716748ab522191be13048ac8e1b2255487e0a888d50d5a41e274dce9b11a14876122809d2401430619b90c0a43707cc0fd88eea43300bc04e814f222d3e8e7d188e49e3f1acc35788d101363c7a90bc1bd242b06ec738521380664822908c12d224d483e1a183411ce1483687f89312199482e0cf81a31ce9482610e83bf04e1481e19e9205881610027f3cfe711c5480e46a8039034643f2900c03102b2445a8ffc50321a947f6185880111bd47ee12982551ce147e641388291ce547de3829146a3eb234488f8911223547ce03d9140a3e332e46664ebd995e322c75e51ef98d631ea8f6cc4718b947ae6238c58a3d3309461c51e7a0de30428f2cbfd182141c65fe8c16a0e741cc83851e396be2dd28f0cb5f16f5477e8c78b48a3232ccc5a4519996662d3a77acef5164146368c68afc9e1b2b8c57e4f09a31a2bda787cae315ed428683490a1184d41a68379069182541be8378f0f1e123c345e3506fa0de2ffa787d1971e1e46645c65197a32a465c5bb5195a32646545b05193a31e464c5a5518fa31e464459a518f9dea463c5914ef59dfa3bd45864efda31a3bf457c4ec39cf6357c78c8ec2a31b3c148c68ae49ebf356c6ac8e79009a3d7c01551dda30a0c7282ac2a50ef21e0c1509054a14b18140d790a4a3b722b42db51d9917616d28ebc8bb0925475610181f09f1f080c02c4ee986460c82836c3df02413bb6212839c9e073c0c776505f9e0629c482f906d15113c167818f051dd229ca7e1cfc31f1d466e8cd8f8ea33f3f0c8cf51d3a336467a8e8ccd519c5473e6698ce2a39b335467051cb99a633828e4ccb51989471e65a8cc2a38b320c74f51c398ca31da8e0cc6318ed46fe6328c74a37b318c63a51bb987e314a8dccc4118a146de60e8c30a36b307c61851b3983a30ca8d8cc1f1865) (ReplayFast.packedGroup 6 0x235423093b8a8a7165c87b539b890a4e6a9bcd37904f13e6e25c8f9aa8a317ec8a7544f9bfe37cc8b3544d8b2219fc8aa544b86c20d9c9fd83c121cd512619d833d1ce1481e9029207067639c2a0cc8d92832437aa23c45d1d49511618982ec9d4f027c75388d0a887461c8e35441a22e46247ba543f97f23002a1ec095029e4d6aa1dcefd275a3f549808af0a86350c447090a711bd50e646990bf121a3efa7d9cc6d27574eac63e8fb2a86f03dc2b488d2a48b491446d500b91a23d1c4af900aa26317ec89850c5960a2c1c98290c4a86b18cc3188e72a86738d473b543198ce0b44634542f9ada35ac5418a81258203dc468938311a550b636588d2a56f317c95b8ee6a8573e444715429a02e1bdc8a3542798460a8c6104ec99842252461151efa3de3b22a12c48b0ec1508e40792a6a84303cc2be88d0a2b7454c4c0915aa4a7494c46c541f91c60e2c09592f8a83b189426a926ca2834504468541b9e4e49f2a0cc9832051505e9498101020e4002a0acdbf1ce9504e46d8b43215a50465a68b62a6fb2354236937ca76f234452b93b6a81f3e9494ed3a9253936e68af8db9221d503646c86bb2155502e3cb87991ce550268429086a80f0ad410982392675501605480af1b763caa84fcb69213e2d0c5a64fa19f42234aa01c4891c2711847525315a62a384c73b5401872223ba9ffcb59272e2d6a7fcc3b31ff14ff60d881b511dd4fee08e85a111a94fe604980951ce142de6dd90b71ce94fde6388cdd18fe333c77393f5a75232fa9f9c13125f14fc625f8e76a7df238c1e7915ea7db238c1e7910ea7d70e4c47153e9a1b6246486e53e79eb244629f2c6cb21354f8e0238fb89d371abc261913e9eb33d6474d53df91aa0edc9ef53e1879e235a9efc03b21993fe611e8ff8a7bb3a0473b53db9c52453a9ecc8db21da245487a53d791ae44544859088a7ab21148a15063a0c623629e9c1f91d894f4646886ad0d66235401a911aa79f235408e90fca79b1ab43599102a0c718b483153cb82360e2c1b453c99d9a364486d53c7981a30a4615909d17f247926cad11d1b2a446a9e2cb05160e06bc0db8e74a023158480853c3843a0ecc1384da7a19a369c88153c19d423a5a9dfc48b1d514ef607780f111dd4eee6e18e74a77323542cf887121cd3eae472840b1f554ede7818f0526ca29aa9dac505090e48ba837ceb10d9243b275ece851ced471604b88d11d4e41e277ad0790a0202644685289a51239da784c7fb100e23c28e8c87d0ede4b5a9a7c8df269e44ba94bd29723a14c2627b90789dd73bac57888d12612295c78488d71faa392477a4f079dd62bcc46b88d515be4c047838afb161d4b3694b92cca52b4a5c94a519ba52e466a8c3d18723893b2676491871d793b9694b8ee49f67461c7d951a19dd64682839d2cb20e54dbe77592cb26de41bc60b4f01a5963c028caceeb26de46545bd4effa5963bfa8d7d2cb235d3aae7758eaaa7673bac783518da6de3bac8c651a39dd6468a834ceeb25964dbc83451e7a6de3bac96591e6a3bf3bac9b791dea3273bac9b79192a1434dbc77592cb214230e29d8d36f1dd63c228cbceeb26de465a9d7d36f1dd646545ba53ad9dd64dbc77a4efd9dd64dbc77e4f059dd64dbc7824f039dd64dbc781518f9dd64dbc8c78b4ea34b3be48d24efb9df23bea8e9d29723a53f0e94b8fc2a33f4a5c8cf5075a52e41d27d2d2971f49472676491c8a38f3b248e34ee7a30e3b9a74fd187190a3a7a9d5cec919614ea67648cb2a74f13ec27e8e72a74b10841e5831703fa10b474953a391a203b401a911ea74304c4893539f826643b29cec6f31fed4e6e27a9236a733427c5968b36a71f219c43688f0a027234c6f0847f2025414e46a905308ce17ec9c753978d2e1a4c73b539591b218843408e98a2474de489188eea28344644819140a72744bc4c3912aa72323548a5938f92fa40529c6cc2120aa308a9c5c031244d3d667ac88d8a71309041238e70a70f133c7eb538591ae220495a9280a7072a0c2b48a80a70323843eb8e0b21c94dfe46a846126fb1aec873537ba6de3bac77e8fd51dea430c579537985320a6c47752f3a5e623829bbc71f0e4639ca9bac2eb250e093492453738862239445a88dca0ef1c84432536d8d5a23629b8d185101e3a5277cceeb1df24dc4578906b26da41da9b8ceab20ed41ae9808adc9d9332ac9158cac9dd72a945538eeb1d922362775c11d11a94a5e4718cfd252e4d029b7d36f1dd64624835536f91aa41ac01f8eeaa6db3c1c8d15261a4c2237a9b5c3cd076139268618adea29b235c2d486052299392e7258e572269394e7298e4922694da6427884d1ced4d9e3b190251e914d9654180f3150138167028deb1ce549ce93988daa6c7229c4559160a6c344b499d822711021d729afc2c1058645029aec8d51ce61654950535b805e445a9accdf51bfe3ab29abcdeb1bd2433a9aad0d71be6433a72dce4f1cb5399647288a71cc949ee46d84cb24f54d4e2b2856711e1498e93188d0a6a3237c10f84c31fed4d3e4b68fcaa69b4cfc4b59222a697234c73b848120254d2646b8881091648c29a3c02d0086445a9a2c3cf07614d0e2688f9aa683220446b522391b219fc911533f91b219fc2ce903ea67b2204245875c9c5f437c7179158a4f3236435d9278a67708948965339860e)))) (q (q (ReplayFast.packedGroup 6 0x432489f8df91ef14b4e23092d2ab03437c7bc91589bdb118c6f68de9291a0efc13a557f82324842abec8df0df2550aabdcb1b296e2c729ccc8db168a2d449cc557991ca102c15790d8aaef3aa428e8ea4aaeb374c2449550aa83237c84c82eb11a20bfcaa0553b91ca54ec8b1557385fa5552ab8d08105c64a1c8c282491f1955be86588d2aadb4fd4667556b90ea219291ac155246955a68f29567a3c641ca7fcce75006e3fe2ab1c21d2ac555968c4803f11a9558e2058366aac347ac8f7555faa96430c46a93c5285e50eaaaecb5903ca2d6aaadc1e7165a2d6c59b9410aab3234403d83052281555e189809705c95556189809705d1554eaa588d314da4d9477e5551a00e4b5aaa7c2bd05c15536aa588d314d64e0c77e4f05aa963c149db554b947e3a9c520554996722d34a7954b7a96e2372aa3c48b102a1da2aa2d4831831550e46f87ff2a83130c8154fab88160cd47d5893722c154fe17c809705cd54f639287291ce554ee4a9901aa47748ec73a55398c5218ac7394f059e0a3c0c9c18a6caa6f41547c6553582ae056479e5533861a0bcc172553182aa054c79e4ef785e23bdaa97d3fb283154b66109021184554ae61690591842308ca7a8c010ef24ffca94cf1116c62de2a93cc211d7a308aa92cdad1ce9548e9d58cbaaa430cbc759551fa0060a243ae5495a1625252a8ec11906bd528e801804d0ec536668a48d992249545e46f84c32a2d3c4e098917c9e23468c7884ecba34646ac5a98ecb16ce46bc5be91b71e263ed4a4191bd1832510c61691cb187a528c94a5073a34641caa8dd1a31e2546b68d191acaa33468c7655069a34641a28f3d1a323cd42868d190a0a58b23446d392c4aa2f237c44b8ff6a64b0f349925515a2b2437c89e8df31ef140ce15782f52065544e051804b222d54462d290f71c5a17d2a87c811246154362048e90aa17234401a91f4aa1304cc1c1529d88da23528dccc01183641648d88c3d237231348de8c5f288631c48e5946b253a4a52a83c595279d541646b848b1fd9540e4129452a5d72d9c84f90ad25d5540646c904d22dd485620d916122ca363490a545191ae120ca2852e7a72e2362974c8db25d225cc97354ff91b61b24a1a8e730b563eb2a7ecb050c3a2c1aa7dc8e10e061f4c7e454f9a58e2362a7bc8d709161b3c81254f598421e0c61154f396ca2cb48c85433a54250cc874526fa4de1b6446954f192f251f2925c62111ba1b244bc924aa9df120c3c1875ea9db0d7c9fdd3fb11b153ae6f08de524c153a69799270a9cf120c2fd9168a9cb1d1481753f1a7e2237aa63c5f711be17eca639130a9c73a1c73b54e1a262167c75f4da59b4a4442778cef10766537e6d58366a9bb3d9c87a54db89a6433a9f8d3f11e75522646f87d329114fbe471813327dd5366a668f52a87301fca1c517f899245faa6bd2b52505535647183d71ea5534e45a88dca9a323442bf84692279468e5c3947f170947268e491a3299e2bea8d1d1a31625533e5828b0715e624d457854cda5ba238a91bc4fd246d532e21794c9855e4a8aa63c4bf1e7553162b785751ced530e27b88d2a9831c142438e72a97f135c9aa4f1d91a239c49248f1ca97b08848964fb18c4218b431788db11ca106c157842f1f6152ee46a86ad277152e61d9821504e13b0ea4782250eb93d4e471841b1ea54fe69fc8ec2a96f18bc46c54b58a06141473954b3834a068447754b189724352a57c8f10d0622748ac50e391c2438c4c89132a95b461440782eaa9571fbc12482e2a953357c6ad88e3241e106c0988e96a94f0bd410e8ec0a94b2c3c861949ca947313466e94a198be333ca4fcc7128d64fd2a4ecadf1e1a23545878b112602526e5788f0ea9330bfc8954f0184763c02a4bd0b3292b38bc73b54938d9613dc86b539191aa119c9c8549191aa17dc2cd90e8a91f1c1c470548d807e3a92a45c79b11c1522637d934ea72337d49c85487a00e500a77bc2fb11dd3c0617a82eaa65f234c40a932ea34f226c74751aba356469c5ac8b5b16a22d1449c8b429c2344ec708913e9f0b3e1421888e4a753228446c523d8e521dbc43c848725ad462e2cf88d52316167491e90fca11b42344715187a30e4ea274fce9f2751471e74f91c69e233c447804eab9d562c4a8e4d1a316294ea69d491c8a5974ea46604eff9dfe4b2c77b8c0aa90b3bfc60354839dfe3012773cc811dcd520647088ab0846236a96ec88325b951fea3f88d90d8207b4468547f91aa1afc46c5467a02e519aa32cd6128c950a66ec9428a837375ca0d5221a4422362a26d44d11b14f4635793d0a61323743679308a027377c809534da69a2362947c725251d51f692588dca3ff18ac25d91fea403092c900509391c6106c8494ec39ab23b0a9cdc729273550f6025943ca80f0d04a03547b890a45e275ec77920421e0c75e540188ca42f2818ccd719b240c4a005393a726237aa3cc6290b2a43da989d3131e1b468478651f3a3e62342a3bc8d300fe42faa3ac81511a551ce8968e70a8e33ffc8964f8f9f1e0c92a37c59521bd3f267e488e0a8db39e4739546b98fe3b9aa34c48b1fd9519e73985ab0c46514aa32d20f2675518e1dc838506cd5176a2e88e4a8c3235c3649230a8bf1224918545d8f22225c3138e64a8b723843c888a721c95166236918904e1515e3c888e4a8ab) (q (ReplayFast.packedGroup 6 0x488475b93fb1e924bec1af92d711ae0fac801957f1e99528e1d083a511b2130c35787ff055e496ca7682b9299a528c3ff83a507420ea41d583a7299a13dc40a922524c64aa4a7b934511c5528e46994a324a60d7c08c8f3d2196238c1d083a524b60d9c35783a9075653341e7841b06de235c97d8ded0cfe38a471986931daa453c758900321e2445c03f802d20c937b69308e831f8e419423895d2a94b529447188db11ca575446c862109861abc39087ff074a0e841d483a7299a0f3c46b92fb0d9237b497494ed0d02577c93054a591c655ecac688e111b62364aea8c0d17f20ea4ad48a551e0a46848e48efb168642b48d48b27165a2cec5a88b67235a46bc31086af214e315447283a507420eac1d394cd079e235c57886c915f64ba4a528b25166e504c5bf951b290630648d88ded196e3fac9c68c2d187a46ec8de8863116e31e4a2195e12bba3cf473e93a720f15786ac7958d18f232dc7c88c0d1a1e2394aed840b1886313462f8cc918e2472ca3593f5199e33748cf8f8b25de3e9c8ce907519b6332c65d93ab18da316c6248c3b185230546008f1116de2de2aefc40b055e576a998d3311e7239dc7289136abbb00cc138827505ae415499a900325ad576e1b3836b22c15766241874d0e9e575e79c8fc89bdb236431084c30d5e228474c90df0cfa1a0c2cb93a7283a519c8038ded116622c49279574abab0e941d083a907560e9c9b588e29e9b486479e502da05a3d347bb55d38082445aa51ce2f1e46488475b8f491de311a4a8a92d6ab8b23941d38fab2b8a238a9cec8e522c224dc86c55c591ca0e941d383cf0836235c8b092fb24a63adaa46c3a507420ea41d583a70c5254e49d38463217a235c9a288e29fc313dc8088532a807234c18982e0ab93218c4708f6f11ca0e941d083a907560e9ca6695a92b920abc15c88d90d5e130ca018fe1291a1c0c47183cf0796235cae283eb03764f2c90a93090066234c138827521964ce499a900325ae4cc482a8eb7204a227444f86d127395716472841b11b2130c35782af1e263ca479e8e2f21be00ccade95c4a91b23947b788d90d5e3f84a0184c305720abc1d495a9074a0e841d594cd291a0fac0dd8f3d006609c413a933905ae4cd4801951f25ae205499888d31d6e544c4508ef1294552364728f6f11b21abc7f0940311c6236426188e5055e0e941d083a907560e9c1e783cb08363c4c46b8f291e7a56cc86f80332b893ade7178f3aa5034cc494055c591a609c4ae2933910823fda7f0c3a92b520e941d083a7050e09d413c8033007e4ce479e8fe11cfa3adaa01c3a507420ea41d583a7299a52dc31586292a724e9c75b8e791e7a55fc08c912711ae3a8409195751bda1224a019055291a453c30290fcaba33c8cac055cf91ae1b3c2428fecab9323847b788632b92238aae6c2e32b97247c1754eb79d6e0a1c6f688d6ab5f3c8c7bc55c9874e23947d583a92b520e941d083ab299a0f341e7841b1e86235c46c9161296e06ec0de88b70d5e130c92993091c5e234cae4948f22ee39c4865933505c6400c99c92d726623ceaae4c8d909861abc86f93fb22b238bc46b94cd2b92165c9d386af291221047bc934f26723ce4ad78278ab933fac1b1836d22ee39c486594a2a6f33bdc9bc55c783c643c2ae2c8e50572236420d8f131e52459479e90cb21be100c99a803327f60104138836320023bdc1b7807f03c207d40ef55c3a92e2284a76928d8cfe4a32ae0d3fb2b7f0fac1af50dd80fe4372adec4c30d5e13dc8088f372192559499c8270ab7704648934f5f8066028c7af4f6f874a0e841d483ab074e3dbc9a288e2ab7337cc3b154eda2b245bc92994ecab5b37c4a8a50218066544a7b7c8e307420e943958dd511c21c14a1488d909861abc45b8f6f11ae0ea41d394cd079a56cc469902111b61b249c292e9238a3ce47e4918526e20b9499c9499226e494c377835f1cee4fecad65477a7f6437aad6c68122a9408639588d70e0a0f34ad988d3074a0e846ea94291fd60f2c7b78e7f11ca0ea41d583a7299a408446c81bb037a1abc2618e712196528c3798861228d528e46c88d700664cd413a90032946547cad688131c5e409444e889f273b1b149274f6f91ae238c47083cb079a52dc3958dd5074a0e841d483ab074e533438294291fd656cc81088db0c422362810c8d32af239fc4728f45083623648b28f290986100c7898f3d219640847b7939ca043234c019933504e209d4a5182d31dee40840fa80f528ed56de9cb95b5a7f640a2ad9c815267956c686582e0ab5f0a1c3c19280a4bf234c27b881524be4d2aad6d0552946432c88b4ded9ce64e9c2448ded248156ae1b18dc91b9b0d7c6e68362ab530bf49235069aaf65634aa5906923d2564485055a7a68a238aad2d53928f9568e5b28b2f2321568646b848b110245a2acfc47924d556768c891e1a3c23c42acdc8d50076235408c83bf2199566678b9226aa1f234c96e83cd079e235c408848b0e5a1b3c7fd950eab2f049408a9126ab2b0efc1375593a456457aac8cec91819563e4718d212902348aac6cc352b1a30d44708795186d563646f82b3186d3beeabd8b271df5562e5a9909eab13234c80093c9061e0c5c94955879d42520497c55859e8e258479b52b39d4e13dc9598e949c6338dc71855838d0a079c46d4f798c7e) (ReplayFast.packedGroup 6 0x17dc2cc914a9ae31ffc99c8ec104f209c446a945911ca236c20d9165080e563c7a288e1129a0af479483cf11ae0f2c1e38ed1202a3dd479c93fb269e0d8c9d095e506de4004b0f8d711d0646e489881e129ba394aa63cf6f11aa0f3c46b83cd11b2130c791912b298e1f443ea962911aa235c46c8ed10b3240a4714868b1daa4a7c36888dcac533cec23396150a6621647009282ac4f235426188712922414c9dc8f3929325162b12c6fd20554e1e47087d7270d588e3c994871e4d52c631994b0ac43487479e561fa672461440a94ad2bf2234c0518f3ca5ff235423392ff0a65587645b88dcac37236445096198b3e5062b0bc8b711b9585646a85fb08ce4052b09c2bf05824e72b08d1bd288557c657895f111ad583e6fc8f46ac1b0c3c17882e4ac173ce489a560989863a764508e9cac0f3fdc37b93a6ac0b235c95a927ea51353ec9528f392511580e27e93a71e4e57dab00d3390fe60b8aaffc5ab2a0557f63f9913ea9631354a5855f1a76257c2afdc48928cd500e27b84ff2805381e70384fd0c52405ca9c90072bed57e699c87f305c947de37b882323ed57de37b91f6a4b7130c92d544fa37a513ca2191caabeb560c73a55f3916a23729e7cfc321764f3aaf8cfd51c9250ea9a5cde12695513e6068c0320b230549f093c7189a513a9a1c4b9268557bea4493f0ab9f3a84ae755ed8c0a183473b53db9c664f6aaf5c8d30d9e497a809d011202611fc4b890d29c43235c24586cf102a3fb49188e21200d511e23e94471ce5513e62f94a318e23124a2755e1a00e5782af4cb5916c5579e6f98dff22d157964728f4527423cf2af1d26f11b556ae7418e769b9b3734ad58ef7061e0b92aeec89711b1578646b848b102a3fec9a4506585060b926f6cf231c3639daae9c02d2ba5498e8f391e8a28b182c8a255079be644f2a8ad3fb21f5475646b848b203d569e340867f24c148963b189670ecd3bb69298f2906d60d9a6d9c7791ced3dbe7b788dc9b5f2394201841322c14336340867f25761ddc73b53cf9f163e9c9774e51a00e4d22a27cc5b28d631b49fa93ab199e32ec66e8ccb233e336c7c5907525de46768ce8fa6a3733bdc4778dc705c9563e4728403082a45929dbc403080e23baaafd25311420d7a7b7c8b51edd55eeabd955eaa97552c9db558dab1a563c8dc52cdab1e4b2c966543baaf6552ca1d4ecbab1a563c7655297ab1e4a5a775d54b2af63baa9bdd57b2a964dea9b7d58f25994a56ac79294a3d356348f451a3aaf6552c8d1936ea32b552cabd9194a37756348dd4fb5ab1a3ed28c6d54b2319479eaa5957b23cd477eaa5957b23bd464eaa5957b23254286aa5958d2af642829d8d54b2761465eaa5957b232d4ebeaa5957b275d4eb6aa5957b27593bf6aa58efc9e07552c7814fd5aaf63f528c7d57b2a96463a8d2d57b23493be6abd8ef916522d027c5d58f1f153e9eac78fa6a947563461d504baaf62c9aaded57b16494f86ac68c3ca10701fc8784e55a0063ee2aeac3cb20023bdc76055c988c642f27b7cf6f078e238a86bc7ff08e244fa92dc7ff24b53f467e890d69edf23947b783a507420ea41d394cd11c21e34ae488db2baa236435784c30c4253b433f86811caa1c848418ea72a9e461495492fb27c2238a72ac3a707420e944728f6f057a2384ae488db0f1e575446c86af09861884a7686830cfa1a0433f878d13220ea41d595a91caa0e841d494cd102a56f43818863116622c48254e5591a6573499c82f505f60bc472a8ea7274e553c8c28dcf2946494c45095db11c5528e46c86af074a0e841d483ab074e5334a0c902b27f6165c70e95ab2946529446b803f0d9244f4a278e770e06394443187669cab56a446c862129da1a0433f899111ca0af4864913f1bf2559473b82751caa494c45095db11c539563bc8e872aca0bc417a941920564fec2e788411caa37349e790cd06c636bc6c28db3054e3bdc15483cb1dda0e6a841c8e320f20f3c84155c5902a120495455c99ede23843c787930f1a264447282bd074a0e841d483ab074e53347d5939d24a6101c20188d90d5e130cae495c529da38bc86f92250ffe55f439095a72b9a475475393a72a9e373c18788ef294a02cc2388fc72a2a3d328eac7ff27f61abc7bc9099016a02cc1798dcf02f64334a59859508da235c85e8e72ab4f0e941d083a907560e9c469925f0d9e569c46b5225874e0e944728f6f057a4e7492988d909861abcae290df27f638bc1d094ed11c2572420184071f561e344c8878f07520eacad492252b9a4ce4178902b10820d8c8ea8ea7274e553c73e8dcf1dee529401988e311ca3d0c1b681bd2a0d47569fd88d91ef244fc7438e512aca173c13a93cf23aa4332912c8e107420ea446995bd0e0648941d283a107520eac1d3934511c5489646b88632b653d367a492d6aa0f45dc73854a58b2a4feca529506a9474d1447151d59b0a36cc15381ef23aa0aaaae2c8e5074e3dbc15e94b71e8a238aa46c815090e1d72ae4c3a9074a0e841d383ab26d6238aa52cdb3219953b674c94ec9edf23847b794a511c23dbc47283a507420ea41d594cd10c657243ff948d074a0e841d483ab074e4dac471548d91b21abc261948d2b8a0abc15c925b29da528c7a69253113a227c1af81191e7a49249ad900325ae22cc8164f4d91b20abc92d8e2f21be))) (q (ReplayFast.packedGroup 6 0x491e1d083a905fa491c138918929754dc68b18f4529024aac46d550fac622384a8788e3079e235c46e8f6f11a20e841d49091074a0eac1d395a92c4e0bf404b91891afe0b949b891852c663ac436286d10d92421446d841b03764e84837906727f636a47b3807f1cea3a1c6e0907d0fae1f543e89131253e43aab19c3a707520e847b788d12c62543c04b937105fa5734b1391892b52238c46e83a5075658cc42c88d90d5a52ec87393fb2c5d58cea6688e3079e0f3446b88dd29ce3dbc46882fd07520e9ca87809705ca46141d0963126e25734b1391892b52238484883a50756236435694bb237258bc9fd81171b3a4154a9b8eed264a1c0c38284891cee54e4928562f86be0d8c1f5836f224d58c646e88b511c9543e7b788d107520e8447188dd2a1e0f3c1e694cd074e2384b18886311a6205446b848b0d9e4cf491887052c5e3feab18c8dd116a2392b17cea7296a39f49b8550f91a6141ca87562da3de32f2a73d4e711ad508e3bc9422ac57235420193b72966440e0f49102a403012c04a9200a92f52d473984871d4954568ac915728fe545277dc6fd10de3bea9c2d43d1e7955fe0dd957ea05b54e48b75023a04640b2aead1d708ed3db62cc916ea62736741af54c7913e22744785371ac4e00c479f4f359ce647fe26991feac3f39f4af054dba3ce42bc8f455e191a6235caf0848b102a536a774cee907c13bee2ce88429b9b47948f44e07a1ce3814a0c4fbd8c4618947394edb8fae4e4ab13c2fd04e14fa69f488d29cab461472a4e9585ca3a54a4c4f6f874a0e841d38f6f11aa589c76d88e51f7a236426188dd09fa23844718e07057a1e3c79395390b2a418486f92532bb5381e47183cf11ae0e9c1d496271d4e3b6c47288dd11c23dbc46a8fbd074a0e847038dcd1df61b24b0f96150bf6120c79a561fa96e236426188d5215653b4470928d29f6587c9b88d9d2abe531a77dcf6f11aa589c1d38edb1f7a23741d484ff09ee238447183cd1c0e0e841d288d909863734a5b9477070e3324a768f91196e29b47818add079e2bc478788d721863f5460683c72766472477d904b165a2cec8d593132b7a2cdcac591ad18f2343c46d8b45288255248c88b6f18862dfc5bc951b1e223bfca428c1923623ed4a27907323c62d649638f6d2b061a5caea87ff0e424bec9304dcd9ede2354b138ea7074e0eac76d88e51f7a23741d488e111c60f3470383cf11ae13ec46c84c3074a0e847768dcd0c421b24a0c94ed28ee4fec2ca836f224e4e9c803961f0e0a4e14a4b4dcd874a3b6c7b788d52c4e3a9c1d388e51f7a23741d484ff09ee234c47088e3079a381cabc83a111b23bb47c88cb714da3c0c56e83cf15e23c3c46b90c31faa0f2c1e393b323923bec8258b2d167646ac98995bd166e562c8d684c31a1e236c5a2841b2a9246448b28b7f080e546c77f8dcd1886303447084ff18f213ec27e88d90d3e18a4a9c8b6f200e1c145bc93851e2252146648c1923623ed4a27907323c64b1c76a93fe9b9b53b4a3b836f06a24f640f18dcc9dab3ce4b14c6ef269d510647282af1f55531ea5b88d90986437c79d93fb2b7e5802830c8d91142418297fc2fd05c950765ac958316b5381e46c84c31142167c70390dea0db579c89e561f8cfa1a0c46a84c329f64dc4b0f881310163c8c94f889f0c823e4c75f4edb916a2372910cdff227949e646c86bb24f2488473b544f91c23154853944eac4f589c6d5c8b511b9363637f931aa49f30849278c22a2e3119c2b19170ac4739cc73c9036ab8316ac87b4e53aaea39ca7cec8d508da21d47ce4d7191aa21c4a485617a30a4aaaa74c8e1102a53a2b13cf6f11aa589c35a88dca8ef0d9c1b1925328ed589e1d088d92c4e585c4728f6f11aa0ea46b888d71ca64ce4a2c93b907520e8446a9459296e0e941d3930910ae234c7ba95c12b99394e7b788d507420e9446c84c32c4e52dc4728e5311b6586cb118d8d07d60d7c1b393fb1b3a36ac76d906d038206fab11c8e31ede235446c84c31ca6236cb0d8d7111ae2384b1394b711ca0e941d083a7299a0f34aed92530816437c2ca94872c463adca0e8f7f25fd394e7b788d51ae2235c47083a1074a23642619627296e53b4b0b88e507520eac1d394cd126e06ec46e930928fa218c45888571166234c76896151e72394ca6382bd055e0ae479e8eb7219601343209440a98f236426191612b9a494cb099499298e437a729c8d911aa3b44b0a8f39098653b44728e53057a0abc75b889d0c823dd47b08ebf2312177c7c982750efa4b5a729c8d909864584ae692532c26526486f85952c4535c61d283a107520eac1d3934511c553763bc875ea90f3744a4354c78f261e3c261859525a63c9c89f909906260a0c469939b2121589eb1388e2ab731a3c47852ff91aa119c97f853310b23804adc562791b2130c4728f6f11aa0e941d083a907560e9c1e683cf11ae589cb0d8eed2af250649fd85990b2a0d8c1c5836f06d6449c8b18f3d057a39e447094c7283a4ce43ff961f1ce6401ca6e8278ac4f3dbc1e788d7079a236447283a507420ea41d388db08363d148b28f29057a253447094c726721ffc13c96272c2a1e0c42c9282ac4f3dbc46c83cf11ae0ea41d09617074e236c7a288e5074a106c79482bd22ca253447094c72c4e0eac42b8d70a9bb1c14a9b51b991aa) (q (ReplayFast.packedGroup 6 0x18f47bc544bad0e512ab2ed65d11c95aeeb5d88e4a8073a9ca0155159d725452a3ac7f1230a20043ff82e711a2025ca3a563f8e4258fab3bd67711b945c68b888d0abef1e3cafb54879ba6521a959c4ff2565435e86b88d0aaeb3744aba4fab9f562392a75cde729d5524ea4988d2a8533754a14541b9ba2506aa32cd5d28c95bb61968151076a4d12abfc33d2afd3a462148e90abff188caff525ba4b6237aac2d58511a1492e92588dca76b1c8c9da4ed9a0063b6276ed48f1db95a166388c4928d6316c9fa8c6d2d0941ce01a80ed0346011488056a9ad5241cab75c2f924995ba646b88d3102a122caa394f71ff63d22b73d3891e7d5b96157953eadc7523479a53e391a603b49f1526b88f649aab70c27d050642629bac09b013a246c92492db1e7a44b41469374adbf3ce49c9566f95062a04b3792c0adbb013479e56db855e0be494356d9812e50b483c505b91a244f4a75905aadaf202c47853e591b6135c9f2512181023d6489056d58f123a2a8c1cc431d95365646a959505420efc6ca91832416046c87f56d3a892408612390209d3b3a7446c56d1837606f49c456cf88fa4b5ab66c6cb26a95b2e26a927ca1bb053c0a68e70a75f4ebc839557384760bf4ab9894f2aad40860a79020a313462466b543791a650dc86e56c996de46e2a24c2bb28915b1e8338d9321d93e2617f8f892bf1512679e94492afd5b165b191e0ad2f5a5caa456c398aa316ab60c8d711a61b3caf056bf9bd24092809c8d31bc2404a76bc2af1dad5af637791369e232284a445195a32a3c4274dce9b11a159de3109676ad77102c78c939cad73512486c56b78cca197c74c56b5899a44e27cdc4d31f3556e65ac8b5b203a56e2b59d44927395ac63eb9136ad5f3f548cc56ada3225aaea788fd4ad532cb49d74f01855e3c0298fc7d927254f3e7d28ee5279d4e8e2618f59228203ac96193a302be059498f50fba1f6240c87e4f079e0e56f2a4ed49d2b795a9e838963ca94730aca5155cfa99a0f5cae792f8acc73a9c92490791b3e598ab52c3531f9d5a8e41f883510c95a869fa936ead3f3d648a0568da5265a32b4ecb2d11b247a48348c21184653d43bc93fead3703c419793b71ead5a666009652ad2f59c45b1569585fa09eab49c8d715e64c048345691a7124cd2b47cc71182a417ea358c291d3e417c96652ef9f164bbaa82c8d70db254126e5cdcb04dd5a369db9686aab73f54743955b27895a2e54180fd150145ce7ea9173160d5a265828b0725a206bc9c6563b95062a04b1d92c0ad0f0d9c4938360ad0b548c94b50a197f247a48508c2118462a0c540942f0ade3af2b41c6c720f15a06929840b1fed3a461de8407060207ac748567f80760efc17e938904f559f607681a3220159ee83993ff25da4ebab3cd25308165742b3bc6af20f159d645a88e4ace7225c47254afa95e2362b38d0ad168945ce56f917311a95966b2c9072acdf3a1ca62566d96b22d6cafac1e52be959ae52a88d115be23544698a6b270650eaabfc14d2afd417ea51905f275559565a28b6329e659549ff5669968a2b7c46a8b6329e64b1c82e943aa3c741cc8f1966796b22d6c9ff81e703ca428ab32cb5916b6079c0f28f16acc751fcacd51038342440ab30d2cb199d3b868018ee0acbf30843be8c22acbb5124abc565ba0e653c4b2ccfa723c555eea789192ac87295456f96431faa3a1cabd5657a5a24e326d9cc21184653d46d95655a5da3f52b07d60f227d4f1e56f88d511ae2bcc98093429d93528c76493c6aca73054b1e55058b565412b28c105282d45ce7ea943b22e62c12b27cc7118925936a35964b98b63a7c7d992ccac932df4a8d56478076589a6c2cd852829591658795bcac7358e4138564394aa234456f88d51faa50ec968905cac834294583563f8492589ab1ecc29294558ee74294c4ac7309f4137563796c658daaa5d3b32392412c59e93992b1650d459c954b26873c3c7ea554b9e06552c9a18a6cac6f30545bc8f11180146268c48cd8a42b30b48de93e1288631348e58c5f242958be5b7962eac6b3f5459c562fa3725632875c6cf28d13e9e7ea9190a5df4bbc77290bba1763e9aab4d56923d141f68f190731b834794a9391e89b53300c60a506fa322559ab19cc5b295330a4a518c48a9e32c1458393c51d0657b2ad1cb392b4548569fb9294a6e33a1c82e55a39686504c5a695a2aa6f312465d8d7f98b63eca8dccb791e21508e7ea8b3916994de611d9378a48f09e44848276a32f465c839529ba3964fd494d9294a3130e5c1cc8e74aa1f3ce49548e771e92262c37c9142a64f235c3649326ac633dbc46883a92c6256a446a563191c60f3c46b88dd1ede23441d083a92c62543cad4918911b21ab49239423237200f4b13542391c60f341e788d71ede23441d083a921221cb4470880f24fe237436488db299a508c1d283ab074e39dc46c90912c4e00c46bf9537296e18b49b892151e7949fe3c1927eaa6f236474184c1200251da8c4cf6f11a2237447183cf11ae543c39688e1101e236492386ad299a539cb1883a1075242441d283ab074e589c8c48031237254dc31694f0aa6f54dc46c86ad11c2203ca5494b729e152a646c83cf11ae0f34776921511b61884a7d95e4aa6f3cf49b894b729e157968598e76a42b358c90a95e506a2045ca9b948f2951) (ReplayFast.packedGroup 6 0x106c965892d204253cc9ec9717241e3d0c1578f3d1e2259ea965c8e311aa10c44708df911ba2364a3988db0836130c35788a1116e55cc45888b51166235c9658e7d068604c47a193d9055e3c44b78824923ee581c74c90290b3a4e9c3159539288e12248dd52cb91c6235421888e1299a37e446e88d928e6236c20d84c30d5e228445b88b52e2e4b2c91583752c060aec79e93891cf2591c1e088650e56401c9d3953924fa4c8483c560391ae236cab9809705fa00ec81c82e305ce47dc4329603271246141e28e7b1e6202041378e731d624fe493f8489204a46ea965c8db1e860aec9c483bf2c8d581e9cb903d25055bc61df9646a37749042928f3aa8e722c445986211f015c7e7818f0e9f3755cc46b86c9256a0bf404b82bb1e7a4e2473c964705ca405c1e0918510ca401c2d590f71fda164c3a695d6ad130b9c7a19163230a4ba47a092aaad7f30b48254df9a99a238c470843111aa23446fc94b711ba22dcb5f88db037606f4b6888d91142130c357971722b2437cb4483d7125a3e6c46884c320424cdcb808f3d1cfe5c7cae64f9b91a63e6c80391f72dc639cca478e79241e51cab44c8d11bf25afc46d88d9098652dc45088dd0d5e437c8ac97172da206ec45b88e311c210c446a88d72612234c99b9689062646ec1a083f12b6146ee46884c3114246ec99d8f1121965bc4b038f78ad132fe46fc96bf16de2b7c52a8f051e1a2bc478795bd168a234446e88d90d5e52dc46b930914da590caa491b91802303460a93b323922cb459d93992c92520c82c8ef923563c2c60d91b127c2464426188a11c5e22d468788b718f223848538ce50862310c788904b20ba5a24b8991bf189631848f68c7118da51ac9d58e9f25964a5c65e971d23dd51ce79e9472ae3f4e9c17f95aeae3b31548f556bf91ba22c44598df9296e23444708f81a962236445084c30d5e3e0299bc2af2e370bd4ae64df991a22384471843111aa37e4b8d88d3266e236c46c84c311ba22d427b86af23fe5c5cb60900723ee39cc73c832f2423106ca249162a66f2384b8d88d111b2130c45088d309ae205446e86cb29261abc310933729f65602b2acf3d1e855c6e471832f1bf22344a6688e311c2339421888d52e36234447088dd116622c4a5888d91142130c35786211f015c6e46d841b11ba4ea445b88b3116a22c463c8d0f1e860abc15c8c432912315446c84c30d5e5c5c5b7971b11aa236c46e88d111b21abc26197172752106cb2a8af1125a061c9ec970124224fec86f90290c5640f49739007250559565fc8adf2766472477c8b2d167646ac78588d9168a303452a8f051e1a429c46a8f0f2b7a4e6459b9649169a520cb2a8c19237246c4a958c011f6a412c60a91bd18be31c4a358e9f2d56312462d8c6d27564b32b8dc8d7125a4f64b80967b829a48449fd90df205218ac81e92e7200e55448fb847d2a715a2659688d9181a2fe456f968923ca59ecab356ab981a2fe4b1e97131842308c8c882a12d553e0699f971722b2401c33e91f71ce6511ca4a8f390e061bec3da87f9295e43349ea52b589064ad47f685ab2aa1596e6068bf92c92520c60c91b11f6a46f4a2191b91802416460a904b18be31c4a3593f5252e32ec9d58c6d18b63124b1e94a31842308ca7a91e50ef20a8498a965aae33315460690a72e26312462d8c6d27564b326fcc8dd11aa10c46fc91bb11c60f5cb8c88d111ae23847c0971911a6238c1eb88d711ba1b3c46884f711aa10c46fc91bb11c2236445084c30d5e1884788934d202652527c0c8db08364ea4a448f80a37708ec78082f5237537e645b88dcae33238c470843111aa5c6446e832f116a08eca668df907ae235c46886c92e363a9cb3b88d8ae370c4c78083d711ae08ecb78971b11b137e646d8f431bf20b5c14392469bf323441898f012752522411d83d72de2236426186af1fee5c5c37b93a71d3643246fc93f11d6e1a84b5f9538ae371b2445084c32bfe581cb3b5719916e2372b44cbf915be23548f496892d395c3e60c8c2d27c246f4b875385812e4e14171511d80760bf488e5239950648e45404e8ba08a3a2ab8bc8d90c523a727c0c8d3102a53347c095eb1ece53dc0c6818920cd5c5641286310b26169c87b5713ac7a528ca7a91e527fe559ab88cee71d3d4cbe469848b0db24cbab87cc15209658f462f964eac9b31c4b26570da8d631b48c3924da7564b32837c8d9165a42b4837511fa23e446c8fa8f5924995c2e46882c1058610149de9140a7bf07a49ef570998c231c2b83cb0503662c1ab82d1932acd4c867589320ae070db4a3b570191b640847389083837a53ca745c57f1d15560eac1908311b55a6e07580ef01da5a6ab7fc96f226d5bf60f49292adf71f5c89a56f9a4a64d3aa79c8db03f23cc2aadcb4511b65954aad94f2adef194c32854b189f652c2b20d64116095bd618996f39e7a4202b78c2ff237657e2832d065248d46ee1419246a6770ae499d4eff9cee3ce489c568598be5a12b31d4b72cc556be46f863d2b5d511e27e8dd1288d3e263f98f88a7f3357c6b093f8a35b46b477f5519aa323bfa8d7d1ad235d3c2ea8c91ae9f173e2c78553e1a7c246eab77d3e1189d412e9f08c4c9d573aac82551c9a392412aa8dcb7f2a3556f658895bcac57101cb155289a512238293ccf2324f14cc699888de9ef3))))) (q (q (q (ReplayFast.packedGroup 6 0x339421893b323923be446a8b4325960f5c9808c0d2c8a205459e91ab16a24bac8d788d9165a188485691ff166e3e04a098a572a36520c60c91b129e62bcc9e3919123c2300482c8c1527c22dbcab38c5529f647948de971321425936b778c4b18be59328c5c3bf2c8d53ce469926f2bfe1414a5a9007202e57da7cdd2191e7d4b2eb4488d311ba37e417e88e111aa235c46c91ff2bfe5b0411d8287248d5b0646996c1200e47dca5a5473904657da832c23b20c95a2646a8df92d1251ccb4488dd116e37e417e94cd11c210c446a92cb03765b449c28f9aa597238c1978bf90862238c46e88b52d12235496588d9215a2d0c56f93b323922cb459d8b5116ce4c0447094b7116622c46fc88b72ae63e0452b8f051e1a591459b94132a36520c77c91a9235e303460c91b107aa0bf462a80970076372c6878c79214e3394a798bf90862238c46e88b52d122354965902111b242b45a18adf276647245968b3b16a22d9c98088e1296e22cc4588df9116e55cc7c08a571e0a3c34b228b372826546ca418ef9235246bc6068c1923620bf404b803b030e06048c58f3d1b3a0efc87e518b8d9206040c39573181a23641ea94b718aa00ec6e58d0f18f22fe48538ce520720b8c1738b6f230a46e4a7d8c0123165c3c62196b726c649a4955927f2b2953ce57993c7232247846009059182a4f848de94f3055e310c8258b6f18be559c63891e528d6528c74f8c4918b631b49d592cca9e7429c62a90ad16862b7c9d991c916762d445b38a571e0a3c34b228b372826546ca418ef9235246bcab98c0d183246c48f08c0120b24f848de8c15296e4d946878c7919ca23541738b6f230a559ca7d91e52e265bbc62f8c7128d63a7c96693ab18da316c6248c4b188641a48f496b714da53d48b084d70d964a34796547391b65b441df96469e233c0c7828a6d14ae581e3579308a31723646108c2329ea09648c5928d279a45ba965d6891bf2237445888b5116622dc47188e108622b7c9d991c91df2235446b8af10d922bec96594b71f014b2e52b8f051e1e56f459e91ab259648ac1a19606a5972fe45a18b5125d646bca5b94cd25d20bf462a9573012e00ec6e58d0f18f2429c67288d9165a2cdca0992cb0492535c79c8b6f1e220abca9f91851b9e4aacb5b9362ad1310c446e88d5116a238cb4488db28e624b481094f3241e51247a1547391c60cbc5fc8adf2766472477c947314ae3c147868af11e1e56f459e91ab2d124e648d788d711c6236c20d8b450862237445b8df918aa55cc60688b51a1e31e446a88e1214e33947a182af0576310c5b79649290630648d88fb5237a23645968b37169a54ac8258c5f18e251ac74f96f1271204c49ec955b237230046068c15259a5c3c9d58c21184631b43bc8c5b2d563122b44c8e3065e2354b44902111c610c446e88b522f651247a1571981e640328bdc8d52d124084471892d22f63cf40a6917ca2f723648568b2d15be51cc52b8f051e1a2354b4493012c8a2cdca098b430862339447088e31bf2237401d82fd1b9622dcab990a7116a343c8bd824923ee5c649e3919123c22fe49d991c916762d4c84f951b29060f5431088a118aa303404b8c7905ce458c86c91851e825adc6218d950fae130434084cf270244e26cacbf918022b7c9d991c91df22cb459d91ab14ae3c1478688d52602591459b8b53213e46bc60c91b12e1e308c6d9933f28fe3652b8ccb2d15be295c7828f0d11aa4c04b228b3711b2504c5fc93b323923be459d91ab16a6427c8d79021125a0f5431088b705fa3154ab9809718f222d40c386c92bfe5c64aa9881509ae122ca5a855f01e6403483c57198d922fe4a8d9483181a30648d88b4311b242b43108b2d1faa46448f08c012e3245f479e57199a1e429c8b190d91e8249cc9348db32e1e310cb5bc4092e1545ee46a83bf2c8d5a2646e88d90c4222846fc88b72ae610c417e8097299a238c47088d511ae1b24b44922b0686581c7cd8249048e4e248fb94d71e7a39ec8bd82e728ce3d648c2848924465adc955568997f22b7c9d991c91df22cb459d91ab28e6295c7828f0d15e23c3cade8b3716a6427c8d788d911ae57fc46e86c9086222dc6fc8c552ae630349b288b51a1e31e447090a7299a238c67288d52d12106c7a18fcf055e0aec6218b6f2c92520c60c91b11f6a46f4b788249271247dca6b81312e32235c7ea8eeb25a229b424596b729d15c668cc96972a5646e48258c0118be3054b878c711842308c1a9946b0ef20a8474b8e9f29e2523cb8c96e32cf55a2646b86c911b2188445b82fd18aa55cc04b88b51a1e31e445888b3214e533467292e928264b2c12494d72d123ce41578b6f1e213e6e46c8621116e0bf404b82e305ca3e6c8c294fb24f9581e46b86c911b2188445088b72ae60bf404b88b30076533497492cb0492091c9c491f729ae219479e8e7b1e720f1443382e728ce09bc8c284892aea53ec95292ab24621df494688a5098242c471d9138acf729b48c956b78cde3fb293ec8d70d92236431088a10976135493e869d292a5adc2418fec9e23310c5fc951b2906303460c91b111b222848dc8c012e1e308cb2f8db3219a13048ab8841225d4b2e1df96469b970eec6e554d7a9ae235aa39cdf911ba22dcab988b1116a22cca6688e311c210c446a88d911421abc261947311b6) (q (ReplayFast.packedGroup 6 0x49ba88ecdf91ede23426e5cddf2025576646d88d70d9223849bb86310b563fb497495d89dcf31b47735445812e511297ed48518313e0626186af1c5d572645b88dcaa1b07aca8652e591b616a433f92e49fdf3d24954848325ad4c764b98facad83120c7dd55e9a1965112b58c4bf2d61394eb188df8a47b1884946916eab9f130c3579418a6eb4664b4b5097a67e488ca3f8f59212d369e6118da728fe42cc99f8db29b4f369c84b90551eb2488a6c5d47f23ed584e241878325ad567e0dd8f44adc706f47a255a9848a56a2747c621251a1942b7acf8b1e293d7e8658f5f2de947de46e86210d9241e26fcc43119ca238447194cd1bf221bc46e88b7116622d445891f711b6106c747886510462094b71843111c2238c6fc88dd116e22d48fb8e8f299a21bc432922b11b2236cacf82af2c264a1c7a18ea71b1606ec96d93752b9a419446991ff202d567e1eb88d72456208c41288d911b64ea420d86fd299a567c45b925b2ae62342acfc8d323fe52d43678e732b3e1214ae7902524823eec79c8737225e130473b93690e06450ab71d6e3055e3e8ab71c8d927521bf4a6696e315be236492d8a571e0a3c344688c43213a30345a28d0f18f2429ca6693b323923be446a9365247a2b7c46c925b14ae3c147868c43213a30349d48b451a1e31e437e90a7299a4ecc8e48ef925f6394c96392d12352591459e9399165a2cdc5a68b632a3646b48db8b6f23725214af48a571e0a3c34b228b37169a2d8c8dc88d11806559c8c88fd52aa647fc24594970e764b5aaf4cc552e1d48f646b8af3278e4c04b228b6f167a4e64aa48b2d2c9246e48d59191235a52148db923d2ace4ebc5ac8b5b258e29b481186972b8a47fcaa8523d98063154b8756e391a647fcb7194b5102a39cca4b94c1247a4b5c39b8fcb0f7257a483f524d98e231b4a35924cabd31b1c867555baab657a288fc8d1277a025c01d911eabcf579c73b4e8f8e4237e28fbcdf911ba21bc47094cd23ee219441188251d1e37e4b6088d508622384471886f11ba22cc45a88b1116e47dca6688652456208c412931d19ca025c46c86211fde0f241ea95c9055e5b941878f812d6e45842098e91277a23bc01d92fcab932b7c9d991c91df223542188ce511c253346fc88dd116e22cc45a88b123ee21bc432922b1046209498e96c111b23fbc98095c915e62becb228b3d235642b431088a1012e42746068b6f1a1e496c52b8f05278e2ce45a9909f2c9246b48db8b2d23322d8c8dc94851b96488c99f8f5928fe44726e5d25b14ae310c4509365213a31e48538c552e1e300cab3919314da47fca4b8e7308be372a747c8d309ae1b2ca5a8815219e121c80b91ff11b14bf60f491f4a8db51b479e55c991b2228421888e11bf221bc37e88dd116622c445b91f7299a21949158823104a4c7404b96c125f6572497e86211142488c33f933f09761aa473995750ede3ddc83f88a51d1d4bf672982af2dca461497e4e8f90963a3a729cf39225e130425d8f491ca54b967d6897324d13fbe31088a1012e2dbc6878adf11ae1b24ae48b2d1fde0abcb72918525fa488c97290249fdf235c97d90ad26ca31e4621970511421bf45828b0725a2183c3048fef1f7641448978683114a3a3c2609210a5fb4bec97e92ab09824e549b1928928fe03cc9af5705a76647245788afb11ae572452b8f051e1e56f459e8b3716a6427cb248fd523322d8c8dc9485181a427477c91ab235a46dc8538c5525ea5c3c5369705180548464248e76ac2f4d8cb0b52f591ae1b2426b92f5296a122c40a95a1114a4b5c2af8e3f1eed5726a5893a72b9239cab60c8e111c637e443788dd23ee53344328823104a4c741eb88d711b25b0445b9572ad83234c8ff94f29b971cfc7dd50a198024166a0991b8a4ff2a0ca628a80a63b2344a5893a71ce6419446c51f78e4237e29bad24326e9575e300860311e14d5646984d7102a4d5ca4b506591a21ffc2318e9aa70f262c9c356898982133c89c518b92aa4362965c23b288937e646a8df92596462c96594b72d1223746fc94cd11c2235483288d911a647fc04d8ea70d96135c40a9355219e121c80b95d704924e248fb931cabaf591c1e088650e9a401ca8185a72bad462e46d96d1077e591a832d2cb1bf2235483296d12315419656f93b323923be4b448a6b1e063c3446a88e1299a23742188df905fa22dc832927f2602591459e91ab181a234c96594b7116a343c63c88b111662fe48538ce516862d4497591af11b22cb47c08b6f215a47fc59b8a572c9253cca09948315e64f1c8dc8c192322300482c91b12ace30549f091e529464284b778c4b237e3184638946b1d3e4b349d58c6d18aa316a965c8d51bf2237445a88e308624b2c46d8dcb24863d0c16e83bf2c8d372e471832f259623546e588dd1bf2236c21888b511c65b041239210ad8323541df96469b972384b4488d311aa10c46fc82fd11ba22dc83292cb11b600ec6e588b511c623648ff96c11cfa0cbc83294cd1e860aec9c4924705ca371c6e791dd1dd20f72b04c8d90c521abcb0452cb91aa37e4965963911c6237445a84312316091c1979210ac735a2446e88e111aa37e401d82fd299a49fc1df9638a4ff235c469950524de140cb6052cb95be5a245358f031e1a234c46e88b51a1e22dc63c88b111662fe447090a711c6) (ReplayFast.packedGroup 6 0x122c5368f031e1e56f459b9413116e23546fc963111c60cbcb23823b11c2429c6728cb70862315445a8d0f23ce31e446d88d9215a2d0c56f93b323922cb459d8b5116ce3be48d48bf9235e23545b7965aac2f10c447096171dd222dc46b88db26be0a4417e82e4a1cb43944c58fd69dd322dcb1888e1299a37e4471832f11aa3ba4469936511ae2364b6088db0d92535c79c935f2c2e18848568b2d19ca10c456f8c792b4653246218fbb24a6227c44b896f2d0e343ca7592612b4e44dc1c484cf24e63eb437994f1115216ac5b79704ac2f235c47088d51bf2238c19788d92d82236c3648621299a10c49af828b29ae585c3f882df101e427c91d561791c253346fc88e3065e23541458ee911a6235c46d86c929ae4d7c46c96c10862568c91d82af0816585cb72523b9e7223643108feb1f76494c4b796392d0e4984ad394ed05aa0e2474184cf227251fc357923a9dd3235c46d86c911b21884ad995051dd21c14260868124e653b445486b125e9568e63c963111c2238c6fc832f11b2533446d8c0d213a42b45a18adf276647245968b3b16a22d9c77c91a915e22bec8538ce5196e10c43ff95a311ae47fcad9950509161c14b4f92d6ab47295c4698a6d2aa64d9477595bd18aa22d48c895a31a1e4784a8d9485235a30648da8c2d27c246f4a21936f27ea51ac6388c5f2096479eaef8c42ad3f1cdca4b5631a89e0f3c4714ef191a223643578621292a1dc4778544fa89e58c28bdc8dd0d5e13fc8fb54ff891253fa788cf1111b9513e46e88b7289d3bb6a5b862d22c5427e7f7840b26c649ca7c0cf8111b148e60dd8f12a12b130c35794eca89f513c4714f55a4a6225c9ce544fa89e23747aa809711c20f3446b88d51bf20cd41da88d9212a10c491c953105761c8484f9253113e2274776955f2d0e36748fd8f3d26b6574c801900125ae3a0c3b5917b205d427e91c82af188610c46fc88d5076a0f34a98872107960f1c7aa969b012e4d9447090a718aa42746068f9118f22b7c9d98af115f6235c8e48ef9165a2cec8d588d9212a32dc76d8ee914da3c0c78795bd166e2d4c84f969f25a24b1c7ea91992d2e546c8d691b71f6a46f4a2196c116de46e4a428c19185a412c62f8c7128d64fd48e68f6f14ae464c8f388d711b21b24310867f229a4094a8a90031eb2465a8f3d567168a300c8f38c1523d258f48f58c4b23de316c63693ab197633448f88cdd19b641d47e18f8b1e2a467445a8d0ea89f3dbc46851979f720b4c8a056c191b61b2431092e4ad3f3b6c7a492d7090639dc79c8fbb2afa4e4c8fe969ea47310c47aa83a905fa57327aac8dd15be4ecc8e488d51bf20cd45968b3b15e22bec5358f031e1e56f459b8b53213e23841e688d711a6122c84a88151ed61c14381948f19923a4484e8c0d1f220f2c1e38c791df246ac46c8cb708621b3ca7b8f5524be3a8452b917323325a5ca8d91ad236e52b446d8b4508363a5c1c38389247253c48ca9485183230b49f096c1055e310c3908ee91bba38649ff8897232e343ca2756c191ae0f34469848b212a20547b586cf0e0a0cd4a5688db08360ed446c96392d82235c469848b102a3dac38294ad11b61b3c124923f1dd23fd470c56c1ad825bc2a56c8d711a6122c937901f296958e692988972bb537e66fc911d079e238a900d2011e7d44766fc83a52239447e26890cea23b37e488e8f6f11a1447688e88e29ca7228476d55c9876e3e3ab38d1e12ce2465288ec4311bf24474ae488dd11c2235c72993a9223e0bf4b1c93a911c2106c91f94ad055e4812a56cedb11b158e6b1c82af29925734a568ea711a61b3cb3d56399db6236288fcdf9079a572488e93a911aa10c446e88e11ca6425488f82f9055e58e415782f907960f1c1e688dd11ae4254124839f247e543499188d91f623ba446980972dca5c2c8c284c30d5e4e02b1cd5cd2c72234a88fc4311bf2425472995c9223a0f3488f88e1075242d446a953111ba235c46c84bb2d56234c04b927d200612249ad8f3d1cfa4a3c739527da12a49f446a877307423e3a93ec72125ad59ee2458ffaa70338bc7f74f8f80765a52b55c7211dd142d69d488e10dfa42d47fb93930faa2354a9888dd11c25aac469809705ca461447087fd1f1e400c9ad8f3d03763c4a7c7c72111ae3fbc96b917b20493b6676c8f8f23b945ee36886c51eed5aae3908ee8a23f37e41e695c9223a0f2c1e384311ca642541d488dd11b2496c45a90990836235446e88e122c258e446995cd061e0c046d793b703d2447ab78c8dd2c731c84774c8d70d9e20542459230abb3122491b511d91c64474ae48e531bf210c4aec88d8ad8338647fd8ea72991576645083cd11b6235c84a88e12bb20aec1578edb11ba1b2431092e51e925b0412491fb1fde4b5c73e880b102612242418fbb2a1e3ce473b87fd108a21249c992bb11e212ec3548e7322de20b4afb56c19142238476d88d711b61b2431092e51e924d7c39096c0abb323841e688db11ae4254aec935f07525322aecd5d911b95b067f792d7230a120c8638fbaa8eb49cc7f755d991c2228476d88d711b61b24470862125ca22847a495d9049251d2aecc8d711b61b24470862125ca4d7c84c82e3230a5bac7f784bb2bb13b6e2608edaa8eb3fbc96b94752d81386670c8e092725373e3eb84b527254d7e7539211812e))) (q (ReplayFast.packedGroup 6 0x472477c8a6b1e063c34b228b3d16a246ac97588e31f222cb459b94132a3646b4b158bf929064a0c63c88911a1e577c62188e118aa429c664958d16de46e2b15d62b18f24f54a7688e307ae23549808adf14d63c0c786964511b62d0c9d991c9167a2d449758ef92356454c46c8b2d166e504ca8d91ad181a42748db832f25ea0af444895db0816310c7da8d0f196e33944708c55214e4532b15d2f50f1a2382941c8b711b94bd69ea8ce522a6237446a94ed26022d0c46d8adf2766472477c88e311c237e41eb90a7196e303419788d9165a3fac8568621167646a45a88b6725ea31e49418bf9235e58ac94188e322a637e419794ed125a2354b2382472c5e3cf40a681192b7e449ab17c8d511b623748a988e31bf253b41ea92f52c5e0f24b4d88b5012e236417e900d00763a441978daf2c7241b4b4695daac5f235494192f511b64f5447191531bf223648568b4315be4ecc8e48b2d16762d445b38ef923522fe48d78c791f2253b465b88e1214e339446e930114d63c0c7869645166e504ca8d9483116a343caef8c4319923154b17562b91a2295484a8f050cfe3c349c69645236e2cdca09951b2906306461693e1116a343caef8c43209646fca21936f27ea51ac6388c5518bd5a36b4694b32c5607a49d1952f21fd4a0e94188d129da4f5447183d7213a303446d915311aa37e446c90ad16862b7c9d991c9165a2cec5a88b671df246a4980928314ae3c147869645166e504ca8d91ad236e4bd463c8cb711c2429c67288dd2d3e343caef8c431f6a31548de94431dd23f549e395532d823bfa774c8db11b242b459683d7181a32dc5a1919123c2521460c8c2d2096317c638946b27ea4a5c65d93ab16de31b48378c5b18063ba28a6d1bd28864dbc9fa946b18e2317c8258c2d183252145b791b8ad3f22d446e5283a7aa53b447183d70e42427497a8c7911b6454c46a8df911b242b45a18adf276647245968b3b16a22d9c77c91a9299a2374310832f181a32dc47090a719ca4c0484a86af098619fc340904d28ee4b5c1c695c52a1e29b49418f03278e3c348c896452a92546c8f091ad290a46dc60c8c2d27c222d468795df1886412c8df944326de4fd4a358c7118aa317a97ac8b711b94d9e24388d2a12b425446c53d5a9da0f3c471515391b62364a2e88e09cbb234452b9552a3cf4af4243876126bf1cec75256179322550a83bc3c120ed568e61693e0a49b316c926570f8f421e746218c692e1d4ad6ab390ad11b14b7646c91df25b949ae84e8bf89ccb10c4a2e88e0a5bb42b4ab3544f9e1a5912974c6fd0e8153b647194ed0862236c46e92e90c422362974c8dd11ae4ba4a2794ed057a236c36492dd11b23994a27878d11c1399691d8e6511c14b9620993bca5d3235c46d88dd0d92238496e944f25d22354a7682bd25ca1e3493592b5065e0efc7f5938d0f222364ad18c43196e339463c90a7181a2fe45788adf2c2d4ad646d88d70d921e3c3c992b511b21e34a33872f2aea122445988b1202623449af9081230a479c918501391b2228426186af292a3a64866c775219949ae7b795a911a14b96a2794ed11ae236c46e86c925ba235497288e125d21e3411d899111220af446d86c911b248ec93595a3077e5a54197963911a2236436484c328061abc8098e5cad2b08ec01d96e12d293976abe9494a47755cc18988d124764202869c2fd2b994b9646b88db11ba1b2496e944f11b223843c787930e424b92935c8db11a6135c3c9878f13221b2437e95ff28ce1c84a5a8485116622c493590d3219e39743dd87bd24e6454c73b92bb0f0e4f52a7fd3a72ced4b9697492e50f8225cc3de8fef1ed61a04a7f52e591ae236c97292730f761efc9b3909b091216ac793523b8d5e4712732c78f295941b6179830f05cd3bc6abe8ef0a9db513c472879111c1569e6ee8ff2a7373c3c7818f0514da4e6c52b51e78eba1f04939511d906620ec43255dda3725c1659b9412a89f238c46a83bf289d4fc638295b2a93f32dc8df8c61293d513ea27832f11ca22d446e5475a8ea4fc2a27c8db11c2513cb828adf27662bc457d88d72bba239488e91e711b22cb452a8f051e1e56f459b94132b4e577447288db08624474aef91e725ba2384a7688dcab4f239421895df1886343c46d88d511b242b45a18adf276647245968b3b16a22d9ca8d8bf929063be48d491ad11a2130c7c88cb719ca31e48538c5511ba1884357947719920e24ac691e123223f54b2194f114da2054a7d54ed91a21ffc46c84c311ae1b2431086af29da569c234906cabbb22d446e544fa89e2394aee8e650c6a2372b8dcf212e35427e79c860b20fd5c1645b88dcab470cbc157840b1f460dacb4355df865e577a99dc24d267551d637c934ea93f510ca4f52e5a5ca51d2837cb4320de236a774cc152951545e3ff9516acb7132c7d6517391a629ac8b9561796864ecc8e48ef911b642b48d48d0f15f62dbc7888f0b1e1e46dcade8fb5167a2d445b3964929063064616904b237e510c9b793f528d631c462a8c5ea3cf479c46e4eff8e424beca6688152b66135c2458fef0e064b5c8e884c10d023b6c3b68eff113e22742b588f1115253a2a4fd49f26dd479e46a8df911c60cbc59688d91fd62b7c9d98af115f6235ca6688e12d82479c3909616a3cf591c01d82fd04760924137905525ae) (q (ReplayFast.packedGroup 6 0x106c1a59164a9bf537c1af4f419e82238288bc095222d554e7da91bcab3b088c14b8294a4cf482c0ce4e379c6e4c749335549a4920b8aa79c4bb20c14b96356859f21d1369e2608e8ea43f1b0c83f5153a26217d290ed21d116a239298ac8971f75487645b921c9fbf1f547ef521d916a0cd490e83d31c8a093ca9a83b307614a663fc8f92a43b238c90e88d31c8a4a64468824f06260b840508ea7262a4cecad891532b3e04bc46d90872cee236290ec8b5066a093c72283d3262a487446884f707660ec4a9a88d9243e236c6d388e2a43b093c72283d3262a48741d983b102ae3cfc924933b11c538ce46c859921d238cc8b74d958b3248f2a91cc5b20ea31b4a9193189b4f5194b719152ad2b130c830537fa6fe39caa1bc8d3286e5a52b26d0d112ee3ab29f6c8e302664fb28f4c1a91ce94c5698a88b511c93cbe0fc8f2e9fbf1f4479c846b1fbd58ce9d5963318d94c561278335085e4c52884d10927794c664718cc91f224c62a95d1370c863f2a98ac8b711b20f4c49e8215262a0ec48a988d12a6a54aca0188d31b56487c46d96e311c551be314946eadff3eec79c96fea43f1884365921e9e6b3c9c79a515382b2454a837c8db03f24dbab4ed3111e3b41acb224fdf9fbe4052a95c8b700a60f4cae6831304ce098c17082950762028c0508db722a54a661279298ad9f52dc83c4ef186220b929b7c8db083604cc8335509883654229cfc8db08364e7ab46cb37293f50448dc53119e1a591498895bcabbf1b2c75d543991a603aca1c53d591c604a41c592f8ab630c4cad8515382ae39c290ec05124394c562178335127a0ec40ac8157042a492479f5375965a2cdc9ba88d89c8b10c445a88e49c8f391c7228864ab9f573c46c51b3981a46dc8d98c21184653d460c877929064c54732cb632a355bde45085972dee540aa09d41311b6399446c55cba026097c13595caa027097c13582e2a82723541df9412abab575477054eda066310a97acddf0b3a3a3ab15c86f0e422192a09d4132c56234497a94cd11ba53b446d960911c226443c787931e4e404c1eb88e2a027236431086af098622848ac867d21663e04b049007288e39dc45988b10df61c0c80987672286202cb1cc845295d504ea76941307ae238aa09c8d529da4c0456f962b14aa3c14786964511b62d0c9d991c9167a2d449758ef9235623645968b372826546c8d688d109862374357862125ea58e43f68c7922a64f546728c0d0e421cbc5fc9483183246c447090a70f22238c7938d0f2bbe0cbc7f5944d18864e347da8c2d2096527c624963d182a30045b791b8ac7358e4a7683d711c558e646c962b11a2237446d862111aa53b49808adf14aa3c14786964516864ecc8e48b3d16a24bac77c91ab2c722fe48d7968d18f230348a993d525ea22446878cb719ca2cb459b94132a36520c60c91b111c2429c471832f2bbe42547f58c430cfe4e347da8c2d209646fca21936f27ea51ac6388c5518bd58e646c915311ba236cb1592f5112258e4470513b91a211a42b1913aac730af44c888e311a2130c3ff94cd065e577cb1c8ef0a0cb234427e9064ad1b4bd43c688e0ad2b03f473a562ba2a64bd415e88d52c565a5497a878d11c158aeb15915325ea0af446e88db11aa22dc470878f05fa5a3404b908111b21884b678a6d0d960344806907909ee52d48a08f592e2d5b3e46d88dd27aa58ac46a92f5116e23843c796cf2c8e00ec17e826f2d1a454ca768891012e2fe4120824716de23648568b4315be4ecc8e48b2d16762d445b3964929063be48d48f0b181a30648d888a10c424d948538c551a1e31e467293011e063c34b228b37169a504ca9591b927c230048de8c151e3a5a7446d88d9215a2d0c56f93b323922cb459d8b5116ce5924a418ef923523c2c60c91b127c246f445086210d921a6c9e390b3267e41bc6d991e52c7a47a4b26569da9fe295ca1d906f23ca528cb778c5f18e251ac74f92cd275631b462d8c4b23d25a746d3818715e55a3646a96cf11ba4f5497a962b116e238462a91532d1a224468794ed18f230346728b4311b6365431888d917f223549808adf14d63c0c78696452766472459e8b5125d62dbcb2494832d1a1e4c6ca96470482234c36584d725ca091c85394f3278e55248568b2d2b3a3c728f3c4f72ced36563c9878f26aa3c9a78ec8a105fa235401d8e7d2c12165c78e947f21665c5c3d28c431b293c7645082fd11aa00ec9618f1d22ae310c3408d94a5cb234c40a8ea72492433c73e84871e4d5b3e46e88db2d9e188446c56cfa99a23749ea92f52c5622dc46d88d52d1a23843c78793257a40d44129355012e53b48a988e3065e427437e899118aa224468783d5079231e460682bd19ca4c045a18adf2766472477c803b05fa420446c8b2d230a42b44508b3b23522d445b78b672c9246b48db96cf28fe1abc34e900d2586295c97291e71e0a554c8158f0d2b7a3f54aa4906f2372300ca42970ea89f3c14a2751f5a8fe47d2972d6b72a1a4b948b056cf91b22284859933f1e925b3c954535591a61b2c9aa568d84921c84b23562b91aa00eca76962b22a6236497a82bd11ba236c44888e307920f541978daf2bb658e4b4d840711c21e3404b82fd20da4034b46511b80760bf488d562ba9da454c46c8cb725ea4f5467288d526022d0c46d8adf2766) (ReplayFast.packedGroup 6 0x4232bb8c33f2ee153ce46c86ad29e5579ea7b95e6af3739cc9bb95d8a14b2c1c5828b5916b6507434b90a4af334fec7595797af26559abcacc152e2758f4b898c22af275074bc44f8b999e47347c5579191a62054aef578f82aa092c99a578d865e4a4c1b2578b855e48128a6c8d124b21aec261897522995e2685693ff11b63a04aae8e74ad134a3479c96891ced43c626091389b2336446cd90f0af0f4c14ad593c4af0b22dc46e4ef184763bc2bc1c31727795c1646c8b2d2e095e061e08864aeff52dc3168f42aefb236c2d586c9251a4c72aacc8d101d65562bbdc8e10e06438a872d0e511c15de646b888129cd5dde7ed8e811ddd5dd645a88dca11342240948e74a643238479c87030f1a4c82bb8c3b72ee15dcea4088a71f5d5dc611e936aaedf49cc954576d85f242d2860c25504a643048fd576b90f221fc95d5479a8f2165432e916ea18304bc8605769848a54babb3d253111e4582bb2c3b71e665d52addc8d9097a4e52860ce71218256eaa1bca83286e2a02bb1c6a10d4a433a96ac77125a93d8e472840b065e3d8abb0c8151f1943d67b384d721e95d7e471841b065e507a80dc47d1d494b7e9bb92dea52b5d2c9c6572b989231848e1944323965cac94a545b9b224912b28c75d0ed23a9414f9650ae2758f4b89877918415c76b8e8c6ea70f238426787d7114e1e449c3945aa8e71caca39518b91ca462c80d575d9d4204cc84d575b8df21d02ab7cd5d1ab6400c245956f26695d663648fccaba3237c46884ff0fe61abc26195d1219142d64688f2b216a39d29e1c24527855d5e46a811b033e43eabaac151268957c678295f0a6f74deca1d88d4aea70f2c9495481a902238aba8d499043e09c2831cde51bc64d9493f88d2a31f11b435a8532a12f39cc24292409d573aac58291c927662b7c56e8933160d552e75385089dbf234401e8edeaa170e2ca854fdf9fbe2352b87d70f11c95bde31196f69ba33744aa555af8c8256bab38d67111b150de2b49436a8eb237c3ff9474adff5bfc46f534da69a425a8cad3ad23293c5678a88d2a75b4eb48c74db191c6236c09593d91b624be29fcd3ad27f13bfe6ef8efe9c6738cc46a54ffa9fe237297acde725e953963a194e4a47b48f446c56d99d4e5b6277dc8a11df5511e6ea9446a6db4db48314e379c5638da88dd11b11a1577eaef88d2ac0f581c46e550d86125432b65c7932d955b8eb7188e4ab930914ae4559fab3e2392b58d6b111bd373e6e788de9db73b6c46f5517aa2e237a729ce5311bd457645b88dca7430d0c0dd93a09f5f23947d79162a2b7456c46d4fb79f6e239272bc2391cad3b1e0f58ec6a63b236c98e915cac9b593446952b184a24ac299dc341267552c63c994b0a3ff1e4c8ff4eef9dde319ab93d7272d394c46988949ca4270bd4909574f885e091499b574d9ad235949e2574b9ade35ac9e2574991c60cbc8495355a6aa39caba3cffb1c1a1a743529158a0cf3ac43659066ad4332dcb50504f9d0a3dc47f48e7724a6385286ac4b321a95746b0795d0a41b483446a4f419e82413ab7ec3b31d8154968538c4523d54d0e7428fdaabe357c49a15089a1125ceca924f1586263c52888c8e3222224bc886550b91a20e24795950b03d65bf292ec33524b93e7e46a887508da3e7aa9ece732a7a52d4917537d91aa21d49be574585ee0bbca594eef98d250c477751f391a6404473b84cd21a1406646984850a0a4062b28d56504e53c9606a8f24a82f505cb2880ff2001542ea8591f320015d0e46a86bb27714df62ca937c9e9b22047a6574191be0be403c9148ae7f39d490581ad1d7d5cf63949236a3cf479c46e50ef83ee03d4877572dae5a238ab9dd0891af23b12b9cc931220d5cde19788e2ae6b21c401d88d4ae67433c079855ead3b5a74a4e505391aa1ad482950e18c5a22548705471a8e239c2831cf5920c5395e11291769c9b393472b875eae63391446e572f91c6483cb96c22329a95cae66e8ccf27ea51acb94d6c318e553cea7988d8ae4f5914861949ca6872bc446b88d515ba430c9a14da59b4a457ab92c7dd0fc223c29f9c8e308364fcab91cf41114e458ab17c8e32c5e39d2b90c20f29793d5e73a82191ead4fe68c791b8a64323844078fc8ac073d6486f51bb98de4eaa947cf5926da437a93ecf5922915aae6bd8e74a16b01ec8a05381a46a3c4ab85c3b52a394c8e03c9140a01f3664807567b83d243ba95fce971d424afab78d2511c6239da7b1cf6311c93b1e184930aab7f56fc3c28ec6ad3b468446b8af315f65a727facb3727322d4c975561991b21aecb0c4f1591a639c4865804d2791525e8039496ad2f2c149e2817d2791463e78291a115f6591459c918f2d2e2362881d10311a93e2e66e91f19f4a4c5a8cbc46d10ee176aa49c8d7211236e4905535391a64d4ca4955f7a6ee57daa8ad0651ce53bfe6f084691fc159c68c996709dd32d149d750fba1f62352b4fc317061e52ca8f4c8d314da4d949d85317a33e467472296f4a1ab132486a53c5960a2c1c9e288d52186235c98b91e8a7870bd49e150ffa30a1d72985c3bd26153b364699001252601140fb80f91d9950a6a9e94291ce554be91a83b707614e8e3619150ab7f4aec3c38ec69ec7106c7b1562fa002088c888514d91a21ffc236913cab1b11b480a5283a6725732b87c8e32126)))) (q (q (ReplayFast.packedGroup 6 0x5f4624588811d865f42bc4c8d9287a23546cf97cd15be52dcbc4814f1ae635d446b8af111ba3d7cb0384311e223c3c35788b1116629b4a64949d23ee238446f93750a32144c7ea8b05160e4b44976815b02ba182484f949aaf133d7ca1e8d9f012e5f2c6b09788a89b52dca2657eba87a5fac6ba9784afd750f4bf58a6d1e0652749ba93c7030e2b7c5788f0f2c864d9477588dd1faa4bb446c86af11aa4294b4691f70a2614648bd94b70d923bd42188b0502ba056c9688d9f2f9a532446f88e11e725e14a4dd49b057a5f8c79d549b9e06526c9e357e3afc644dabc2d7eb14da3c0ca4e937515be50f49e3818715e23c3cb2188dd1b3e5e14be557eba99a5f94a1e8adf11aa52dcbf5943d11ba5f740c38f0726ea4f1c45b97e8afbb50f46cf88d722ba236412097dcafd75f2c73c814f1ae635d446b8af111ba457446c96071e222344a4e8f0f26ea3f54852968d2fc310c446b94c911c25f8446f57e99e0a29546ae8d612fcf025ca1e8d9f08625b9abf2d7e5116e2372bf2d573165a23645b791b911ba2b7c46a94b711a229543578f05293a4dd4b828b37278e5efcb038a6d2876590c5418a81285e5a2c78785812f422bc4b46805303f21b2477a831321b53d7e45b88dca87b50f446c56bd89ae45d640a855ea87b50f48ba57df82665eaaa1ec8b711b945d68ba943d1e0a5f7c46d8f0314da06ec52a88d508620bf404b8f3f05ca03649ad5175afbe5b4446d540ba8162382befd43d1e0a295c7818a6d296e5f7c46e84f72f715f7ea1e8f0514ae1abc46e57d58d5e130c45092f4a87b2b7c46a949d26ea23749e3943d15e23c3c7ea88d9214a5a34bea8a6d2c864d9477597df1ab245d4beb9388a2eb10c497692d1116e02549ad8e790d92532447088df09863ce4b3b91750a2214642d59689274e3c9cb5e57dfa93a5b2446e9375278e2b7ca1e8af11e1e5f5453696432fae5e166b088b7012e5e22bead49d26ea4f1c56f943d15e23c3c7ea88d52faa5e14bef824704825b22befc8dd11b24294b4697d72fba5b242188e7911c25f7c15788df1ebe5f82befd0cb2fbe0b82bf1c21f2abd5f868ff848b2a0a5f62befc0d926695f76a5b8d5d08625f74b0388d0afbb025c79f57dba3fe5f668038f72afaf356c6b196c8a87b5274a1e8b6f2e0a46e2b79d0212de5524e81097889c9b23843818e4d0eba3f2415e9038af134e242188f3ea17f1c847f7512d8e424aa2a1ed49d26ea23549e397cd15be52dc46c943d2c0e29b489694b7293a23649ba93c7287a581c5b791b9165a2cdcbdf81f911aa5f54be68097217e5e240c78fbf015a02c40c09104af1307e45b791b9165a2cdcbdf94b711b2581cbc4809703764614a84948f292607e409980eb019a067490582212042485aa49cfc12006012c3ae8f3d086240e285fd4b711b2581c86d90bf02fe02c40569104a25b29549bd88d9285e5a2c5418a810b025e84b4681c9225a3a1c8b68e74a25b52dc46e88d9150650bcb458a810b025e84b4686c92cee1434357843129a606ecac09253273a408479e4dbd8d9257fca7f5509a96e23640fc9607012e54240dd804b242e3cf482055099f7e03b407590012a115e26029831327d150f646a88d122ba10c4a1e81bd03764e22a1ec097037650f479f57d3a0422364a0e81bb037a485c79e88e12fa61c0c74b97891b7a4e2489657d391a2025cad984312071537646c941d2aba523c8109217044a088447097891e56482c73a8815091600d402294dd22015f56bea97d311b6236420d94cd2f9a2354a4988d9296e3c42a49c8d71e0e04cc0fc968d283a524abead49d26ea22049e357d391ba22047839375278e3c0c5368f0514ae13dc365967711b15f4620d81cd22bd5ed6a4097b4af9f0abc7d153d391ae04cc9e95215a90646dc60c8fb524295f3619788e2a9373c0c6ae8d5915be2354be290212936590ab46cb45165a2dbcb46555baab646e2be5d4b72d922364a4e8f111e0d5b26b6492172e095f2657d9644a823236c5a281c52821447e46994b5223e39cabe3ca5726f55f169c497c385fa5522be0cb6f2c915efe0e781c7168a50465ac9410af7b48ac17183ad110221929bad37516de46e2afed5fd11a152e617e94b8a8d34fb48888e971d4251a2b01d3d12c064502a34d4cd28d13dce40a8f731e695eee46e86cf1f995ee646e86cb20f14dae11e936aaf6f2d445b3570d98be316cb94970cab1b21d4ac64ebb91a61b6475d5067960a2c1c304860f11e143464409468af0f53f4bc3534b9bba4d2aac2c4c30a654d2e6ef934aa0234044ac2513b9e1244ea754c8d31d5243447b39066a1134fec9064d938b3e2b7ab9dc8db02665cec9cf936f1b264222ac2c6af2b095ed675081d127c95eaebd588d6af6722d44724df79bee1d9abd8c6af2b755ebe73b928d099e19ea970c8db0d96135c97057ad91ae04bcbd5c3d71d895ea67ac91549f5f239420d8faeacab595447256b5897e5ad2749c3db1d255e9e2cf85daaf4b2cb4b385265a4ca234ab92d72518d15e8eaae966eaf43557485193fea8d351a446b5585897a56129b5c3b326d54dc6a17930526e24f129a2c3b326894826182803b24115e7e1d98f6f07615ad62b087d72d694656a4088a722c947869bd8b2d23223c14988937511b247848ca941d27fe3a1c9e2546fa8de2362bcec8db0266) (q (ReplayFast.packedGroup 6 0x3f22bf8c46b0e7e1cf4b7f57efa99a424abf6c7ff11aa3e7c2368fe0afd33ca47dd5201848a10bc90057dda26216642ed540b857a0914217940b21a544de45a88dc9dd72cb49424fd9a3563f62bc2c705223d5f96a8c8b2d2fc9526eb2495189fb35f94a8c4d75910240d27afcf5f15be4ecc8e48d7516de3c2a7afcf5f23923aac9d991a115e62bc456e8f031e0a29b45358a571fb2236481bc8dd09ee1ad436788e1102a408483c862b0c5240dc8038705267945e63979178a1a3434446b52ed9e0646828bcc48722f13d7e5b78d751e155d5619f97549fb323748e48eab276646845798adf1e063c145368a6b14ae3f6447288b72ae55f8646d8b43215a5edabd0d41d2e9a53f4bd04d759df246ac5968b3aaf973be459e91aaa5d72cf45a892ea9d0f234c5369365231951361728eaf11c1590e46e94938d96479a761cb2d167554265a188db1df246a48d590ad165e2cea9f4c79111c14ad6097917ca327464c95a56a1981a305476452b7996e46fca2192b72d413e667cc88e09c171f5c70590e4a53b5a1c94e944aaa0f37c4a835669876a48d41d84ef5809a3ee2a6ec83d2f455ce68c287eb1dd30bf412282e4a55b37dc956500f91be0874157900e9d2707fc18d8e92a56b4ad4774552f848a3cfa851d42f2d16428c82e570b866a2354b18970b1e6654ba9a0c6b922a15b3646994b52d995366a6c9340a59f235c0d692cea7a7235c1eb813327a607e40299738a59f235c0fc92ceac4b2284b124fb791ca1e444538fb6afa7141cbdd57a3807a00ec873510ba21623929d7d567275e53e4bd1571d988a47b4b8e532391a249249914df79bee1d7289cc4c10d021f5c89c4e1191a211b470857bfa602235a764cec92c7950b6a1688da9fab22cc45890229b73235ca59815127ad522ea4588e49fc31abc2618fe0ab8339cc2ca95c0a66b208c46c901723cb54e4a7954a3ac7a528cac891e4a88b0bf4a2253d391ae014c1eb93d2a823238c11294d4adab54e446e4f09859a0b2ca594e6f848a10bc1d84e698e661ce43b0501b88ba406aa28d4b72c0e2362a73d4e713025142735c8d510ee1194873542195062a04a1794212a4d39b67368e6b1cd239bc78496d49e43379c9735213877e237c10e951d05ea484c790900e9e2323544388ebeae0b5ce4762510b867e3eba7c5d3f51f15402646d841b2011441646f91052c6150eea4b900727e145d62459174a20b087c7fb57cd85fa08ecaab4f0f80760edc17e82451b7545ce46b8af121865f22bf2cff52c915f1e46884ff2bf9386e7918e1b22614f1e1ac835d2c4d495e46c88a124ad43ae87588d6acd7400c1498f6aa6eb485c7a1521f91b64c74366921ea36b0f1c1e588ee9ddf0cb47f555f1abe2464292bc8d90c56495a9a1d3431ddd5c96b928c66a223238c1118389222146c68d891b52b2230629dfd3bf11a550f646c943d14d63c0ca4e93752cd64f1c4698adf296e5f1ca1e8a6b1e0652749ba93c711ba59ac56f88d52fca295c8b98f0f15e25f3495897cd287a29ac781949d2fae5b246b092db287a29ac781949d2d92441415c943d14d63c0ca4e93752cd62b7c46a88dd278e5f9452b943b150202ac885510595be23549ba88dd278e59acbf28a5728765f348828a8122ba10c494380a722155f1e46d968d29f25574b03966f2f8d4416a1e8a6b1e06527415c96c8a21750f45358f03293a4dd49e388dd11aa59ac8858d8b2f9a2b7cbf28a5722e63c3c578943b220a5194471510baf9a50f45358f0315be52749ba93c711aa2374beb966b2fca295c8b98f0f15e250ec54088d31d4e141c95896c91e7a093488580ab015e4414a3288e2a21710c49435105a85e235410892c12416046c882920d03060d345b7910b2e0a46e2be6c431287a29ac781949d26ea4f1c44088d309162b7c46a97cd11ba5f5cb3597e514ae45cc7878af128762a0c36794b71e223a9c28385350a725044440848b126e0734b688f3f1c9a053c99a963b031e36e2a08ce4d15062a042ba927f251a16a47d64f11a87a29ac781949d26ea4f1c93788e0afcb234c36791e6afd71dcc88057e7965a3fd2a1ed43d11c55e260e581cf21b550f646a943d2f12236c0de88dd2fce5e2446d8b6f2372237459688d92fd65f94a1e97cd15be2354a5b8f11293a4dd4b468b3716b25574852941d2822070c7ea8f0f15e2053cb6497bf1102236420d94b72c0e5f4ca6e88d0af7f391446c94b71e222b7c7878af11cba236c59688d9296e2374788949d166e23540a78d9f1e7a29b44408185168a2d34bdf81bd0d5e22dc77a85e72cd229549f48097207254248c28ec29deb23540a78d9f1e7a29b456f94b71dea4e24a49972114aa39d4b45937aafcf235c783814f26ea4f1c7828a55116e5f9ab34cadf26f659a4b4590a2af1350f456f88d52f12234452a8f05293a4dd446e93c70d922dbc8dc96432f122954782949d296e23449ba93c72c0e2362b21ca6d2c864dec7878a83285e5a2c578814f11b25b2435796771cfe4e9c286944d20ba3a1c73a916d2e0b0724b825789a6ca5f94a1e8adf11aa5e2452b8f05293a4dd446e93c728762204536915d012e2364be58e79029e35d4bf057d19e0a3c3abe5d78914ae3c14a4e9375278e50f446a936515be50ec5368b6f23725fac6cf97cd2f9610c479e809720725c14be8881511c1) (ReplayFast.packedGroup 6 0x238426b9518b0070cbc4715801a6e63b92bffcfe91ead5c16b8288d6afef2cb4bfb88d8affb234c367848b2e8d5fee46c862121665c6489c57f98d3a5c5ca5a57f7aa5246e48568b451f4d3b9646e88e30836091c79e96d1116a54ea784cf0924154226a3f9088a177238c7c88eab19923c0cb8f8ff5166e5924a4195451f6a5afc8df94432396317c638946b27ea333c66e8fa51f865bd485d8ee5263232ec9d58c6d18b63124b1e8c1518022d34a9491b92f423e9abfac8d928e654e4739859722dd579e9cb868f0d321dd44785487a74e521aba0c8df043a102cba057ed9cf24cd2761c037244d502e4698a6b27064ec2bded64520d63c0aaeccfa720d64642b7dc8e1099a5bea964c87725915b9e46f88a1225d500646e88d90c42236445088dd0b3e1ab483c8655207d5ea63ea95d7213d40260dd9008a0af4e9c35a9056a5cb4b9446a4fe3a7b645ba963d7a5273143ce0fa81e100fe43ca7afcf5920515466470881521c5390ebe88fa6a19b433494655c791b607d4ae3509b91b61b2484d561991b2130c4509618a4ab0d9449e8360a777558ca6f93baae4f2d34732513784920bf439695ccae73520420d90e0abef57dc739549f97f25afc825938d182a5d2caae8c012c6a527aa12c8b728493c0e78196452b7a533cb8f5425a84a5ce4a67913711ca5c9cab98a6b24aa44dc47297272ae6234cb9c8af30d9e2bc47218b6f14d64bb48cc91ab2a325924bf08e4511c20bf47af8bf915ba2b7c01d93010d5a591445988b110ea4b1c9588ea728924a1a963d1f728fa2d14bdb8b5b203a4b1cb32955d0c6e59bc8c68a5708da372c2ed9667036e178c2fe804922023f8c93252559e065912b9cd13711ca5c9cab98a6b25da2becb9c94252c8a56f49808add2e3d50965b78e43165a3f62b9cce4316de44dc47297272ae629acac98b2d1fb1564e9768afb2b7a45cc56f971e9c8744dc47297272ae629ac9768b2d23915f96be988dea89f235456e90c3289d5c9eb9397e4af7f3c34b1a8adf21865efc56e57d38dfa2284b0b925aa6ef4bb48d0903794da524c52b57e596de5f9481b92df165a3f668d28fd8a06f468452b92ed14d629b49d98adf15ba2bcc81b8af0afcb4664bd291ab2fc9526e8cc97a523565f84a4d5311a3325e948d593992935580eb0188d8af3b5e74471518da5da4632825cc2f20955bbe61796eea7c330bc9f051b1985a5bbaa42d48523615276a428c1aa907520c8d8569da906306aa8dcb652a3546e65b291b89d573aac59d52df9d562cf277cceab1df147268e48b3aaf4b472459e5199a3923be29bdd37b233146469bd91909e1b4dec59c4f059e0a3c328d0cf0523413c0e7818f0ca8f318c4a3c57dd9bc65f72b9dd73b11ad4eb69d697a4a183054486057479c125d1a6e8cdd91ba156be31f95aea64735849915375a6ea2392ae0cfbd2b8136f66de88dca68b0cb49a2556f848e55baae8d5d111b1376e6ed92deab4b569446e577d8c525df284bd4b5212d59c69d69670ad2b5a5446c4e0b9c162382b12d62511bd539ea7388d6a88b08eca2254b984a652e28c7c8b711b94c866f39320af030eccbc050e1a1c22392a23cdd3288d542645a88e4a56b053495a517f8f2645fa975c8b511b93f467e888d2a273133c89c4e6d8afe39b2b35d4cd2cd538de71b88daad971894b654f219bbe3c82b93d72725d644dc7af8bf92a12463cb4e949d276a4c4431586292a724ddc9da848b11ca22dc44097d31c8656cc47057d3aad60914a6588e11ee6237a988d18f26222b74b4e949d234245cc9da86ad0d9e0bf447296071f9a5f4c39088812b262204390848b0d9e0bf47228861048a5ce4a6582e3267a4b54a128e6911c2237c15e87030e6a3dcca889254ab2755ac4718e91083604cc47088e32456220439086ad091656cc96b948f0e0a3f54ac98fe7296a0f54a0b85952f524502a84c8db0d96542478291e714ad54265b791a123925424a8c96492fc22cb459d572791a629b478191a12d3a5274b939311239245cc7438add14ae44dc47290210d5a4bac72288b7280239ec27d91f711b655fcb7354019ebe2fe43908e45226e239417e88b711c2220443a940108da408435692eb2bb239f42ca8f3f1e7a5bcc2ed82412f7a46142f085dd0bc61d844718fd52f964c72aecce45226e239445b88e11ebe2fe439095d9110240845b7979b1cfe1c14a05956b2456238cbe595092a32592476197e0af972394a249374a803408472286210c5618a435288db26ee5e6ca0088e10e0a22dc440940b2ad648ac47194492efd463e7828a570d5e13dc470918f0d9e41e4315862926ee5e6c38295b2a31f23947228f0314d6238440a8f0514ae0bf446b8f07276a463ca5b86212a721c1445b88e320de5f2c7b380d7055e0af489a82e511be1f4c12394492fd9463e72282fd231e3c1452b86cb23cd463e47188b71e0a295c27b86af1e0629acbe582af11be130c3ff90790a82463aa05c8612e9e502c96f88deaf970b8c17396d101ae41ba975cb6f1d4e025c4698a6b1e0646848e492eb012e29ac78191a111a63a9c89b88e51ebe2fe4be5969d293a4c4436793b522e62b74ad28e7f2afe4922be5c09714d63c0c8d091c916de5f2c59e95192c922cb47fa52eb91b62d0ca8486210d965464b2492eb28fa52727fdcffb2bcd5fce47087d30e02))) (q (ReplayFast.packedGroup 6 0x3d548ac4f7ba0061abc2f3987115e64bb457d97bd18aa4d1467284c311c2429c82588db168a22cc45a88b1116e31e45b792c72c923be496f91ab17f246bca418d0f1d623dec1df8cb717f22bcc96f8ef911c633247e297df065e3e440d18c0d165a551459b8b4d25ee4fec86f916f24a622747aa8e391eae0abc927941d23054bde471832f17f2548475a8c432cda3ed4a9492b718026022825d04b065e238a825d04b11c21b3436185e715e661c456e971f11aa429c261934519ca2fe462a8ef925da2becbde92df23561abc45b92f72fc246bca9188b516de0aec15c86cb11a63ac44719787181a421c11d94092b3a04a479e8f15219661f29b8d63526e23c32c3ed3471ce946ce60690ad165a2cdc5a68e65236655147da92b72d7e61166108c232cbe53d43bc8781308a5252a91c5e715e661c49768afb2f7a1abc46a904b0d861b3497b88e1116e2b74b8f90a709864d146728c55116a2dbc4718af31df24b7c8d58bf92fc246bc36588d323be3034bc3568596862fe4596940d166e4164600986130f65a128efc6cb11a608eca048e572b615e1e5fc96492906343c5a18c792f0e55146219579266e090412396c9165a50346009817182a61ecb7792b6af0f5924a4195451f6a4adcc0496bf18023084611905905421de4bc39634a5ef235426188e11d62400c334866b1d720af487287d50fa24a7c9b38f3925ee3f144714eb98cb23d5475c5317b0f65e549828fa6a097400c75885e730e22bcc9768afb2f7a31545fc934519ca238485388d515ba5c7c46d8b45116e31e445a8b6f258e592477c92df235646bca41904ab0f72fe460a97952c7a4a547d3504b9a1e238cbef841b181a2cb4aa28b37169a615c6009817182a4adc82597cf1885614e29f88d2a85b121c79a4d5b9dca3cfa9a2c42f116e22d412293451ab650b40a89852a85b237c99b94412859356e9a28151116e54d41d78b6f116a343c63c8c5511c261c42f38af325da2becbde900f243a130c8538c0d1ab61b2c469974f303a310c52a86cb196e2b7446a8bf91df24b7c8d58f0b11c633247c8987b16865f84b2494832a8a3ed4c2891bd18be510c63891cb28d64fd46678cdd262e41d498c8cbb275631b462d8c4923be30546009059165a2cda6add345075e22dc807921d181a238485384c3196e1abc0a885e715e661c456e971f11aa54d40ac83a302ae2fe477c92ed15f65ef496f91ab16de3c2c45a8d0f18f21a8c62a88db168a4b1cb5d8d5b1eaa59246219477290655145968f811f6a2cdca4f91bd169a317ca21985718e23004a358c1527ea238c6648f910716472c667938d19ba58f498b8c492a454d9e6fa8df12029614ec2988d4a68b09149a288e29ab7085410e821f09860cd412286af1eaa4e741ad946f1f02356cc108f371e7240ac9a793391e4e57349b3587b8cb23d5475c500f866a0ecc8075879a6723a6a807c245201d3c2646f821d081644946cc8f08b07358d4c1c5877ac6a5abac3ad071294561ce30997249e6f37cc79b587194da1544535586fa8e63cd2766c8d3200203ec766586d82660f5cb82586b91aa167c7b25869981a594ac33c6af1faa3a62c32c34326e9618e73f8f34a75b618495b5855b0aa4eb2c30d49d3011617e596928530ad56163ff9584b0bb3004b5f8c152c7a5caac2dcb45169a236c732951b2f4261665968fa6b0af5fdcc2ad7a12a51614e35784c320c15cae622972aad331abc59695bb166e36cc82c9698a3bf2fe453688d315ba2354b1e97131842308ca1091df05421de4bc3585197f229b478188d330125afc60094211e1a4162c27c25d212961366f98df12b094fde8e596bf27ed465e2cf9196b0970cf4a8e58498d965b1a79bcdf11e6d3cce79983b0a24b237c10e840b2249611e46f821d08164522c22c6cd0d86531a8f0ca6d1e062cb459b8b4d11b2234c8f096c530875a2cb33584191c60e2c197812b08363a5a8abc8d90c421a148b7508991b2228474c8eb92112455a6c0cfc511c535e66bc8d811f71415e8c8956717f2373494a9068a77f1b3c9df4dd59ba6375482b583f91a229549c1918cb07b2d6c31b88d8ae23238462a90a718b631c46369710b0773734aae941d2a5947c685796bea7ef317c9fb91f0b0732d34bfb4f8b98be46fc638944328d63e2ac1bc417082623baa2dd0a718ae316a797cf2f11b54c5698a88de9b37366ca2d5835a85e4f12c19c1a300924402c18d7e1165e3fd297fc23b25fd60be600969cb05b235443a9614ab0b1abcac2582b88164e72bd8d7b111b160a6b5f92b6b04f1ab49da946f1ce5383e46a86ad1c1d6096be88fa72ace30346e6942120d1460646e862d2c0d403e46f840b05ea403a6adcd5b242e4602808d01111a1608e6019070a21b092c0ac9344b043091417e9820a227238c8898955221960862179548a97f1b2ca5f581fa3223e9ca179640ab3b0f5c02983132b393fee469848b1ff64efac0ec24521a5606e5b79648b0330edc7375817ab46601c9f0568389ee1aacb414ec39cea3c5c76158159e0a45cc56f4ec385fa3b0ac09c32f21196046861980fae3e3e9ac06cdcd2e3a4eaaac9caf12b25602ebc38fa6b0135afc8259807ab2230526bbd1912acd4f8e469831327c535f66be8d77220d533e46c88df11a245c42619278ab7b2cdc782cf052c8a56f4a6797d0b00b) (q (ReplayFast.packedGroup 6 0x412c9dd934511be130ca5894732dee39cc23e88b12faa238479c88a109861b3435795cf1d32525486686fb0e0620dc8a14f7ba1a63dea9a2d3bb0d96234c36686c3215a587463c904b268a33945fc8c5511c2179c5798ef930e24bb457d97bd25be46ac3579337049208ec1208c0d22422d0cbf091af116a22c46878b6f165a5ec4b248b372906551482c8c01302e30549c893012d32592c68788e3055e0bd436686c319ca31542f38eb1200621c4b0c8c4530c2317c8e1905f10ca48ac624972918b651ac74f92cd275631b46338c6928620b3c9058fc51b0e4372b25d6ef15be317cb8f91c31f4e559cb4284c3214e61146388dcd28d6312cb25539197f230045968c5511c2235456e939110e2167cb0c971f1d7e311498b987330c231248de970cad0b2fe46228c492e52316ca358e9f259a4eac636971d28623702b4ccb2d166e41646008c150d5e5a64b1e933f1b07226c927505f98aa238443c874b2e4a308c638905e9b0f611c6c49578a24358749dd86cb11a64cdc1238241055e412c35786592da2238c45a93750686483c74c90cb22414eeeb0e8c7920964d146728bf918aa23842f38af31df261c49768afb2f7a4b7c8d58eb10d5e400c46d8b45258e46bc45a8d0f16de5924a4193bb11be310c8538fb5237a238cb4a88d515be4c04c36971f2c6a30345a697f71802618462f8c7128d63a7c96693ab18da316c6249795165a3e9a9ddc8b511b60abc471841b1f455e66b68953aad3b2d145a698592a3561cec398fdaaf0f085c1374d99843a102c6cc504b9d62412c46f821d08165e1c36588d32c3a4cdc17a82af048244946cc98472d3a5e641df96872a3a537c9dd8dc32712432c01c8d891b0e360c13757998bce2bccc388add2e3e235482588df2c3a0abc17a98471eb25e1c36588d3266e08ec6068c790816311465b934519ca2fe462a88e11df24bb457d97bd25be46ac3579799116a343c9ce8b6f2fce5f04a068f0b29063f6c7da96112d095a7619788e2af0f5e1c19788e2ab23237c1828079308d5e1e46d904b11be102c15792eb273947c697e91f0af3337d46f8936722960f04bcc53adaa525e84bfb4eb9a4a64fec92a585f968a617c46d504b98aa238485388b718f24d146728bf90bce2bcc77c987125da2becbde92df2356412c75c8b6f1e161abc26193ad029e38e4bf0964929061b2c46988b5165a2cdc82c8c01293a605c6879845256e5676b5f91b1188658f499b8c150476303275cceb9065e238a75cc5e715e661c456e971f275a1b2c46986cd0d8622dc9a28ce517f23be49768afb2f7a4b7c8d586af1d720af41578c4316de3c2c45a8d0f11aa31e447090a709862fe462a959d2fc25924a418fb52f0e4adc60695912d7e1d543ac969d1f92300486291349d73179c579987115ba5c7c46a93ad0d96238482584c3268a33945fc8c551df24bb457d97bd25be46ac75c97e1235e22d43518b6f11a622dc85384c30d5e238cbc38c0d2f9a08eca228e571e6e5734ad88de9267239f46cf900b1e4e59e48c55135ac6a4162acec8d509862384334866b21ca1f543e8929f26ce42ac79c53ada75a0cbc47153ad8bce2bcc77c987125da2becbde92df23562fe496391af168a236c47088b718f2412c853934519ca31549d688d30a9e1524ace9301029a053c45a8b6f2d7651246879649188644d4596948315be2cdc7da971f169a5fdc6009861256d56769d688d30a92153c2f38af31df261c49768afb2f7a4b7c8d58bf9258e46bc46d88e1116e31e4853934519ca315446a8add2e3e44d41578c4316de36acb2494831f6a477e6878b4523be236a89ac8e123fe130c3578f550902121c4708f8128de3ce4a608f2722694a5e63c8cb715e63be49768afb2f7a4b7c8d58bf9258e46bcb2494831f6a46f4a21971f1a1e2d1446d8133165a2cdc5a698571802618462f8c7128d64fd494b8cbb275631b462d8c49262e3034ac897cd04760c4c1eb959d2c7a295488390711b5a06ec86596971af23e9cad64dad91b604cc20d8b45273e5b1c6d693c5286e5aa2ad6d66d2acd4c5e5fc93169e4751bc86995cd2672375479392791e4656b29d6c8db2096130c2f38eb10d5e400c4718133275a0efc0a6814f2e0a5c04a249702a75b179c5798ef930e24bb457d97bd25be46ac5fc92c7235e2d1446d88e1116e31e4853934519ca315446a8add2e3e4eb41578c4316de5924a418fb5116a343c8ef53ad8bce2bccc388add2e3e235446d88e308363be49768afb2f7a4b7c8d58bf9258e46bc5a288e1116e31e4853934519ca31545968b37169a616ca418dab1a1e3e8c5b78c4330ae3ed49d65703a08236dcb8151dfa56e2cb459b8b4d30ae5f1e6009860b0132d1446d8bf92a8a527cc0493052fee30029d6cc012759511646984c30d5e08eca2294032f8e3dee941913ea097179c5798ef930e24bb457d97bd25be46ac5fc86af11c2130c8258f7b116e1b2c46990211c725f848d78b4318f2429c9a28ce518aa3ac480188e323be0abc79e8c432f5a4ad47ab91b2a3bf238c19785e715e63be4c3892ed15f65ef496f91ab17f21abc47084c320963dec45b86cb11a6408471c97e1235e2d0c63c83bf214e4d146728c551d62400c8ef88b51a1e46cc621821d08163b147d14f5787e6343a762d5632bb60dcc7624e398cb2512447192f7865e) (ReplayFast.packedGroup 6 0x39e423e945511a63cf486e93d92b6e4e82c3cd73711b65bdc31686af2f5a61c447090a711c6106c8b182bd05720aec62a8fcf116e31e4b8d8c4317f2343c3158629026633248018cb71f2249d4ac7840730f230348d293012afe5d94b80944921ba33944698a6b2d2202744b394c12df64bb4c1f8b6f2c8a509c90a51a591c6236c35797ad30e25bdc316973730f2303420d8b2d234a2384853916318aa3ca445b8c792e36310c314862b09862fe409988d515ba4ecc8e491ab3052236c20d8b2d234a2b749d991c9235623547e784072b1e04cc93a8cb711c2429c8b182bd18aa3ca463c84c317f22d14801953519ca2dbc78592970902122c4b394c12df62bcc8cb8a6b284e42eac14d08519ca60a4240848b12ce5304579919714d63c0cb8f92c7166e616c8d794831f6a2dbc8ef5829a10a236c20d862d1f22458c15e8f290266234c83790d71ece582c56e8a6d1e064ecc65b862d11c2429c62a8c7918862fe46878cc919ca60a2842c3cf076639bab05c8e1184653d43a387492c15509ea13952724365b1a8cbc2bd11c2152c86b960aa52f236c20d916305722dbca9a8ce515ba4ecc46a8f91196e315463c8bf91a1e04cc66488d314da07e486b92971e06061c90a910f07164e32c3cc41b1f9e04cc1eb823b25f25354b87834f050209d413c90912aca61e2b8dd6f70c5a236c471841b055e3e8a933d6c724cd5cdeb7b862d11b6238c20d88df055e3e8aaa4cee52a915bde35797ad20f1614e37993a6a56708ec959551390264a7a7a3c7ff0836130c19795792a76512483d8f291f3e3ceac07c8d515ba4c14c0750d791b65b4c9ec88d52ecf1a4c2cc9028acf75124a9d5589ad5e5fda9e4c07f01d1528ea518c48a27b2becbde584fa96e18b4abc50119bca4042826d2bb263960a65b79214b0732d14c1c4e399e1a41acb1a4e6da71a4852aa1d2ed258e3eac98088d515ba3c34c2d5215a58e4c44b249214b0e352dc83c5859b0b2559ac34c74b0eb661a2be9d06128793d7e9cb8f5ea097178c8744fabac6a5a7298ac8e5067e10bcb2a525d849e10bc92e52d9969a4eb2bd6c6a11c8a5eb2784c8df05ea3c22a8ec40b055e087417a9847048e0904a8e92d8af5b5eb498a8fab076a054419a88e3079e39bab0bc8df0ffe087cb0b93509f57238cbd6832f11c23eac82588df2fa6238c45b8c7919ca130c6219315213a31542f38af330e24bb457d97bd0d5e400caa186cb11a622d46878e6d204238e2bd6c8b511c938e615c82bb21ba429c5798ef925be46ac7588e391e7a5f8495a97ad2fae5f0460692fd235a46dcad198289cdb3eac471954311c2412c98a88b51cda1b2c3908eb11b5e413446988df2fa61ffc26186af20060efc11d825d309e51dc33f86850d020e34a878e811be611a4c269001227a3a9c9e480eb1d225624b4f967aa09b3eac46f88e120965f4c4719543262a1b2c46988b72b9a130c35783bf04d251dc84a838d0d4619fc82687ff09861abcc268f7b251a3ce439e8703228539b636588d30d9a1b0c46f88e1116e412c45897d309864c542f38eb10d5e400ca6688790eae1d4cb82907f1f921e541df94af1cda5d9c134825d2b995d9e46f84c30d5e51dc1b990952ece55f494655439f562384825931511b655fcaa182bb05723cf486e9389262a3eac82588df0ffe130c35786a321ad550e46f8f550d46550a86bd0032432435c7a3951330a5550e35788df098638bc3ff984d1e72550cabe873d2ded3eae7d586cb11a65cdc45a88e5116e5d3a7d5d73711b622d447282af1f555cde45a88e52e6e22dc825971b11c61c8445a88e5055e4c542f38eb10d5e400c2058fa31b5e4e7420b88db0d96234c8cb88b511ca0abc205939d11b61b2c46985e711c63e8c20b8daf2af222dc98a8eb120065334b82821d210a0dcc7a7821d0d96234c20582af029e0efc17a8d6306d2491c86e4f4f9e9e5d14ae683bf2712491c1b45197a06a5a8c418919711ca0abc205939d11b655e40a78d6321ba3624ae782f5308d465e7e281a72e8a465c6ae927d082e5d1436588d308160abc842837321960b9cb4f83bd2616059c6b0527dae0a102c10e941324fa437a6aecd5d1ac5491e9fd8d89248e611ab8dc8b511ca5cdc45a88e508160abc98a85e71d62400c8b088e32e360dac10e9686ae37239420582af22c2238cb828373043a5a1a6b0c21d06d154dea9b93189ac7358c6b093892e354d1627e88df0ffe4e9c79386f32dfd36aeb1e96eea4b358f4a9b531591aa412c47085e70d5e3e7c43a9367262a4964157904b30d6102cb9b8f6527f658746d5939d11b61b2c469934511c5496645a88e4a62b237c3ff931511ca23847cf86af11aa21d49b388df0ffe4c5445884c308da40549be8eb120065cdc92c82bd24c23eecb7f9253113a1bcc9d3958522fe382c2bd8e732902399c7ee8e7922ca3cf46cf8d80a4b3235443a973711c23e7c35793671eca4fec46f8f3909861abcb0e846d0d464964ac282fd0a7e234cae695cb04ba557cabe9580adef5604ac2531591be1e4498a5345ab965482b17d2492db55ace472840b2d65412e82588b511c94f569ea962ea48f4254ae786570caa1e9c3d190e4a82b2cb47fa54a785ea08746cc9125294e5054923504b9c8a412a9ddcc01262d3efe46988db00fe36447df5869984661a2825c8e10d5e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f4c72796ff27463f24a1491851cfa431c8fd8df2ade339ac80b84bb27461f4c7475127865e23847e588a10c4221bc4689723224e5bc4893832f11c23f2c45a8f4314ae468459691c92fc246648568b432352462c203953b082e36bcb918c552af2310c68790a70dfa2284310886f11a24c0492e8c0d0e42427445b8c7924465c542cb95ff28a6210c5798ea115f6591459b8b4d1cca46b48db8fb5237a601446991e9012e41b47d38b6f2d8a559c97e8c032d425afc6248c5f2e22316c6388c6d28d64eac9668ce5079e36e2911c8e1065e3f2c45088b52af2449c62a8f43165a462c92e88b718f242746068a5723424724bf09199215a2d0c8d483591886429c31088d1285a234c5368e872f7a606c5b78b37235a41648db92fd1f6a5afc8de8c5f18e251ac74f922316de50b498088b51a1e429c8568a5711a257dc6f48def217a2bcc8f48fa72ace300cb508c4918b631b49d59321048a5d52990cce525995bc646a86ad0b3e4b24a7993672db240fcb788e6b1c9e4c84afb94530cb6438c8c29080b00b1884365980512ce49ec7e987532091497692e875b2c55449e19788e11f9622d47a18a5723422cb48e497e1233242b45a191a918aa55e46218d0f214e234441a8825243e4c048938c0d213a50b445b8a6d1d0e31e4bde981b16de2cdc8d69059236e4bf47da96bf237a317c638946b1d3e5bac4708fcb104a50b446988b7116a20d490f832f2af222843109222add7405c6f48def217a2bcc8f48fa72ace300cb508c4918b631b49d592cd10c23392911c4bb24465baa893c8b5106a487c8c5835d116e4cec95a924905fa4a1a90fc8d50d5a39ac99a4fcb865e237c45a95789c6f38ac42588470cfe1bf445086211c6e1b0c36690511f9622c490f56eb91a2025c45088e1200639ec25d879327465bac79c95cd05ce120c12e824127124374097912729e64fec6fc90df2e0a033c80653a389761e4c9c94df390de1c847a4886510f221fc3a987571f921f443ea8f391be637d46f892e90ffa414495d86a92745582e5b795669e4714dc541542da8e650b2c0cc1513031421612a9218aa6b0cbca9a9084ae373ca42678f2c9e633cc4bd686af2e365b44c388ea709fe3b5c47088df28e658249d34f3191c604cc20d8f310c425eb43579003065e49d4791960b30e2073c0e58ea709ee3f0486d88d311c24d1486b94d32f9e237c26187ff2da6106cbe788df0626461419792f71b5e4e7433f8681080e44b4bc19506a68b238c9a28f692f9d582e79188e3065e106cbc5960b09ee234c4709345116a5b4ca9d560b9e625eb4b3b4f239e62188447197ad0d5e400c5fc971b30e2073c0dd81cb2da23a9c27b84ff16de4ddc86d8b2d1dae234c5369199230a0c4c8e488df116a30342618d0f1e465b4c7cd92f72c0219fc33086810cc6541cbbd8e769e47237c26188e1214e310c62a8c79165a238c7c8832f196e18848568cc90d5e235456e8f2321563c0c15e8f3d166e44346728ecb29ea4a94b05571b91c60cbc20d8f310c421abcbc588df09863ca4b8d84f711a6238483d88b52a765b4c7c0941922b223542ca86830cfa198433193a721ca1c143e88f3921c6544c9b3571b9e625eb4b3b4f319e62238c46d841b11c25c6cbf282af116a3e8ab8dc8e311b604cc197841b24ea3cc4b8d84f720063a9c46981f91f7e13fc47086af1c3e481c20d82af29a63e8a903d34511be130c46d81bb037a52dc19781330836400c9c49207077e5b4cb79970125ee36bcae683172e42085477b826504da482ca3b95c7200203248804e1f91c60cbc79890032e363a9c27b88db0266106c46981f91f7e238427e86af2f16237c26187ff1e5241ec9a88edb1fee1bcc9d395390c8e164470f92611d02423480094cd079e41dca3b50d7a00653342f49704a68b1abc46a8f9f26fa21d49b393449e635c6c4708f3111be435ca399609274d435e4718f91065e236c099971b09ee238479888df214e310c3578ea709fe234c801841b03f23efc5fc8c5514da4bb463c8cc9196e435ca5b81bd03765b445b792071a1e5bdc60695b9077e5b4cbb297011eaa3c8c67282151f022b7c7f58f031cd956e680188e311b6106cb8d8ea709ee13fc09988d303f23efc19790d72da25bdc60686af11c23cc49038d0f16de2fe453692ed23322cb48e491ab1e1606eca5b8cb71f22237c8538c4318aa31e466488d515ba3c0c96397c1116622c4a418fb51e463cf48868ce5242a4adc6108c232cbe5f1c3c095b92d193c8e46f84c30d5e3d5479156f791a60c4cb7b82fb05c9481ea5b88df0986225c9f483f32c02434c90350d7996e238c7c8832f11b604ccb8d84f711c23cc446f90a70986310c3578ea709fe234c801841b03f23efc5fc8c5514da4bb463c8cc920de3ca483d8f671ed2343ca9d8fcf2da6435c2038add2c163c0cb7b8c0d252e42146728b6f24295bde469813306263a4c97c8ecd1f71481ea838eb69e63238c46d971b09fe13dc4698133083607e41579337048e5b447989206ae375c6cb7b86af2f5a236cc3888e32e6e1ffcc2687ff098618b420d832f2a763f3c47082bd2d023d1c3798e792a715cdeb7b862d11b6238c20d88df055e3e8ab8dc8e3065e5c6cb9b84c32dee18a431686af2f5a236cc3888e30266106c794916311c20aec15c82bd30f251cca449539285a) (q (ReplayFast.packedGroup 6 0x2bcc73e921916de31548d08afb2c8a236c85697a52fce5f042cb8ce5116a343c5a190a711c652dc5968efb15be50f4be894851f4e559c601949d302e46f4c3497112142310aafdc8b711c6606467288d105fa00eca1288e111b622d468790ad28e6429c4508c7926025dcca5b8a572342400c4698a6d1d0e025c9a695732f7a315459697fb181a2dbcbd297e7166e36cc8db97c120b24bf4ad191bd2bf636cc5968c5511a2234c9b28a6d19ca236c45a8d0f215a2d0c8538a57055e0af462196bf18be31c4a358e9f259a4eac6368c5b189258f460a8c0118062fe4ab38df31f4e46448f48adf15e6122499a55fba0da57348408241062e57ecab38c032d42567462f8c7128d63a7c96693ab18da316c6248c4b18863734aac8bf92b96096c12e950d2cfa0cbc2058daf200252cc1b48d9d25865f14a09910926454286197840b2f9e4d8c850571198aa61846248c5f2e224932c34cec930d241c481a8bf8a4330aec79e938924315a4e5798a5711a25f44b498fa7285e418c83e55fb965a2344469936514da2d0c46d8a571f4e46448f48adf15e653ccafd4ee39dc63eb2b89ca5711a258f4b898c2118463e9c15087792c764ec27e5cfa7285e4ec2bb7d2e12edd596e340965aa53751ac687929aa6cf5fec73b508991423084844825726995dcebb993671f9653d446a86ad0b3e21c49dc92a1209643a46f48edf08ee476477288e123fe50b480b86291ea2389c87c4ee592ce235435693b91bd2167c43892a111c247fca1684d7202e3bee3568efb2479458e17e8f3d2a914b0e31086ad20c205aca2992c2a9eb22dc471977326ce234480194f511b62384a168e7d30023e6c90c9243116a5952a7aca57234223447e59367116e5dcca7a8a6b09162bcc57d97bd2f4a259c243848111c66064672803b260231e4a128bf9200642b431086cb11c2429c8ff942d09ae22d480b8e7d2e2a343c62a9163047630345968b3721123b94b8f93b115be49fc3568efa9dcb3b947fa91b72d5e2d0c732960aa2c73e6c90c92431e7a458cb9190a09df751e4bbd5089a71a35ac84450a19e5a5dec946560b84763034aa28b2d2b463e9c8de96c518023054b1e91b118be31c4a358e9f259a4eac6368c5b1896582c6e650899842549c12c84c10d024222a7ac5510a8e2384a398487285a54e473e94f5012e0bf4b798e3720f153d646a86ad20f138de068900caee7238c4698fcb2baa4084bb988db20de0204907841b116a51248b155d591aa1ab42cf887125425752bb9c8d11f9622dc17e88d311c24d9c45a8d0f215a238c853957328e6295c8d08e8714da5ef4bd28c55181a50945fc930130322dbc67297732bf62bcc8f496352b165924a4195451c6e53d423e95a31ce646f473e90a130024e1271bca5711a222dc470936728e65dccafd8af323d222d445888b31c6e3f2c5fc88b711a2234cab98c0d16de295c8d08e8714da5ef4bd293012c6a562cb249545284a520c471981919ca343c31090ad26ce23848538c5511423bec82c8adf18021ab42cf9817237a42846108c23219a1de46f886509df73f2c5fc88b711a2234cab98c0d14da295c8d08e872f7a5e94bf090ad1686606caa294252906238cc0c8ce516de00ec9808d0f0c424d9c47090a718aa4d9472e8f0d20b23004c0b91bd1df637446108c230e8e43343c087791be25fb44508f3920fe1aa497a57ed9f921e548698259211142865a19635214237464689573181a305462a8c792b3a58f462f8c7128d63a7c96693ab18da374462d4e3791a6408447188d105fa38dc86082bb241d374662598591b9937c6468803b05fa2284260934d1ced5dce7e588b711c6606467288d111a62dbc98088e126ce22d468790a718aa55cc6068a5723423a1c53697bd26ca31e4a128bf90f265dcc6fa8df129ea120cbd391b715e62b7c9fc8dd118025924a4e9817182a56748de963d18be31c4a358e9f259a4eac6368c5b18965fb46e6577391c6234c8108e7b241e238426a93670f265b2c25d862111421a7497a8f3921ca5dccb7386fb292938de471902128923d0a77dc8e3012e461495a96f2abcb4d34af255d5a096575487354bfa97e234abd3c8712f4d4216ba5966ea75f295cbe888d11f4e4ebab78c03b060a087490489432b295a1667288db168642b47d395672d0a22d468755d59bd2575476f536791c6237c19792eb2af143061a083432a9160661e7833f30313f2e7e588e29e5f38e45a654538c425b62bf6cb2d232550a659695dc9bf31aa4361867d22a1449e5969262af4f1ab4bd34fcb91a223847e588db0836449c4508df9065e50a446d841b065e5e2c83d8e530dfa228443797ed0e42514c46d81331e5e07e486b962b21825bb2a29c8d3285a18a42cb9453108638ac1c697ef2b8950a646a859f25920e349f69093299a58aabf6d2b5065e4ac445a96549bf3449c7e588db08362384915882120f6458c7e7883506a60d7490f90931bf25fb4a2451279f96236c20d88df065e5e2a7e5c8e110de2344310832f1f96228437e88b52af2449c15d82bd1ca650a419788e11f9622d4abc88a110de20d49b3912705720aec4689003256a437479e92492d214d9e46a86ad26ce5bc2a14d429057a394c1979003256a3cf4842962b1be6533477d884f212638daa14c8d50d5a167c96493672db243a473594331c6a) (ReplayFast.packedGroup 6 0x3054764510f98865afaaeacfb5256d475e93592629dc3480c8004f2196b63c845ac4d6f9ade35b4a9655579bba377c6d94efb9bca379c6d94d679aca359ca9650e9a1d24282b17d62f11c54e8e46f8f39274558be964838d065a4fb2825d6bf24d65f1a7dbd1f91f6d5dce87490a1916a2392c2cd85918053c7678e8f04a9c7538c9e2536d87da4db48a450e9a1d2487487490a111aa52ec6f4977311a2412c0dd88b710e21d443ad886524564cd4a08962f11bd412e82590e911a2428446a86ad11b622dca2996db11be235435694bb1bd221c42cf92a11df62382825d0e92ee62344469904b037a06ec45b92db05fa555a825c8db116e234446990e906265b9446f90a111aa21c4356859f254252ec6f4904b1dc2475c28595d52ee6443c47050e9a142235443886ad2ee652dc468900321d206ec824920112ce4bac45b88b11166218c42e88612c42408ca2088deac435884a5c5201a0925dcc87481bb11a2234c45b8097240141264709773214243a449b88d50d5a167c438904b297637a445a904923b2238cb5997cf11bd5ace471859f114247fc99a92c9065e556495e51d991aa22dc0de88d1297637a443886ad0b3e4a84a5b8edf2da211dc8ec96b311aa21c4356859f285a38cc8b795030cbe43e2b59c8df055e4a8c04e96b2a093428446a8871116a2384bb990e9126e1ab42cf904b2baa238c45b904911aa21c4356859f254252ec6f48ee123ae142c24a91db296e51cc8878e3329e639cc87c9502a0935f3c46f502391aa167c4508e3322de4b249289023209152e6a5d803d05fa52e4aa450e9a1422354a5d88710d5a167c95088db116e23848748e3721d2238446888db214222dcbb994bb1bd2234caea980511aa1ab4a29954b202e57dc73e9200b00b5d3c46f4e3791a21ab4a298de9048a532c77d88deaa9752dca7950e991c2236c85088d50d5a22dc52b91a115ba3c14bd297e1233246acbb997c1235a2d0c606859f10e2412c57997d1297637a487492a1296e339445a8d0f2a9638dc390909d116222cc62a98052d9e405c82195fb296e151cbdc55fb94d657ec46d8b6f2f723c8cb474e3791aa21c445a8d0f19ca2344356945318f242b460694bb1bd2167c9508a5715ba3c14a5b8bf9290631545968efb11be3114a6490331f6a090412396c916de5ee471b8c012f8e140c29b8a6b262e317c80b8a831892470c43291912e521d2cab3946b18463a7cc0692ccaa97428446a8871116a343c67288e111a2236c35688b714ae468456e8f052f4a5f84bb997c1181a52ec6f4859f20964a84a5b88d314da575477093650e42427424a91d718aa476c285910f116222ccaa588db21422354356977314ae2b7478291a12f4a5f84be088710b3e43a482592a1296e375c26a972511b61b0c33e86111dc55c96c398b6f2d1d552e80b954b2086236c5b790792d1e1b0cb9255fb9fb61844b92580591c61c8446d88d5297637a42cf88a123fe50b41979017257a540cb8a92c91d420e34c0256cf8d5a52dc28197b89df7135c4b3859f285a4cd477d568f94ae468478297a52fc246648d591ad236e31147da8f0d18f2236c8568b4320b24bf4b5f8c5f23865a3c52b8c032ace2cb48c8510f91aa52dca7988e311aa167c450832f297637a435694b7202e4af4aa595f7259253343a987572a060e34750910f2902438c33396cead7707a40bd5869af4a5f9cbe0550b96de295c8d08afb2c8a2344b46983929f35574a7c966f2761428646888b72142237c17c82af11c65dcc801950b037661a4860809d116a5aeaa85d7732602295c8d0950b09162bcc57d96452f4a22dc85088e3165a3fd4be08b3711a2237c5b7981919ca50944b38481188a238463c94b72006236c5a19059215a52147da8e3714d657ec7d3956718065a14c309453116a1ab46878adf20e21c8446888db28a61ab456f94b7116a343c35488b31162238c9218a572342122c5798afb2c8a2cdc82c8c452f4a3fd4be09861284a52147da86cb215a2d0c4b3848111be0be4157984708160874b3180a526c64cec62a8a812ede317c8d191c320bd41c662288df11a22fe48388ec918923184b9491c328d63a7c96693ab2e3a5a4cb788c0cad0b4c0457988e3165a2344c0c88df05f20abc63c96db299240cc1738c0d048222d4b4288db0d96237ca8682f9055e0cbc892974108163e8c6d78dc521ba4d8c20b97b529664454a66976ead0b3114468942514ae468457d9645166e4164a428fb516862fe460097c7182a5c4c6248c612386237c5a18bf914ae468457d9645166e41646008c152e26236c36588e311a20cbc1df840b043a4d8c9e58c5525c249ccb3793b12d0957eeb8f93b115be2a0c35685372f7138de17c8547012e5b9471b97b8aa17234485088df116e234c04b96e5062e0be4157906d2b9a238cbb988d1012e237c17c82af065e0efcba0950b081608749c48d9d06d154361e1950ca1435dcc47090a1285a20942cb91ff090e238cafd81bb114222dc468900305fa606490c90c12cfa21bc37e95cb257959f6b6888d1007622d49e3939cab97210caacd4cd1be70e3484950a1aee657ec45b88d12006234c04b986983765b447cd580591b653343ad910f29026012afdc8e111b622dc63c88e326025dcc52b88d120065094c0c95fb0902121c4b3848b285a47fc36584d7202e))) (q (ReplayFast.packedGroup 6 0x389c2ee90f90b663a8c45088e311aa21c4356859f254252ec85096951dbe40d4aac92c89cc7238478d88e3211e3a3c85093732c5e4c3445988b1083604ccae5885b10be4b5c46a887125ca398c45094bb007a1ab42cf92a1214245bc90f933524a2579c17e87030ef2523446992272da24f62ae5c8a111c62354438859f0d5a4284a799251200e1becae58864a61b22cc45888d510e21ab42cf92a10c424c342cf885b10be4b5c866916ea61b4c3487b865f22dd4c3646a86ad10e2167c950862129e645bc98690070d0656ec82196d69d1f423c45a88df22674dccc15568fa30a203cb72508f91b6188446a88710d5a167c95088e126e622c4459908f114251ccb4791ff102a135c89984c328aa4dfc3288e8f202e396487b513391c220548ff88d50d5a21c42cf92a11142369cbb99715200e56eab47d08f1142236c47188d510e21ab42cf92a129762384469968f2266130c29297d52a063a3a899c8d50d5a21c42cf92a1211e236c4508da7116622c49b9862125ca2384bb9913315e6220436485dd0bfa44c498e904d0e064334405875e9cb31974bbd5715902a2094b8a8e770df61c0c4218e591f6e263c3af55bb8c4248f48b78703219a1d92899c8db26e6238446988e3211e5a3c62188d510e21ab42cf92a125ca22c44599873116e31e478d88db215a2b749d98a6d1e065e94bf08b4311a6295cc0d9199235246b49b28f0d16de4164a428fb52c4246fc45a8d0f181a339462a8c5f18e251ac74f92cd275631b462d8c491d92559c5968e38ad1f22dc9b988d50d5a1884438859f25424284b4796e52902461446a8e3320c21e94955508f916e22cc458937311aa1ab446d86212db2238c438859f2542238485088df05f20abc81982e7230a5a3ca40908f09ae1b2c796928d219a1c0c91291330fb65daa847c8b726e6237c17c88d50d5a236c31096d911c2428415782e7230a40cc45988b110e2167c95094bb211e145c29195bb1d3242acb3b8e77219a5eb47ad508f91c2428447188db11be5a3ca4088b726e60be446a86ad0c425b6415782e7230a21c4972859f25425dcc8478af32d82220436485dd1c9a5eba847cadd276629b478197a52fc22d0c8cc88db215a46a49b988e11e36234c52b981b235a4d947868c55116e23543568c4510e2167c95092e5116222ccc3988b519ca2dbcb27cc7911b642b45a18d0f20b25214b1092d91f6a317c8df964eb0e73f6c3089872a5b330347648b2d25b1564646f82af04825644be2568fa6e6428445a97ce9e373c6c21790a0addb4b549544f1b9e360cd48504f1b9e36238cb768f1b2d1e428412a88e3079e106c849923f2afe0d4c8475317902a3daa78dcf1b262e234cb47920511c247fc46a86ad0b3e39ac8fc88e3079e23848ff88a111aa1ab42cf8e6b2e920e3480b92c8a3f323948fc9738a40b2354b4788e3079e428446f982b11c60be4157841b212648141ab936c9e373c6c7e888e29e373c6c8504e1791a6130426686511c2e593278dc24511aa21c42cf86ad05fa5a3c47183cf21265e8c1d9835704e13f8646f82af05fa613c94798469f6f20543b2562f9e625dcab9cc8e311c21e442cf88a12e7258ba98bd3172141494695092511c6639da98bc8e32a6a22dcc0e4fd1b0324282b47c8e3116e10cc46d968f1fa25a3c98b4fd191be3f4417e824511c2234c8ff88a108663a9c28282e32a6a3edc4724fd191be228446986cb11c2135c40a9791297e3f44bb9851b0a3e1484bea8fe12a073ce4a81531791b6234c47088b70866091498b8ea70a06141478d94c921c14c5ebc897730d5e428412286212db2532a870c2b311ca229c8fc90e09b4f37946d3568f91c622dc219981d2a6a4282826c8db0c424132ab4d5691895449e52b8c0d224d3c8ebb98f5ca4cf2294939572f80a6236c0fc88e32e5e420e46d813321055cbeb9788db11c65cec099841b07ae05340dd9266ae77238c90794111ce15f7e46d97df2e76014490b56bd8902158cb5e54a791ca2354a538ee18482237c46a83bf043a0bd447282af11aa102c1979579308e36646c4938921ba04647708368ae4f236c5a190ad2e4d506e27d941aacf759ec47255fb91ca0abca5396d11ec561b6028986ca973303453688d329726092a53c2af077e102c10e832f2796529ab67c6af098651ccb048e990cb253faafbd4211df9552e6068a6d11a63054bca963d284246429fbd2d70eca523ca6c4e9388561064749582b91ca0abcc1551e1a0464782a96cd652d89584665b91af290655147da96112a59462673290ad30b554b665b952d23124fdac02c38d108538deb248f8aa3b73be48d58b2d1d554b66ab38e3991a64d9453691e92bb1602ec059566a76f4edcbc65659968659626f6cf7b2b9a119c99c8dec9e3b468457d8f1d276238e496c55038df640aaa16d52927625aceb4591d9a046599aa5ccdcd1e425db6aae938ca9c74c14a7e94e2a023234427b8de32021359677e95d8b00f46c4c0396ee9ad735b46b58d6511a2025cbb65441890617d2811ca830b022a027c5d4852c423ed47c552639ace35bcb369528ab2f0d0cacb57b9a96a5ee26cac2412401377e3568ddf1bce3652aead4852c42575282bcc0d20ae42749315621981a4bf4825520180760efc10a9626abeb57d48ac511f8d96447a824cb4d1e1a4214b1a4ec99806) (q (ReplayFast.packedGroup 6 0x4a8e81092a2a3eb4dccbc888b711a6238485086212ee640d447191f523ce4dccbc88f1b214240cc81a8da3299a2194438821d2825368e5798da316de35a26d1caf314ae468473193011d0e5914bd291e92c6a562c8cc91ab2e4e46b45a193732f223c6c45b88d318aa2384850968f05f24d9453690ad18f222d46879035181a429c6728b6f20b2521496c92fd30b2601cc0b91bf18be31c4a358e9f259a4eac6368c5b1896368c6b380ed224e45049e8961b15bd368e5b782af215a295c4719301216a3a14205832f22da4d8c6d1948f165a438c82b940115bd47d6b6593732d1e40cc17c88a1202e216c75292d71c9a00f46fe934d1cee5a2485980f323e935a66068a572342398c9808e872c8a5e948f496352b1646648d59727235a35bc8db88d31ad635a45a193732f223c6c45b8c5511c24284b728317055e0be49b28a6d0c4242b463c88b51a1e40d485388a111c6339482c92d925fa6164c0395a3237e317c638946b1d3e4b34748840b065e400410d8daf27565a7c6368c5b1896449c56f859f251e450416493bd1b7e4b8ab0dcf592c353aa628f8ea8a06b22dc81a922b1042237c744937330553a2646d8e89214210c4bc852a3855e4a8c6b190e89d1340d4410922b11be4dcc74488df05f2238485082af26e60b9c8c2903510be216c89988b311623724579978520da529c47091852f0a0c5c81a88212456428446f82af30563f9aa53d373206a2084850922b294d37266e488df26e640d4410922b30562384b2786cb2266237c17c90a1055e4dcc1739185206a217c42d92d50c422084471976f29025f3a6e4d0a126e640d4410922b294d3a26c1588da9fcf1b2431088e311c25b047f78681099e49cc98e8f2d114a4d8c75085e5081210147b592d7291e3ddc7f3915f1d123722a53d4a70b3e20c47f0564f91be4dcc81a8821245660ac899903510be216cb278823104a4e9c31088e12cee5eb491b92d7202e12dcc33564f94da4bb4731930115f65914bd297e11df246ac9b988d318aa44cc4708f1b206a217c42d8821188a339452b977323d2606c96b9635235a1dcc3b8907326862dbcb27541191c60d04a085035a06a44ce85088df055e0be49b99133250e5e4446d5035a14210c481a51e7a1420abc17c95cd048222d4874578591a6135c36595ff203256cc2459784a94f237ca5388e29e0f2b7c7838f031e0a1b248f38a6ca06b40d485088b511c6106cbe788dea06b40d446d97911dc143a615782f9048e43049ba5037ae3e40dcbe85791af222382770d0a111be0abc47188b51dc24a8a8f3d1e714ad5e4604b8ea728a65e4435790e8a06b237c4718e63116a40d4afd90351e3622d4438859f0d5a428446f82af05f2236c31096d920722194a66888126a6428446f82af0c425b6495188e31cc6494c46f950d00760abc17c832f2f9e0efcac891251b32087420b826f029a04bc9e58f091b7e5aac88a5353a51e611a81ac8b52142237c471903508365f3a917c6a5245e54e2b26c8d309ae593281acf1b214240d4a668721208635d445988b10b3e238c1978fe111c6428419788df05f20abc35688db0c425b64173918525461c84438859f26a63a043b8846b2b2236642ed812f200237d484553539136236c47090a111be102c15788e3065e4d8c17c86ad0c425b6417391850e424d4c45a88e311be4284157832f1b5e236c7318e910d5a1884b6c92a305f20b9cb4f930d2b214d4e46986cb09ae4b8493993531e454c360a6812f27ad398e8508431116e238c73188e12142106c986908f297600f445a9357057258bc9158823104a487cab9823b11a63cd473c9217278e4592b17c8e1261a22d49ab879511c6398c09990a1083658bc747908f07ae2354a5d803d10e21ab42cf92a12ae64da411d937f296e1a9435092650a3e5d8c92193c722c95d8ea5b823b05fa234c471841b05ca4614bb190f51b2e0cbca0f91111d854dfe84788e11e36428446a88710d5a167c95088e307ae4c347478e6326ae1e549b4823b05fa0ae4a5d803d26fe0b9492192491cfa572a90fc8d50b3e487a9bfc8e307ae0cbc913827f1ea54da6450859f2e92394c9b492c8a6af42844718e63211e0f5c197974906a64e72731c8b7261a236c84788e311c2398c3ca9357116622c446a86ad10e2167c95088a111b6369c31092e521420cbc9bf88d30d96389c46d86cb09ae235435692a1071a38d473094331cb63ce4727880d209a3f5a713c8430df639dc9468e2726394d5e46a86ad0c425b64a5d90a11046209417e95730476234c17284d70d963cd48c29356a09b561c826537faae64282731c8d50d5a1884b6c82fd250d4c3685088df08623a3e850908f1d1e236c899c2af116a22dcb6d88e3013a490ca0893749d1f428484788d50d5a1884b6c88b72db5423e84790a1065e238a847cf1b11c2428446a859f10e2303445a8d0f211e3a3c9b9962f116e31e4471913318864c347318b6f083652dc7e786290c56401c62a94bb28e654e42328bf915ba4dfc52b8f051ba6216c853942527665e949cc964929063ed48de8ce51aca5234a4783531fcd35965968add2766295c78297a5273259245a288d511a629b472e93651aca617c60097952e21374e46a887110ca53341a990929cc7238478d908f1d1e42849b9962f261a235443892e50b3e398c6e9882521ee) (ReplayFast.packedGroup 6 0x2b7c356859f2a7a4ed49178e17104a422c71892c8aa17295c8d08afb2c8a5e949cc9649181a2fe4aa294252906428447188db08362d1445b8c79116a4dcc8538b2d2a163004c0b8c152e26601cb8854f9aa5253e4bfb50e9a99209048744f5f85fa238471c8815206a47fc471979111b604cc850841b26e65dcc45b94731142398c04b908303f240849078d5b1cfa05340dd93a12012525c80393d920f64fec7b380cb27ee392c80691411bfa3d7ab88d1bf1a1e238cb8897cf188538e68508e632f22236c4698097116e4dcc810957f1ab55e469b99773206a2384a398e632f2238e436584d7102a577caff94b51b165ccc88d55df91c238e440a903526e65e44310977328e6228473182fd2bbe40d471c90331886398c01d942505fa238478d90a1271e2dbc52b91a126022bcc57d96452f4a20549b997910c4222dc63c88b51a1e5dcca398c0d214e22844718ce520422cb4bfd934d18aa3fd459b8db32c9246dc7da91bd22c65c545fc95452d7e317c638946b1d3e4b349d58c6d18b63124b1e8c1518025624be88adf0d5a167cbdc903f104a197c87b55dfabbe593434e94b50b2e385cbfc57158e423d249fb516386820d0c8b1538f95e638e481a90331886238471c881526e65e443109773206a51cc4508e6305fa4e3c731803b284a0bf452b91a126022becb2297a52fc238e49b997910c423c6c45b8c79116a343cbb98c0d11c240d485388a119ca2dbcb248b2d2ff64d34b8a8f1b116e238485082fd26e6315481a90a7181a509484e91b71f6a46f439091a11cc64c0457d96452f4a5f845b7964900762d0c40a84d70d9647fcbc88621215a31e445a8d0f28e622844718ce5165a5fec9a68b371eba3d2482c92d51f6e5884a66885b291e317c638946b1d3e4b349d58c6d18b6312476495671f4e5f4456f86ad0b3e54f4a3c92c92eba0e348895715966e36cc5fc9059236e47d4b1095baa71f577cb26869d296a165c70b97f9a8e652d42cb869d0a0a47fc45988a12ff25fd47ac86830cfa45042ba8577271e5c52845d017114221bc37e8721257a0cbc7a48843299a0e3484555bb9f6a46fa819d3732f222384850903305f2205436591ff0c425dcc45988b128e6398cadd8e6305f24dcc45b90a1055e0b9c0689141201a3d64bfc9078ab77577c9aa964d2ff21a742cb8f592b7615d48a04e3985fa3c6c45b88e111a64dcc62a8e6316de38e457986c92bfe22049518c4314ae46849808e872c8a5e949b28a6d2f2218848568c79116a343cbb988b3116240d4a398c0d214e2284672942500762cb4bfd934d1fea2cdc6d995012c9246dc5fc8fb52a8a46f4b5f8c5f18e251ac74f92cd275631b462d8c492c7a3054600952926f62b7c356859f28fa4184a79903f1c0a554434197a7208a3e4a8facc0d214e2cb4bfd8b371b6641646008c152c7a5c42a80c88111421bf43908f4d25ae1f5c2608739205538e617e8f1b116e238485088d326e6315452b91a11cc64c0474396452f4a47a4b1a958b233246ac71c8b6f2c9246b447192a318864d9453697910c4231e445a8d0f2ee622c46069035214e2284672803b165a5fec9a695891b665214b108fb518be46fc638946b1d3e4b349d58c6d18b63124764963d2326305456f8c010d5a167c5fc903f2a020cbc39092d727ee202cbb54e399cc64a8c62190ad1e3622dc45a8d0f26e6238481a90a719ca315452b91a126023a1cb2297a523d258d4ac5919923565c9c8d68b4318f230345b79059290a58847da91bf18be31c4a358e9f259a4eac6368c5b18923b24ab38b2d1c714a8e46993732f2222dc45a88e31cc6428495193732f2242848fa88d3116e5b9418b82af20da295c8d091991cc64c0474396452f4a46ac45a903511c62d0cbf0981b235a42d44708f1b1cc640d49b997732f225b04b65869d214222dcb4788811c9a40cc96b96e5062e0abc83682f90c4222cc45888a105425cd49158fe700765fec10b90451cee09bc3bf8e011c060eec95d8df92d6e45bc83f88f126c6469ab9ac8811aea21941e097352f0d42d685a9089079248acb5b91610826543447793bd2c1542d64708e63206a4dccbb9979111a647d4b6096cb0d3a295c8d093011d0e5914bd297e1233246ac8508b43303646b4b47903311021d74a478e4d25ae35ac17c8621116622c4450908924565fec75e90451cee41cc3bf8e011c0642d495d8df91b4a45bc83f88f12902469ab05c1e92235469e41691a6a1133c6c44093732f2222dc4698c5511c24284a6490331cc64c0452b91a11d0e59149b28a6d0c4242b463c88b51a1e40d48538ce51aea219481d8bf92e6a2b7c84494831cba3c345a6960aad974dcc850968f1102393481992d72bfe0be4a3988a12d9649046fe9366a3eb4dcc45a88e3214247d420d97cea3eb295c8d08e6326023a1cb2297a515e647a4b1a958b233246ac8fa8b6f2c9246b434e93732f223c6c45b88d318aa238485096e5062e0abc836903305f24d945368621215a31e445a8d0f181a40d485388a111c633945a1905925b2521497e9859300e605c8df8c5f18e251ac74f92cd275631b462d8c4b1d0a234c9b28a6d0c4242b46b380ed224e364cb014e859d0a35bc6b49127299a0f24748832f2f9e36bc56f96a3306e4ef494781e91de53a168568a57260242d4742916d22ae2cb42cf8adf20ad)))) (q (q (ReplayFast.packedGroup 6 0x42b45a18add276646648d4984f11aa1ab4b6c94c92db63154157840b2316343c17c8c4518f223845368f032f4a5054c3491ad201e22d485088df055e238c9b9832f3056236c205918b309e235435696d926265322807d00f308e091c120959119ca3d64b648d9d2156575492a838b2eed47d69b988df214222d4471832f3056236cc2788d50d5a5b64b6d8c0d215a2d0c56e93b3233246a4a6497cf29020abc205918b1f2233246878c4518f232dc4708a571e0a5e94a0a9869235a47d446986cb25c249cc6d991b71f6a6174850937311c60cbc45a88df055e102c8c5982b11b6613c46a86ad2db24c4ca6451f5916a428446f82af15ba4ecc52b8f052f4a238ca0a9373065e60ac46d90ad168646648d4840b231661a48d6984f11aa1ab4b6c96db181a5324be794811f2233246878c4518f232dc47091f50d964b849398db3236e3ed4c2e88b511be0abc56e88e326e60cbcc1588db309e235435696d92db65f3ca4088e123ea4b84365927305f20b9c8c294ab1fa6614483c585d97f2403c12382412a8a3394b64985cb0a323549da88750d5a140c2a38fb71eba4d76382935ca3eb428446f82af2766295c78297a511c65054197982b11b642b45a191992352102c8c59869235a5b6c60694c91f2233246878c4518f232dc72e91f517f2403c1238241290655146728b2d16de5b247da985127765caa8fac8df2142238c19782af0816462ca64931391be102c10e825f2626564281ad18d2c894806abf920124914286850843111c240d48fa91ff1e3638e447094730e5e60128facf1b23ea238471c903511a651cc39795392d9e402278dcf1b23ea23848508e391e62398c4718133083640d4a398ea9206a238471c88b728e6238c8fa81332142106c26186af1142398c04b91e72042356c8b1814d03764e8483d93fb2912437ca0c90292a724f64a2393969d53234c8ff8815300a3aa41209200b00b58247394ea991a613dc73c8ea5242e3aa2c37c2fd2183430417196d11e853c6e78d91f511c2428471c8f312e7a40d4c3788e11c72479cbf2586f91a647fcc3790170b2e6014b1551e7916e47d48f388e2a3eb42842188e3911b647d447090a11c721abc46d86212db25ec472f94932fa9397e12497e50e4e5322bd8ce3911b647d446d97b11c72524cbea51f5a3ea428445b9572a3eb524c46957d5a06a238478d8e39116e31e4a398e63284a0bf45fc88db116a343c35786212db25f5485388a1260233944698a6d25da31545b78dbd15e622c44598afb23ea2384a3994b12faa228426188e50d5e4cdc1248e992c1239cca7f94472f5a525479c90cd0df61c0c8a187650ec6397c40592baa3eb591462197a52fc25924a418fb5237a47d2bd8ce39206a23843ff886f2faa52c4a3997b12c123d24739846325d1612675898489b37366c6cb91411b1e491271cce3911c6398c95890a126e622d445b97732822458cbe557739c724dcc45b97730476238485097cd11a6398c95888db0d965d1c04d8ea728a63abca3f86ad21320ae479e90dd2b355d1e4708e3926e6236cbb988b704764284be688d30d96188481a88b311620bf473192b11142238c9438ef12a663cfc172944d0f2a39f40978343230a1a74a5a97472c9a4cfcbf994c51cee446c8a085730ae207a40f58f59295e3a34c1b88ef070e4be2804c2fd03f2025c81a88e128e622844718e6321420924396872f270a0b94a9c8e7d029a4e8480480c9200e4fec8069328ae9319bc33690e4b00b533442d86fd10de228447198052e9138e64708e39206a47fc78d90a11cc65e4446d93732ee6238c7af950b11024d7c876809d1d4e490c8678249200e39f49009248a19f1b3c4708815219e3d9c47188db214256cca478f53031a4dbc80496d1242e3cf48bb50ed9c72542c36788811ebe29ac470903523fe398cbc888db16de2d149b9977328e6295c9808b2d21da1cbc42f90072a72544481e8c552c92238481a90a71e3642844719373116a22dc46d90e9188650948ff888126be2fe4a418fb5237a3034aa286cf05fa2054099841b18f2343ca3988a11cc63394bfe90ed04922154397885f2956401ca9c82bb057239f42cb90f72a2243746ad8f9b0bba36cc9a3818b031e5afc62f8c7128d63a7c96693ab18da316c624963d182a3004c0985971102398c01d82fd206a4284a7c943d291e1ab42ed875f1d3a3b4c6fe816d1cee1de4139503da3424724bdb8ff52aba5914c01d66f231943b6367888111c2205481a91ff11b622dc9b988e31cc64284ad992d7291e1c0ca7c90ed031a600c7a950ed91b604cc47090a1083622cc458936f21da3d9c81e90cf20321a74bfa54f985fa06ecb6882e31f360fc40c78f52a6bf2054390832f257a4fdc282935eaa173d7c53588e11c723c6c731979116de40d49808ce515e6542c4708e39102a40d48ff979111b64dccbb98f1b28e6238c73190a10e4253e404d8ea724864fdc39d8773292e3a9473e92bd249253646db967ea9f340d44708f1b2142398cbc888db16de295c8d0930115f65914bd293992c923d7c71c88e302662d149b99773116e22d48748c4318aa3034a12909d236e3ed485391bd0e42295c8d08afb2c8a29ac40a91ff116e31e445a8d0f28e6228447190a119ca2cb459b8b4d29f2588462f8c7128d63a7c96693ab18da316c6248ec9275e) (q (ReplayFast.packedGroup 6 0x5dec47186210d963cb494684810d0619f435691ff07de44dc83c88b30a0a438c428929f208a4b5ab5ed1b72af2310c7da92b72d7e5514b5e8a571e0a5e94bf08b6f2c915af636584f72d794d7656e93b3165a4724bf088db23ea23546ef957311c24dcc850843111c6615c45a8d0f19ca3e446648c55284a429c63c8cb726ba55cc390881511aa1ab446d86cb0c4252049398fd330a241e29aed7cf18865772871d4811e5a438cbbd935d251957765b794932c92295c7c58f052bb94dce469937320e655fc2188f64a4c73ae42608db2a0e710c45368add1e062cb459b92ed2f4a3fd49b988e32142234c8399573284a2fe404b88e123ea429c63c9857299231546728c4324c64284469809720e64dcc47194c91886615c6728c5523ea39742618a6d15ba3c0c5968b371f220cbc66492ed2f4a23543569573181a2fe48cc88e1214e31e465b90ad0c42377c45a8eb91a1e2dbc7655263968a2d3445a8d0f16de4856b2488e31f2233246068cb7242a498caea4e5d886241cc5fc88d32ae6235453692ed15ba3c0cbd28b2d1fea2cdc72e936514ae4dec8c4942529064dcc47190a11f22332404b88e123ea429c63c8cb730ae315467294c918863ed48de94432396552c839942517f2235453692ed15ba3c0cbd28b2d1fea2cdc72e88d326ca295c9bd918921424dcc47091f5214e377c5b790e8aa972dbc5a288d514da4bb456e8f032f4a3fd459b918911c63e446648c0d17f232dc9d698091802317caa593aaa1d3238c7c88cc9196e31e44698c552906025ca648c431f6a46f4a2191cb30ae339456e8e5d11aa55cc60690e9275a4e1c60096211b66305462f963d275731c49d554c988360cbca6496d12f154dce218907311a64dcc5b78a6d25da2cb48e497e12c92236c8fa88e111c6606467290a12ae650948538c7918aa443c469907305fa31545fc9573181a4dcc5b78a6d25da2cb48e497e12c925514a12948323ea3a1c26186af11c6606467290a1065e0efc01d88db0c42025c47090a718f2377c45a8eb91a1e568c95b96bf1886102cb72821d24123acc18b94632d3601e40b580c2a21f3c1c59b9059221e0cbc1df803b1d220bf404b82af08165b9410e92092ac641b418b94632d3601e4ace9292a21f310caea88b51a1d56760f480c29d0f10c446990732ae64dcc5b78a6d25da295c74397bd165a2cdc82c94252f4a5f84b2488e33032339485088e123ea429c63c8c552b3a0cbc1df82fd08165b9410e920930960c5c887559d9886575445a8d0ea21f518cb4d9322a6e710c48398bf911a655cc6068a6d25da2b7478197a52fc22cb459b97272a8a5094a4190a123ea236c31088d50d5a4dcc26188e3065e377c75c95a3116a343c47090a718f2615c62a8ce5256e443c62a88e3065e130c46d8621012e429c63c82af081653249b18247048222d468795792d923004c0b92b72b3a36ccc2292729d73555c77d938d247a52541c58eb8a75751ac62493f518b6333c6368cdd27563e9465d8fc326324bba9b9c8e320e6234cab98a6d25da2b7478197a52fc24d9452b8f0d2e4e2d0c5a68e5d11aa47d49b988b530ae31546728d0f21422fe46069545284a520c46d90ad168623848538c79165a377caec96c51802605c60a92b72dde2dbcc3d507391a641cc0fc809711c60cbc20d94df27c650e49ea54df8862234c83994df2afe3d9604b90211ab5615ea9a981ca1d329b49768f032f4a234c9b28a571e1a562cb248e5d11c6025c63c8d0f21d261bc6218b2d2a6a4dec67298572ba9537e46a88750d5a238c197907323ea23849b988b1116a22ccc1594df1eca3e7c9be846d1e62130c3ff8fdf202a5cf479393932a5618ec37993a71ce6561486a8dff24c1537e5368add1e06428483988b5165a2cdc97697a51fea46648d588d511a64d9447091f514ae39749bd9189235a238c19793733056310c68788d5012e429c63c986f18aa54d467295d516de4eb29eac8e307ae4f52839cb6f20e6315415c82bb11c247d485088e3065e537c45a8d0f26e6234c04b8a6d18f20bf4a1295732a6a33948098e9121ba00ec1df90211e7a4ad46ce83eb24aa0d7c1c3825d05ca583418b969f2d765e32809cc4325da429c56e8f032f4a5f84b2495d520b22cb459b507396de41cc98088d3012e4dcc39090a111c60cbca6f8c43116a236c3108a6d25da23848fa90a7284a55cc84090d32026461412e8b2d23925f84b2494292c8a3c1c57d8e871bbe2bcc52b88811fde1a0484a5073a1424dcc45a94df188629b497688d311c247d48538add1e065e94a4d97e12c9250a66878c79303a55cc6728c5528525752a6fc8b526e60abc85088e311b6234cb72832f1b5e47d4a6f8e912d3e41caa6fd37308160abc471832f116a462c469809729be5322839d0a11d220cbcb728317012e0abc83694c908160874809825b04c20d9c1af984b20e659fc800929327f63c7c0f4915721dd537e17c8097043a404c130836729be0d7c1c493fb1b3a3cac7b2938900f24462904c21d081648241df984b271147d645a93732142237c20582af11c60cbc8c591f52626484c1df951ca62742849b988e3116a237cbe782af0816462c8fa832f11be102c15783bf043a4c4cab1984b06e245dcbe151f5a6e6237c45a88e3065e60ac46d91f529264dcc46f90a1116a238c197982b11b6) (ReplayFast.packedGroup 6 0xaec15c95c52afe512486e969120064fdc39a87710e723f547b696fe9ab71c8485088e32a5a5324621942505fa2d144709373102a106c7c8832f199247d48538c79196e235456f957f303200ec1df93b3165a2dbc7b298011ab633948e48a6b05c63e6c0a793471e061e54801975727322cdc9fb9649169a1dac39a87710ee64ffc7c7952904323e2c73a8d0f07e6545c6cd533d91c6106c31694b7165a1c8440a93b52a721c1499e8af31d56343c1978f290d5a310c5a290a715ba4ecc57d97151e424c147cf97b72c8a295c59b97d1169a616c7d396c52ba95c5676d8875102a5fc4b8a90e7090218e4b6f55c5a76a21d4356872111c22054471832f1c665fc487385951e6a1bcc38296fb2e2a3d2424095c51cee3ce4a668df3228556f645a986ea08f10c485688e126e620546068c552142238c7c8832f199254b48fa90a718f232dc17e94252992310c8238bf92b7a4c04abf803b077e60645b7949326ee22d47b2980119ca295c8cc8d0f30de29ac6dd8b2d0f2a4724a7d963b231a59147fa8b372c923b2caea952926f62b7c3568ddf24c556f68238bf92142238ca9694c9188623849b98c0d18aa3e441978cc923ea429c63c8cb711aa2b7435688b51a1e61bc5968ddf2a6a339493193b3239246648568b6f29263b2c52b95bca4c718849315047a142238ca9694c918865094470937309ae1b2c40a8c551f220cbc66491f5214e31e465b8721208e4c04abf83bf30322dbca499377116a3d94c008f9b19ca295c687986f14d6400c596879527ee4724a7d92910e6a1dcc39c8f8f2dfe413c10c8ddf25822b7c7838f0d1dfa3fd4ac48e36a08f53243108815065e235435688b510ea4ed4c378e330f2a53ecbf890e70b2a3cd438296fb208e5c52aa3c8812a8d54b6471952d11b618848509385220654b4958823b21420efc17e88e3065e3a4446d93730d5a10c4a29953305c63bc479f8119256a04bc1f783eb29264be4bc694172c15440e21892b104760efc01d82fd1d22440c95883bf0076026cb6c947f241a046479e8e572f89440e77892871e7e54cc0a68119256a440c1f5978ca70b10c48fa88e126e64e1445a92e115be42845968c5511c654b4c0c8ce5284a3e446648c79196e546440a8c5511b6135c3658621214e5204796977b251a1204a5f92911d5a3a9c2b988b511625dac68792d729da5772a8ccadf21422cb4471952d30323394a128f9119924dcc47091f5214e31e465b8d0f2f9e310caee5385a5c231549c288db26e64b844708c5509ae47d4a4095190e0a10c4bdc5385886254b48508b2d15be238cc0c8ce5284a3e4466488e123ea4dcc8538c79196e22d468797cf18865772bdcc097165a2b7ca9683bf00760bf49b997b928fe403490680d102325bcabdcc8e123ea4dcc46d952d2926025c471981919ca509417e90a11f22332431090a718f232dcbdc88b51cfa343cb7993852bba03449c4932318854b86471952d30324c04470937311b647d485092e111c247d49b988db116a343c35694530862303462a88e32a5a6064672942521423e446648e9126021b2c31090a718f232dc5b7949326ee41e42a3853b165a377c89c91c91b665f848db9649256e236c26b948108264f94a8c8705296a39f42d596f301b2034406d969f2236058c7e252b7af9e310c7da8f8b256e4164b5f8b372a8a59145fc8afb0e423d3457952e19bbe236c45a88e308621ab4a2992e12f9e310c53592ed102a303462a8ce5065e1b2c31090a718f2393446d88b511c610c4356945325c25f3c535881518aa135c36591ff214e21d439098570f2a53ecbf89359102a236c365862123fe4bccb7d91391db6596c45487050ad615b4a6393551c46410a9accf491cee12049ac8fb70bb61c142ca9354b0af4bb41df942505fa238c19782e330ae0974b2294931fd6295cc014e4d97f239343ca94fb24be49fc52b918d2c8a452c6d984c11d7139369768c55284a0bf4c2b964529262bec52b8af3231a122c4408e4d24fd4b86356881511b6135c365862129023cb497092732a325dec33e86830e0a39dc24092af26b25b347568595116615cc94f85daa297343c46d90ad168646648d497a52fc246bc8db8fb5256e5afcaa29727165a2cdaa96c2fd26e6236c46a84310d5a514ca96823b05ca4a1c47091f522964d7426b86cb0c42238c1eb832f230a1e5446a88db29f60a14147915f1d4204bc98e8f3d251a4e2c95793591f0d54b68a5935d23ea4dcc46d88d5116a1ab4a2984312142238cbe78c4311c2205456e93b314d63c0cbd297e1284a0bf468788db214e31e462a98570f2a54d4a7d8ce5165a54b459b97272ba954b656e8a6b1e06235446d86cb215a2d0c4708b2d1bbe2cdc92f927f169a295ca96585791c65f3c6218f911992343c63c8cb705c654ec1228247048261a4b648ce51f15452e9ae88e123ea4dcc46d86cb0c4252049709273102a235435684d70d965464bbd87051cee4abcb6693590b2a452a9aec8e123ea4dcc45a95730862238c850935d2f9e310cc2b8ce51f22332462a94251a1e2b748538c79196e2cb4aeed3b323925f84aee88daa6bb42849b988db086247d4ab988e330ae339419788e1102a4d745fc8c55181a509445a8d0f15ba4ecc26b86cb0c42429c63c94811e5a4b84939977b251a36ccb5e957309ae205446a84312902))) (q (ReplayFast.packedGroup 6 0x412cb5f95291e424e32900c8d515ba430c7214dd98e0a3762b7cc21f2df141067648c48a9cf235c44094e6a8433034a10575b9e925d6c73b54759e7251d2a10cec92c7a50848c95449ad16464aabfc4f70d9e45d298fca5511a24c7c7d35175899a15848ba531fa5a24644c0f8de520b9448e7d38e49232161ce7ed98730b363c42c24d68b20464d0a8ebcc0d23ae41a2bd1d05d232142467c888e29c2712247094dc19f6646eca188dc123d560568d09814b0174b7c9cc56ed902a5bb2c0bd2fd302d3d2e6108c230f02597c7a58db2af275e4cc05521b91a629b49b2937ab06b0e24c1a4da799ca369ab87d7c72535514e6d98dcc9edb4deca944f4b9e963db2767cecf1ced41ae8358f04a14333947d256b988165ae2a07d1bd281d50fe83a97cab06b3e9cc1a95d8afbb55b47d997dcaf97467cbe553979992238c62a91f1257251ac74f8c4918b64e5a78cc40b1e32462a7ccc8e10fa63e627b6c67f1ed946c68d8943f300d605ead19817287f4274a1f53979f6659847c89396a81f510c8f891cb2572503a9ddcbf927754e5e8e58da6abcf579c3bb9396afff0efcbff552d916e54b2835d06b2f9147d695c8fb528d646fcab6918727ea369abe5d19d2de94dce62d955729514ac6781906b20695f7666e8cbb233e4c64b7a907523394a6e8de92b928864a6a6d3d1d319ba369cb7a540fa3a651aca0796f49b4f3e948ce540fa81e46728e6cc0d236e49aca4153f5a7ea47328d5cc6118e5470662f91c0a353317c6394ef99df246a28ccd1992355368677c91aaa3a7343c8e9519f9a1e467a8cecd0f23395f7e1eb97de9ff73fec46b5255871649546d092f89bbb37746d357d3a96e5f4abd4c7d12f51379e6f397dca83718aca0d5037a06e23726edc8b511b95d66bac88dcaf9f5f3c4724d999b32237a9b8cf0326e15d9ebb388d8a77f4efc469574185765d029b5c32d26d537666ec8dda9c2713f47094ddf9bbe2362823c8b711b937566ea88d0a1e743cc46d5683ad0623729bdcf0d26f5511e3979446a3e347c4b104f0d9e0a3c32a96d52d116a2392ac6d58d11a9538ea7193f8aa5b54b4471904728224ac42189372a5632354958843111aa0cbc45a97caa6e71ab4471904707ae54b4a088133065e106c97c937323ea238417e823b21420274a2992eb242e4dd4c15907b1e523f3cb8782db080e0d3c90d909104f621d475386ad11c604cc97c838707ae49d44708037014e5e8c9ea979d309207cc0fd9079224618e498f50a1a08e08ec17e952d11c60cbca6a828f05c9486e471813325f20e1c1eb927505320a7490d979ca08f411c850843111aa23849b9952d2afe492404e94491d22246c40a88e302660cbc20d927500760efcc00821520820bac900963f1f1e523c3b98dc727ee4894a6690d721260e1c90d50a18862509482386ad28a64dcc975809714d63a9c04e8c552a5a238c20d90a1065e47d463c88e13056310c90a88e3065e4bacc158c55083631e447097bd296e5dfc83d967b2a6a339499e57bd91c60cbc975982b25da2cb48e48b450d5a2dbc62a88e12f7641e45798afb2f7a4e64b2498270f2a5124ae25827a76a1c84471832f3056310c68786ad11c220548ff90a718f23d549ba8e7f2082609c79a948f0986165452b916f1faa4fdc912853f10ba2a0c6728f1d2ba948565fc9215296e5dfc83d967b2a6a2b7467290c4a42b2fe4a9690a111c60cbc9b992eb3056310ca128b2d1a1e1ab49768b6f083623848fa90a718f25eec5798afb2f7a4854672981927da4fbc12283b32a6a567c42e982110c6215c719838b291e489410a90552121411e218904718aa54b447188e123ea429c63c90a1284a53246218d5b17f23d946ad8bf92142238ca9694c918865094823841b065e23848fa937323fe31e4c37879505760ae4a9a8ce529fa52dc31686291f9e401c8628add2afe0efca2490dd300239e4b48964720060d3cbf78f72a9fb238c850986f2a6a339415c82bb0d5a356c5fc952d2992310ca12904718aa0cbc9b988e123ea429c63c94fd260255fcb69944921ba2dbc975980114d65a449a38d0f25da2cb490a964515f62bcc984818f14ae424c8c6942f200153f656e92eb11c64284c37953519ca1ab46ad8bf92a5a53246219425208e31549b988e123ea429c63c8d0f165a53f498293b316de4854782964514ae2bec9848af2a9fb238ca9690a1165a343cc37953519ca23848fa87951ab62fe4a648c43284a411c9b98c7929f93d9646a8adf2afe60649d98b2d16de3d946728a6b1e06485445a8d0ea18b18b459688e11a1e315485393b3218a23848ff8629200e238c20d832f296e3ca4356881502663c147818a5714d6130c798917903f24f64837976727ee54e47b98f671c961c14a6696fb27ba5e72862cb6f242953f69d99199239246ac3568b45102a303462a8cc9214e2dbc90a8f051e06295c53584f7261241e4579854d15f65914ba6974b29fa4314bd097b72c9258447cc95aaa42b47245a29399166e2d3490a586faa5a238c975986e9ab74284471952d2992509482388e126e6205462a841b065e47d463c87211ab64ed47cd95bd296e18b4a9c879505760ae4a9a8fcf0e0a339499e957f077e512486e98012d22400cb3593f721261dcc1a78f8e9f371c84471952d299223849b98815065e47d435695bd0f2a) (q (ReplayFast.packedGroup 6 0x236c5a29635169a2dbcbfb94851f6a57dc47190531ace3e4446c8cb711be429c66495f919ca22d445b906518f23154b8755f99ace238c46d88df2bee0cbc83d841b11b23ca4b9788d511ae0c4c11d88d10d6a0f349d283b3116a215c7a2916520ca563c76896151f960ae42038f39267257e4865934f27e604c410f83852dfa4de40fa908ca753237c9d4907b2bdd414eb9788d711a2414c6b388d5062608ec35a88df2bee238c46d841b11b2130cbf288a11ffa35c445b93b91e725ef474a9565225e5264a4480a10146087c73b920f04ee3a0c6d88f169ffb52dc8304d67886257dab97d5f72e5e2954c0a8af1301657dc4718d67116e0c4c11d8c79116a236c9e988df214e2d146218cc9234223445b793112c923ff465b88d91f220cbc35784c3165a2cdc94c81bb28a229b4bd194851f6a4cec46f95f711c65dc4be59402a677339462a929b2f8e61845fc8c030ffe4cec91292172b62432c2368de7009a0af482d8fb8a5332d1452a981511b6238cafb8d67116a22dc7fe8b2d166e2d3446888df11b2130c1978f91196e2bc4c058b6f2c9246849888313047631e445888b327a6429c20d8c4319923ca483291d92f7a2fe46728c5529063ed494d97c72a52556cbd18b5b203a5f445368adf0d9e4a64ad0572fa0425cba7feca55302a2bc4c058b6f2c92468498895f711c6359c45b831318f222d446d93d311be429c6218cc911a2236435784c32fca22845fc94831f6a500c6728ffd296e5144be99061165a5f1c56f91bf263e3124b84946b1d3e610c7d98c5518b53ff646d8d672bee238c45a88b70626236446f88d1047622c445993d308365ef47fe93392bf2573405080a31e7a483c9f983531f9d5ef683d97bd2a9d3ff646886af11be130cb8b88a11ffa3fdc3ea87d10dee4e9c89f960f2bde3adc2ce95d70d425b548148de91c52459aa01c8d111be130c357823b2bee238cbb891d92a620554a5b921728060bac86f915928ca0bfcad7821f132255028ecd7712a623d126b3c4312bed4c7e600987514da2d1446d8a5511a25f4498f8d672ace4764abe57a3968a2d34bd188daae0f2c145839707204d4a6646f92991c3557deb3a88dca5674acc4684e1197f2295460091b1182a38449dd52c794aa2b7478291a1258e59245fc954511aa5afcafb98089f27235446884c30d76215c12283b32c2a3e4c7e54f8da19a3e32c1dcc0d2d5260ec8eb4fcb91be130c76896151e754c0e66b8cd9260621348f95623a8e6588ac39d87311a940562428eba9f273ce43fc97511f26559480a5751aea244bab45d4991d8140d646d8a5523424b1c81a968b25615e8ebd190c3285959b65a288db2cda39d47e59566a8ab235435d9454a7ab238c099805327aa36449e45215a85e4852a2cc3c128b140d65a28a552342234496397b723b240d2b59d0552aa14d06aab8efb2cbe493c9468f9326814b76a7892dca5634ac4c0a56a7a03639da7b8c3bf1ee1595eba596569acf359cba696a6b02f3034c0b57cbaa623d526f3c46d10ea379a8f1d74b23c5530e75881f9298661c2722c7210ede21e496b578991423e02beecc4918b64ae477397dc9c87235c5798e42adbb5574a9451e3a1464dea9b8d7d126e135de8518d76a44b29b49128af115be235452a88d123c6408cabe586d91ae238cc36973a9dff054446b86af23ee093c77f533b85724cec7aa9616a5b752dcb0388d3062606f40dd92db0d5e1b248fb91c528065b74bc44fa588da1aec43a8de6a3c72b7c5368a5515e24894ba691e2b08759848e798431f4a3914be55843a1223372721d3011c854e06050938121955a765a28b4d1cca4294b4e57a3968a295456f8f05166e2d3446d88d52a52556cbd18efd1bc2610aa8dca551e0a2cdc5a688d11cca546cb599190a3c329b45a28a552fa22cb47d388db11a24784b3855fd898657f2ba6ca6d11a65d34a2453f7a3423c14bd28f0d2b165924be396bf27ee4fe2a16ca5511a250b4ac45839a61e36caaa6cf0d16994cbe52a88d1265e5534c1c507f91be41fcc13557daace4294b5457e991be0cbc20d907b2fd13db6ac490c3214a2b7c7b65569ac7a3e9cab4515b91b6133c340915aa4c3237c79c87ff0986498473b82bd1eaa55f2bcdcc5525355bfe46f84c30ffe53ac46d96c12efa52c4b7f86f32f353bfea989402a0cb106c19797cf1e52419446886af0ffe130c83d8ff70de654e48ac8f8121be3adcad784691dfe3a9c9d3905b11a639f41898ef52ca93ef646d821f0df21bcc7398fbd0b564c74a3b92bb2b7e4a341c6886910f64512c13d4c722553ebe9078faead875b0c8d5533d98aa4702bdec0a10146483a88fd11f11a54856b4597fea55b461418992acae1f2fe4b8750d794aa29aca0595d8a2e3234427b86b522e13846afb963cb06b60d4ab35849b0923bf2a1ac8db1ce650d42d5931cb06700e4c1957a39e062cdc52a88d1169a54a48dc8f212f4546ee8e49198aa4b0ecc11e8219052e09e29e7ccc9196e312c62d91ab28d655b466e93cf263232ec7d995252375614e382931aad63234435a88df2d62614c708520195e2480446b4f8f94aa3e3c468522595e2235c52a88d515be5f44912540b94aa502c46856ad9ade5ab2a66d2951b9948967d38e49263d4fde6b78efb29e13e3e4698a6b270657c26ecc78f1bb1412e60696492a8a) (ReplayFast.packedGroup 6 0x3ed48f891bf2886472cb6888b5257251acab68cdd287e4c6465d8fb318b63124764922521864a6c67294b709861abc86f946f0b9e3ad415e878f274e3dea75ac8e32bee0cbc1df94b711a21abc46f84c311b6437c9fd8eb528de38bc8ac96d11ede39fc15c93a71bd93dbe1df95f711c60cbc46d8b2d16de5b440de81bb11be29544689217219659a491a95d31ede59b49a88fe907d65802900c8d515ba48047fe97d1196e3e44a2191cb18aa4ae4a35956d19ba50fc98c8cbb1f66316c6248ec927765d34ab3982d2ccd58b663c88e31f22337462a943f23d658b498c54cd981a2d1446d8a55299a52e2b6ad5f511a25cbc46f88b718f2235c46c86af14aa6054578980b23b630348538b451886332447196d511aa2b7486197d11f5646b48e68fb52d3a18b4314862b1ca2401c709953928e632dc7c88c55165a47848de920123e2510c95c91cb28d655b466e943f263232ec7d98c5b18923b245b79567277660f47b0569d916a310cb978a55302a2bc4c0591db11ae5b5446a90c315ba5f447d591ad239a3ed4afa88d111be22dc63c88d909861abc60690a72bee238c46d841b168a33245969061196e3e441978f2918aa38bca3791bd2886472c72891e123e24ae4a35956d19ba50fc98c8cbb16de3ecc62d8c492776503e3ff982d2fd1394646b91ff0d9e55fc40a8e50adab57d4468972f11be22dc63c88d711b2130c3578a55302a2bc485395f711c6236c20d8c4319925b5465b8f91065e41ec794940f2d3a430c45a953b2b1e3f3c62a82bb05722cb48ac840716de4c24536942d19ca09149c095312ed2583491c9477236a4c547c481f503c63c94bc7569dadaa5cbc46f88b718f2310c85395f5281e22d45788a5515be5f444718f91196e234446c86af302a602c8ed88d7181a236c5a28cc918aa2cb459b8b4d2d3a46b48e68fb5237a510c8e58b6f26124894aad8ec923e25f72a07d5f711c6236c20d95f511be5cbc46c96d5065e3ca483d8cb711a222dc63c88d71102429c621862d0c5218ac776900705723154a0794870e0a56cc5369105048a54c49c0979f24724d4498a8f892ade43fa882c8d72186238c46c862d165a3e4452a981515e233246728b6f2859503eb6a95f711a25cbc46f88b711c60cbc46d841b11b218b47e784072bea315477682b90576563c31586291e5241ec1df8cb711ae22042618adf281e0914a98976927025834bcf9239220a46d410f9617262a4ce4879912f006655bc13987d71d7a5542a07cc4314aa6054578980b23b6235c47188d90c5a2cb459b97d12d3a46b48e68fb5168a2d3446f88b71f2231e48538cc919ca4a6cb108b6f2ab550b65a28b37169a602c60688db14aa46849889649285a4734c0b940eadab234446f88d711b2130c35788a128e65b5456f859f290e191ab6ac8b52bea2344b9788df116e315446c8af114aa5f44b6a93a119ca6054c0591db2fca2fe48d78c7911ae1abc60690a718862cb459b969d239a3ed48de980b14aa5f4459b969d168a2d344688b6f2612556c98f9396adab4e84b9788d911a2237ca3995f511ae220426186af2bee238c46d841b0c5218acb6a9007288e55d424488b311621a847f690251d423ce49ec95e7065e237c45088db20f65b9c88e9028a743237ca3988d911a2235c26186af2742521c83053a1abea238c46d88df2bee0cfc83d83b711a25cbc12288d92fca51cc45088d71102130c35793a111be0cfca39841b0c5a3bb4b6a95311cf24c54098917ca74322d47a2953107623dbc882821f26725b9cb8b978921be4e9c79c93fb288e4e84739965524da00cc3db87b929de09caa43c629290e5b52afac4312bed51de1d988e32bee0cfc46888df0986236c20d912b26a251dc1b7838927b2191c2cc8f391d0257d2ae8c8d111be130c35790a718865c5c9d395d127d21e3463c9396aba3234435788df0986456486f95d1250656ba829c8d511be21c44508fcaae5f2344b9788d50d6a57dc47188db083608ec189905307ae04cc0fc941100a63a4c6da91071b6a414c46d88e307ae014cafb8e93282207e484183130476234419790932f3a06eca28918f1e2a432c7dc82e505f63b32bcec8e311a257dcb97823b11b6414c09983d711be36d446c832f2126106c0fc93d92f3a3ca474088df20f6130c46a86b528ea0f0443a95f31f9e5d9c1a78f392d1551d674088df0986235435a8ed11f963ce4a3a9339225e087caf98ec106963f3a883d107065e49d4b63909303760e1c8c790cb05ca4f540d58ef69b6b10c4afb56c791c657dc1eb88db065e424c1c38133083649d4baf81f900a6441c749823b11a24f64b63979d1b6a3c5c6be92cf1dee5634913505391b657dc829975f11c6359c7c888d9196e29548d0972f15ba3c14bd293992332235446b90c315e25f447d591ad168a58d45a688d10d6a42bc46f90a7188633245b797f7290a3ed4afc9451231e29b45968c7918aa22d48d1885710ea3394b8751a39992238c7c88c4314aa2b7478288d521864684bd293992fa23eac8cc91ad11b62d14b1a8b4d2fee52147da88df214e46f4a2191cb2bee0cbc4688ed12c2a428cb548c0330c24ae4a35956d19ba50fc98c8cbb1f66316c624963d30ea468c5fc8b5b0ffe11b47e39260abf3310c52a972f15ba3c1446a88d721864684bd2939915e25f447d59199235a))))) (q (q (q (ReplayFast.packedGroup 6 0x461462a878f165a295456f8f05234247247fa88d5116631e4a588881214e57d48dd84c3188633244718f81216245646d990bf17f246bc8db8fb5254e22cc44094671162511c8669574a54f32dc7c88b6f2c9222c4aa296bf25363394c0c886329ae525486692a6a04329548d08b2d23922b7c7828ff511aa5b5445988d111be22dc63c88d9214e57d48dd8c432bee332447190212f8250f48d694851f6a439492988a1113e227465b8f91065e0efc7f48b6f2c8629b462a91bd2886472c6bb92b9253651ac672956d30323374578943f263232ec7d98c5b18923bfc6068ec92e9a5ffc6b6942f2326419ca78880b29f54396afb9021287a5b5445986c911a2237c45b94b111b21abc3108881214e130c7c095cf216245649fd867d16de590c8fb8a6d116243945a1933926a244ac7fb8eb72662427ca8385f51c3a554480394ff247651cc72083f107d65e041af4effabee238c4688eff2ee135de5b78a5523422cb48e48f051fea5f0446c90ad11a25884c3092db18062d0cb608d76a0432cb452a8adf1e0a2cdc8d091c91fea235446c88d10d5e5b5431088df116e1b2463c8881214e57d48dd90ad0986310cafb8cc911c6408492988a1231632dc15d82b91f220cbc1df8c551e5246547f4841b2152428c5a19727235a2dbcb2191f720b229b499c948523223ed4ab38c0330c24a6c67298192a624dacb858863043e535c7f85021965a295456f8f05166e2354b6a88b311a2237c45b86c92962236435786211102429c26195f711c63e04ae790b122b219f45b7964323ee29b445890e51686416499c912b1d6e4cc484f95070bea45a470e90212aa248ec95a8f3ca6732344afb8c55188629548d08b2d23922b7c7828ff52c923f64a428fb5237a235446c86af2daa18848e28c792bea42b446f84c31992238c3ff93390a1e2fe45418c012f8e464495c956728d661d474f8c4918b63eccc218ce53032091443182e5230a0c4cb029288a44337ec91050e58cbe198433190e51e72427ca2055f5916a2372b6ac8dd11c2236452a91a111b657dcb6a8b2d237647245b781bb296e234446f84c30d5e57d447190832e5e30348538c43116e48a4a3997e51ffa5f4c5fc88d515be3c2cc0c90211e0a33949cc97c1239a605c8f891bf08625742914d5f7086257dc46d972f2bea5b5447181bb11a2237c45b832f245222d47c88cb718f229548d08b2d23922dbca5b86af214e2d146218cc918aa5c0456e8f0527324c4459b97c1169a47347da8e2f1eaa54d4672929b2c425a345ad955d0c823d848254e2f98865cbc46d95f72daa2dbc52a91a111be57d4a5b81bb2e022b747829311165a47249cc97c1239a3ed45a28b37169a238c62a8f9121064e2463c88d109861abc0fc8133214e106c66491591c5e51bcac193092bee238c197841b11be23449f695352002573474082ff1cfe49e2984cce525365884b4693ad2aba5f448518af31dfa4c2453655d1abee3cf446897e517f2300460a86af11be130cb8b93a71142437c74c93892ba25734b1e82ff1df63de27b0cf6117f139fe6ea8f26ae0357dc471832f21064e2446884c30d5e236c09997012da639fc7aa95cd28de437c17f93a70b9e3a6a914d5f711c63e4465b95f52daa5cbc46f88b718f229548d08b2d23922dbc60690a71886332446a8adf287a60647828ce518aa4e6498897c1239a605c8f888b508624a6ab6ac8d111be130c35796d5114251cc91488d12bee238c46d95f503f24e7c46f936f1ece506cb6a977528e6228426186af2106408490797171ce6511c2189654a4532354a2a859f2a72191ab2ac13311be41ecb2a948924524b9cada56d5916e57dc65b96d5206a22d42188b452bea29548d08af320d6236c4718b2d166e2d34afb832f3016476c7c88c7918aa5cbc46f90a7188633247a195352da6339456e97d130b646b48e68fb5253658845b793aca06b57dc2188a552342236c47188d12e5e237c45b95f72bea07e49cf936f1ece506cb6a88b5165a472486186af09860cbc20d8fcf24a651bc8038e131ce61c14ad98a6d206a5d9c8dd8f91196e31e462a8c0d214e2d146218cc91e8654d4b698ce515ba513ca8d8b37235a47345a68fb52536503c5b792c6a81f503c46f56d591aa238cafa88db2bee408420d88b5086259eaafad72f181a237c8538b4511b6310c66488e314aa234446b8af1302a23648ed980b0d5e130c45b8c792bea5b54be0945116de2cb48d691cd14da2cdc7da97a323e246fc45a92012e5e235c46c95f52daa236c46888df116e22d48538c4314aa6054578980b23b65f048d691cd1f6a30345b7945114da2cb459b97a323e246fca5b8c7909861abc5a28cc91d6a5f947fe978917f22b7c912931f18925c24a358e9f299a47b47d99661239e58b275ad5f72e5e235c46c95f52daa236c46888df116e5b4445a90a718862954c0a8af13016476cbe091ad239a3ed46068b6f28a229b45968b372f4647c48df81bb18f22d1466488e3196e3e4419783bf288631548e592b9253651ac672956d19ba50fc98c8cbb1f66316c6248ec9244a430c75a92531eaa3fa415c95311e7a432cbcf95d3043259b275ac8d711b657dcb6a8b6f2e5e23645968b4511a251446068af114da2954c0a8b372f46310c47195f511be22dc62a90a718f232dc6648f913016476cbe091ad239a) (q (ReplayFast.packedGroup 6 0x238a901cfb3081608741df8c6718d2480c1b493cb2665512e8539846aee348d4bb853438d7650c49a1900108ce512a94ec4312bed60d646888dd0d5e2dbc52a91b11c223b24c1a929caa9f1e34aa75319999232f46658cdf263250fa9b8ca5526e22342b6ac83910622192afad5f708622384afa8a5523422cb48e488d111be236426196d5188657dc66488e3214e408446b8af320d63fd459b9717057a1e3463c96af2c3232dc7c8832f11ba2dbcb218fd92c9229b4ae792530f3e3d546ea8b4320b2315479394851f6a46f4a2191cb26fa57dc47188d111be5b54b0c832f15e629549e9921527614df656e937d2fa22fe4be392b9253651ac672956d243a3374606943f277654daae7c8dd0f261e3c46c86bb0986573ca3792d31e4e401c9d394ff2f5a3a92b57c8df2e2e1e3463c95f7165a408446b8a5523422bcc8358b3723923fd485395f523765b5446c90ad1886332447188d515be4c04c0c97d12d5e339473291ad16de54a4c3094851f6a45b44508cb71f225e6a8b6c8d911a25b54b218a6d11be5c5c46e88b30d5e18845b7878d1322408457988d7214e57d4261915922da19f474e8f27288e525445886fb0e06433481591430ff258e2b8bd717116e2372b8bc8e311a2237cb6a97172c323e4465b8b2d2042235c52a91a115e641ac59b91c91fea429cafa88d9215a310c6648c7920462b74be888dd16de590c6ef8fd92c9229b4ac68bf929063ed48f197c7180246fca2191cb2b12339490e8c0d182a315495c946b2ada3374a1f931919763ecc62d8c492c7a4a54a1055899992238c7c88cb718f2315494d51e394aa2344a9491e32b11563646886bb11be130c3ff937d2b1a53acb5892211ced408eafb88e311a2237cb6a97172c320cbc8108af3214e57d446c8a55077e23745b796431bbe29b49e993b12046428c90a8f392df23faa9e9ca5523422cb48e488d715e641ac7fa96491fb257dc471981919ca4c0463c88d111be5b54b0c8f91196e2cdc46c90ad18863324b5797f7290a3ed4c308c552535618646b93012c4261849e9965918055c5eb8b88b711b95c5e52a91a1165a472481088d715e641ac7fa91bb2daa23648568b3711aa4c0456f97d12d5e39948d688df214e57d462195f71992238c4688c793032339446e8b6f2c865fdc53694851f6a5c5c65b8f91065e45b492992152326300cc308c55253545b64718f91196e310c52a91a1165a47248358ff52daa23648568b3711aa4c0456f97d12d5e39948dd91ad2fee52147da88d10d5e1884afb981919ca31e446f84c319923e048ac868522da428c8c98c0330c2315494d571791be52c446c86af0c42130cb8b978928e622849ca9489274e401cb538e72a043237446f88d111b2130cb6a95f711c6188435794b1116e1b248e288b320420cbc858889f1e960af43c7879f210248ec7aa8f411baa461479395c1286a16ac84d87c310be4a047c64f4b91a2237cb6a88d90c421b2445990212162227c44e8f4b24a657dc4719619065e3e4465b8ddf116e52c435795f514aa468459691c9098633247f48add289e3fd459b8b6f2c865d647ec964914da13f462a919526f633941d9886310ae2184b0a931aa6f72dbcafb88e3065e3e4465b8c792daa1b2446c862111be429c85688d109862cb46218cc926f648ec96d83ef20b24954a428d7723e94dee46f90a7188629544688c0d239a3ed494d96212d7e54a4aa2937b17f24d0482e5195a4a6237c45b8c7929621abc31090a718863ca48ca841b22b64164a428fb530a61abcc1696feb0a72fe4be3929b19ca218c42b88612c2a5704c298e76a6831ffca754f4b91b23d2c9a08579249d3fa646c88df2162227c92995f711c62344b6a90212c320cbc7c88cb71bbe22dc63c86c929621abc31090a72bea29548d08b2d2392130c6218cc9077e3fa48518b6f2c865d6453684fd256231547fa8b371fb25924ae1979f165a29549588b3711b241647b68f5527625b4c578579fa90a3ed4bcf88d12daa1884357975909fa57dc471832f1166237c36491c52962130c62196212f8e0c4c11d92db29a15e7e94d8ce530325de443188612635570e62a83bf11be227c92995f711c60cbc7c88cb72daa22cc46886af0c4222dc36491c518f252c485384c318863324794918b232a106c82c94851f6a570cafb88e3065e2344c0c82452ef254c4bcf886310c24aac10f95c11316451aae1cce525365884be383130476534298dd5c10e0a451c98d821f2b8553465fc8f890e425bfc43a846d0ee253447de8740a163234446f96d5204258646ef88b311b21abc31088b70d924714a588881098657dc47190b122b251bc341867d200e384c7938e730e0a3b546f094e708ce120c2fd91530cba3a2c94f9615077e4ad4956975921025bcc45883eb30964aec9a8877f0a1e44a295ad2ad256a5bca745c7d110161fe47454ed591be23642618ed52929408646c88d10d5e5b5431088df116e1b248e28c791102429cafa8a5523422cb48dd91c9188657dc66488e311aa2b7c7828ff520420af4840923b18aa461460692a724a622848c58cb72f8250f47c8832f077e46b48e696211eaa3d047f48fb523824ae4b60915b271a510ca3590bf239655b45fc8cdd180250fc60a925926314a9eafb88d111be22dcb6a86c911b2188481082bd2476303435791c52102) (ReplayFast.packedGroup 6 0x106c721936f1d6241e47c294e311b6376c47195f7055e3d8a7c2c8df28e654e47c28e792cf54dbeafb84312bee538c47188d726de3d9c46d841b11a2390c6ed88dd11b2506ca7188db2bee238c6ed841b2f9d506e46f941b28e658247398e792cf5588e62294a89c87376c46e88d111b21abcafa88d309ee57dc47188d51c863ac483c8f850c5218acb1188df055e4aca721c8d51bb6236446e88e329c6235cafb95f511a623449b78f670862390c15792b29c87237ca0d96092c455eae6b997aa9edb22dc46e4f2fa5623cbaa71c8d111b257d4b2188d2a0eb336c83a55fdabfa2342a18cb2d1fe93ed6aa9949cac6f5514b5f92b9238e472c8e996f5233a4284ab6946b1dce31e462d88b729522dc4b1b51bdad7e46f28ebd1cf1b4d5276a4e96bf257251ac74f8da92952316c7d99661239e474c8eb96f4a35f468495897a523323c348d796492906554c7da8c6718d250c4be387e329c5475e8ce909121415586ab09318ab1757d4469960711a146f68e592b923a651acb7a91c1aada42848ce5855aa9a6152835d1a120d6605289ed59325da44f283accdf20e9467e66e919ea1433374850549d980652728e9cce523a5466e672919a9f6b3ed48e055a3ab4646f29f0d3e123793c36786958aac6b58d4ac554dba9b6475abdfd7bf1ed95f7ebef88d6aa930bf4aa4581fb03e390a9c9d3932ea1550e9589542aa4b54947fc50d7a1ae3e3aaecd5d92be15efe95897bea53b46b48e64fd9ac923f648e655f5abea22d446e55f5abea57dc471929d065e420cc1588daa107234484188d91e0a1aecc2590ad2af252dcafa929d11c6315447095f7065e3e442058cb7199229548d088dd16de492cb21975918f25d3c99b8a6d1d4e0abca03982b19ca09241238241165a42049b18c0d16865b048e491bb230a456c44097b71fde36ccb248bf9235a4734aa295a3289e55e4afa929d11c6420c62a88e12bee0cbc7c8840b196e332452a92151ee24ac4bbb96c925363004b2991b0a89f2b74a2796c91c224cf4c24929a9e0b420c46c90ad14aa4684afb957915be3c14c34943d2f4a5f9cafa88e311aa2cb48dd91ad290a0cbc7b8840b242a612c94e8c5511c23e4465b8cc911a223745b79643116e29b463c974f1dfa501cc158ce5181a605c5a196c125fa448cbbb956725363b248d8584babea4a7447195f7065e612cc1588daa67b234446c86bb11c6315447095f7065e3e4410e840b196e332499e929b2886319c63494312686472c16787df0fc64f14a938e811cee3e9c7ce956717f24eec6e693ceb0972bcc52a984b2d0e2b74be895792342235c83597a52bee420c46c90ad2fce4664c3491ad296e57d494e88e318aa23841978f91043a102c65b8cc911a22dbcb218a6d231e4dc463c974f055e0bd4780982b19ca2cb460691cd16864164c0b92fd306a4a6c6338c69214e4d0c3ef87e322923a04a068e76ad0f420cafb88e3065e57d410e840b253a0efcb43952102c205a4197840b055e5f3caed837327ad612e78095792bee50f446b8a5523422bcc835908311b242b4c348c0d25fa5e94bf39199235a5214c0b95f50816087446a83bf3096238c5969301065e485456f929d18aa23844688b6f2c8629b48c98c032d4246c499e91f716de238c7c895f52bee32dc6648a55037a2d0c8eb8c4b2d86471c8e5918f259547de8c79389266d4b2e4718f9118f25d3c67293ceaaf357d494e88e32bee0cbcabc52b38816462aa06cf592819501eafa88e32bee501c46e88d10d5e0abc17a92b304764b2c8fb95e90146619446d4f01abea57dc46e929d062622dc7805083a53a57d4afb88e32106236c20d917b266e0abcb68953aa2f722dc46e5083a106220446e88e111a22364357929d2bea57dc8bd8dbd0c421b248fb88b3116251cc382872b238a4acc15782f52ae242048c28df7219a3a647ac9846a107237494e95f52bee238c46b88b7266e091c84188dd116e57dc94e95f5266e08ec5b78a552342235c579906b2f4a238c5968fd91fea59248e68b37181a091cba78ce5055e31e445988b111c2234446c986b11b22344afa88e3253a237445b95f7266e235c120824705ea0abc78c920f21ba39c4097980710e2167cb0c96b91b3a102c10e8fa3077e366489283692796370c1b5973f27ad5ae6afb96b92be9601e47195f711ba22dc94e95f5266e091c78c920f11ae090486e8e7118aa2dbc52a91a115e641acbd28b2d1fea592411d8fd9239a236459b82af26ea4164c0b8c0d25fa2d0c98088d12c8629b4856974f19ca31e44708cc915be390cab38c031d92601c99e98731b3a480c85688d118926094a588c44a4075b0c62d946b1d3e480cc215873ad7257dac35c8d515ba61aca5d96192fa2119c62298731f6a31548de93971b123eba841c8db21063ebeb688fae9b1306f47b15397968641649dd93969e332344afa929d11ba22dcafb9337048e0bd41578f191b1239ec56f9619308d39ee5b78a552342235c579906b2f4a57d494e88dd116e2cb47fa96492bee4cdc11d8fd9239a091c12088d911a2238463c82af2e9e3394b218a6d18aa3c64b649817181a4bf490b8b431b1239ec98090ad05ea3324721956718063b24c03933d304a5b0c62d946b1d3e610ca258fb2b04b2cb452a88d11892312c622982528e65824a8a8bf89e33357cafa95f71e32))) (q (ReplayFast.packedGroup 6 0x5c24a2d91aab01f29ac56e971f301e42129d7ca6b2e3e295c46993af260a5e8484295669e0729ac781904911a5421653588d31f4e4214aec5793981a4eb49839792a5fb303497e93e0af274104a548d6f1df65e4ab6ed6492db95ab682094a92d5a559aad3cc432082316cad356ddac425b748254da1a5be3682bf1d06b25bd58ce89e92dea71b4e34b1957f7b0ee5fdab11cc432082316c8d595a723af51acb3091d6ad874ae4b6190a72c45569e62195a6ac53237c3e99628a4d7234c40a8ffaa7c330349f095a324d64c1a80ad01511a53aee4698ebb090a519a6d3d46b18b63a7c7d991cb2cc2369a7dacc0d253a42747da5823b046528a79dc8df1e763ce4bf155a7ab4e378c6e05041981a4102ad3cc4311be3eccad38dc1981a37026e6d19d2f8e52848505657865e3ca2c1dd83b2cae3732a05d40b2bee10bcafa57979ade3becbcb55f5abea234c468940b2bee538c471833f1f62237427b88db0836235c9f7948f23420bd415782453032236446a86bb1dda4bac83c961d22165eb442e886305d65eac87f4fb1a342238ca0588d911ba3ec4ac551a1abee502c2178a5523422344afa88d3270629ac95897a529c64e645b7964911ba4bac62188df11c657dca05833f11b6106c5a28cc9221a487446b8af128a23d0c8b282bd24a6476483288d12bea234ca7188dd11c657dca05833f221a487446b88db08364baca28916524a63d0c15e91d911c25224a7088d8a0cb235456e88e118aa32dc46c90c30d6a429c7c89065208e6154b548b2d17f2215c45988b118f2608ca5197c7235e3b447c9970918b6510c80e946b1f66472c834956d2ac1443646e92eb11be238cafb940b067e538c46d95f511a6234446c84c30d5e23848ff910d11ba238cafb940b067e538c46d841b2bea234c46888812b1655fc77695351c41443646b9819221a54d446a93751eaa45e4a379862a9c3235446f88d30d76167ca70974320a63c4426685612d6a200c3fc85151c7a17f48b58e431f41460644094f6a3333ce430397a8a817502c4704f639f66608ca518c5aa81757dc21888d111c657dcafa88d329c6236ca0588d91ec6237ca2888810916106c8cc918111ba581cabf91ff0c52401cb3d88d12bea234c46e84f7281620549df85690d9e4d2c46c904718f2538c52a938314d64ac48d08b6f26225e949cc9649168a236ca4888e323022cb494295f728a231548cc8f6311be429c6218f91196e33248328bf92906554ca2191cb23a65bd48ce90a12ada51ac95c97c7237254a47c796653066599ab3dce211ee639e4b3d518191a257d4469940b230223628ccc8d111c657dcafa88d329c6236ca0588d91ec6237c8538c4314aa46849c18a6b25625e949cc919911aa2b74861914d1dfa3eac5fc91ad290657f462a95532fb208ec8e38b6f265e5f1abecd4e311b6238c46895f511a623548bc88d90d7657dc20d940b28a23d8c46f832f1e52130c440848b11ba47fca3797d8abfb502c46c88d12bea460446951c791b2234446a86bb2bee238ca48832f29c6236ca0595f511a6514420d8fcf24a63d8c46f90a71f2232dc664953b20f6315495c91c72396474cb7a919d214255b4a358c7909f21fccafe82d91f964d44a2c4f63a8a20abc8c08f62a92357dc21895f511a62344a05848b102a238cafb94e32922515446c95eb202e3e0c26988db28a2237ca39888111ba581c27b86292a724d2c8038e792aee106c197967b204a4ea280bc6cf11b957aea2a940b29c657d4afb88e311a2236c15788d328a23d8aa2ac8b511b95246afa940b11b2234446a86bb10e25244a2a888111a62374b0395eb0c5218aca9c9007202e391c9194e43903223c2a70c8d510e25382a05c8e12bee10c452a91a111a257d4469938314d64ac4bd294e32732466446b8af32816390c46c9543235a57dc4718f91196e3db463c8b451e5e236c6648e9d11be310c8539301165a435c46e8b6f237252146d494b72da25a0cadd88d711a257dc35794e311b657d446984f730e25eb436a94c3037a06eca5b881511be238c19794112e5a5354b9d986d2fbe0a3c6b988d52a9e3e248b890c9299e159c29e889d1f324a7c71991f2ab775884add94432396474cb7a919d214255b4a358c55257136a652a91a111a257d4469938314d64ac4bd294e32732466446b8af32816390c46c9543235a2d1446d88e31eda4c0459690d71e5e3a745b791b9290a237446f90a718863e4465b8c792bee332462a95532886472c8e996f5233a4284ab6946b25725884be3906517f14c0645a88dc9d3b57dc47194e311b6106c1578ddb1f45390e4708f6d18f22954afa8a6b11a2234c9c188d729c62d14579940b1e5e468495897a52732236cafb8cc911ba13dc5b79649262223643578ddb1c8652dc0dd81bd298661c4b418b2d0daa5eb486b91b9290a3a74afb843129c657dc46d8ddb11c6106cbe74e9d91be310cbf290a723fe130c8308e9d17f2235456f97c7260261b4add96a91b5260ec40a9473200e528c8f68f352e123ecc218901b28d6598498191d79d3e475a6d4d5f511a6205460688d10d5e13dc6d493072ace2fe4790901d20221c84722913b1eb95eaea7188db2bee5b4446888d70d5e530c0de81bb11c604ccb9d843100a25eac76b4e439bb6237446888d90d5e538cafa88d309ee235c47188db2bee) (q (ReplayFast.packedGroup 6 0x2372829c8dd2a5a235ca5d88d50d5a414aabec8dd2afa22d4472557d91be0abc6ca52dd95be235459697969dcf3b9c62a8c5aaaf7236c5a28bf9165a5e4a6cac8dd1b2a2dbcabd88dd2a5a2bc496e82fd2afa08ecaaa8a6b2c665f84b248bf911b642b446b8b4311a6419c56f964314ae5f44ac98f032a5260bca12948318f242bcb7088e118aa5b047ff88e31992429cad1919b2af64b7417e957d0476236c83396f111a9466e62197c7257251ac74f919b18aa238485390ad16de54a45fc97c72572237446991ff15e2590c52b97d114d608ec63c88d72bfe22d4b98928705d63a9c8c290151d763c9cbf9927f3045466e65b8f912ada472c850919b2dea22d48ce4d95916a23927ffd57d11be4b74abd88db04760bf483396f111a95b86abd88db2afa4b7411d82fd20ce235401d83b7085e09cc94396e1013602747ff8d952ed14b7645b88dca9472d0c46d94a9294635bc77d92dcaafb2374abd88db2a5a55f41248fa311c255ec471957d0492434cbe78245207642046218cc9181a236ca2e832f1e8222d446e4f41ae62429cabd88dd2a5a235cb608cb7012e0bf463c88db0d921884a128bf915e22dbc62a8b2d1d565f84b2494832a8a554ca21942b098249cc34091391e825c648ac4fa3a7e22382840c09705fa2374a9688d71102236c36486212e6222d445888b321023e8c470918529025b04a6b915b255648c473b878f0f2612243819435219a55c281dd7cf012e55f41228c7921a6092466488e32af6236c46e942517f254b457888d716de5cc4836908111c231548c283172d82429ca398dbd14ae5f8cbf09649290640ec6068bf916de55ec46e952d15e2236c46b90d32f9e55f412282492e622384a398dbd14ae5f8cbf096492a8a5094a4198150d922204a6b90a72d82025c8408317230a315445a88e520da22cc45095ff18f233244718621215a2d0c59692852a524c1c97e947d1ad64c3c56f903727d636ac46d8c2118463becb2f95270f025a2493990b3114a38ea6d5cdab2d86475c7d98ec7065e36bc62d97072ad140ee621955320764fac6218b6f15e2236c46b8dbd14ae5f8cbf09649302a237445a97312bfe220460690ad16863be45fc8b2d261e4a1456f9529206e4c1c8d491ad23ae5d2c9c6503b91ba54b446b88e1214e3154578903aa7d7335c66c93eb20614c3e45088d70d921884987945f23c951f6aff88dd0d92188446a94bb28fa37ac8f257cf916e2372869d57d21a6091463c88df188a2374a9688d71102092466488e3181a55ec46d86c90c4250945fc8af116de5f3c869957d048e091463c88df060a311446e952d11ae22041248cc911c655ec46d86c9284a2fe45788b6f2e6222d447288e118aa2cb4b6094d71d563f6cbf096492906554c81d803b2e8208741df96a32daa597419791250816611c6cc93892b2a4f2c7ac8d9f1b0a4f34a0c57cf996e2cb475597e12c92520caa29731116a5f3c4708c5529025b04a6b915b1fb63fca81dcb6f165a3aacbf0964911ba22cc45888b52e62236caff8881181a1b2431090ad1686235456e90c30d5a51f4438859f20764ecc81b97c92fee3e9c97288232ace17e47038d832939434e45b88dcaafb2374a9688d72af6236c36488812afa0bf486988d32a0a5cc41718ea72bc22382869d73121a5419e46e86210d5a5b64833557d916e2372abdc8dd2af622d4472557b91c62374abd82fd2afa5cc445a979911aa5b44171809d248636549ba579988362374356952d11ae0bf4bcc88d30d9e61c4a9d557d91c655ec17e8ea72afa5cc486056d1ada260041a18f42b03f220424597daaafb22d446e53e7a39655b48e990a130754706aa9928528865b748e592b923a651ac8e096f4a69f4e4c9a793e6b0774674b7ad7312de95e5eb8f97bf260e5e5aabdc8b711b94ede0f4816b276d5e5ea5497971ade55ea831cc0d17f22374a968af111ae2dbc831983aaaf73becabd5031812e335c66c83951e56446c0f581e92061419eb9882e2af332394bcc95cc9fe7554c7f9559985fa00ec11d95989eef237ca3988a127463dda9f8c8d71102234c9f894ac9eef237c46d88d711021bf445094672aea12243b58f4922d25a2493994dd1c7e22a445287fd1eed48b639088d7110240947a650b991aa21d485c538b91c64a2c142938b24594a2e46b888105220a3c94590eaa2f3220456e88d52fa25c7c52b8a6d091645e2933cedb217d3fcea21942aa8df46144078ee8a65b235c245932d29d147366ee8db2a35b310cb2491ad239a554cb1092b91f4e559c82090911b4d414e2929052a2f3130c35d917928de5f6a767c8b511c944a63c19128a9bb237c26087d7205537762cf86ad1bb95c6e46f86812e363b6a897d12f29ba4e4a995d32b1d9d4cb646b86d90cde4cb2c07d567165a603ac08c8d515ba60428f2d1e51ce54eb65a288db15e2235456e91ab2e3e4eb2c11d09123ae3ecc62d98232ace2cb4aec56ada9523becb5653738a2244e28d4cc432f8e4c1c62188df257246a49b98ff2ac83236cb20926720cd5536c0a8af111ae4ec4aa6506395e2235c831957cacdf58d4786974b25a259ba724ca6d2b262bc446b91e92a9b55347249422a0c72bc4b8f95f120c6607a781cf0325a2508aa15ccb71b6650ac8de5797a9525e5cc1151abab262bc446b88d515ba430cb8f9422a8b7) (ReplayFast.packedGroup 6 0x237c47090a71886315463c88b51992238ca84952d11ae22045788b6f2ab645d446e955b0d5e365415788df0986238415e82fd116622c4a84957d007654b446b8881114251cc80396091f02437c9d388412d4641e4b738ff704921b1479c85250a42489cbd48483225145d665b8f91165a3aacac98a6d0d9e581c8ff84f722ea3882755ceab168a2fe4c058fd92381401e46f947311422374a9688d7110218a431586a10d4a54e4803944709123a9481285252bdd556e6ca88dd116e0abc46f88e1214e310c62a82bd18f222d466488e32a1250945fc952d15e22dbc52b981530165924a4195532ab62fe45b788dd2a5a2bc4c0a980b168a36541578c432dba2cb4942555ba57251ac74f93e718aa310c46f88e1214e2fe446e942516de54b45788a57302a602cb2494832aa622dc63c8b45116a5cc466493652a1255f446b888128e642448eb8b2d1f664a1462d955b2f2641848f486290c561a84ad085cd292d418646e952d302a2cb494288e111ae2fe45788b6f0d5a5e4c83091e909821b3cad088152f7644c42a28f98a7cf32dc7c893e6aab72d14c0a9285181a2bc446b8adf25ba5f44536955b29ee4c1ca54976d2d59542646e95092786238476788e2a7872374a9688d72786236c4408d9511a64754a6b88b511c9535e46982af11c2237c9378505303d3b3e6ca8ecf11be0af419f88dd2a5a235c9e188db0d921884abe83b700762204b609731116e218ca6b82fd2a6256a412280971cde3ce410f960d28de0f1c1e594fb1f924aac952977d1cee4a34b44948f0e0a52047d694ff1d06130407993c12dce446c1c583551d224edc85b90fa9d9f237445b974ea78723749e188b511c960ee83a983aa7874f0cabe83b700762374a9688d71b2a3b3c17e894f057254c478795a9048a09cc470961f1b2a3b3c47082452afa0edc01d82fd04e654c415c894f11c6445c46f88dd2a5a235c44080971dd2584c53694f7091647fc06c978f1e7e485c73e95972d65584eb0988b511b9584e6ca8ecf11c2253c04b946f048a5834471833f2afa0edca988e6f079600ec17e82731e1e31e488b88df18864f0c46e952d11ae220445988632c264b1491c8f3d1cf25e3cab7951f25ae523c38287810efa6104a9c90551f02409436294c6a58b2374a968af12c66025c9b28d9511c2429c62a894f05fa332447182bd15be55f401d8c0d284a2fe446b8b6f14ae4b148188f0d28fe592459694832a8a5e5caa993f728b63b9c62d8e9f1f66472cb309319233e47bcb7a91eb233a418c83a8b4525e21884a7d8cb711425792b0fc8d30d9e587c46988e3067e0edc73783cb0836371c8ee831f1f523b74748946906aa4f7cba9561f9dd23a9cb0f92489d9f22dc46e5117855e36529e1c8e12786237c46e957d076e00eca9688d71b2a445c36790472b4247fc76785cd05fa253c15d82b92a620914a1d88e304e639f419f8f3d24923cccbc78ee9079635ec06c8dc71db1445e46e96752afa0edc9e188d305fa091404b803b04e636544a7946f2a622374a9688df0d5a235c44088e324723cf473c91172ade218ca8f8761291e1c14c20953920aa16647f153c3aafa00ec9e1557d91ba54b446b88811b2a50945b788d50d5a55f482392eb091631e4472894f057a0abc47088df1e522374a9688d711aa55f497588e51b2a238415788df09161ab4440987711ba54b446b957d208e31e46ca88d525d6239415788df11c2429c62a8c4317f22bc456e93b321865f2444094f7057a1b3cbbc932d30162dbc4a794e929022cb45a292852dba4ae4a358cc9066a45e4bc98c5b1f66598496f8fd92aa63a7c1d982451e721ab460688e31f22472c98c919f23de5bd48f5919d20ea4bc465b94bb0b3e2284829912f2c4e13049d79452b0ef236c310975923aa218c2828f729e533ca446b88d511c2237c47188810d9e5de4a7b94e9199252048538c4318aa23945788add2766430cbe48c0d17f24cb45a2980b2c92520caa29553065e3e44596917930ee5e4ca4f945b1b4d3ca646d86212eb2475428297daa2f32b748bc97d11e52514452b557d91ba55f445a88e4aafb55f45fc88dd284a2dbca968af115ba4ecc46b88d521865f2496f8a6d2e3e58d4b2494831b2a555463c82af11c2315462190a72aa6419c6b88cb72886569c65b88e1214e31545788add2766235c46a90c32f924b7cb8f96352c9237364718cc91f22472c59691d32fee3734b7a55a7965a55f46ca955511c2429c1578c4317f22374a128b6f2a5a2bc456e93b311ae235486197c925be29b4b8f96352c92520c62a955318f235c465b944311c63e4466491cb11a6025c4a7946f20ce0af49b286ad181a5fdcc3b93072f8e4ae4a35956d233e5bd48ce907525e23eccad38c5b232655eca548a570c42539cbac9327254a53ec6d985111e724a348784d71a0ce55f46ca955511c2429c1578c4317f22374a128b6f2a5a2bc456e93b311ae235486197c925be29b4b8f96352c92520c62a9553129e31e415e88d326ca1ab484894bb10e2167c6b890532542295cb138c4327665f2496f971f2c6a59245fc93f92f8e3324b118b2d2325589e4708f39007a51cc450809705fa2374a9688d711020ecc774824528de589c9c99227043e1304769934f1cee49c406780c9280a238ca7d877929023f94aba902ca0cf22d446e5555916e)))) (q (q (ReplayFast.packedGroup 6 0x1b3c2458e193032237439093f09c33236c83d8e192459532e472974f2996442c75395e2a4cf23847079266a1b30cd44724fcf91ca10bc7e790d911c2401447282af11be0af4a4088e111ba1c8497d88e30836236c95596c111b1401640a900528dd35fe6bf88e09abf22d446e4d7f98aa429c6bf5099a30a203c84c4ffb91ae234c3678ffa9ab3502c6ac8d5f013654ba9adc155013a4d6a9cdcaf12736235a84bc2bd0f1a4a1a93bd277212d3f667fa8fd8aa5b502ca9688dcaadb55b48cf52f1916e2372c08caf13022235a8cfd19f25e260eac0ac8dd302a22d447258159992238cc0a8d9511ba50945fc952d15e2235c5b7894f057a0aec15c82af11c2315446f8c43214e5f344698a6b208e58cc63c966f11b62d0cbf096c1215a590cb248a572906554c8d597711b96237c46e952d28a1372e65b8f912886472c6e591d32dea4674850956d28d64ae4be395292a9a2054a7d927ea357365462a82af1886238446f90a717f22374a128b6f2a5a2bc4be68a6b2c6659bcbf096492906554c46988db2c86295c31090ad11ae5b045a1904718f21b3c15e894f302a08ec17e8cc911c623548d586ad25d63f34a9496d90a0a5f1c17292b9230a51ac74f93f511aa238446984d723fe1b3ca5d88a128ce4abc6ee97f31ced4fd665b8f912ada4fd48cf96f5233a41d4978980f1ec5372e45a88dca8a3235c4409473295959be46e952d2f9a235c46986cf1b2a238415788df057a253cc0a823b11c6106cb3784f728a2130c45888b31b96595cb03803b077e4e4c3ea87d11e72575cad056079b2a31541578c4311c2237c8538bf911ba50945b7952d2f9a29acac98af111a659bcb21980b2c92520caa9894f11c6106c46b94512cae1b3c27b8dcb2c0e376c357904718f20af417e981511aa2b7482990c32e3e32dcbaf94431b9a215c43195251da251ec74195392c5239dab37c8dd2a5a235cbe6904718f22bc453596332b26365447082af11be429c6218c5505720aec4a78cc911c66054a128bf916de295cb379771116a566446e88e3302a295cb37841b2a5a235cbe688d3047622048758ea1077e0cbcb23835725f1566665b975f28625664b248b2d1d0650bca4193b12aa65efca21982f1b9a4b44a15566f91ba54b446b97cd11a62bc453596332b262dbc56e971f2cde59246ca8c55055e310c47088df214e2fe446e94252906554ca968af12f9a29ac56e971f11a6235497588d72186238c20d904718f2564c36782bd16de2204a7b9779265a4eb4be392b928d63a7c9f388dd2a5a235cbe688d30d9e22048758ea11b2a238440a848b208e0abc46f82b9057a253cc0a823b05fa238c1e6833f10c2218c8af928b291e3ba4aa396fb1d4e49248178e7d1b1a3cd41d99650a7cf4f9c6ca82af11be5f3446988dd2a5a235c44094f7057a2354367977929d243ac97586ad11c6106c82382bb129e605411d82fd27160b94753924330e25a94ac353e7996e37329c5d81511ba54b49c557cd91ba36544a79815116e5f32c0ad81511ba54b49f38d952ab6234c46b888123aa535aaadc8db2ab6365446e93e711c254b482382af11be429c6218c551992238c63c8a6b2b2654245788b6f1d56365446e93e711a654b446b82af11c2237c471841b102a0bf444090eb1d42122c367957d007622841df832f2ffa4d24124963f244e0d5c74b948f0ebe1de4a724eab996e3e445968eaab02b237445a88e4aab722d446e53e791ba4f9c45a88e4a7cf54246068d9511ba50945fc952d15e2235c5b788e319925cc445b88b5116222cc63c82af11c2315446f8c43214e4f9c6ca88dd116e0abc46f88e1214e310c62a82bd18f222cc45888b51992238ca848c0d17f254b457888d716de556c364981509861abcb21967714da146428895932c6644e46de8cb71f2250c459696491fb25514aa994432396474cb7a919d214255b4a3592b92d7e308461195571df6597c6d98781219a48f483f8e2d22a16056aad8d9511ba22dc15788df11c2429c6218c55057a31e445a8cc911c65424abe952d11ae22046068bf915e22dbc52b98152fc635bc46e952d15e2295cbf198152ab618846ca88b7055e237c47090a71886315415e82fd18f222d4b988cc926ca5424abe803b181a2fe446b8b6f2bfe2284a398b2d269a3fd47ec96492aa6424446b86c911c2220487595a123fe525c3378dfb29d1424653691e92f7e424498391a923ae3ecc62d92dd307252a26b7ccb71f2250c459696491fb25514aa994432396474cb7a919d214255b4a3592b92d7e35bcaab8efb29e237348f494f726594f9e46d8b432d8242b436493e72c8659dc6de8a6d0a2232dcac9963322723e44a188db32c9246dcaa99637165a4a129f3c8df214e310c9b2950911ba50945fc952d15e22dbc52b97e32fc25924a41955327ce30345b788dd2a5a2bc4bf197e12c92551446b88db0d92188485696c11686237c8538c43257246a4b5f95291842308caab8efb1b6639243c0968924e6229499553e7a8d63a7c9f390a717f22374a128b6f2a5a2bc452b97e32fc25924a41955311ae236c36496c1012e4d94a84957d181a57fca39909123ae3ecc62d94a30916135c40a94b51b165ccc88d54a39142236c8568b4311ba54b457888d716de29b47249529260e528ca5491cd15bd36f6a398dbcaab7365446e88b7055e) (q (ReplayFast.packedGroup 6 0x1c8447092fb110223743568e0f28164014bf883b32552499c85c8f75098222742fe93fb1e7622cc828581da8164bc4c0e53b3a8164bc4c0e98152a5a235c39088e125f64e7446f90a718aa4bc463c8af12a7e235456e93b322e64b7c46e86ad2186383ca05936518862dbc84e8c0d11c63324a4d948b273a237ca9688d711ba383c47098150e424bec79c940b012e4d94b339749168a2cb45b7952d15e2235456e93b322e64b7c7fa964929164e7446f88e1214e310c942952920825884b848ee725e231e49ce88df11c241046bf8c4318aa429ca968af111aa2b749d9917325be2dbc7ec95531992461cb3091cf19924bc463c939d11be23848208d7f2cc2238c8538c5518864c648f791eb29b6295c92d911ea9b7605446a88752a5a235c44088dd0d5a430c7078add273a237c5b78af1181a536c536848b276a5fc47be97daa937236c5a1949b306242b436486212eb240dc2d591b72c923ddc43094232aa632dc6ec95291f22510c9d394b52c42472c52b8a6d25725aa4a358f44a23f32dc88f5667b02a54b446b872125f62204a058b5916b6599c34b80ed1e9a42fcb768e54a0834e7462198152a5a235456e93b322e64a1443a88dd0d5a235c8618e0f11be2dbca9490412ace60447d397f114da4e6c7be981eaa7f502c9b2939d1886237c5b788dd2a5a2bc446b953f2cea238462a90a723a23c8496896c1230229b4ac98da12bb254c44718cc921b238a471585a91c4a169466c8b453016592494e8b2d2aa64a14a949621257251ac8c391cb2ada32dc91c947324ae51b2ab6d56d1afe4104ab38fa71f4a57c286cd67525e2576415c953111ba54b446b88e123a25b04440940b012e4e7446f90d905fa3ba4a5b921726b655bc06693db229e4034716916e9f4b5c7c52b8fa515bd5766978981d2815464e8c995d9264e2b7a8e8d67528164bc49b291d12cea41b4a4582bb2a62238c19f939d302a54b446b872111c2502c04b92391e7a47ec9ad95d320063d347418edb1ca6494cbff51d1b03a238446e88db116654b446b86c9302a1c84440939d11be522c8e8948b11c6238446e952d11ae605439092fb273a236c31086c91eee3e441da8cb7215a2d0c19f8cc911be429c62a953f18862dbc84e8af128163034801848b26b629b479e92ed2b2658cc08c949b306246dcb2495532886472c8b484c12e363cecbeb87ff165a588452b92b92be251acab38f44a2d36054a9688d711c22204a059005217d47468e88f4d25ae45a476d91390eda38fca634f45aada41046bf506d91c659d420d833f273a237cc0a952d11ae1c8447092fb1e722204a0592f1012e41b47a2977f1eaa5b8c91f93a321325734954830123fa3a0c2608edb2c4a40ac3c7821f076a357c777959f20063dac9b0948f242e48d4b348e79005e574c8da8e732002529443092beab3f502cb3a92f11e8a48fcae6830111c24264b71959f012e41b49d2833f302a1c84a9688d711024d6c9ba9471297a523c7958e750ece00d49fe97eaa23f3e44ab65327a64e2d12b3ad67511b9407e46e952d203e447a9cec8dd273a5ecaa9fd2f118f14e76b989815273a238a95ed52d11ae605444092bca943510ca50539d855e102c197939d11b6238439088dd2a5a235ca9f93f0a1435cc485054a1a942474a850d0a111be102c157940b2db6236c9ce92f106760cf4aa456dbadb6462c46990a111be36bca9f88d8adb7235ca9688d8aa7f237436488812816025c20582af25e21884a9f96db11c246149b1832f11c54d8e9ce936324d249cc85f518b9b5e1c8485088df08160abc46e940b05f21b2c8c5952d11b1462e46b91811102122c471832f231623849ce9363296e20548ae88d924e63f4ca309547250e1c0c75380971ff54286bd988dc9b5f605446c4f77b02a54b47bb577faefe23728c0d18111ad3f4e7e99814a12f425ca2b57f1afe260529d1d3a33029436686c940aa6b709549ad50b9a17260527d2cfa530295896b1298149db73b6cc0a4e539ca660526afc32f1abe36babf2d7e53029383e7079814a4b7496cc0a526fa816025c4708ea724de235ca9688d8a3a7472c8e990a1233a5bd2a45c2bd29156056c0a940aa33b357c8ce50d99abe4362ab6cd5f2ad93ed66af8fb4a633357c98c51d39abe474a9bacd5f26e9462e6af918aadc7357cb71559f9abe567a9cecd5f27393d166af8f44a1b34364c0a88d8a1b3436446b952d11b14366472842f048a43647e7925311c2401447194ad11aa4bc41db803b30323564a6588df1c32607415e83e9057254c439088812ed258c410f8e6911ca10bc46e94ad11aa4bc486c8fcf24a6238480288e3048a532c70c981d057a025c44087212a6255bca9788d91db63fbc78996c09cd31d7473487031c2a5724af6835b21f952b647188e5085e436447090051f9e494c46e8245295a4bc4c0c8d592996237c70c8097303a0af41f482b92a621c8444092fb2ed24c94244956f1cfa4bc4217956f1e2654ba73ed52f11b639f499394fb1cee3ce46e78f7f1f914c9647192530eba4c9473487030e6a385489895c8a95b238c472842f21b223848028fcf24a6237497888d91c1e1c844408fef295a5d3cbfe54ad910254b447088df24ce1e3c3ca907b303a52b446d55c991c61d74992914f291e1dcc75095c9069e3a5a70cc8df11ca606446e842f11a6) (ReplayFast.packedGroup 4 0x47a4bfb90c311aa4294a948adf2816486c5b7952d11ae47a4bfb90c311aa4294a949675287a4b4444088dd302a238c19788e1273a237c458872109161b3cb7692d71d061db4875862111665c6c83d9640a1d72d14775521b965a486a8f4d8152a5a235ca5a872111c24bec46e8881273a237c5788fa523d2122c87591ff262e5bb4382957f14ae5f4456f956b1c4649da8f4cfa5302a1c8446f88dd2a5a2bc446b940b14da47a4b8f8a5715be1ffc23688752eb637949ff968d0d924dccb3b4fa591ba54b457888d7281646045368fa523d15fde5b78b2d2fed476ea968af123b559d6bd988dca96b605439094b52cea54b49ce88df11ae234c47088dd0d9e2054b3994571db64d22a5ad4b52a5a235c46e967511a61b3c245939d11be502c47088152692133444093f12b4256cc86888e320323a0c70688db291e1c14750833f083654e47b9946922be38741d583a1200245bc01a81b7279952d6b3a94b5302a237446988d5276a1ab4a9688d71c1e1b3c245939d11be238440a8f4d303e3824706862922a952d6b3a88e111a62354c0a88dd276a1654a5a952d11ae383c9ce88df0e0a205479397612df63d22a5ad52d11ae237436794b52b4959d6b3a88dd2a7e2354a9688d7276622047ca981d29164e7446f88d5066a605443a952d11ae))) (q (ReplayFast.packedGroup 3 0x235cc0a88810e4223849ce906b227a295c53691812afe5bb29cec8e1273a3e44bf28a57296a2374a9688d7302a35d4b3a8af125be332462a88df214e476c9788c7918862dbca05882f286259247da92fb1e424b448c08fa52ace234c5369365165a464a97dd39d11be605437e88a12a5a235ca5a872111c24bec44093a32a1e4af4a6e87392ae93e46b3a952d15e24b7c66488e318aa4e7446f88e1214e52d48ed92f118f2310c5b78cb728623e44b24929d2c424bf4a505675aa5a235cc0a967511c61c8447092fb273a237c5b791e92fee430c96888d5287a4294a94921b14ae1ffcbf48b431dd5486e5b7952d11ae) (q (ReplayFast.packedGroup 2 0x407c84b8f96b02b4e74b9888e325e2502cab9952d065e605446b539da73a2362753cea72421605646c952d273a234c46e98150a0e3a9c46d841b28164a2c97f5815b02a237493588d8b02b605446c526b8e42220446986cf2a5a238493587032dd149be46986c90a0a1214937944ca73b5cc446e952d15e2) (ReplayFast.packedGroup 1 0x46e97b311b2428446e939d04764bc4a0595732a5a0bf4b9888b3302a235c93788e111a6135ca9688d70d9e22c48c095a10916220440a8ea72332)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x800084000008000000004000000000000000020084020000410000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800084000008000000004000000000000000020084020000410000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1.H1 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleBLeaf.s0 := TripleBLeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x800084000008000000004000000000000000020084020000410000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 58, 77, 86, 91, 101, 170, 207, 230, 235, 251] 0x800084000008000000004000000000000000020084020000410000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 43 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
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
  · change Q7.OrbitH7.ext p d 85 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
