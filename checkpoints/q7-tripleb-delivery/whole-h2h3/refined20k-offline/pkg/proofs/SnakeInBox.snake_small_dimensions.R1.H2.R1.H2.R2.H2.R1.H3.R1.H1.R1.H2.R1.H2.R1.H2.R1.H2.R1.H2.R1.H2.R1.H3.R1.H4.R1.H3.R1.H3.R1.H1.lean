import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0xc05792f0)) (leaf 0x19e27c4788b)) (.fork (.fork (leaf 0xc611c21803) (leaf 0x128649276)) (leaf 0x1d636c678cb))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0xf5de4258)) (leaf 0x1d62bc558a3)) (.fork (.fork (leaf 0xd619431843) (leaf 0x14c868)) (leaf 0x2023f47d8bd)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0xdcdb2362)) (leaf 0x1ba2844e81d)) (.fork (.fork (leaf 0xc21442784d) (leaf 0x142e7e284)) (leaf 0x1c23746a89d))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x10de14266)) (leaf 0x1ee2e45b8a7)) (.fork (.fork (leaf 0xee1d439853) (leaf 0x63e)) (leaf 0xde19c27847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0xcf597242)) (leaf 0x1ae2dc4b893)) (.fork (.fork (leaf 0xd61342580b) (leaf 0x13666527e)) (leaf 0x1e635c69853))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1025fd3f8)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x1776e75cc)) (leaf 0x19222424809)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xe75c7250)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x150e9a28c)) (leaf 0x1f63ac6586b))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x118e2a26c)) (leaf 0x17a2ec5689d)) (.fork (leaf 0xf61cc3585b) (leaf 0x1de3ac678cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(prev h 4 5 (by decide))⟩,(up h 71 [69, 79, 103] (by decide))⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(inc h 34 3 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(inc h 19 7 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 126 [125, 128, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(prev h 12 6 (by decide))⟩,(up h 78 [80, 110, 14] (by decide))⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 41 7 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 26 6 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩,⟨⟨(up h 57 [58, 59, 41] (by decide)),(finish h)⟩,(cycle h [35, 39, 51, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 8 7 (by decide))⟩,(up h 75 [73, 91, 107] (by decide))⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 38 3 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(prev h 23 4 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 56 7 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(inc h 15 6 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 45 7 (by decide))⟩,(up h 117 [125, 101, 53] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 29 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0xc758730c)) (leaf 0x1a228448889)) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x13065927a)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xfcdf225c)) (leaf 0x1622bc5382f)) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x16c6d129c)) (leaf 0x6a054)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0xe25bd24e)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0xe616c29843) (leaf 0x14968b514)) (leaf 0x1e63ac71863))) (.fork (.fork (.fork (leaf 0x7a0d419825) (leaf 0x11361f26a)) (leaf 0x1822e45b8a9)) (.fork (leaf 0xea1cc32855) (leaf 0x17e2bc4f88f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0xd65a5348)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x13b66f4dc)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x108e0a264)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x15687c)) (leaf 0x1422741081d)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0xee5d5254)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x15a6ad292)) (leaf 0x1ea3cc728b5))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x1398c2)) (leaf 0x1ca354628c3)) (.fork (leaf 0x19226444809) (leaf 0x11b806))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 6 5 (by decide))⟩,(up h 72 [68, 80, 104] (by decide))⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(inc h 36 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(inc h 21 7 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 53 6 (by decide))⟩,(filled h 41 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(inc h 14 3 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 43 6 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 18] (by decide)),(inc h 28 3 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(prev h 10 7 (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 39 6 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 25 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(inc h 17 6 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 48 5 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 2 0 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0xc3d802fe)) (leaf 0x11018f)) (.fork (.fork (leaf 0xca13424845) (leaf 0x12c651278)) (leaf 0x19e31c4784f))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x12e82c)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x1686c929a)) (leaf 0x87)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0xdfdb824c)) (leaf 0x1be2844f89b)) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x146685286)) (leaf 0x1be35c6789f))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x110619430)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xd219c32863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0xd2d9e33a)) (leaf 0x13e2744d893)) (.fork (.fork (leaf 0xa21342580d) (leaf 0x1386694d0)) (leaf 0x3d86f0d81ae3184b056))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1318b2)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x17e6f52a6)) (leaf 0x13a2540e815)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0xea5cd252)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1488e0)) (leaf 0x1e23bc758af))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0x138840)) (leaf 0x17e2ec5789f)) (.fork (leaf 0x18622c41803) (leaf 0xb355f2bc))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(prev h 5 5 (by decide))⟩,(bitC h 6 1 1 (by decide))⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 35 4 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 52 5 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(inc h 13 5 (by decide))⟩,(up h 79 [80, 77, 111] (by decide))⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 42 7 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(prev h 27 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(prev h 9 7 (by decide))⟩,(up h 77 [78, 79, 73] (by decide))⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(prev h 38 7 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(inc h 16 5 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 119 [120, 117, 87] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 0 7 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0xcb58f240)) (leaf 0x1aa2d44e895)) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x133e6027c)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xff5f73ec)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x1508f0)) (leaf 0x7f0fc1f03c0700c0)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0xe45c1380)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x14ce92522)) (leaf 0x1d239464869))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x115623444)) (leaf 0x17a2ec5989b)) (.fork (leaf 0xfe1dc39867) (leaf 0x1f636c5d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x12581a)) (leaf 0x1ba2744d88d)) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x13f677282)) (leaf 0x1b235c4c859))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x10ae0e41a)) (leaf 0x1ea2d452835)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x18ff1862e)) (leaf 0x1622bc1882f)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0xf1ddc256)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x15eeb6294)) (leaf 0x1fe3dc6b8b7))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x124e42274)) (leaf 0x1a232463889)) (.fork (leaf 0x15a2744680d) (leaf 0xbc5712e0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 7 6 (by decide))⟩,(up h 74 [78, 90, 106] (by decide))⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 37 5 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(prev h 22 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 55 1 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(prev h 14 7 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(prev h 44 6 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(prev h 28 7 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 78 [77, 70, 110] (by decide))⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 40 7 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(prev h 25 7 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(prev h 63 7 (by decide))⟩,(cycle h [23, 24, 87, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(inc h 18 6 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 49 7 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 33 3 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 3 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x11e88c)) (leaf 0x19e27c4780f)) (.fork (.fork (leaf 0xca12422843) (leaf 0x12a64d276)) (leaf 0x1de33c6584f))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xf7de825a)) (leaf 0x1d62bc5588b)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x1656c3584)) (leaf 0x20238460881)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x12689c)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xc214427811) (leaf 0x145683286)) (leaf 0x1c237c6b89f))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x134838)) (leaf 0x1ee2dc53837)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1a233c2884f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0xd159b244)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1376674cc)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1035ff3fc)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x17aeee2a4)) (leaf 0xda1341680d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x129822)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xc21742d855) (leaf 0x15369f28e)) (leaf 0x1fa3b4758e5))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x11ae2e26e)) (leaf 0x1822fc5d8af)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xb155b2b4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 5 1 (by decide))⟩,(up h 71 [79, 103, 7] (by decide))⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 34 7 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(inc h 20 4 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 51 6 (by decide))⟩,(up h 128 [112, 96, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 42 5 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(inc h 9 4 (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 38 5 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(prev h 23 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [6, 22, 38, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 46 5 (by decide))⟩,(up h 118 [117, 114, 126] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 30 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 0 3 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x120890)) (leaf 0x1aa2744a893)) (.fork (.fork (leaf 0xa212422809) (leaf 0x13e8cc)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xfe5f525e)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x16f6d729e)) (leaf 0x610a212422843084)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xe35bf37c)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x14be9028a)) (leaf 0x3d0760e81ca388620a4))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x114621440)) (leaf 0x1722dc54839)) (.fork (leaf 0xea1942a835) (leaf 0x1be35c4f897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0xd85a9248)) (leaf 0x1422744d88d)) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1418d2)) (leaf 0x1f23646b8c9))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x109e0c416)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x15787e)) (leaf 0x15a29416825)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x12b8a6)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x15deb4294)) (leaf 0x1f23d46a8b5))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x122e3e272)) (leaf 0x1ae33c638c3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xb956b236))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 74 [73, 78, 106] (by decide))⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(inc h 22 3 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 54 5 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(prev h 14 5 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 44 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(prev h 28 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(inc h 11 4 (by decide))⟩,(up h 78 [77, 80, 70] (by decide))⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(prev h 25 5 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [18, 22, 82, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 49 5 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 32 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 2 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x11f88e)) (leaf 0x1a224447889)) (.fork (.fork (leaf 0xce12423843) (leaf 0x13d84a)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0xfb5ef3dc)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xda1a432845) (leaf 0x1696cb594)) (leaf 0x5702e)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0xe0dba24c)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0xb615429813) (leaf 0x148689288)) (leaf 0x1d6394718c3))) (.fork (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x11161b434)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xf21d439835) (leaf 0x2023e440879))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0xd4da2246)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x13a66d4d8)) (leaf 0x3d86f0d81ae34863056))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x106605262)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x181efc2a8)) (leaf 0xba16c0e81b)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x12a8a4)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x157ea8290)) (leaf 0x1de33c5786f))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x11ee36270)) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x13224444809) (leaf 0xb5563234))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 72 [71, 68, 104] (by decide))⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(pinD h 36 0 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(prev h 21 4 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(prev h 52 7 (by decide))⟩,(filled h 22 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(inc h 13 7 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 43 4 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 30] (by decide)),(prev h 27 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 10 4 (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 39 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 24 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [13, 14, 45, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 47 7 (by decide))⟩,(up h 119 [103, 87, 55] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 31 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 1 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0xcd593242)) (leaf 0x1ae27c4c897)) (.fork (.fork (leaf 0xd613425843) (leaf 0x134e6227c)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x130830)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1518f2)) (leaf 0x18620c21803)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xe65c5250)) (leaf 0x1c22844f821)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x1468dc)) (leaf 0x1f63b47586b))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x11762726c)) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1ee1dc33837) (leaf 0x1f63ac5d8ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0xdbdb035e)) (leaf 0x1422744a81d)) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x141e7c284)) (leaf 0x1be36c4d85b))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x10ce12266)) (leaf 0x1ee2e45b8b3)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x2b9)) (leaf 0x1722dc1c837)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xf3de0258)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x161ebc296)) (leaf 0x1fe3ec758bb))) (.fork (.fork (.fork (leaf 0x1021041e839) (leaf 0x126645274)) (leaf 0x1b234464889)) (.fork (leaf 0x15e27c4888f) (leaf 0x11d80a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 8 3 (by decide))⟩,(up h 75 [76, 79, 107] (by decide))⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 37 7 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 56 1 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(inc h 15 4 (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 117 [118, 125, 53] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 29 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(prev h 12 4 (by decide))⟩,(up h 78 [80, 74, 14] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 41 5 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 26 4 (by decide))⟩,(up h 91 [92, 89, 123] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(start h 4 (by decide))⟩,(cycle h [27, 28, 91, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 19 3 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 50 6 (by decide))⟩,(up h 125 [127, 117, 93] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 33 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 4 0 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0xc157b2f4)) (leaf 0x19e2bc4f88f)) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x12964b276)) (leaf 0x1d633c6584b))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x12d8aa)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0xe619431843) (leaf 0x164ec2298)) (leaf 0x2023e460881)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xdd5b3364)) (leaf 0x17a2744681d)) (.fork (.fork (leaf 0xa213c26811) (leaf 0x143856)) (leaf 0x1ba3544e85d))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x10e615266)) (leaf 0x1ee2dc59837)) (.fork (leaf 0xee1cc29833) (leaf 0xba16c2684b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x122894)) (leaf 0x1ae27c4b817)) (.fork (.fork (leaf 0xd613c25843) (leaf 0x136e664ca)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x102dfe3fa)) (leaf 0x1822c457831)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x1528f4)) (leaf 0xba1340e80d)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xe7dc8250)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1478de)) (leaf 0x1e23b4758e5))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x1378be)) (leaf 0x17a2d45689d)) (.fork (leaf 0x1f61ec3585b) (leaf 0x1f63cc758e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(prev h 4 7 (by decide))⟩,(up h 71 [79, 87, 103] (by decide))⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 34 5 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 51 5 (by decide))⟩,(up h 128 [124, 96, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(prev h 12 7 (by decide))⟩,(up h 78 [70, 94, 14] (by decide))⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(inc h 26 7 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 75 [79, 107, 11] (by decide))⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 38 4 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(prev h 23 5 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 15 7 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 118 [117, 120, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0xc8589310)) (leaf 0x340580a012223846010)) (.fork (.fork (leaf 0xa212423809) (leaf 0x13165b27a)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x12f82e)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x14f86e)) (leaf 0x79072)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0xe2dbe37a)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x149e8c516)) (leaf 0x1ea3b472865))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x113e2043e)) (leaf 0x1822e45b839)) (.fork (leaf 0x1ea1d439865) (leaf 0x1de33c5788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x124898)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0xde1442784b) (leaf 0x13be704de)) (leaf 0x1c23646b8c9))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x10960b414)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x1887092ac)) (leaf 0x7a0d416825)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0xeedd63aa)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x15b6af292)) (leaf 0x1ea3cc6a875))) (.fork (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x121e3c272)) (leaf 0x1ae324638c3)) (.fork (leaf 0x11e23445883) (leaf 0xb8569236))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(prev h 6 7 (by decide))⟩,(low h 72 [71, 70, 80, 88, 104, 8] (by decide))⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 36 7 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 54 0 (by decide))⟩,(filled h 56 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(prev h 14 4 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 43 7 (by decide))⟩,(up h 114 [118, 122, 50] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(prev h 28 4 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(prev h 39 7 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(prev h 25 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [18, 22, 26, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(prev h 17 7 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 48 7 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 32 4 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 2 3 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0xc4d82302)) (leaf 0x14224447889)) (.fork (.fork (leaf 0xca15426845) (leaf 0x12d653278)) (leaf 0x1be33c4784f))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xfadee25c)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x168eca592)) (leaf 0x4f01e)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0xe05b924c)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0xb615429843) (leaf 0x144858)) (leaf 0x1fe37c6b89f))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x110e1a432)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xf21d439865) (leaf 0xee1cc33863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x123896)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1408d0)) (leaf 0x3d86f0d81ae3484b056))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x105e04262)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x1548f8)) (leaf 0x13e25c0f817)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0xeb5cf252)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x156ea6290)) (leaf 0x1fe3bc758af))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x11de34270)) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x18624c41803) (leaf 0xb4561234))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(prev h 5 7 (by decide))⟩,(up h 72 [71, 68, 80] (by decide))⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 35 6 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(inc h 21 3 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 52 6 (by decide))⟩,(filled h 14 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(inc h 13 6 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(prev h 27 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(pinD h 39 1 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(inc h 24 4 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [11, 15, 75, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(inc h 16 7 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 47 5 (by decide))⟩,(up h 119 [117, 127, 87] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 31 3 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 1 2 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x121812)) (leaf 0x1aa2d44a815)) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x13466127c)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xffdf83ee)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xee1bc33827) (leaf 0x1736df2a0)) (leaf 0x12620c09803)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1288a0)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x14d693524)) (leaf 0x1f63bc768eb))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1368bc)) (leaf 0x1f62ec5989b)) (.fork (leaf 0x1ee1dc39867) (leaf 0x17e2dc578a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0xdb5af24a)) (leaf 0x1ba2744d81d)) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1428d4)) (leaf 0x1b23544c859))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1338b6)) (leaf 0x17e2e45b8b3)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x2b5)) (leaf 0xea1cc1a833)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x12c828)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x1021842f821) (leaf 0x14b8e6)) (leaf 0x3e47b0f41d03605c078))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x125643484)) (leaf 0x1d232463889)) (.fork (leaf 0x10f18d) (leaf 0xbd5732e4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 74 [90, 106, 10] (by decide))⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 37 6 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(prev h 22 6 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 51 [55, 59, 19] (by decide)),(inc h 55 6 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(prev h 44 7 (by decide))⟩,(up h 117 [118, 119, 125] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(inc h 12 3 (by decide))⟩,(up h 78 [77, 110, 14] (by decide))⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 91 [92, 89, 95] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(start h 2 (by decide))⟩,(cycle h [25, 26, 57, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(pinD h 50 1 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(prev h 33 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 3 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0xc357f23c)) (leaf 0x31c3385709011e2284300e)) (.fork (.fork (leaf 0xca13422843) (leaf 0x13c8c8)) (leaf 0x1be33c6384f))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0xf8dea25a)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x165ec4586)) (leaf 0x85)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0xdf5b724c)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0x1a214426849) (leaf 0x145e84286)) (leaf 0x1be36c6b89f))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x10fe18268)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xf61cc2d853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0xd1d9c336)) (leaf 0x1b22844c889)) (.fork (.fork (leaf 0xd616c25843) (leaf 0x137e684ce)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x103e003fe)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x1538f6)) (leaf 0xbe13c0f80f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0xe95cb252)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1546a128e)) (leaf 0x1fa3b4758ad))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x11be3026e)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x12622c41803) (leaf 0xb255d2b8))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 5 4 (by decide))⟩,(low h 71 [72, 69, 67, 87, 103, 7] (by decide))⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(inc h 20 6 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 51 7 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 13 4 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 42 6 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(inc h 27 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(prev h 9 5 (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 38 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(prev h 23 7 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [7, 15, 39, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(inc h 16 3 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 46 7 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(inc h 30 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 0 5 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0xca58d240)) (leaf 0x1aa2744c895)) (.fork (.fork (leaf 0xd214424809) (leaf 0x13365f27c)) (leaf 0x1c234467851))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xfedf63ea)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1706d929e)) (leaf 0x640a813024043084)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xe3dc037e)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x14c691520)) (leaf 0x1f23a4728c9))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x114e22442)) (leaf 0x1722dc4c839)) (.fork (leaf 0x1ea1d432835) (leaf 0x14227c4e89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0xd95ab248)) (leaf 0x1422744d81d)) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x13e675282)) (leaf 0x1f23646b899))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x10a60d418)) (leaf 0x1ea2e45a835)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x18bf102ae)) (leaf 0x620bc1682b)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0xf0dda256)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x15e6b5294)) (leaf 0x1f23dc6b8b7))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x13a844)) (leaf 0x1ae33c63847)) (.fork (leaf 0x15a2744688b) (leaf 0xba56d236))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(inc h 7 4 (by decide))⟩,(up h 74 [76, 78, 106] (by decide))⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 37 4 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(prev h 22 4 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 54 7 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(prev h 14 6 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 44 5 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(prev h 28 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(inc h 11 6 (by decide))⟩,(up h 78 [77, 80, 14] (by decide))⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(inc h 40 5 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(prev h 25 6 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 62 6 (by decide))⟩,(cycle h [21, 22, 23, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(inc h 18 4 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 49 6 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 2 7 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0xc6d8623e)) (leaf 0x16224446889)) (.fork (.fork (leaf 0xce13c23843) (leaf 0x12f65727a)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xfbdf03de)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x14e8ec)) (leaf 0x6604c)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x12781e)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0xe615429843) (leaf 0x148e8a512)) (leaf 0x1e6394718c3))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x111e1c436)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xfa1d439855) (leaf 0x2023fc4087f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0xd5da4246)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x13ae6e4da)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x107607262)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x184f022aa)) (leaf 0xbe16c0f81b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xed5d3254)) (leaf 0x1101a7)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1498e2)) (leaf 0x3d87a0f31c434859072))) (.fork (.fork (.fork (leaf 0x820f41a82d) (leaf 0x11fe38270)) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x19224444809) (leaf 0xb6565234))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 6 4 (by decide))⟩,(up h 72 [70, 68, 88] (by decide))⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 36 3 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(prev h 21 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 53 1 (by decide))⟩,(filled h 37 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 43 5 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(prev h 27 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 10 6 (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 39 5 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 24 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [13, 15, 45, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(inc h 17 4 (by decide))⟩,(bitC h 18 1 1 (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 48 1 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 22] (by decide)),(inc h 31 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 1 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0xce595242)) (leaf 0x16e27c4b893)) (.fork (.fork (leaf 0xb61342580b) (leaf 0x13f84e)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x101dfc260)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x176ee65ca)) (leaf 0x1322240c809)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xe6dc6250)) (leaf 0x14227448821)) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x14fe9828c)) (leaf 0x1f63ac718cb))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x117e2826c)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xfa1ec3985b) (leaf 0x1ea3946a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0xdc5b1360)) (leaf 0x1422744681d)) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x14267d284)) (leaf 0x1f636c4d85b))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x10d613266)) (leaf 0x17e2e45b8a7)) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x2bd)) (leaf 0xda19426845)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0xf4de2258)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0xce19431823) (leaf 0x1626bd296)) (leaf 0x1f63ac6d8bb))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0x13b846)) (leaf 0x1d236464889)) (.fork (leaf 0x19e2bc4888f) (leaf 0xbf57723a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(inc h 8 5 (by decide))⟩,(up h 75 [73, 79, 91] (by decide))⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(inc h 23 3 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 56 6 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(inc h 15 5 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 45 5 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 29 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(prev h 12 5 (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 41 6 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 26 5 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(start h 6 (by decide))⟩,(cycle h [34, 38, 50, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(inc h 19 5 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 50 7 (by decide))⟩,(up h 125 [117, 109, 93] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 4 3 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0xc0d7a2f2)) (leaf 0x19e2bc4788b)) (.fork (.fork (leaf 0xc614c21803) (leaf 0x128e4a276)) (leaf 0x1d633c6588b))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x12d82a)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0xd619431823) (leaf 0x14c8e8)) (leaf 0x2023fc60881)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0xdd5b324a)) (leaf 0x1ba2f44e88d)) (.fork (.fork (leaf 0xe21442784d) (leaf 0x142e7e4fa)) (leaf 0x1fa3746a89d))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x10de14426)) (leaf 0x1ee2dc598a7)) (.fork (leaf 0xea1cc29833) (leaf 0xa213c2684b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x122814)) (leaf 0x1ae2dc4f897)) (.fork (.fork (leaf 0xb613c25843) (leaf 0x136e6627e)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x102dfe260)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x152874)) (leaf 0x7a0b40e80d)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xe75c738c)) (leaf 0x1ca2a4528a3)) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x14785e)) (leaf 0x3b8760eb1c43285506a))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x13783e)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1f61ec3985b) (leaf 0x1b235c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 4 6 (by decide))⟩,(up h 71 [69, 87, 103] (by decide))⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 34 4 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 128 [127, 96, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(inc h 12 7 (by decide))⟩,(up h 78 [70, 94, 110] (by decide))⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 41 7 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(prev h 26 6 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 75 [79, 91, 107] (by decide))⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 38 4 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(inc h 23 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [6, 14, 22, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(prev h 15 6 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 46 0 (by decide))⟩,(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0xc7d8830e)) (leaf 0x1a22c448889)) (.fork (.fork (leaf 0x9211c22809) (leaf 0x130e5a27a)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xfcdf23e2)) (leaf 0x1622bc4782f)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x16ced229c)) (leaf 0x6b056)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0xe2dbe24e)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xe616c29813) (leaf 0x149e8c288)) (leaf 0x1ea39471865))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x113e2026a)) (leaf 0x1822e45b899)) (.fork (leaf 0xea1cc32835) (leaf 0x1be33c4f88f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x124818)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x13be70280)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x10960b264)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x1568fc)) (leaf 0x14227c1081f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xee5d53a8)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x15aeae292)) (leaf 0x1ea3cc6a8b5))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x12163b272)) (leaf 0x1ca354648c5)) (.fork (leaf 0x1922a444809) (leaf 0xb7d68236))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(prev h 6 6 (by decide))⟩,(up h 72 [68, 88, 104] (by decide))⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 36 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(prev h 21 7 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 53 7 (by decide))⟩,(filled h 42 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(inc h 14 4 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 43 7 (by decide))⟩,(up h 114 [113, 122, 50] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(inc h 28 4 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 39 7 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 25 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [15, 16, 79, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(prev h 17 6 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 48 6 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 32 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 2 2 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0xc4581300)) (leaf 0x12223c46889)) (.fork (.fork (leaf 0xca15424845) (leaf 0x12ce52278)) (leaf 0x1de37c6784f))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x12e8ac)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x168eca29a)) (leaf 0x4e01c)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xdfdb836e)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0x1a214426811) (leaf 0x146685508)) (leaf 0x1be35c6785f))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x110e1a268)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xea1cc32863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x123816)) (leaf 0x13e2744d88b)) (.fork (.fork (leaf 0xba14426845) (leaf 0x140850)) (leaf 0x3d86c0d71a43184b056))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x105603262)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x154878)) (leaf 0x7e0dc0f817)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0xeadce252)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1566a5290)) (leaf 0x1fe3bc758cf))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1388c0)) (leaf 0x17e2ec5783f)) (.fork (leaf 0x14624c41803) (leaf 0x11a804))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(prev h 5 6 (by decide))⟩,(up h 72 [71, 70, 68] (by decide))⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 35 5 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 52 6 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(prev h 13 5 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 42 7 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(inc h 27 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 77 [78, 79, 69] (by decide))⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(pinD h 39 0 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(inc h 24 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [11, 15, 27, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(inc h 16 6 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 47 4 (by decide))⟩,(up h 119 [117, 127, 103] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 1 0 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0xcbd9031e)) (leaf 0x1aa2744a815)) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x133e604be)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xffdf825e)) (leaf 0x3b85f0b015e2a85308e)) (.fork (.fork (leaf 0xee1a433847) (leaf 0x172ede2a0)) (leaf 0x11620c05803)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x128820)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x14d69328a)) (leaf 0x1d239454869))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x13683c)) (leaf 0x1f62f45d89b)) (.fork (leaf 0xee1cc33837) (leaf 0x1da394568a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x12589a)) (leaf 0x17a2744d81d)) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x142854)) (leaf 0x1b235464859))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x133836)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x2b3)) (leaf 0x720dc1a833)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0xf25dd256)) (leaf 0x1d62bc568ab)) (.fork (.fork (leaf 0x1021842f851) (leaf 0x15eeb656a)) (leaf 0x1ee35c5b877))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x125643274)) (leaf 0x1b232463889)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0xbcd722e2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(prev h 7 7 (by decide))⟩,(up h 74 [78, 106, 10] (by decide))⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 37 5 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(inc h 22 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(inc h 55 5 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 44 7 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 78 [77, 94, 14] (by decide))⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(start h 1 (by decide))⟩,(cycle h [25, 26, 27, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(inc h 18 7 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(prev h 49 7 (by decide))⟩,(up h 123 [107, 91, 59] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 33 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(prev h 3 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0xc2d7e23c)) (leaf 0x19e2bc4780f)) (.fork (.fork (leaf 0xaa13422843) (leaf 0x13c848)) (leaf 0x19e32c4784f))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xf85e925a)) (leaf 0x1d62bc5582b)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x165ec4298)) (leaf 0x5)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xdedb624c)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xe214427811) (leaf 0x145683504)) (leaf 0x1be36c6b8cf))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1348b8)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xba16c2a853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0xd1d9c244)) (leaf 0x1722844c889)) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x137e6827e)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x103e00260)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x153876)) (leaf 0x7e0bc0f80f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1298a2)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x153ea028e)) (leaf 0x1da3ac728ad))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x11b62f26e)) (leaf 0x1822fc5b89f)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xb1d5c2b6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 5 3 (by decide))⟩,(up h 71 [87, 103, 7] (by decide))⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(inc h 20 5 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 51 7 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 13 3 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 42 5 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 9 5 (by decide))⟩,(up h 76 [80, 68, 92] (by decide))⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 38 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(inc h 23 7 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [7, 15, 23, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 46 6 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 30 5 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 0 4 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0xc9d8c240)) (leaf 0x1aa2d44a893)) (.fork (.fork (leaf 0xb212422809) (leaf 0x132e5e27c)) (leaf 0x1c234467891))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xfedf625e)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x16fed829e)) (leaf 0x2402803004003004)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0xe3dc024e)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x14c69128a)) (leaf 0x1e23a472869))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x114e2226a)) (leaf 0x1f22e45b899)) (.fork (leaf 0x1ea1d432855) (leaf 0x1ee35c5b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0xd8daa248)) (leaf 0x1ba2844e89b)) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x13de74282)) (leaf 0x1b235c64859))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x10a60d264)) (leaf 0x17a2e45a835)) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x1578fe)) (leaf 0xea1941a825)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0xf05d9256)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x15deb4566)) (leaf 0x1ea3946a8b5))) (.fork (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x12363f272)) (leaf 0x1ae31c61847)) (.fork (leaf 0x13a2444688b) (leaf 0xb9d6c236))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 7 3 (by decide))⟩,(up h 74 [73, 90, 106] (by decide))⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 37 3 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(inc h 22 4 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 54 6 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(inc h 14 6 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 44 5 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(inc h 28 6 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(inc h 11 5 (by decide))⟩,(up h 78 [77, 80, 110] (by decide))⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(inc h 40 4 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(inc h 25 6 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [18, 26, 50, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(inc h 18 3 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(prev h 49 5 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 94] (by decide)),(inc h 32 7 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 2 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0xc658523e)) (leaf 0x14224446889)) (.fork (.fork (leaf 0xce13c24847) (leaf 0x13d8ca)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xfbdf025c)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x14e86c)) (leaf 0x5b036)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0xe0dba372)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x148e8a288)) (leaf 0x1d6394718a3))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x111e1c268)) (leaf 0x1722dc5a899)) (.fork (leaf 0xfa1d439865) (leaf 0x2023f44087d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0xd55a3246)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x13ae6e280)) (leaf 0x1c23646b8d5))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x106e06262)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x15587a)) (leaf 0x13a26c0e81b)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0xecdd2254)) (leaf 0x34c3985b0ae15029c43026)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x149862)) (leaf 0x2023c4748b1))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0x11f637270)) (leaf 0x19631c61883)) (.fork (leaf 0x15224444809) (leaf 0xb5d64234))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 6 3 (by decide))⟩,(up h 72 [70, 68, 80] (by decide))⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 36 1 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 21 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 53 0 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(prev h 13 7 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 43 5 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(inc h 27 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 10 5 (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 39 5 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 24 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(inc h 17 3 (by decide))⟩,(low h 83 [84, 87, 91, 67, 115, 19] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 120 [116, 128, 88] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(inc h 31 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 1 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0xcdd94242)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x134e624c2)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1308b0)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x176ee62a2)) (leaf 0x12222408809)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xe65c5388)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x14f69728c)) (leaf 0x1f63bc7586b))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x11762744c)) (leaf 0x1822f45d8ad)) (.fork (leaf 0xfa1ec3986b) (leaf 0x1f63cc5d8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0xdc5b124a)) (leaf 0x1ba2844e88d)) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x141e7c4f6)) (leaf 0x1f636c6585b))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x10ce12422)) (leaf 0x1722dc59837)) (.fork (.fork (leaf 0x1de1bc3384f) (leaf 0x2bb)) (leaf 0x20230440841)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0xf45e1258)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xce19431843) (leaf 0x161ebc576)) (leaf 0x1f63cc758bb))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x126e46274)) (leaf 0x1d234464889)) (.fork (leaf 0x19e27c4888f) (leaf 0x11d88a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(inc h 8 4 (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 37 7 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(prev h 15 4 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 45 4 (by decide))⟩,(up h 117 [119, 125, 53] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(prev h 29 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 12 5 (by decide))⟩,(up h 78 [80, 70, 110] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 41 5 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(prev h 26 4 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩,⟨⟨(up h 55 [51, 39, 119] (by decide)),(start h 5 (by decide))⟩,(cycle h [32, 64, 96, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(inc h 19 4 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 50 6 (by decide))⟩,(up h 125 [121, 117, 93] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 33 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 4 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x11e80c)) (leaf 0x15e27c4780f)) (.fork (.fork (leaf 0x9a12422843) (leaf 0x129e4c276)) (leaf 0x1a233c6388f))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0xf75e725a)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0xe619431823) (leaf 0x1656c3298)) (leaf 0x2023c460881)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x12681c)) (leaf 0x1ba2744681d)) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x144e82286)) (leaf 0x1c237c6b8cf))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x10e615428)) (leaf 0x16e29c4b837)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xbe16c2784b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0xd0d9a244)) (leaf 0x1ae2dc4b817)) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x13766727e)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1035ff260)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x17a6ed2a4)) (leaf 0x13a2340e80d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0xe7dc838e)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x152e9e28e)) (leaf 0x1e23b4758ad))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x11a62d26e)) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1021f43685d) (leaf 0xb0d5a2b2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 5 0 (by decide))⟩,(up h 71 [79, 87, 7] (by decide))⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 34 6 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(inc h 20 3 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 51 6 (by decide))⟩,(up h 128 [120, 96, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 78 [70, 110, 14] (by decide))⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 42 4 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(prev h 26 7 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 9 3 (by decide))⟩,(up h 75 [91, 107, 11] (by decide))⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 38 5 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(inc h 23 6 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [6, 14, 70, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(prev h 15 7 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 46 4 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 30 3 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 0 2 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x120810)) (leaf 0x3485909a12c25049812)) (.fork (.fork (leaf 0xd212423809) (leaf 0x13e84c)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x12f8ae)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x14f8ee)) (leaf 0x2102202402803004)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0xe35bf24e)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1458da)) (leaf 0x1ea39452865))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x11462126a)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xea1cc2a835) (leaf 0x1ba3544e895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0xd7da8248)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x141852)) (leaf 0x1c23646b859))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x109e0c264)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x188f0a2ac)) (leaf 0xda19416825)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x12b826)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x14a8e4)) (leaf 0x1f23d4728d5))) (.fork (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x12263d272)) (leaf 0x1ae33c648c7)) (.fork (leaf 0x13623445883) (leaf 0xb8d6a236))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 73 [74, 75, 77, 89, 105, 9] (by decide))⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 54 1 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(inc h 14 5 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 114 [122, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(inc h 28 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(inc h 11 3 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(inc h 25 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [18, 22, 50, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 122 [124, 114, 106] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 32 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 2 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x11f80e)) (leaf 0x16224447889)) (.fork (.fork (leaf 0x18a19426845) (leaf 0x12de54278)) (leaf 0x1de33c4784f))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0xfb5ef25c)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x1696cb29a)) (leaf 0x5602c)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0xe05b9370)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1448d8)) (leaf 0x1be35c4f85f))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x11161b268)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xf21d439855) (leaf 0x2023c440871))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0xd45a1246)) (leaf 0x13e2744d81b)) (.fork (.fork (leaf 0xda1742680d) (leaf 0x13a66d280)) (leaf 0x3786c0d71a43184b056))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x105e04406)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1816fb2a8)) (leaf 0x4207c0e81b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x12a824)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x1576a7290)) (leaf 0x1de3ac678af))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x11e635270)) (leaf 0x17e2dc5789f)) (.fork (leaf 0x18628c41803) (leaf 0xb4d62234))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 72 [71, 68, 88] (by decide))⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 35 7 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(inc h 21 4 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 52 7 (by decide))⟩,(filled h 21 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(prev h 13 6 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 27 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 10 3 (by decide))⟩,(up h 77 [78, 79, 13] (by decide))⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(inc h 39 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(prev h 24 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [13, 14, 15, 16] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 47 6 (by decide))⟩,(up h 119 [117, 103, 87] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 31 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 1 3 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x121892)) (leaf 0x16e27c4c897)) (.fork (.fork (leaf 0xb613425843) (leaf 0x1346614c0)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1005f93f0)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x173ee02a0)) (leaf 0x14620c11803)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0xe5dc4250)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x14685c)) (leaf 0x1de3b47586b))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x116e2626c)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1ee1dc39837) (leaf 0x1622bc568ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0xdbdb024a)) (leaf 0x1422744a88d)) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x14167b284)) (leaf 0x1f637c6d85b))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x10c611266)) (leaf 0x1722dc598a7)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x2b7)) (leaf 0xee1cc1b833)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x12c8a8)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1616bb296)) (leaf 0x1fa3ec758bb))) (.fork (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x125e44274)) (leaf 0x1b232462889)) (.fork (leaf 0x19e2444788b) (leaf 0xbdd742e6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 75 [76, 79, 91] (by decide))⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 37 6 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(prev h 22 7 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(inc h 15 3 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 117 [118, 119, 53] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 29 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(inc h 12 4 (by decide))⟩,(up h 78 [80, 74, 70] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 41 4 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 26 3 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(start h 3 (by decide))⟩,(cycle h [25, 27, 57, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 50 5 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 33 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 3 7 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0xc357f2fc)) (leaf 0x31c2b84f09011e2284300e)) (.fork (.fork (leaf 0xca15422843) (leaf 0x12be50278)) (leaf 0x1de33c6384f))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xf95eb25a)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x14d86a)) (leaf 0x7)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0xdf5b736c)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x145e84506)) (leaf 0x1be36c6789f))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x110619268)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x20238440861))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0xd259d338)) (leaf 0x3605c0a01322584a018)) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x13866927e)) (leaf 0x3d86f0d71a43184b056))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x131832)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x17def42a6)) (leaf 0x7a0d40e815)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0xe9dcc252)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x148860)) (leaf 0x1e23bc758cf))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x11c63126e)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x14622c41803) (leaf 0xb2d5e2ba))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(prev h 5 4 (by decide))⟩,(low h 71 [72, 69, 67, 79, 87, 7] (by decide))⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 35 3 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(inc h 20 7 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 52 0 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(prev h 13 4 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 42 6 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 27 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(prev h 9 6 (by decide))⟩,(low h 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 38 7 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [10, 14, 26, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(inc h 16 4 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 119 [120, 117, 103] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(inc h 30 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 0 6 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0xcad8e240)) (leaf 0x1aa2d44c895)) (.fork (.fork (leaf 0x9e13425843) (leaf 0x13365f4bc)) (leaf 0x1e234467851))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xff5f725e)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x150870)) (leaf 0x3f07c0f01c030040)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0xe45c124e)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x14ce9228a)) (leaf 0x1f23a472869))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x11562326a)) (leaf 0x1f22e45b839)) (.fork (leaf 0xf21dc39867) (leaf 0x17e2ec4f89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0xd9dac248)) (leaf 0x13a26c4a81d)) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x13ee76282)) (leaf 0x1f23646b859))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x10ae0e264)) (leaf 0x17a2d44a835)) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x18c7112ae)) (leaf 0x1622b41882d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0xf15db256)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x15e6b5568)) (leaf 0x1ee3cc6b8b7))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x13a8c4)) (leaf 0x19231c62889)) (.fork (leaf 0x15a2744888d) (leaf 0xbbd702de))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 7 5 (by decide))⟩,(up h 74 [76, 90, 106] (by decide))⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 37 4 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(inc h 22 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 55 0 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(inc h 14 7 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(inc h 44 6 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(inc h 28 7 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(inc h 11 7 (by decide))⟩,(up h 78 [77, 74, 14] (by decide))⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 40 6 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(inc h 25 7 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [22, 24, 86, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(inc h 18 5 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(prev h 49 6 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 3 3 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0xc758723e)) (leaf 0x16228448889)) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x12fe5827a)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xfc5f13e0)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xd219422825) (leaf 0x16bed029c)) (leaf 0x6704e)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x12789e)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0xe615429813) (leaf 0x14968b288)) (leaf 0x1e6394718a3))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x13583a)) (leaf 0x1722dc5a839)) (.fork (leaf 0xfa1d439835) (leaf 0x17a2b44e88d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0xd5da4346)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x13b66f280)) (leaf 0x1f23646b8d5))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1328b4)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x1857032aa)) (leaf 0x13e26c0f81b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0xeddd4254)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x159eac292)) (leaf 0x1ea3cc728d5))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0x139842)) (leaf 0x1aa324628c3)) (.fork (leaf 0x15226444809) (leaf 0xb6d66234))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 6 5 (by decide))⟩,(up h 72 [68, 80, 88] (by decide))⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(inc h 36 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(prev h 21 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 53 5 (by decide))⟩,(filled h 38 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 43 6 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(prev h 10 6 (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 39 6 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [13, 15, 77, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(inc h 17 5 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 48 4 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 1 7 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0xced96242)) (leaf 0x1ae27c4b893)) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x13f8ce)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1025fd260)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1776e72a2)) (leaf 0x15222414809)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xe6dc638a)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x15069928c)) (leaf 0x1f63ac7186b))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x11862926c)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xfe1ec3985b) (leaf 0x1be35c678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0xdcdb224a)) (leaf 0x17a2844e81d)) (.fork (.fork (leaf 0xa213c26849) (leaf 0x14267d4f8)) (leaf 0x1ba36c6a89d))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x10d613424)) (leaf 0x1722dc53897)) (.fork (.fork (leaf 0x1021c437851) (leaf 0x2bf)) (leaf 0xea1942a845)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0xf55e3258)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1626bd578)) (leaf 0x110a1f))) (.fork (.fork (.fork (leaf 0x9611421803) (leaf 0x13b8c6)) (leaf 0x1d633c658c3)) (.fork (leaf 0x15e27c4788b) (leaf 0xbfd782ee))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 8 6 (by decide))⟩,(up h 75 [73, 79, 107] (by decide))⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 23 4 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(prev h 15 5 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 45 6 (by decide))⟩,(up h 117 [113, 125, 53] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 29 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(inc h 12 6 (by decide))⟩,(up h 78 [80, 94, 14] (by decide))⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 41 6 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(prev h 26 5 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(start h 7 (by decide))⟩,(cycle h [34, 42, 50, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(inc h 19 6 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 50 7 (by decide))⟩,(conC h 7 (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 37, 1] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 4 4 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xcaa68fc725031a347a67accf50e41347e1d1838e9a3b1c7c68e878104e9347613c871e9a37022438d84470e4534661c587249a2f08d41178c549a2b01fc21a87209a270c941968bd1068a316267fc24119fd34463278c3d0ca9343e09283369a1b318426284f70981342e1d983869a130edc379871a9a0719746814d0785aa0af4682c2a10546315267accf50c92340e3308c5a9a03122c3894cff8472315267ec3b3076a164267dc0e301ca316267cc6350c72315a67bc61f0e3d33d6390864518821922679c299052a3152678c4d707661c6a677c23b196133b614f829d18a933ae13f828518b133a65b88b80994f329c4f54ce7994e27a2672cca713cd338e65389e499c3329c4f14c8b9916240266fcc8b11fd337664588fc99b7322c47d4cd9991623e2642cc8511e5335e64288f099ab32144774cd3990a23b2668cc8511d5322664488d4999f32244694ccd99122342665cc89119d332664488cc998f327c4624cc5990e21b2661cc8710d533066438868997f321c4334cbd9926212a646cc8d107532ee6468838991f323c4164c83991e20aa64cc81d1932320c4074cb99932202a65bc711081d32d6388840c99671c341f94cb1859e0af2657c7190a621e942974cad8e2600ec05d4cab8a6a132c28d4ca9896612d43984ca793be318c4f04ca582da1c62651c71d04b62e9c1314ca18e2e146c3cf851898ff210c4228c79886602043904c7b888a1c8a644c8c918c2232a642c8e711d2320664084d902521c6a640c1270e3131f646b876911b1322e47a8c6911ed327645a88b3110e1d844444c97913a032444f4c9f993e22bc44e889f1922327c64a8c87115e325c42e886d10fe327c6438c93115e325c4588895112e221c444887b10d6327442d4c9190e21d7c4394c97913e2274429875510a9327e64f8c97190e21bc64a8861192221446468841191631f46408c85191231ec63c8b7f16fa1f4263ccc790fbd31ee63d87ec991332243fb4c85990a2012640cc81102931f663e88249917322c4194c97990e32546498c8d191e220c442887110e621b442e885f10a62154426883b105a325c6418c7f101a203c40487fd181e1fea64bc81d102e20640688c96993f321c64a8c931132226c4438889193621fc436885f193b212c42187511089326e444888710e21d6c4394c9999321fe462e87fa993331fc3fe4c9789261c52643c86318ce219264acc931922213a649cc93192a321c6418c7f103e208440c880d101e20243fe8c0d0ff53256647882e9927323441e4c919922323c64588309923323441f4c8f904e31944144c8d906a317c41b4c8b98fa321c4114c7d990231f44094c81990a32044014c85991232143fa4c899912322c5be8b7b0f9d322e63c87dc991331ec3f54c8798fa320c4084c7d990231f44004c81990a32043f94c85990a321c5bd8b790f99321e63c87da990b31ec3f44c8398fa31fc3ff4c7d990231f43f84c819902320c5bc8b770f95320e63c87d8990331ec3f34c7f98fa1fbc63f8c8116ea2dcc3e34c8198f21f5263fcc7b0fc531f663e8c7f16ee2dd43e44c7f98f21f5a63ec7e518f71c3c3f04c798e161f4a63bc0090f3a002a63ac0090f36002a639c0090f32002a638c0090f2e002a637c0090f1e002a636c0090ef6002a635c0050e82001a634c0050e7e001a633c0050e7a001a632c0050e76001a631c0010e72000a630c0010e6e000a62fc0010e6a000a62ec0010e66000a62dc7110e1a1cb262cc70f0e161caa62bc70d0e221ca262ac70b0e1e1c9a629c00b0e120022628c00b0e0e0022627c00b0e0a0022626c00b0e060022625c7010015312636d800a988f17f40034c458bf6001a621c5f9000d31062fb8006987f17d40034c3d8be6001a61dc5f1000d30e62f78006986f176c0014c3589d6001a619c4e9000d30c62738006985f13940034c2d89c6001a615c4e1000d30a626f8006984f11340034c258896001a611c449000d30862118006983f10840034c1d883e001a60dc41d000d306620d8006982f10640034c15882e001a609c415000d30462098006981f0f9c0014c0d87ca000a605c00707c60012604c00707c20012603c00707be0012602c00707ba0012601c00707b60012600c00707b200125ffc00307ae00025fec00307aa00025fdc00307a600025fcc00307a200025fbc003079e00025fac003079a00025f9c3c700112fc61bf800897df0bd40044bed85e600225f5c22d00092fa6115800497cf08a40024be5844e00125f1c22500092f86111800497bf080c0004bdd840200025edc1ff00012f660fe800097af07e40044bd5826e00125e9c13500092f460998004979f04c40024bcd825e00125e5c12d00092f260958004978f040c0004bc5820200025e1c09500092f060498004977f02440024bbd811e00125ddc08d00092ee60458004976f01b40004bb580d600025d9c06900012ec60338000975f01940004bad80c600025d5c05f00092ea602e8004974f016c0024ba580b200125d1c05700092e8602a8004973f00a40004b9d804e00025cdc02500012e660028023000d2e5e0028021000d2e56002801f000d2e4e002801d000d2e46002801b000d2e3e0028019000d2e36000801700052e2e000801500052e26000801300052e1e000801100052e16000800f00052e0e000800d0005) (q (ReplayFast.packedGroup 6 0x1c4426d4e4d98c21302725c1bf0e35392663681fa9c8f070c38d4e4584e61c7a721c2610e39390612e871c9c7f146c38b4e3d8a2a1c5a71dc27b0e3d38e6138871e9c6f19543914e358c9e1c8a719c6dd0e4938c61c487249c5f126c38a4e2d98be109a715c49f0e29389e24a87149c53127438a4de7892e1c52648c4990e2931de63b83ca9c2b00ec38e4ccd999a385445e88bf116a22cc64e8c911c2a22f464e88b3116a22fc255889f114622346f3887108be21ca648c71301d62274451888d1bce323643880a310e5385670a8c8d113e22746488c8d113a38a470a8e271bce223c43a8cbf1a3631fc65d8c831bca32e44038747101138a6646889d1c2a1c4c444888d1c4e379a648c887111a32446f34e2790e202744394e25952a35cc54b4e2382b61c5a710c2450496315270fc0a7014a315270ec9390a7a24ea70dc30318a9386606e87149bcb379440d4c8d991a229a697cd2f1691385e6978b469c2b32344544c7f98fe211a68dcd1b10ad384e38e803717560972708cb2506f62c9a5eac11317aa06e2707ca53050e2952706c9890b3e262a705ca950cc62a5a704c9890b4a262a703c71d04b62f9c12e4e058a92061c62d8e0398d63162700c9c5192a270a6ffc997133226244c5897d0ef225d26fec58b0e3537ee15d8759058937e612f871c9bef1c4c05d8757017137d6092833c9be71c74131874504bd37c66bd84090e2937be16087850575347638f823105d234726f6c21507520c926f5c65f0cb61cc26f4c6370c76342e6858724993308441a28328998f1c4c0618745017d325e16482e30589326e1bb813f06ad321e27b84fd18ad325664a81f70ba61c6264ac5d50e29324e17482eb0e2a327e22184949a8335043924cc3880a101c662c2770e3d3226286850f18ad321617f83590649322e62e83e898fb14242808c569bc7378c63e8c8b190a333c4728c89198a330c64f8c93192a321c46288b3118e21c464d8c9710e621c445a88b31086211405484670e25325e425885f192e21cc43888b51166214c42a80c7091e1c5264bc86d10b621ac4408895192e22aa661ccc310f6331c64e8890998b331c64e8cc5112a22b464f88c698fb37544874de3924624846f1891118fa244a6f1cccf11c2335c66f8c8f9baa2432667cccf191e32344568de3198a225a647c8c3191a229c44e889f118222d43b188b2991b378c44988911936379e66088769bc73304661887c998333046f18de7191a323c6f28c989bcf31fc4244de39a3621626f2cde51bc61c5440b84091031379638f8de51bc61c5440c8407102d379638c881900a6205a6f1c8171af620626f0c9d118da274a6efca0b18d628326eec71d143208fc50d4ddb9bb61c5456182ef1589376e5618d471589376658d8d81163934be6978b45074a2d0a697cd2f0e4932f65b08c7516c5375e5b48c7716d533166618881198a346c64a885c9987330c6eb8c7f1979375e68d885a98ff210c63f871300fa21126eac9030a2224126e9c7231ba627fc11089fc9ba71c7c4fe85ed13fd37460de871a9b9f26240ed898a9a37214c68d88549b9b22cc45a84bd0976316a6e5cc5b18ce31626e4c3ef0a39371e63182371b8d370e3128dc29b8f08341024dc596020d3c5814dc38c56316a6e0c6cb0d8536fe6d18db69b7b114c1f683e89b77320468d8587037936e6148871c9b6f180430282bc98431c642958db31842316a6dac6430e4136ce38c8d7f185214aa6d8c293051a31626d7c7190bae135c6bf4bbb830e05625dccbb9177606d26d6c38d0e4936ae38a84651b53174424a4d1d8e3e33ac62c80411a39369e34c869b18ad369628b87169b470b5438e4da1808e09c25e8c7150932362c5f5c4a518b5328e38e826319460cb41928beb17a231626cfc72f03de07140e04d9d817e03142e080390e2d366e67d8c59006a03126ccc5ff0c06315a6cbc09b0e2935ee6bd804f0e3136561ad83010649364e1a2834718b1364618a831318a9363e38f827704f61d346a387149b1b1c8432487bd0c95362e38a8499184612525e5cbcb17aa0cea6c4c6450e41361e0de81c11796072462c4d858ce619d462d4d83836a1d3c0dc4d8186d61c726bfc5290e3135f663483470222060409c4d7b80a2102c38f4d7998d633ea6bbc5510aaa1cc25e4cbc918b135c62e08d709a5f2d0c5a28d2f0dca1c826bac5a70b421cc26b9c6710cd6316a6b8c4ef08aa17446954d6f805a1c726b6c6530e4535ae13a871e9ad324fc4aa4d679312072c4c54d658f46127a6b1c6590f52194a6b0c0df0e29357e27785b69abb19343904d1f85fe347a6a1c2f91a85356e32c87ab0cad35661aa872e9aaf131c2604c71965e31c45984d5585fe0e426a9c0e10e2935463dd86dc98f70afc3c582ba9a37346c63d87149a9f29c45404c6f959e31bc5684d49969e35226a6c6910e45352e2ca871a9a5b34b45ac4d499a5a2d5a6a3c6970e45351617c8d349a870e841c84d4187221dd41c34d3f89361e8424e4c2f8e2e145c61785149a7b1c7c1b982769a7711442134d39874e06341c64d37874e0e3269ac7250766347a699c5370a761cc2698cb0106922c0a697cb4307562d12696cb5318e62d52694cd290e2934ae3dd85b69a5312543d684969a4f135c62b4c27984e316a692c7170a2a1edc2894d238bd21862690c3290efe) (ReplayFast.packedGroup 6 0x6447904f55886e128c2504f538a0613fc62b4f518286315261dce911cee30ec6104f4f89f213d462b4f4d85fa0bec62a4f4b8d420c443924f498212048473a4f398e26027c79c4e439c821df47214f4789ea355a63ccc790e253ac638b8175006e3ac27a2c23b01423c9270dc3011c3537b608a8369042a37b43c883229e8700bc050813d1cc5350e6a187249e831c941d381931b5934e669c87249e7f173c38d4f3d832e065462a4f3b8e4a0e8c0c88e309e731c4c0f180731cd53cde38e80331e513cd608f8e749e670c3c1868c549e631c5c1b481151e5f39543b68e229e5b05c40ba8c589e5701ec74a4f298e3a08541b48e649e4f1c5c0f181091c453c9601881491cc53c8e2308e2c9e4309341278c549e3f1a7434f8c569e3b17a47494f1b842e1c7278cc2870e393c5e62c8d9302320cea63fcadf157631fa78aca9915513c4e53b8a8a9e2329dc5434f0f94ae29aa786ca2d1485377e5168a489bc337846ef4d2f931e268a65ec98f13513b3676589789dab258c4bc4ce192c625fa664ccc912a937566ea893099bb245c4984ce39baa24aa6e9c917125538066ee8e0114b137766ee8dd3148937766ee8ce319ba33844fa4ddd9bba28ba671ced319c63b544dd4ed39da23b4c4d24ed19d9e3b444c84ecf9d963b3c4bd4ecb9d963b344b24ecb99923b2c4ab4d9f8eea0e7c38d83991b3d33266688cc9128133466ea8cd11259375666c8dd51231345e5c28b8318ba011c68b802a9b970a4c3148631051a372a702c543030238126ecc6ff09b9330637f841099af335c6604d1b99ae228c68d8dd91175336666b8cd9197a2292638cc711a5d3b5e76b8d2e9db731c476d4f0b9dae3b6a784caff16193c1e57e8b0c9e0b2bfc5854f0395fa2c2a780cae515e53bfe5728af09dfb2acc6414efb95262a9277cca9115493bde5498aa29deb2a445514ef394e22a0a778ca4f14c53bbe5288a629ddb293c5324eeb94a22992774cccb1471329e4d78ca69dcf26c46534ee5930e266a771c98513353b864c3899c999f25744b74de39bc62532666cde3129533064518cd899af335c660887899af21d44474ce996b633a266fcb5b16bd3b7e76f8934991f3b7c4994de39dbe378c49b4cdb99b6246a76fcedf191e337c66b8ccd199e238a76fccdb123d3b7666d891c99d32d746744d2d96a234b2697cb411a5d3b6e59f8d2e9c2f2cf470b4ed99676385a638cb1918e13b5e58b8c709bcb2c546f24ddb9626379265ccb111971320e5608c8299772afc65d4c6f957a31bc6ed8ac898df31bc56a4e019482374e6ee8a2a999727ec6654cd393f2334a66ac9f719a9377e4f98cdc9bbb33846ee8ddf13e2374c5004ddf9bbe283a6eecddd1439329e4e08ca699cf26fc6734ce5937a33926f0c9b919c5338676a8ce11bc226dc70089c69bc337844ea4ed593423b4e4c68ed192ee3b3e4b08ecd92a63b2e49e8cc9925233466ea891499b322e468d4dd59bb2375466c8cd111b622dc6644dd59baa241a6ecc8a1197b21d44454cbf901232fa6ebc807197d33a66748dd7197a2d9a6ebcdd716dd33a66748dd9197a2d926eccdd716d931c66388b2d1bb22c8a638cc71166d37966f28b2b1bb22c826f2cc71166932e665c8b291bb22c7a65ccc711665320e6418ddb1599320e6378ad8997732ec6ed8aca997731bc56b4c7f98fe376c5634c7f98de2b4a665cccb18fe374c5044c7f9bbe285a665cddd1449334e6698ccb1ba6281a665cddf1429334e6ee8a2299ab33546698dd31409334e6ef8a1299ab37745104cdd99ba33546e98a0299ab377c5084cdd9bba287a653cca719ba38044e74cdd9bc22772673cce719ba38044e64cdd9bc2276a672cce519ba38044e54cdd9bc22762671cce319ba38044e44cdd9bc2275a66dccdb19ba333446f8cd499b737544854d1b9a36336c6698ccb11b9346e6ea8908997f32fc68d8c7f1976320c65c8de49d930fc470a87129d8f2ae416b8ab69a8f351c38a82f10e3e1a4c3914dbd990e366462b84011b79361e6c3871a9d8b31840a3811f02093b0e62f807300dd3b0663082fd021604126e4c7170a72372275fcc5f012e021c0374d558e4a0e846aa4ebd98ba36f25ddc717006e2eea6abcc611aad3aee631820d05f6081275cc68b0d261a446cb82c29d6f011438c804700921c7c36b85289a77317c69d4cab99561c5a75ac543030222d445984b10956381407c87129a031c4c24487a71a013ace6348347023605c408881389d631c5c0ae876502bd3abe392838f0f1a0e2a688cd110e453ab629587189d5714c438c4ea9871e1c92753c3870e493a961c887249d47164c38d4ea18b1e1c6a74fc5910e353a762c6871a98db31b42ec4e9b8a5a1c6274cc52f0e313a5e28e87169d2b0a9c3904e9398c61772639cc730de93a4630c871e98eb31d41e44e8f98ce113a746c64b0e413a2e32b87229d1319443914e878cb21c8a742c6470e413a0e63182049d0319243904e7f98ca109273ec6230e3d39ee310871e9cf3186c38f4e778c3a1c7a73acc61020939ce15487209ce30aac3904e6f98be01ba736c0b90e2539ae05d87129cd302f43894e6781821c4a732c25b0e39398e62e802a9cc3096438e4e5f98d204e272ec16f0e31396e0b187169cb3057438b4e5798ca018272ac1590e2d394e0af87169ca3058438b4e4f9902))) (q (ReplayFast.packedGroup 6 0x1c941d9818d1d5d41d638d8fff1856309a839c63d0c7e315a704c989131638242d78730a0e30a74105822f1fd537fe4cc8dff12e625f269fcd3f0e2941be20184f120db0fb4645506b9fa63ec462d506989e23af26acc10902c937165808b031b8a3562709ce071c263162833d03d15d9419638b814320bd418e2168c5a9bfb173c6fe4c7980fa31e282fc71706be417a830d00d18ca316282fc0391c45417678d8c850e39392e01a90169c8f1c6c72387531c95416e0f181b2a0b317ac19b505785161cba82ac03518b1414e2778e3ea0a328f452e8a291e19413e49c893b0302061c62c4beb89462faa826cc810671412e07380e90e5d412638b84d10d9638f26f8c0531be21c7a7a0cbc3177a06c2768c7251da20c547a08d909da31c941d38ea91d4a06446764f4199da3d0263fc5ed04421c7a77eccd719b2402c44e4fdf87463f7a664c3a71d29338e6348c5a9e13026c389845f0b6d3fee3908ffb1d0938467088f089f9f11542db4fc59f8a24943898fcf1112338c38c8d691d16332266dcfc5124e1c6438b89131f8e336c49789429f4f38447d34f819c223e0276bce111dad3b1e7638efc9e973d2c7638c7e9973384465c4c6f9d8e31ba76ecfc51db937867d28de099ab3e9466a50139f8a404c76889a899a73e946694ee99f4a3ba2647cfc5191d411e7e28cda9bab404c7e28dd49dbf3f1476f4ddd9f8a3e948098ddc9d9b3f148098ecc9d9f3f148098ece9c03404c7e28fa51c0229aa822d0131f8a338a769cfc520263b4a821d0131f8a3b444d150419f8a404c6644cd19f8a404c6684cd99f8a404c66c4cd79f8a404c66b4ecb9f8a404c765897e999f33346674f0b9c223c2a638ce1118e13b6e7088eda9bcb38446f24ddb9c22376a780cf4b1e013bfe7a58efe99773b1c65d4c839d8e2ad4641503f9e962b8281ecf4b15c540ee22c845b18ad40e60918e74a06f31646c98211064d40d66b38996a0671b143648730a05f1c5460283f917a1372638b8dc907de14e481750318e2e3a5c817c7b31b493cc638b803903c63cc26e5ca531b962952816c71305aa00c4735502b8e3a00c47215029931207644c55027846e08f462a5025887635b2811c8b5095622ca646c87110e6323422b8712a0431c5c1f685c51c79407e580900d160540768098fc519a235a46648e1d124d406e14082830e5d4066675821b1c75405e3898e690e9e399a7e0cfc10e45405608a803906d205926ebca3f0e3e297c5308de39c1e291c5138a30a023296c52e8e0f144e3c3265fc3c30df61c92666cfc5199a32fc4928f832022378a65fcc8f1bc53e0e7e389109e972b6c7a58adc9c23384438f8b271f063fc2809d013197e3b246eb50138e2e1c746eb803d197d3b1e763871ca023336c76f500f86e60d5a745ce1d122530e61b983369883310461c8e8aa01b1acc3588c5aa01722d407588b29ee33dc438d5009808e400a803c6ef0de63a92802c71718ae321c2628c1aa00700bc7315001982a30746f34c0f981e30347134fff9c5e304c7134c47987e311a7d1c7250dde3e8a7fec4a709521cc27fdc7a71ab93fe638a8c5b07f62f427fbc71f0e321b5c2028c7d18753fd638a84a3086e38ba7f9c37506ad34ee21e8d3a9fe31b5c38c4fef841e3faa7f6c71f0dae10147484feb843a3a0a7f4cfe905ba1c727f4c6850e413f9e0198e629a531c542218d289fcb12bc25687309fc71c6429a84d51d553f8638c853509aa32ba7efc3b307253f7629a8c5a9e132bec7848f811fb734c45834fd98bbe3a4a7ebcaf716093f5649c817d12753f4e4c485a91315346e70e89271ba5327653c8a891535335e66b8c9d1a353f46190833c9f9f375c70a8cbe9f9b296c7e5ca31148d3f2649c854f12753f1e49c817912753f1646c811711ad358e6b187229f870ce43c0833c9f83198421c8e369f7f2ba457b4fbd9272152449d4fbb92be259a7dcc7190e36135474c8c311a953ede38c871b09aa3a8c6188e989f6b04540d94fb387460e4a7d8c9890b5a262a6c2ca951b0a2a5a7d7c115065530ae74f8c2b1bf93eb61be87189f5709241218c54975b2eb462a4e778e3e39dc3df8cf69f5324e42a1893a9f4f2bd46988f0315f22c1c7c04f919f221c8a7d2c9ed1e3627ba7bfc3431efd3e8e3e28e329f3b165c7ce4fa1880a1c5268acd15086239aa7cfc8b5116603e407f8c589f3b16743984f9b951a2a7a610ca9f155d305e6028c01182e30827ccc2e90e293e5e0258f429f2b087c7414f93983230446f34f919f1a3e3e6818e369f1b1c8c3d5843b1d0d3e2e16882bc983738f460d8e3e9f131b1c36687309eeb3dd438f4f8795f22c1a7c2c2e91bf53e0e592837d164d3e067858ddb1a5a3b6466f8d4919d13dfe1a0872e9efb166c62d4f7b85821e1c15e4f7989da13c462b4f7792ce25f27bacf750f7e1c7c1fe86d719ed3dd638f83fd0dae39da7b9c42b1c59311e6238e8a984f1c8c38a84431c6e34446138e2e9ee3166c21d8e9e9edf1c543488f6e9d0f1c8c6818c5b0bce3a1a7b7c715088610147134f6d8e3613542cc8ea2992338ac3d48c909ed71c5425184391c5d3da61d38e309ecf0d6c64d4f65841a31527b1c5bd1abd3d8604f80a118a93d7e5e18bbf1ccd3d7638e835f007239927adc09f01423cca7acc197032a3c8272cc7171cb21d9c72d4f578326) (q (ReplayFast.packedGroup 6 0xb547ae4ddda2da45d48a98ddd1e1e45e470051839ace25ca806cfb718ce403289fc71907f2152489f5181932a257c76a517f8e32101436b8eac997b32f476f517d8e2e00e438b810b22f70da47114e618e3a0da47305179947a3d2c51f51779696436c5a6517594ce45d453387230c7629a28bac721053629a26ffc9831bfd45ce64090db1f853e666b084551f3231ea8b8c1d903aa31628b7c50b02821c6279ac10b1e6945b64a7916912a140d638d8975130240d28b5c72507420a5c71851698ad2063c38d514d8e4a45347535167865a1dac194516585aa45628b1ce1f0e2945868338af89ea305147a8515f9a5e3782764cec9007a1c5a8aed1531c3a1c5c82790a121593ebe17f83a31f5d456e174809b057d4566174809b0585455e8a98715113e402c66850cba19639da8aac2a5057533668a98cd91df9454e4388d6110e544a64b4897d2251454681f8a4a9f5f0d6c7d7514f85a2026c160514d8f2636b28a5cceb039e406a66cccd919ae408c44f51498a1a39328a3c147029234128a2c2e3059a0afa8a1c145028634125d4c725061241da5d2cba5175237e2665c2cb199545065298db114a9339676f8993134d338e5298ce314a939c6085832497833a545e08e709dbf3b7c6724de19dbe3782673cedf19cd3b9e76f8ee6994f3b7c6534ddd9dbe3772700cedf1c0144fe28285d11d59386e70d835906ad36de38e8297059e36da89ec0a7008a398a89dc397073a43e289cc39d18e944de5ff8bfb0e32101487450bd8d3642f289ac113068e0caa7ddc9971bfe38347dd5133875206ca7dbc34b069a316274dc71907fa3a6a7dcc71b1f721eac7db51319272154c49d512f8e46179c32e8d5aa25b1c6420285d11b6544ae529863114a944a66b38992a0c30d3483050a59836429471f4f6f9ede175c38a5127873e31d2892c5570b9a1ec47b151239f823a1a890c5bb0b861cc288fc3fd0a723ab2831d0630e4144766358c5aa0c30d2c8304bbd977a331a88dc07701892f3661c8373179a0cfa88cc43f1c4d418e8318cf4a1bf1c8432e90de9c8f1c6c0e3811d1c8d445e38f8e3b0e9a33127bac71f06f2013471c4c17982e3dd288ac71301c6331a889c3791a1d3b7e4da90d913653c067808edf222224ba76fcedf128d444649c893b124e1dc4492510f8782443614b8f8aa21712c425b8c5a97af06cc5eb81b4a07306241859038a2131dcc0d85075888641d2883c5e90802315a882c4431ffd440e10c8e82a2031c5c2de90489a1f0ecc68750ff8e4a33b47b450fd8e260b6c01c8df69a3f347c39250fb88c2118c62b50f982ee05cc39750f7885238b287ac7231c6a1f0c74450f38cf6422415e50f1951a2be454f90cd20cd43be4898cdd0e2e250c4a28fc721db24946e94e819d0243ae16b871c99ab08c466a50e98e3231f46bf50e78b9e115471750e58e2e14d42668e3ea1c71a346bdcd47057d37c66f88d7b0e2931fe63f8722a1c3190439150df8bc63fea75ecbf91d7941be6cc906e99970b4c3974cd5859e0b12694c7150d2234a275ecc871d793b864c481d513153b967728ee11312262c4c089750ef225ca695cd2b07861c9281ec3ad0dbe41da646c715113a323466b4ec79d8e40f2641cc8320793bfe6418efe99cb339466a4c8f991e251a780cedf129140f681e8f009f4b40f45774c6f98de2a645564cd399a63e946658a3aa1bb334c51b503f99a628d2637cc6f207d32ee5588cbaa1b71c8c37983b90e353eb61bd871f0db23eb286cc1e70e2e07ac2e38712a18f369c86350c59716431284ccbfd21313fbe12182951fdd3cae39083a91e5541762f0905c9f9f17447e7502f980640ba80ac1e32029402604c9008a1af0bec7f74f238ac210ac7914f4982763d22792c2411e4937d61d98df4a16301148585071861a41c2834c3ff20d1338e3148db10c62338a721ce430e39337676e8cdca1ab0d941b0872ea1a71c946c88e30a1a3012c71c50cf8362045438b4d5b9ab61c8a866caaf1975432e6cc871ea19310146bf50c798ae31f426b85592179399e38980311ccd43167998fea9f473e8c39250c3a04e1c727d1c6370dc615747d150c18c6e1c9285fc71707da412285ec4c91c993fde38c871f1fda17a47fb4e9b8a723a6a85dc305060e315285cc3eb191542de17482c69ac3028c22f87129c331c5470c874b1ac142d67638efea16728a451850b1813204f480150afa12e36e439750ad99a241046b48fc71249428e85187231c161c826f8cdf1080e1c62663c71300ee331a855ca9b215340fc5558c6e97871aac5814d77927235dc49d4bbd977a2f0c0db4fdd8a723f72853c5670aca315a852cc3318b5428e54a82ad152d42865cb8b95116a22cc7cf80ed0e26408c38a509f97d6128284acbbd212942762e78714a137110c3914ffd8dda3ff2610ca8d184232ea6dcca531b72295284ccda70bc23a4a84bca5514a60a3c38e4f4b94a61e2452a4f159e2a3d2a84acbc30369424e38a868f1c4d424638b8e5b0e923942847c0eb09761c4a846ce9f0f6a3a82845c347023a3f0a844c23f0e39421e7bf80f701fa364a5dfc1b3177e06e2842c71b12e638344be89929dfb1c4c4448efca1072c1c6ed508184223cb2736c7130072078c736507f852e0e9c1c9507d866e2f9419e507b8e3214d426a8e98a0f31b4436a8deaa0ef) (ReplayFast.packedGroup 6 0x1c7a873d0e70e293af65fa8ebca1332fe484c50c5970e431263ac3bd18e9477e1b691dea17b156485e4fef85f63fba65acdf1196948de91b9180a4ab4624929d0271a0d453e14b914ea4773eac91d525184ca099c6fd4ebf80e63afa913c8b51166489c7cf524f852e0b447bd509d813642749154dfd8e36110c6fe524d8e4a063485d923ea4970e8c7185249953e2a145465189847a4622923c195032e409a922c5cf1ffd3dce2208f729cdf020c7374de1827a04ec62a5043a08637828b2c23105aa4594921c78d22b5462609e91889e6b0d4c1a88c58a1770a8c68290bb1e6944a64c98cbca46f48dc8945241950a2a22817c715180a40ba658c29719613b7e2ef8e8ca027404c76f4baf975e06ca916c557245948fe1d190bb1c6148f653d8a8515112f4621c8e8ea3431c545f591a117a13ed603983a31f6948ee6828dfa9f2b3e5487a52399ad2338266ac29719a9394e88590169ca339443a18e5299b7336c8cd50efa1de466a8cfca5d233d488e6b08f610b6e2f1c9114f0fa0ce3c3a91bd229132548d68138fe6993b2a7c52390cd14b6320c64e9176a26f1c642eb91369c570fe47155233916a03bc4594eb59ad23ad449d4c69916a22cc6348f9ea4630cb43b3832698eb0d9c1cd82d903da31d2917cdf11e85478645980f123c148b62df922b8f7216da87bd0f718ad48a670689749d6b244c75a8716a44f31ac8855225910e1c4c48987170e2a227481190ac9e6b04ec79a4c9da33e32748545223a1b245f27d2cfa515f132de6f88cb6a2db294c3168a549a5f18a41468de123de47dc697520b910e244c9058d6918d645b2910d0bb1b8d487e514871d0e3e28fc70791c897db294c52a912b17d94876118871ea0a3244c38b8719124e3f1c9014f4ba33e3d2c828521b948e4812804d1811ace264a89bc4d7226d45ee38b803922f532366468cd92012221a90cc0fb210d485e0ea8e5e9d6b35a48568eb5127148564d58ce69f6f2c047db8b02a3bf0ef416991dea4273ccc83b519785f2364c8cb52118e3a00e48e2520f9286466a906cfbd20d5482e443871312261c5c6b490ad1f523732904ce051275481e1b49196a40b296c8cf4c6998d2442a8a9d0471e0246744b690351bfe429c4b491532407374c6b44d3b8322064c62a515399ae454c69d889ea403064c7d551ff8f721b0a8fecf2d212147ee6b48968a3f3174486451f79ad23b526a4d181132635a4814904e9feb10dc7fa4e179c2e35228bacf0d19c645d28faca33148d47ce52d919f14f14046808919ea3e3468c635906aa3df24e449d904f18ce46928c0c969230147b66358dcca3d73b7c4b489a7230325cc842897d230147a654490aaa3cf269c76f51e59ad225a44be4e6f80e239ba8f1c8870e261c5444e90231d994786079872ea3bf07948934fcd9f9a467a7c0c3a3022a0da485d83249da73b4c6f0518786d2461a7c3cf0320ce3e1c7c051dd8e3217347f0500d9602403458151db9e2a2baa88fd11f0e313c9602280991e49476687d8c571917100464551d7a162341279ac1951e69475666083f49cc700c473151d383d20b8489351d19a0a0aea8e7cc571e4710fc79151cd9c1e289a6c5c7150e321c7c6c584050d2244628e5c3991d5147267869174a38f15642ad8c56a38b1c7416a8e649e8f135c7a34e75821a39d28e1c3ef094a34028e0cc5718ba36f2726c4d71c99439638b84f30d964392891c7230d22448a8dfcd470d1a37ea837cbf520dd46f65f58d00a04b1c8c3309024a36b159c8da51bb8e2e14e41f78da4a35324948d48718a3730b9416582be9f9b28fc38f871d1452383c7e650bd8a02135c85e51b79fce1c728cad19518ad46d622090f6a36743642db51a9a08a46a28d8cd03085a36328d7c403218d463622a845d231946b62018c8aa3573fa433f82be9e3b178478e4d8b9b161c7a8d4cd691d1642b2808ca3f0e3e28cc52390109a7710a469d51a7a1be418a6c4c5e11b1146962a1854918b540e608490389feb30246038beb1c561e8c7fa51a3931245c44c5502f97d640bc1fc91a18f5238aa85cc3f7191242e462b4d8b9b32362a7d3c1091ce9304e6098c1d1d593da639282971ed13fde6338c5a9b171c7c38c84050d22362c7fb51939ade464a73ec719080a36ba67bc71f19ee1e8c73e4bed8c52316a5d2c8b321422e9462c4ccb8b3616647ce862718b53b6676c8d4897e32fc4665872f17da0afa77ec39507361cba8aec3ad0dd60c928b6d16d22b9454e8a98efca2ef45dc7d28fa6a15b45b48a990ac9c2345dc7084fc5a2a645b47e2501da2da454c80e4f0fa2ee3e9a7c0d1771f0145d68ba8f0ea027454c8b690129de745d47794d4fa2ea353a6ead1531ba93b368a9916d1d993b3e8a9916d1d9d41168a990449da7454c8b68ed2a087454c8b69042a083454c8b6904099a3454c6684cd7a2a6335a6b4d16d1ad13b2e8b691531d95333e8b68cce999b45b4666895d12e134b68bb8d2c9a9345dc6a4519fa2ea29b28ced16d12b5466e8b68958a33345d45375197822a0e8c1974d659aca38ba8cac4d71d6d464e01f8e62a3231c9475287771c61463e22a8beb0919463638a82e90575462e15e875d05893df62cc8f7c9a2f00cc0538d16a31300cc89e5187822a0e8c19251858d223fb2700ce1f05753fe638a84550d223dac7fc4f5d8e3a)))) (q (q (ReplayFast.packedGroup 6 0x47666cc91d89d97336476e892f241e25a4765923724c942de16890b69c631c941d182f91c6148a67679228a08725d48214e519ca21c5a966c07320b544f662a8f2122793f5638a889f2016411294fc7230d1a4a7a827c9391276413c38b8e1d0e323f5496650cf8b7e0ea403c90d90b82433a8c1c71721b204547114f99848e3e6287ec71300f6078c87e501391121c4c38a889f20164982932ccd91dba24bc9078dd31ad249944af8ecf2026460c65e52f1971e2e445c98d1c9ed7351c1748f6aa5df3b8491352ed9ea20d7c1ab4f8f8e4630ac7c74d1987663462975cd9304360cfa974c113068e0c9a82dc11520b53e161e08f84a5cf04346c14be38bd2429a6b5cd6b17c638e2972cc7f0c1a38e2652cc95194934266848722a5c7341470052e18d1a3ffa96fc71303c649aa96ec18d12e54b6e6a78ef4a3a70eec8e952c984fe0a1496450ff9a7643fa63bc1f518ed4b6610d827f04f93ffe7ff8c26a0af26244c58dcf234607441449056a5af3d8415e514b8b7a134471f52c9a592452a96ac42f19d14b4e63f8d8ea5a330ac62d52c59fba14ca761c0d51d853e567ca86fb0e493e5637e8f94a58334ec9254f958df60bfc7ca824725720ddc8a3835706b21c727cacf950e2a4ae412392c11fd63cec7004f958df60bfc12392b90e3a0ddc7ca871306b20d5c8a392c49c371c6c8538dfca37b1c4c22a85c1185e46f27cac71d257a091c95c83771f2a451c1518e1a9f2b1c7495e8723048e4ae49608d411a120e8c79d91911f2a110c38d52cf88aa2222810d02118ad3e566fd8d071a8e3e547b051bd8e2617048de4e299c521ebc6f352cd82f63162965c0431ad54b0696086fb0e493f5e57a8d311fad473e67c91cea57f052495f52c1848e0f049604ca59902149465252c983ae074c62c52c187460bfc37d83770e3a1df41ab81492582064c8a38e309ba31c6c0f88dd09e9306447a450319a363e0c9074c1d87de340460e903097872f0c58052c783263b0a7c2c2471f094b161d182ff08aa17041e091911c621c6c2e7916924553a768b485b6986b0b9c15f52bb862a4aea616cc2d186a3a726e8c71b076604946e84c9b86be326a8e9c35d23a5346e66e920f1a36466a5f3c5cf193d39d60a38191024239d25f0cbe117ce09f2961c11b068e3f0a700c2e91c014b061068e1b257f051c62a52bd80963d1295dcf611a0d4ae61e186fb0e493bb651e871f1de23bb45298a552256292c314903f20d632de4c98ce69e6b22d445980ef21423cd48f051d5a3aa32da95bc96712d2257c82885cd24594ad660184cf19d14ace22a922ca503322434d92811b4d4ab666c92aca5031c542e792809cd300e416a8e68a2af1c4c4449156a563297c8cc51e3910e1c4c38a889d23c6408c957d15f1c1a4982766d2611d9a38348af52ad99ba483a955cdd320114aa67d892a7a0524822665c62519954a9616a918aa54740ec91652a1980236128c2c5e9230940264af89730e36466c7bb9008a53f110c71b521b8e3e28fc707921a99a710b46694d4999e63522849cd030a8e37aa7f5c2431fd53e867d09092a4b71c5444f925aa53b41ac63291a29d6b1c5444e8eb4a53738dc3df8d6c9b5f1c6c2e6855725113d4e38c8715080a1a447a98f6f1b5e43ea94cc43d1c4d41fe0c6907ea3c3478445a5229997a48a48094f538ba213fc7a990fb22314a5e04d8f6ea05f300c8174c8b981e322a65dca9b19754a567e98dcca16f026c85b5293a1ba292a89cc1ed22714a2638d84d50b324a22948c7ab1a95496e4b9871b12be2494489888719b2374c389925b0e3140e60a19038a4b7482c76a925aa4b343649474f5d8e3a08ec7ae4ce98aae3df42b94d2d9a5a33a268bce1f1a2e4962947c5570b9a16da697ca290e3a48148cf8a5314aa34bc786528da33a372c52f528b9826316a944cd4b0f563db2943ca31210b42148f35285916a442c45952838a7e15043984e2b8e2a1c646098e2aa5031c542218691181e476293fc42f08763a3a69bcf690f2a34da93ec7951c61496e8af8fd32052496c45a88b31b9a03bc63591a2a4f73d0c6834f1d8d323c7293cccd719b2227c44492778b7e3f3a6fbc1e3035237da60bcc170e3149d666b8dd2a4e701cc761927181960312937ca5f233949b65428f10a41b0a5c6a4c2cf2315427e6828d0a9c0b24e449d8fa9209e227c7028c6b080a1a4421c84550ba2427a69bc2971a6d40268048d49132635a4635920ca1d31c642ff8d990c1643a28ebc09b23ae0af2935c03905aa39aa8e5c3af239549a634d85650986134c8a452678e2a10142eb8d28a4cb257c4b38ce12011498e5478a9ea0ef0be41d19076a4c3257c767915f2306410a92fc3af07323aba8a5d14b039a406a6c3cb97010a361a831cc071802418a8dac4592369497617c9186a4b7244c38b915f20863ec4904d209127143a626b90e8a0c32c048308b02a34b24e48d2893aa4b30ba492bcd051bdd3bce1fc8eac9fd70a847f54cd398b6340c7475223a2d2488a85cc45b17ea42e27facff50e293b9e7738cd2994f329c6694ee99dce3ba266fcca71dd134b66968cdea33346647795181a33229fa8ced19914f9323e647919c9e033c048ce4ce7935a339a8cdc945233546366b0918c9b3b43646ce51c3a3861c4a78ec6351e3941be5fb906e9f3311747cc5185a30a) (q (ReplayFast.packedGroup 6 0x257c8d98967133e25f48f382ed05ca264c4c48dcf033643e438e4bef913e2fbc459875d215a354c4438bb10dfa06449a54d53831a25cc87791eb20a2244c38b889f17de22cc85688871aa6059c4cf91e7269e069c0d190910e394d3e4af81e312ce25f44c989890336424438e4d53a1de47ac4898717113e06345f788b3215a221c6a980451a762e2c5c686fd269a1c729a5c71d1b7f46249a64e918e3e1c8c2f38c3d1d22356c1528dbea69b409c1e18d0697df25cc8778bef269a43bc8f5905112261c5c37e87231b5e06440c981a703460f0c9a58717016e475c813871ca697221c80e90a11b9a31ac796934aa69b257c4b3899f12fa479c4c982ed1312373c0cd81990e3a43e638b91df21f14d2e848871c97b7116c22c90c6a693173485e92a2a68f4d1c9a48cdb23d6414466c88871a762e345c586fd2572026c929871ca137426c2505349a68e4d2469d86d717b63fac38f53498dae4d1c37e871f05d23eb44898d3b043a0a847ba8e39124a4d2469d82a101a60f0c15d5349913e335c8778dd323d6482c1e18dfaa68f4d1c36b83c30e2e1c7c5c38b850dfa345c38e53478e2e336c8f5905119b2221c38c90b1170a2e0c813871c9a870a5c6a150ed99ae2e1c5c189130e2e4cec8c490ed24154d1670f8f6124494d0e0c6871aa683257c0c68967133e1c6c4b9897d23ce47c44c94f219e4237ea99fc92f241d4a6638a90fb2532315a99ed225031a41444898cdd0e2e45a42829189267a2494955533d8e2e48943899051122646244928dd3241649dc44f533ba04e0b5496b5309933e48528f5c18d133e47aa741c2391d0535766ae90eb2611348e38f86911a46473a99cc6fb0e494cde2e7922aa65708cc99553319b4e370273fc5391cfd32e64c089969c2f48cc8f84c9f8e2a175c64f52c589de4b12864c6d721913fde8988ff69df73ac48f8532f924e1c6438b8913265d375e51f90dd14963bac6eb8d4f233a2a3477d90b51e062a7c866906715f22c1c6ed8c711a5a385c65c8b0515ee2ba48548a9b26622a227bac71f043a3dd265ac6fb0e494b8638a85cf08864b826c6c47b08ee3632615c71b0b9e110c615509fa13e1c92965c71f19d60de4965901897a310b45e84cc1998232d290cc72100f60e9c90c53358e2a12a43448e2ea66328c4998533389a2147a648cc910e294cc690d8a78a1f343e484852f3a5e62a5a997cfc724c94cb638b811522f543268648718a6570d648075329a1423f248f6904ea64f0d647f94f298e3a0b6c01c8f2897a3128c3308bd0a64b436c3778ea8a64718dc31d924aa6431c546a3909b21cd4c7e2828719193613ec38b4e4d86124c42945c28d0e3944b6896928a9ef33de47264d95841a365298ec10d171a34ec1d18bbea6371c543488be6a6332e5c5cc871f046633ac10d8373222d349608b81151a494c5e17c8f7f065549fe7be8d0324fe316a7fbcfc91fee413a61ac23118694c5638d84d70b9a3df494853138e46179c87a529ba5361c8a988c35f0466403a987c24f23254c3636786d31f39399611d92ec99ff0d7c67f8e64a6170c5468253099d0a3fec63c8e6aa033406462c53079f2a326c38b4ea3a602372a6d6c09b202d49b6854926d153942de1e08247216d3c762ff8f1ca4fb1c9493e8daca4630be462c8d932461458e5c38b851be210148b18fe6a17317346af4ecb9f2a1c5a85bc297216d3b26764871c9ccb04fc7f951a999b246a280ed01d215a1c5a974d1350efa4ba2925d24b0e493a067408f1b1cc9454e6b38fb10e35334e6048c01180e334a647cc8f12723c04823891312221dbc49d4cb38e26385465952818d324a025facbf522a548a69149264a37b46f438b52b7a1de4ada60ecc1d0e2d3f7e0c68fdea3b332248ec4c4398861c4a820d0411d9544f695f913ca46f410491b52c1a5821c9291fd23f0e494ad660592b49bef37dc38950e98c1243a284ecd6121392fe65fc90b8a30717048c14e699cd21c4a5f3cbe70e2939d61878e74993708cc64d513985be44e2935d26b0e253dce31c8f729a6f34dc39251cba3961c9292fd25f0e49418e6049062a11b423438d4d519aa21c9275dc22f1d754a4638d92911d454b966a392e49c5338a438a4f9784923e5a75fc18b1d7d41de83b87249fd70c347f551b58c7246d2791c6391e45346e68d90ee9e6f1c741678f36a60b0f0411d920ca6072e4c5c7904ea6032e645ca904e97470be46fa4dc189e63702787cae71e1d38ee71d8ba31c713cbe7978716a43348643905203899a32828d4d1a924054bfe3928d3b1ed14bf6790910ea5f70bfc7b35231842648c297cc1c71d6536a638a83ff08c636a2795c721042a3caa97bc0cd018948661058e94a10f421c90c80f51b254bd638b85c5209139766f88e38994b32943b68e5c9c4f389c07584a098873d848168c54a06340c48774dc98e2e17042778dc89c67158c3708e329d77087475d4c3d987a310c73c4f6b9ed61c8a901c9250e321c5c4888e1d2405412e1b7837120954b4e71b92d31ad94bce333866f0e61342668486ef1d4d4a56766929522bd4bae9758c58997b081c8814d1398b2084468952379d96479a651d029209d32161068c8497932a748544bab97562f225e0cbc119453eee0ee81b89b2b04546ca4d199a321c92818cedd0e32249c4979030a06b259c81a89831f75) (ReplayFast.packedGroup 6 0x336444382490dfa37ea7dacfb51a76090c37e8dfa9f6b346c66c88870df61c942e0871721b23ed491f4eb5880a175c75b51b7880a46da5e3c2d50462456a7bac71f05d23dd288dc0e322354d0e38e803906be0b5411d8e06a0131c644928e1d267d489681a9214a0a3095c12a8324a3f347e438c4dbf9e7a342a8d4d1a91da93b4e4b98ed2a5e74bcc54a4f49861e3d2290bc171021e485a8f5c2d125ad3bbe1d182f91d513bae7758eef22f2292a691c9130e2e348c38a889d19ae43bc66e91eb1b7e414491290092686348c44e8cd721de47ac828922512261c5c5e388891d6a374c4928edf1f2e3b7c6df8d3b17163eac691889d19ae43bc69d8e590542348c44e8cd721de47ac91289130e2e41445e38889215a22cc0598e5e9cb3244c38b91eb20a248945e38889215a3b7c72c88b30dfa0f0c7bd80ab1cbd40264af818d12ce267c38d897312fa479c80489931ba63f4c7708925244e4074444871508aa063438d81930ba245a437e922b257211fc39184431ede34fc38f8d471f2e48ea72cc2a11a75397e691889d19ae43bc8f590510a0a1c5c9128e5f24b23b7c4898bc711123ad46e98925215a39648624e5f9dbe348c44e8cd7122643bc8f590510e2e36fc9128bc711123ad46e98925215a22cc38a8d6108ca3e5c69d8d050486397c05980b51cb2431272fc3c31ef53966850871704123e7c79681111cb23cbc0b48319033e397a76fc3c31a46227466b90ef23d6414438f86d70e2a1014489871705f236fc9128bc711123ad46e98925215a22d42e891690e3a3b7c6b08465091e1244905871f0dae10143bb81bb248e341c748813d1fce31a40b5907ca4173a4445a88b3096e4a147be84d51a953b7e691889d19ae43bc8f590510e3e3dbc3914bc78e2a17449594e1b89ae386a96ec99725ba2602691cd23031a1c6a691cd23178e0be448987171dbe1c4c4438cd921de47ac82885cd2572482c76f888719b243bc8b48d230e2647ac82885070b9a4ae44cf91e7122633747e2871f178e0be438b840508aa49dc4af8775031a064c4b38973201225f46e98993124a3f4c09e86fd1a0a1c8c34890070886128438e8beb204e35249898720a417227c905901d1ba622d445990a12466249425e813d26821bec6828f6d1b9a31ac62c819f1d6545be66c8dd29dbf3b7c8b787170136068c0d4926b0e3945be38b888919b243bc04d899f23ce257c0c681e312ce25cc4be899313120674935871c9dbf3f1476f8d230e2e45bc5e382f9122645a49a6813d173a2e7c38c89250dfa49dc1e192791ba616fc37b86f9113e4434877928f0e461c848f5847508de35a449c893b1f523ef40a681510a8a424c876534d8dfa348c5e3809b1a762e2c9a6871c9dbf267c37e91e70e3e3b7c04d81930e2e4ae487c4edf8e32249476f50eda1da0a948ae8cf4a1db335c82890ed0e3945768ae8e8c9dbf244c823892f0e2e063476f92aa9eab1c7c38c84050bae3d5461d4fc5933e479c6918bc705f2244c38b9169031a064c38d89730dfa0ba47d58fc5267a1bf48b2871ca67b221c66c90ef19ba47ac828916f0b9a1bec95c933d173a35849a28d05256e48b48d9821d1fd6462c6a0897d20120ec44c98dd31312262c492819b009a0de413e8be120ae45c45f98ba71e5d4cf64438cd903262f1c7d582e90576341499e871c9f8b1bf438991650e39348e6918fc5133e479c5f78cd7113e063438d85cf19b2222422a897312be221c9a382f922d2353438b8bef191a064466c88870dfa4ae404d82e923a1353638f933708fe353404d818d0e361c5c0f181930322262477090290336067484d90b1232600bc89f91f0a137026c62a8d050e3a0b5465e8d9a9a9b264c4be896719b610146a6909a9a47064c0c890270e393b7e66c88871112335c44f818d0e3645a422a933708fe173c20287231d6f110c8dbc691094144fe89f8e5a9f8b4d0c5f78cd91112335c44f91691f8a115499b4fc597de33642df8888987b16fc21886eb25693db68b4818d1a82436c7b64bef92261c5c87791eb20a22fbc4928dd31ad24c0c7de9341268630f444f920b20163f148db8b831d6e36fc813871c9d6f0f0c7de8fa90dfa02648018c5d0b9a443439187210862340c282922d1d6e11b423a84d724fe40ec67c8edea36f43bc69d91eb20a2244c5f789251ba630f444f920b1b7e2e2c37e809b269a1c7261ed0ef23d641444898bef124a374c6b48717268e1bf461e91b7047a1c728dbcd3b046e1c7261ecfbd26064d049a18dbf187a34ec1e18c5d0e4646dc14b87211a46345c38e51b79c3e46dc15d515d9e364572691cf230e3e101489b8d22a36f03648db4c3d8a0a45a45c383c3187a49dc3894c3d8136341c38e51fd9e46348e6cc8d229b7f2e145c68d3a97df2fbc38b871d231208dc69d4bef97de1c5c38990b11a761c745c68b8b0e261c5c37e809b1b7d2fbe87791eb20a2063438d85cd12e60be438b91690a0a2fbc5d98d611e12029c4cf92b721b234ec8f3897d171a0a844c989892052066c38e9027197a47f25f7cbef0dfa1c5c95c81910e3a495e8c49256a1f3064492a871c97df43bc8f5818d268e244c38b8bef1a8e43bc8f590510e3617344b9845521f21bdc37c82e90e461c7c2218daf080a12845f585e7187a39e474486271ff943e6877845523d6414428285cd22d2))) (q (ReplayFast.packedGroup 6 0x415c8cc4c3b8e3a31646758c3a97df3364804891298770b5461d4ba7a4ea47da912c92524492fce7fb91f6a2e349bc8ce9057a2f2291a888c89d1daa457a722ccc50f0e39126fcc71d06b237e26f9c71d04fe37ca6fcc71d04fe08446fc519ba3f63a2c66e4f758e3e2e345c58fab1ee9459e17b91669c9306ac7244cd999b2483c8cd911122dd2f863918443206139ae0d681af1cd546ce65f8fdf847a34147ef52b78e2a39ac0628455095635929a2c50509f63cc438c533d99d630ee01a8e42a55748e467291e722bb359c6de50f98e2a22748119044a1db483c7c18cd69f7b47dc7c18ed49ad31c843758e84a49b17046af50938cbe4a0c849514ba2961c5a6d0d2151d7d388638f8e211b423152639cc730cda19a462d4f0d8766063478650318e461a4487a4feda2de47da665cccb1ef936f64b991f69ae30cac3be83269f8b42246d186012315335e66b920f2336444493a52b3922249d2912d125125e466c804891324e94ab638b89111c3a4ab27a5ccdd23f6244c70e8f4b1221333e6679224994f33845fa8ee524f2329a6ead1251ba94676530919ca30329848c0519994c24662775ca5f2301437686e8eea97b34374526503fa07e3baa914d03f1499339e4ca8ce6a3cf26548f34c8f991e25aa7bccc8f12d933366478ccc9e033c044b54bf59e0225b2670cf011999407680e8ce09dab407476a4cdda03a25a266cccd919b93b7666c8edc99af335c66e52e1a5c21c8a80cd0190e3d2ff65fe8bf4988331043914f379e6e1c726dfcdbf0e49471e8e38f7899c7351c671532785ee4c9a8b1c23d22c54c562af9314a083410491452d3a5364b4a60ecc1d0e25308e611872297bb2f745ec83330659447e88f87189f4f050c7d34eef9dde1c92990c2e9264138ce71987249fbf0be47ef4bf997ee2fe2877c6fb0e493b0609d8ec09acb359438a4e8f88763a3a628cb8718a14c3e053930ea63b2e1498e4f738ab63dca66fca2917814d3639290bb1b7d2e7e391865d0bca356a967d2cf113d48967729224994f48546535225a44a329a5e0cbc11226411c7808b9f269a267c66f4b9f973e267c66f534d9782244c8238f01269a43bc66b889f19b2222466d85d7199a3b944b592b312bd2f065e08fc51e02323c8238edd124e24944888cd719b2227c44e8889133e35c427784550ba2170466f85b70e4636f44af8ccf1fda15942b38d1b9d6a11f48c24fed8e3625d46b38ee29b7b11542e085d109de1c8c34891890b6e15842af8dbd1b3217a47f64ebd8c063af2864d0c90e31449666b8edc9d7b100475e4fc5933e337c7e286fb20ed2f0638f8bc1133e337c6b88ccd269a3f145cf8ee512d6257c37d8725224a173c39285572566222466c8edd1a3643bc818891120123d8c1e18d61189a4932892c715113e459466b90ef224a40c26b8cf01191e411c76e89271226335c66c889f113a22246b887250dfa459293cc71b12e6383465c4c418e42310432e8e8c9be708446f94b9f92ea1c6c6668d671dc54d36666896d1dc9420684090149edb1c5444f900b1ba92f065e0899f19bd3ace15f924799261c8a5e0cbc1199a3f14772896b12be359c7718975248e3acc5e08ccd1f8a3b944b58d671dc625d44af896d1f2e1c6480490ef19ae336444f8f6d1111491e9238cd719b2227c444926b8b9e4aca759cbc1199a3f14772896b1ace3b8c4ba895f208e3b744888cd719b23e5c44f88890e323db62eb92b297833c046479047178224927e2c9730e3633347718ee51c1a257c4b552479dba3c0466689111a3625b4772899f19bd329639082971e55410e7d683751afd3b060908ec09d9f3b3c8214f0f95ce3bdc85a8c211e1d308e3308c232535325638c8c9519023292905c35b1ea20d5a629c5c918a548ee6a386791d970b5411d82be9ecf3d9c7655043a55e410a69fc23b1a0d4b365c58b831a764b3270ccf9718a9380e85092331c0637325dcd095177238627d9c18d1f65491638a90fb2489354639286370dde35427e9ce15007238f272fc7b10b6d42b638a83ff0ba23242747c42f0b361984747510385ee093410491029b5b36b43894e5996022c0c358834b127224ec9818ff7201a1c5c2a48f4b9f8e1c6290dd21b1e964812870d0e10e49346639283a305f2063468c518f8b7e10c48c74f7998ae13147bc4f0d874e0f041848392a33f48148cf91791e1936ee6dd87209dbf457c6e9d303226247c2795c72105b63caa91fc7211b7634ea5e0cf971221444e10e9112989b1c4c03992de98a32e2c6284c4f832634ec628c20d1f01314e6298c51189e313429b912118d9338e2218e889d3708ec1e083569f4f0c547d3511fa23e1ed474d508f916a22cc850908f19c533ce2d481cb0e353cde1b48721042a39c41678f3719e62f0275fca3f0e3e3bac77891cd207d46de1088c589b770b6c90c4fb59f6a17044894fb58b7e1c7468d86fb0e4a170466d8fb519b2221c66b889d090a11cc23f872301361c5c16a8dbb0e3e174475a91b70e3610fc75f91850dfa318481392b9254936ee282871f0ba21e3415187231d6a46dc37e871b087e06348c28c611a0a409c8c482bf2192036c6788dbaa30b1c7c8ec8d9923093ed668d8cd9110e1bec3928cd7113a3ed43c6871d0dfa2f1a7dad2b91a36335c44e82e919b2221c37d87251f6a346c66b889d05d2) (q (ReplayFast.packedGroup 6 0x3cf65c78b91228147568ea904ea43328a49b14d519e3e3542656d1d5209f1bec392511da23a413a6fbca85151148fe390819119da48fa8ead1d5031a1c6c6fb91d50e2e13ec38985bd193a440438e82d50352068c6564df7a3aa1c4c6fb871f1f2e48640cb8f3ca433486438e52dd97ea4b749845219a4321bf46fb871f0e4608c4389803919be1c6c7068f9723aa222476e8e0b0df62ce49bc8bb31eb6327486c85bd122633645fa92dd2612378c5398297227241c466a91eb192e37841738bc51c4642441b1934aa6f31c4c11881911a0d4d2e0b9934a9bc71c7c5428e0f147e348c9ba8b0f154e28a46f14df78e3a37dc90c536196022c0c5e1901f0d5e3f9289cc36d227137de8ea818d0e3a1c8c38d86fb23aa45a43898df11bee4d842e7844318c24de40d492df1eb632747538d409bef1c4c16a803923aa37dc38a4ea78ad633f29bcc2a31a0a409c7a14f87a19a2ce47c34cff861233fa79ecf3322263cf28ead1d526f21c7475387170b7a134436584fb2092306c8298e3f181a32cc66083f51bb23f4c3918f2326c2369c2af8d0d1852393a7e9c7a30e2e13ec2de84d10e261b2c7e98c1b05aa327437d872326c249a4735901724fa0a94897910b24fd3f7e16a8d051fbd3a9e37e8ea70e3a1c4c7a4871f04623e5c16a8d051d764b5a944c8890e2649d466889272512489a753c71d0dfa47549bc87131be23a9c38d872326c231848d9927b1e863d6c37d909e9d4f1c4c38e93790dfa47543d183fb00720b546f885570b9e1c8c9b084430df631847538f39204d3a9e93d8f431eb634147538d0919fa4c4c7be51d58e2a1c748ea91891eda1c6c6e880871e660ecc37d90bb1d4d475638b85bd09a21b2c27d8c1b23a93db6389871d0dfa0b5438a872326f21bec59c8e0b22ca1c7c78e88891dba3db444f90ed17ea2a1451e8cdf14523f1c9ba899f161e3dcc8d789271faa47ec6ff9215207e45449bd912b07ee4ac462b8ef518c24a1c8d991d6a6f7222438986fd0e3a1c548b2871f0e464de478e8f73235e249c7ea86fb0dee1be49bd8a290dfa1c74389871522ca28f44cf88891dba3db444f90ed17ea3f1c8fd8dff242a454466f903f26ea2c3c59c855726f21c8c7058a850e3e1bac71e9085122628c42de84d1268e3bd49438a55199630442b94e3d94521bf438e87130e2a459451e889f11123b747b690ed17ea49e48e8915119be40fc9ba8b0f133e00e459c937905aa1c8c7058a850e3e026c8058cdd210a28c49a38ef51c7a4d945298a550c0e18bc60890fd0dd6340c6f585b9256943f66ad863b1cd649f2943d1fb250e4d963899165147a291c5428aa726ca48145468a9f219a320c8bb90a9153643f4544537b8e2a462438982d526f64ddc1518f32a1fb29e487e8a7298231c4c04d8c7925bd3dce38e86fd26ea2c3c3898715133e3f1c39193790df62ce47058a8522ca28f438f88891dba3db444f90ed20162a9c66f8a290c723dcc60a8c1122560ff49998ef1124e244c91b8bfd146248545ec9347148e4d9477a9205151a2a7c8668c8322ee42a454d8a8914f243f45394f738e2a1bf438e918918be3ccc38982d50e4611049bc86391ee610ac01c91650e3e026c37585b3256a340c94d8e6b26494dee8c490bb1a1538f604d8d471d82495a8ead05323aa38f2660c7170b7a134436584fb20a633048805105a20a1c526ebd0851bad4cce36593329cc34c049134cc1981a33046594f298e3a00e416d82151e521e0c73051d5981a475465953798e420be437d916aa4331c8414b871305b63d2403d92190e263d8496f5377861a0c3c7ef537586ea0c246a64c9d8aae4272999c5bd09f64cca6f1ca311de2353c8a88de31dea2a3464e53619e3a4d826a6c13f1a994dce17c914726dd4dc60c683b30df63bba9b7c37506b23a6a7efcfdf25ad4db68c48d04974f1c5c4888fc9174d4dae91c93509d4b467c53c513b925e43b25d6d1690ac645aa7cecf9d2521414e38b852320a54bee12383c125f539c61d08297042a0b3c74a823d046e39c45d6534ba69644ec7524d49971a2e2c8138d48a6d348148c052f3a5e6389263bc3b105da31da9b3cfc91b994d969378eeb14e648149068a47046228f29b1ca3126ad4a2e627924aa65347ec9948cdc9c033aec7005171a42a40fc8a88d4f1e1e45c49378a3114a62954842928b0c523fdc8fd53618802473a9afcfdf1a0d4d768da8c56a3c324e449d817f23c14d6e8fd9238a043377c8cf4f4f8e2e3d3c81052f38a9a4bca9acc9731d994d5e5ec9170998333041fa4e958e4208541d08e94a427484c3924d878e362e3c6c353559daa457c514871d23923a8c6ee51679b26459a8cdc9250e324894822919aa6a7227c8c94de3a4de378c8ce53519ace33929a7c95f25554d2e1d883af0e5d2ec690d871c999301ec6644d53a142413a7fed27912be40d2914ca312451480639282bb1e76480492551918742464268bc7251a7634da89fd1691a6d477627791dca32745bc8fb915f147a1c7c8e4908f1bb93b165c28f3d1d8942c65198ddea64f09040a49326a20b173c8824ea19f2a3e5c38b52d986f2013417492d8992b052c2838718a11b3a7c8468c951d41426e11d92a4a3a3267c90a4eb18e2e04fc1af8eb0991b2c043578b029a9b0d7c74d4bed97da1c74707871ea283450438e5347a562) (ReplayFast.packedGroup 6 0x1c5438e82d50136413c73880392312078c88d8f8117120a8c03992c70786031406592569f0331447c08de1210139c68c887150e3a1c5c37d889f122228a43918e0b0786413c17c83a325d22ce48928cd717ea49e48b28a3d0e3e337c55387231e6e39c45428b0f14e6267c90a9171207e454493a8d4f124e3c3c6d7928c9ce3026c8868d49847a352279bd3732135464637d8cbf209e1c841d0829705f249f48c8871d1e6e0da47385191997e1c8437d82f923221c6c5d687170b7a42748868297074249f438e823d046e34ea907c5e9200937566ea920ea487490c8ac504fa09e0f0c8a59371209d452e82783c30e36452c935914b0dfa430c38e803905aa1c6c2df8557213a413c38a91891e92078c6828d0724ae409c963807324e1452e38e914b21863e5c8278cbf0df61bf465691131fbe4d32656d14b197e1bf465682310e46413c5e3871521863e5c38d85cf23aa027c6b08c9d192643642de8dfb054234146f0917ca3ab452c65f86fd0462413c8618f971e92341a8a5d14b0e361bec83b4fdf861a0c3c7ef514b8e3a1c8c38f914b0d2232fc8ea8557195a1bdc74a8f1d0dd6430c82782d5007236dc8618cbf0e3e475437e91cf209d36de5f38db70b6643ec264926903c6405c68a910b097215cc9868e909b7f353c77b51cf85aa3d2462691cea297430c37e8cbf209e452c16a871ca2971c7438a80391e923ce48e7d02723ad3d6e0f08e68a2270c3488951d58e46026c6b08c9d263616fc8ea4e958e3a413c390829705a201ec74a4db78e2a110c71450c3a09e0f0c37d90c3209e0be469a50c38dfa430c38d8db70e463d6c31d91cf0df21bdc38b85bd0d96134427d8c1b0dd61c6c96a85572296413c17c8dbf0e2a173c614871b0b9e110c38b85bd18360d246198c49214a311c6818c3f0d1245cc6b64c298d52178c62d8f7d18524a428e7c7170b7a155c84e84fb2202413c34c869b0e3a0b548b282310e2a0afc22185cf239e351c6075173a2e63e726dfd04f22ca1c727adc7170b7a155c84e8f7b05aa1c72861d04f0e420f0c8278db721861c6c14b86fb0dfa493c0508f5b222636fa861d04f1b6e1c5c2de8557213a1bf49274db79b6e0be48274db79b6e1bec83b4db78e36155c38b871f0d9616f426884fb18361c8c65f8db70dd63c748618f230d22110c6228431217e3d3c2b98ce91b4e39ec8a44c458b9e1c8c221871f0d221c5c2de86cb09a213ec60d86eb25aa3c742ab909d220238546568c4521f61c7471382d5202d430e6db86eb0e361c5c36585bd09a213ec60d91010e46430c7128431090e30f45e28ce89c4b1c5c2de86cb09a213ec60d8db70e361bac96a86f90dee32fc2ab871f22961c8c6568e25124e1b5c2e685210a763f749488f9d0bce332c3438e789cf716049894c458e3e1a4434d926918b6178c2f386a9188a39ec3e08e789c4b1c6c65f87231b6e430c53987170d9616f426884fb1836452c37b86f91c4a1bf4553871d26961c6c7068911208e227c66b8bf524f225cc38a888923a233847718ee7201633744cf908521ba353c90c8ef70e2e16f436584d109f6306c37592d50aae427437d8b39147a440470a8b0f05aa2a145468a9f219a320c8bb90a915362a2453c921b1d9a4c047e48c5b1af2405a861c6fd197e1c5c2de8557213a1bec827910d1ed2064c0c890c29b6f1bf437c86f7197e1c5c2de871b0aae427438f86cb09a213ec60d8723209e1c8416882971b6e0b046a38ba321b63d6422185cf19fa3df466585e719ee3a24332930c9eb31c6c65f904f0e421bf438b85bd0aae427488686fb1eb13896712854b25e53d6638e8715047a35225d1ccbf209e1bec6a1534ba6960f048274e7b8e3e1a4473d534ba09e0bfc9a5837517463d6495d914706363fca95dc18d25753d661ba83b3024a3d64127824d257634147e88ec4a5770dd45d183b3063a0e4a750cea1048e4c1c18992baa6971c6c1e286fd269631ec38a92fb0e423e547118716a5f7413c16885cf048e1c8c14b910d058a35849358cad192531ee12383c501360ba463d87211f2a1c5c97d904ea6971bf41e2871b0e3e4d2c8c7934b0e3e443c38e518f8e42463c38e82d504761c8c38a8f230dd60f146b08463057a4dcc6a88724a31f1c8437587150b9e1c8c2218691263644146b28cad08f211f42408c3d231e2f166818bc4a21f1c6c38a87230dfa0f1411d910f1ac211842318cef221a3c7a887d31b195a16fc827823b0aae42748874f1f85361c943778f1f1c654d2e9a5871ca5ab302496a534b8dfa0f1484d9373209d3e7638d85571f394d5651e871f14521c748c98fc926a9424638a846517cd388e97d904ea6c30fec2528eb6991b094c13e4df78e4a0be47a48d052515335695c86fd19a938465738b390e4a29ec5478a9f219a419c7088ae9215237dc54d51918e4a0a5c8c8506d89f241b25e1cbc3191a32a49b04bf397e6457a77ecefd262d2f162f18db4a0af227c822511d9f9244c488e501ba036390a775ceeb20ae460264bc8b5097a22ca89ccbc3191a1cc2708c3c31c21471611b91c49a270e8c89a8d129a93352468b51c580720da410691c49fa30c5c7e852998b9e4a626f1c97d19ba39848fd521b9466291c90d4bb387464ba289ac3a3226933ce4c58cf313114de65cc8b972281300e6008c0317d9302e6048c0b17d9))))) (q (q (q (ReplayFast.packedGroup 6 0x1c8c81683c117522a1438c926705fe382c1d18ae7147a257c4438bef12ce3b7478090351dca249437e8aa7260a34c469a92e914e625cc4be8af51b861bec392902d07820bfc1ac83a31f5e483c38c87130e461c7c86486fb0e4a40b41e08ba924ce1bf49828a73150a2a9c7058ae707460bfc6988af5110e3b744af8f0117de267c6679035242a3c146a78ef5216a3c0c4b38d3512e625f49748a291f8a3e6c8669161160e3d6c7eb8ae921562a2453c8faf068a31441ac91690326313c7a88033261e460c8d18fcf1a5d370e38b89111c3a47748b7915d1b9647dc7738f051a9e3bd485a8f031b8648647cd90cd22c22c1c7ad8fd715d242ac5448a79240a291c5148a309b87267c8f3520f8e4a3aa493e833122863a6a5d4d02d0df61c9438d83a3175140b638e92b912be221c5f786fb0e261c7c39190c90dfa40b4542871924ce2c3c76e8f0115ea3524539896720ee25cc4be872507460be49748d31154e382c5739035133e333c90a8f051a9e3e1c5148fc5947a1c7c90a9151243249bc6728cf31b9540b637d90770e3534be44f8d2ea2bb32dc8ae8ce69fdb1c5c4888e1d1fd9379e6f38a78a3c71c6436b84f3223d3cde79b91e2a44f489c9544f81913e1c544af92051a5e3cf460191f0a44f41146728e17992e385a8b3c359214248cc8db9166a51342849198d129a7328f438f921b240a423c7675193910e45bc4b9895f23ee1c6c51e8713232633cc7d88bed23924a5694a8c0521a1478e49291e30e3133c690c8f86a1931bec39087190a0a1c4c86486fd0e421bec38e92b91a91432638a84550ba21c8c38f871521921c9414b871924ce362c38d8cf1078634e26a4c7251a92483296ec3351f4d3c3e8208e17225134be51e8a2917de259c4be8ce51462291c38f89250e324814697908f2089478e8f192a722bd4b0e4af8e59203e47dc79bd15322bd4dae6998caea2eb4aa48ba936b1d16407274bca291bb93d566cc8f549b9b373476a4ea1880641b28bad35125512f268558bc9214645d4788524fa466468a868c95f22be385c76752a992e625f438d8ce525524aaa5f7cedd17dd4d1e94993469f570bf41bc8f4d1f5643426f3d21b0e393f6e5878fdaa56f4d8c7c34fa18bae3e82636c5cb18d9415680b8cc720a932a66548c5a9f073e0c66c4df7961e376a800c2d51ef53d6e6f28c9c9f8747dc6a98fbc993b3b6c64e508395ea3c1c78590831a593b0657a8a8524323e6c8668c8314f22a24760514d94f24334544914ca16742cc7755347a1664d1a760d0ab1f4a34c4760514da1564532841cd3121053b067818fdaa29b2b9c8a651918dfa46427c1cf83267d327676c8d2c98e32a2460191f29bab335c7c18dd4a29b2ba48a64f879dea3e6c85a8f869fb73c2c5838fdb1a59420e8418ed89fb7376c76c514d95ce45347ed8ddb1db234b46388e719a62419a827cae922993c16514903e98df2a6c6375067a0ce3c128a6d06715f538b65478aa09df32a3477c4ee3951a2a82670cce11dc53b966708ee4999b33347724f0b96723c2a76dcb391db53b6659c8ed898f331e4716528ba5161c9296acc0125a948d65c19234a1ff43fc39250938cb6424a6a1cd430e494ca666b932898ef0efc63b4cc999921c8296cc23125b14cae17b932aa0db116c83651dda3ba1c6280eccdd20393e9e0c88fa697f3180c5fc50f3997e43ca66eccd919b946468c886fb0e49476670a91d8a323464437d9076a3231c748c88f31229a3e5c118904f06d20b5417c8c750e3639c42de83c3193a451415e8c351a0e042c7608121070a0e0c9358fc3262e421c7ad5191a3223cc2645c50f08c6180c64551918e3e453401c82d50e4639c438d84430b9e46442de83c30df6327480086fb0786453482791891bed400680081e31dde06a495b500189f616f4348871b0886173c2ab90db19fa30ac7b890312626165c2ce85e918b60fec7c99001248a379c26286f9096a3e267c4851ea29b1c7416a8e710e361c5c1e185bd193a453411882bf1ef61c8c8c8924f14e63a845878a851c1e3a5c79b889d19be1bec59c8e0b154e413c17c92c31e1e0de417c826904d60cdc090902b1a093c3e51f8ef11a9e3c3c9378eef1222335c82387170e36173c2ab8e0d0e464b74949899f24d64214444928919ba47ec7e49226a29b3a5c79b8e710e361c5c37d85bd193a0f0c16a914d05423bbc38f87230e36110c2e78d3b006206a40d192b6a29b0af48a6823d046e34ea74bcf3705aa1c8c8c88e710e361c5c2de8c9d078613ec22185cf0aae436c6158f711d3e165c2ce8e970e3e3dec118863b057e351c7c78e371f26400432d8da50df23e2274bc6910e2e16f422185cf20624c4c2f48c5b1f26491480084c51d2d3cde37d83c31e6e3bbc738871b0e2e1bec79b85bd193a3e04150926b1a7606a40d1902c9f030f0c17c8d409e6f413c738871b078646448b2871f1e6e2c3c17c87230d2228a45428a3d19be1bec59c8911208e110c2e785571c162a9c86d8cfd18563dc49898f7d17da3e048b2871f08861a4438b83c321b64c4c2ab85cf19fa3df41fd859d0b2e13ec2de8f23070a3f142db86f908c6483c35a8f891b8639da7c0cef122d629cc6a78f0f24de45449b0888919b22fd493c899f24294d862e7845526c1483e86d8cfd21ea4c4c9078f7c9ce339c437d90769ce3) (q (ReplayFast.packedGroup 6 0xbe422a8379197e1ee497f8e311a861c8c02591691d3a436c22190cf03b2423267ec725052e38c46a1916919f937e6389872508aa1c5c2e09077052e1c6c2e784fb1a563a747184ec99d921bec3924ec98e42480638a920f07861bec37e82f90e3e3dd4174829725fe029c90051bd92be244466c89670e2e40746688e16a01f08c48c492e29f77313c019836908aa313c7dd813d2305385e672902912be4aac672915322393eee8b4818d266e1c6a927cedd12be3c0481a8cb9249e3752932d1f724c945068a090af039a3eea673c95f113e335c4b3897312fa1c6c4438edd1e0240d438a8713196e339c70b8ed4a467257c44f8cd712ce25f438a88871f3233948f38c6b234648cc76a4e3b9baa259a91cc95f247245727ccccd712ce221c389897d19ca479c6798dcc97ab249c5d351b7a36e044c5ea8d70a4cb227c38a88870e2644a470b9264a41f4ae49074dc39e023b926b5cdf11ad5483e9078dc31f5e1c6438986fb1a8a1c6c2e6872505ee0dcc7cc82471a6e3fbc8b48193249a482c38b520f8df6351438c920f0e36175c6e18faf06e61c9439087130a0a115471d835b0e4a0bfc123900f028a450c945871c9c771c5c2e08d5f1d3a38c477790db0e361c8c22182a50e26115438b85c123861c642eb82ff0d821ae435d906920f6091c15182a1214e340c8918d631c6e31fc2f28d4725ca38ec8de8beb18b637c47648c9118ce37e478b8e20975f45a40c68dfca41f483c38e5167a4fa463474e520f8dfa1c6437d8faf150a1c843918e0b14e6351438d889f0e2a25cc90788871dba257c7808bef206a3b947738967124a370c39283a305fe4ba48b39045175e38744cf92ab21ba353c77a932b046634c45738aa7216a2bd47818e011b2a244494a8a3326ae3e6c8669161160e3d6c7eb8ae921562a2453c8bb11452377a700cf3b1c012ebe6e186fb1f5e1c5c392835b05fe091c807814522864a2c38e4bb78d6e36926cac11502aa36547a88bb7175d384690f8e109b87370c37d87130e3a40b46f6902d1f5e1c7437d8fb09bdb1c5422a87190b9a141439282970e4a0e8c6f6927d0e2e170474e4fb18e4a08c437e920ca05b40b437e8fb0a05b257c4438bef12ce40b44b9897d0e261c8c6e187211c1629cc76e8f01206a3b945148ee91f5e1c7470787190df62c3c57392671a6a28fc6988ce71de22a148a88d4f24de2bd47c386fd154d3ec681687230e4229cc6e186fb161e2b9c5538af51a622a144af888717de259c4b9897d1c163b7478090351dca28a47748faf0e3a383c38c85050e26267c90a903f1a9e3e1c937936322a24aa467291e7147e17048ee8fb11fda1b5c88f8c5b244e179c44f8be123f2160c7e7502d8df635126e1c71b0df635166a287249bbb257c8e493791e7a45048d18ddc9fdb24947f687189a6b221c69a87129bbb42846ee50f9910e43e43894ded875237b2954c95f17de259c49287190e2e244c8b792a8a52b257c443916f23ee4a5438951b1a362316a7d7c71d2572221c76e895f1e022fbc81a8ee50e323ebc38b8e1d124a24448b78967247245747738f050e3e370c8ee84ef205a1c4c6e4872324ce43248da85cd1c161bec39286fd1eaa352444f8a73150a353c77a8ed3061237a44b991f714523c3c8684ed3910e3b744af8f0117de40d477287191f5e1c5c70e8925122245bc4b3923922ba3b9c38f902d0e46370c37d871324ce432437e8d4914e646d47aa889f154e37247058b0f14523b4c820923323e244a468591f69da73c146a78a851dea28f438f895f1d8228c490d8a47240a3cf484790771da543465428d4914e6227c5538e0b24323e6c8668c83133e28f45188a4715ea221c8b7895f12e647dc86891931a7229ec78990ab1f4a3c1c7514de99a061c640c68de9207a437c8d38c5b0d021a0c21d929b0dda1bc42c4936a9a1741dc4b94ed3a3e23b4a7d7c7130e3e432437d902d0e46370c7d78d0b0e32499c8da8f55113e3ee44cf92269f7340b4389871f0e46432437d87191b863ebc7dc835f0e4a0c241e08e311dde450c8ca92dd1d353ee6816871f0e46432478e8faf0e32370c2e6871322d21afc7dc924d1e8e40ea7dcc7230e32370c2e687130e3e432437d902d1f5e342c28286d722d23ee4392899f1c16499c1e086fd150a4c145398973236a3d5444f920f24323e6c4438edd12be3c045f790351dca3b9c7828d4f1dea2a9c8668c8315ea28f4492891324b6486c53c8a8921563e947838a291d4742ac51e871f1a622c1c7ad8fd715d63c5478891931d464722685c7190e4a0c241e0818d1a1640e48cad267236a17342828f1d0476450c1508d051c3e31748ca8fe69f5f4ae46e187190e261c8c38f9267219246d47aa889f1f5e3bb44cf922792be221c5f7896712e625f44928719244e1c4a776c6fb0e321c4c391871f1b86499c86486fd1f5e46d47aa889f12e6483c6a48a73110e3b744af8f0117de40d47728a291dd2259c4be8eed1a9e2a9c5878e0b24323bdc4cf8f80a41f257c4438bef12ce25f476e8f01206a1c4c65b8ce71c2e46a27c0ca3d145228c45238edd12be3c045f79035242a3e047604faf8df641da7aac7190a0a1c7c36b84550d2244dc7aa4dc38e361bec83b4d358e2a227481191a899e3353c678502d8e321414816871c9753447c7c8502d8e261c7c86486fb0e4a) (ReplayFast.packedGroup 6 0x2a9c7058a8514e646ec57a871d15ce34c417c83a31a8a4ba46d790851b9643746a78ef5216a3c0c64e8b0f192a28f490c8f9b219a45845838f5b1fae2ba48558a8914f248145238a29146132766988ae7154e1c843918e0b150a29cc57a92191f0d481e17c92c11a8208346e38333240d36363908d030dd6437c6c6927e992b46ec38e8713192a393287bccf9207643da8edcaa71a622c1c5428f5b1e22476c7eb4ce78e361bec83b4d81a3760be438e87131b024a22655c7170e421b2c3758caa99eb08448cb51bb8df61c92655c721086232ac8dd8cf49ad7257c38c88871dba249c7c18967113a43e46b551c19e3a4702972c715180e30248128bd11f824b942ba8ce69d0b0ffc64f4e819d023a126c0ce031b0232aa78cc3f91e3146368f78ecca1d317fc30185cd218e43a47d74dd59baa2fba758ceb118b14d1e51e9346a65345bc9944c95827e1c6464a85bf251e091c8c64ddb9462291c9028ec0a3433e9478391a11bb53cde79b88870e261c5444e90231da9376e6ed92b9193935ae9a78fc7237946866988b06a107135c6ab4f13a4823be48668c8315ea3c4c7d2908297d71c542e7845518d62fac8d093211ad541868308c01258549964af889f124e499438c4f19894a3c6473f52d999ba25f29b7cef31a0546368a1918ca4db221c5f78713233647ec45a88b3214212ec9044f139e2649b2920d2411c593be65428ef8a5334a6438a532f922633744af9175265d3b7e4af891112e63b5438d87171dbe4982673cdf12341483e389920f0e3a1bec3928ce70e2e0da4628936f08aa4b648b4818d0326313c38d8de10066460c99b52d9a5b21bec6e652d98e26483c96c871d0df6339c9b78723249e110c34885cf19164d8439283a3078638c414b872105f241dc5f1524f8e4a1c5c1e1924f0e494dbe37d87250e3a339c38b920f0e2a38049b74bbf822a0e8c5df91b7230d4dbe37d872507861c7437d872519ce1c5c9078715249f4db47184ce78e461c4c37d872519ce17040c6871b22d248cc37d872507861bf4927523388aa4cda700d189189d493e37d871d0e2a35243908e0b14e62a9c907872519ce2a14698818d12e6493c4438edd12be370c4cf92151dce2b9c700937326da2c3c488923321ba353c57a92191f0d380637d872519ce063438e87151a921c847058a73154e483c96c82f9150a0e8c9748d3112e6493c4438edd12be370c4cf92151dce227c0c98191204e2b9c6a08e01147a3c146a78af5145245449b78b0f1f0e3f14937897d211e38ea9b7c2f906b24dbc95f820d17ba3a0a673c6fb19ce373683b871a99cf1c8c67386fb0e4a37341e192d90d221bec39283a305f2110c3898ebd20ee173c9b08be299cf1c8c37d872507861bec69b8a7320ee483c38e87250e2a38c49b6891119ce25cc92788871dba257c6e18ee71b9a1bf44cf923321ba353c5539373161e382c5428d3115ce2bd495b536d9e924db26e6c72505f21c841e1916aa56f28a495b5355910e227487c8fbca3871c4c22a85c123852e965d29354a25332f462a5367910e4d9a5f1c71b26464c9471a8be31f1d4d9e8de90a112be221c4888cd912ce1c5c955936718124472932d2651812454c8948911110e1c4c5d38dcca6cf257c443891119b2259c38b8713237a4d9c9554ff588aa173c7fa51319dba257c780891119b240d44b38717247232dc88e90a120394996488888722de257c66c896712fa1c5c44f9265260644c488e91f1172e3f0c8945265910e45bc4af8cd912ce25f4932524f913e1c544438edd12be3c0438990351972493c6ea8cf323d94b6690787130e3a1bec96c8ec9197e1c941d182f9022a35c47a48c5106d21c7c7dd8e311dde0a8c68283331bc2012c91a82b31c713b2696c8713241e3b2438e86fb20ee1c6c2e789730e3e08c422a872505f2267c81183a31c1e28fc57388871dba257c780871712223e542e084fb19b22c3c8e18e9d1a56480437e8967206a333c75791670e462a145398aa712fa485477890db054a382c2218d4f1dea42d464c8d4705d2344444e906b1f323b5490c8fcd22be384264ccae70e261c7c83b871b08aa1c5c37e8aa7150a1c8c70585cf046213ec2e08d2b23863e54587899f1a622e3c8f88ce524322bd47c352d98e3a1bec39283a305f24ba438f920f0e2a4b6408a836918a23d2464c918905d2387c68e8c4f17714b6637d872505f2483c38e8ec90e3e267c38a87231c162a1444f83a325d2383c51f8ae7110e3b744af8f010e2e24447ca8cd9161e40d466792151de241dc11892f125b20ba44b992cb234648cc85092931daa4ac48af8ef5202228cc7758f9b1dfe1c9465f86fd19aa2a9c539914c9c731c7c11883791c723eac0258f6506492e3e5c78b912595331638f821d045e3312764d20f0e3e3b24021872107520de437d872505f23fbc9188717022a3d246b7813d1bc234ec87f80751d5e0ef41df913317ae054c690931706660a247224d6fa41e3b245c78b9324621c5c79681150e421c7c7f786fb0e4a0be465f920125fe43646b78e5aa4631bec39087130b82480639290770e361c4c65f92011a6e11548b493369d933b24390871f241e1c4c37d92311a8637e2918d20f0e423b2437d87250752364c6fc92310236485c97c871b0b9e1c8c22192b919f9350e39090770e36173c39282971fde))) (q (ReplayFast.packedGroup 6 0x4aa63918e0b150a221c76e895f1e022fbc6678ef11a9e3bd481a921512ce249438992a91bb6385c6858c972386415a685d1f119ca342c4be4f5b8e3e3dd47ad52e38e3a41bc38f88871dba257c780928f0e421c8c7058e0f147e29cc8dd8719124e3dd47c18967206a3d6c38b891122de1bf47ca8aa7161e267c66792151de2353c5148e17950a3bd46ed8e1725c625f27adcf490dfa403a7ebcaf515d62bdc5848fd71eb54b8e83b8972a6231c7c118830906e64c440a291430286462c971821d1fd6094c88b52a99dba257c7808bef206a48545428ccf1de2353c77a8ddb20ee4aa29abc309260d4a3e1e191baa4db184c6bf51b1a3621c82837c7130e421c8c37e86fb20de41dc4b9871d23760be41d192e91a62483c57386f707862a9c67386f9236a382c542926d09f617045398af5110e3b744cf926b113e4db438c892517de478c8ee8e1d251e2fd47fe8ca71a06380c22d92152336421486e8d4f26ae483c3898721086246ec1d182f915ce13ec2e08a7315ea1c7492e8c51022a3c6c6b88f87054a3fec74686e90ada15c4340847108d634cc6298f889f0f0be46988aa7249635040c98331243239945878f86a6af24447668a3326ae3e1c58786c10d7e1ae48e386350bd23a4c7ec905d24fe11a4692536da41e1c4c673926b113e267c83b8d3115ce2a9c3908e0b09f6170453991bb15ea221c76e871d26da244466c8bf51ffa329c90a905126e62c3c6c0908521ba353c7c38a2926c5414683b88871dba1c748dd936d122233645fa8ffd242a483c65383a305f234c45738aa715ea492c79d8d410326069c1d890271ae2462c1a0833305a6414479a8dc7227a28a466e8b0f207e42146784d8192221c748dd82f907464ba49078887265233746c08926a6db0be48c4936d2515420e8418c56a0df1c843918f1d0e26339c8da926d20de1c643898ce724da1c843918f1d0df646ec1e1871d218a42fc9b691bb0e3a462490350c5a3761c74862902126e62c3a810c71319ce49b43908723236a3c748378927110e1c748dd90c526da24448b782a5133e3b747c18bf512be40d490a8ccf0dee1be47058a850b8229cc81087210e463c7436586fb23760f0c38986fd154e46d47058a8509f6170453991690aca16d48538d99238230741f6906d113e3404617936721ba353c77a8eef21b6308c7c88bed0c2a28a451e8ddaa04348cc44f936721ba353c77a9021223a0ecc0c686fb23760f0c77750218df61c8439186fd154e382c5428a7315ea28cc9ab8f9b219a320c8d090ab151229e45149020a17f155c39084310b821bac2688573187a1b2c8da84fb220242fc8028da718ae3df46818d570bc636d42be847124593af62e084551d7a429c99b511d92221c8c443871312e6447476f92950dda22d445984bf1aed44764b98911110e3b7c94a88b52142308c88e50c5933e221c76e871319ce49b43908723236a3c7483789271f062fd44af9035242a333c4b386fb23760f0c37e8aa71c162a142e08a7315ea1c74862830904764dd47ca83751a82462c4888a3d1e0a31dc1d983af05a645bc6a789731dea25f470b92191f36433464191e1078645a492551e1a466227c8f0921b14f22a248558fa51e0e0e8c718932706b2476c69d9103041a371c199832f0226066c4c48ba4a18b1c4c673926d0e421c8c8da8f1d20de46ec17c90c4a3c325cc488888723c141be27d85c10b9a41bc6af845b2076369c841506f8b6a41bc85350c5a3760f0c37d8d41076625cc58788871dba257c780899f0e261c8439186fd154e382c542926d0b82339c539871d124e3e0c7fe8967199e48544be90c50eba02940538faf22d2064469d9233204e32f444f918b24ca029c8dd92070e394996488926521ba353c77a8c8d147a3b0490d92951aa63b7a7d7d1bb07861bec92550c5a3760f0c37d8d41076625cc4af88871dba249c7c1896712fa267c7808ffd242a333c1d783b10e261c8439186fd154e382c542926d0b82339c539871d1bde0ba451e8f051a9e3bd486291690322064c9199027113e462c1698faf1222499476091e1243543168dd83c30df6492a8f0d29523c23b7a7d7d1bb1f5e1c72994c88726521c4a936d1bb078646ec37d87170e3a49b49b69189240d32361bc804d191a43127d7d18926da481a646c21d191949b68dd926d0df61c5c38e8faf21d239348a18145240d43a667387170e4649b49078faf0e261c8437e82e90e3a46d438c90e90dae46ec37d899f1e3a322492d80a7269e418c1529206a0c7339c936899f0e261c8c39086fd241e3c748da8c8923761bec38c86d721d23ebc174925b1ac2029c38e82310b9a2a9c54290df20c63fa48c58d0518c2315c5fc8403235a35fc6d9847b0906316c2db843b0aee334a92dc7130e461c84907871d1f5e08c45538a85237646ac8aa9063269f1a9435186c2a0c71c847058a73110e244c66c8edd17ea257c6679035242a1c4c9078719145240fc6a78ef5161e24948b785cd12ce2bd486f9063234a4d3c51893631f36433464191a121562a2453c90211a8a496c22a8405225a3ada936d1bb07861bec38b91bb0e3a49b49b69189240d49b639187b90e2616fc67387210e324a3c9368f1d17b549b64438edd122633645fa87170e26339c935889f0e3224948b7926d1bfe3b944cf92151dce1c8c39086fd0df6) (q (ReplayFast.packedGroup 6 0x33763898f750e2a34a42eb8c7d264249348b48e3098fb1c4c7ba871508aa1c4c7ba871524d6267c4af8f750e2a1c4c3908723237631f454282a105461bf45538d290bae40bc4438edd204622746ea8bf512263374668871724ce28fc7058a7326421c748e08e0f15ea48549978ccf1d7e4b6c5ec836920ee25cc7de8f3722be378477d4c7d8e263dd438a926b110e3b743898f750e2a408c44e8dd517ea244c66e8ee51a521c5c4af91c12642175c39187210e3a08c481786fd18fa302480e8ee724ce3afc8dd91df154e334451f8e0b14e6383c57a899f265e48646df8e31031a25cc7de8a8517b2457c79b8ee120523cb417392ca9813301c6048f6b236243ac1624c7d8e2646ec7ba91c1264234a4391871d0e2a1c8411886fd150a18e431a8c7d154e175c4438edd204622746ea8bf512263374668871724ce28fc7058a731c1e3b9457a899f24d648544af932f1dce3afc96d8bd906d20e8c83b8115240e459c4b9803321b23cbc79b4d298e263dd438a8d2924d6483a910d26f244134a63898f7523821c8439186f91a5228fc37e8aa70e2a115422185cf266a43e438b91c30b821bdc542871d0462382c4438edd204622746ea8bf51222337438c8379124e29cc9908e0f1dca2bd44cf926b245648544af8d6b1dce437496d8bd91d9e3b7c7e48d770af616145f586e718e61ab47fb52619e0e3f6a87cc71d1eea1c5438987210e4646ec8ef8a850e321bf45538e0b124e43e44439023113a375476e8bf51f8e47ec53993212382383c7728af50b9e11543dc86f9133e49ac90a895f1ad63b9c86e92db1a5228fc5ec92611226170474e90771dde25cc1d88fbd1e5a457a5e1c443178644e480f85a319a52f665ec926f1f36433464191f523e62a2485593609a531c5422a84430b9e4cd48da8d651a524c6c25386ed0c16185c819928123fd4d867d28f071e164d846964d298e2a110c694861120614076668901d22ba4a9c65b5321878646ea796c3790e3a08c47ba87150e2626246798ee120524b245f592cb18b23cb49908043006e12ac72b52618e32249c93053619db234c46fb52619f8e49827a5c95f1e9646f28e0c71f1eea1c4c8e092670e4547068dd91c126c20f0438e87131eea1c5438c93750e2e44fe2e784550b8213ec89f85b6a3831c7c7ba87132382499c39152779eea1c54389850524ed470638c87210e3a4d848dd93750e2e1c7c7ba87150e26173c22a85c109f616dc2b285570ace483c8e08722a6c31c7c3898f7526c2499c39152219e063e6c78590cd1a5a45846fb8ed89e330fbc78c4b8b970e2e2c9104f839dba3e0c5f7513ba44a449489d4de59612379276dcb071db537de5838df69deb2bac57b4bd994662f62785cb0f1e153b5e5878ed6a5634ac477a5199a3323bd266eccdd1bfd47ee8fd8dfea33f467c8c05205a40a29ea7a5cf4b22e94cbe99787169f433e8438a4fbd9f7a46a28e2d1c50e393d2e6ea8f4aa6c31bec7ba87130e2a49ac3898f750e2a408c9b0899f1ad54d867ba872326c2221c76e889d0e261c548118dd517ea249c8228f4b1bfe353c98493469a9f46ec6a786fd1eea1c54391895f154e221c76e889d0e26408c6ea8bf5124e41147a58dff0e322c3c51e8af50e3a4d541e191baa6ab34dc8b4818d2612267c4b9929324664d542e0871712263f1c957921b21663be4920895f147a3a5c7708a291bb9490653d92411e26433453a8c832342382c8558a851511353e7ba872326c21c4c38a902314e6353c77b899f1ad54d864438edd113a1c4c38a90231baa2fd449390451e9637fc38c871f1dca339c9b08ff524713bde38991bb1eea1c5438f86fd0e461c849078f1d0786382c5398aa7110e3b7444e90231baa2fd449390451e9637fc38c8b0f147a1c744cf8ebd242a1c5c48992191f8e498477b921b1d81339e7738f04a26348546678f04a47348e49818fc723e244c27bac6fb1ee93d467a88e4c9eeb3dd438e8ce70dfa3522673c3c323753dd637d8f7519ce4b8c3918713133e49ac37e889f187a41bc3898ce70e464b8c7ba8c3d0e2e1bf49478a8526d941be38c892515ea34c45538ae70e421c8c7058a8514e641bc4438edd1eea244466c8bf50e2e4ca46ff8ee5242a3b9c75f8d4f1dea42d47818e1d23760be4971928f19ce1c7438983a31a8a4ba44b990851b5e380c76692192022487c7cd8f11247a43346378f1522c23f5a61ec71709f61c8461e92f5217e0fbc31a8d8c9eeb1bec38e871319ce4b8c7ba87190e4241bc38f86fd04620ba494785570b9a16fc2828f09235646ec8aa8d8906d20be46988ae724d6227c4cf88871dba2fbc5fa9311161e2a9c3918e0b150a29cc57a9077251249e4653919b145248546eb4d898e4210c46c493489eeb46ec94786fd0e3a41bc38f8f751e92403a6c4c7210dd63622971c6fb251e4b8c37e900d133e1c748dd906f251e3d6c37e9311161e339c3908aa70e3e4bc47078a3f14e628a4954500d910e3b744af8f01255a40d44b387171c3a2a9c38e906f25e2483c3908ce714e61c4c6e4899f23e2483c80687231c162a1451f871d0e3e383c4438edd12be370c5148ee91de2353c77a891123762bd490a915124de3e6c8668c831e06342c5879357124a45bc9558fcd14f22a248558fa51fae3c54788921f22be41dc4b98fec9a172a1477a8d0b1bb5) (ReplayFast.packedGroup 6 0x4334766904f111242ac2368a8924fe302c8f953258e3e4634391871d0e2a026c3c6933d05fe1bec15082d51b720a9438b85bd23221c6483b83a30e3636bc2ab91e3217244bc7c8927f264a03ac2368d3b0352399a872c6fb1b72463437e87231c160a5c5398a290e3a337c4cf9191124a244482387190e2e387499f8f79113e49d48fd9215207e2a1496d878d154e0a9438a900b0b7a28f42828d3122021b2c26890e51956306c44492371dc63a1c5399047267e3de493a91fb242a28a491b9363147a3f2c38e8af505f238b493090ab151241dc9ac90969d0f1c8c6818e150e3e1bac04d871d06b208ec99e8e81085e316c743912f21b6347c38d4caba3221c6428291010e2e16f46554db99b721bec3924db98e420a5c8c650978e360ecc38e91f314a6295484b8db9031a391c6d88ea9010a361c0f98d9ea31b46344cf8d192322249438e86fd05aa4a941189159113a4d4493c921514521c6c706871912e61c548e6891324d622248b792251bc63394914871719be40fc5538e0f24a21c8c5428daf26f22bd470592b11dae346438e86fd05aa4a94118871b239a3ca438b4ed794e64d8c7cd90cd19063b5c54287231c1638344cf8ce514524d8c7cd87151e4649ac444889d0e3a08c45538719217a1bec95c8f7b058a35846a38e85193e33e45cf928526053b5e5738d3122c23c0c6fb8ed71a5a1bec76c518d8df61c929bcd2a50e421bf468c871b0e3a08c416a91cd1e521c5a928c71d1a321c6c95286fd04620b548e6871700720d7c1e08e411ef6494404f80a11b2247147324ea592e61c6c8f98ea526f2302c8c652a58e461c7468c92a51e5608f411b871b1f460be437d92b925813cae795871ca54b1c7c8c887191a321c6c2e6871d0dae1bf416a92a50e2a44dc95c82bd1ac2362c39152a58e3a4ae495251cd8aae16f484e91cc9a331bec68c51a58e3e1b5c20291fca4c736fc93190b5219a32a678191611e1637dc975ced91a5b4ae46964efd83c2055c77e51cda5720af28fad1f5216247348f950f7a1ee39a299ecd470d163b2a7edd2d517d93c1653992151dce3c1496d92191f3647dc8af8de71a623f6a655c48719554b5626885bd25a9422e1d982f921164cf49754fe59fca32a28f2c89d122247947664ef38e3214e477951e5916a22cc85091e4a6071c9449287191a620da493090ab151242c47669303234a47bc6338cf4a3cb03fc6894cfb86d2039467a8cfaa6df1c642eb907b26dd31c629e8e98a4db18549364ee394e64d8c7e58a730e423e6c7718c711b094bae84592eaa5b32fbc4928719208a4b62745c89f244a249438c8fd525b34b6474591e49bc7378c7d491e4a4432b9c5f68d312441398691289250e321c5c4888e1d24ea47925d3c89d122249d45d38e6099c735cc6714de3913a335c6f187149cc3227438a91f71cc23ef2949ca3d252646625f9d37918163cf45f94dd399ca374c9ad4ccd991e33326decf831ef14d4689d8f78a6b74d6c9a88dbd23cd3cf69bc8f3d234538b65398de7151238b49509261a19a3e9493052a194e64a826b3c9750e36359c67051fda3fa1c7a7fbcff71d2d466651e91991ce328a47e54e859d0a1c5264fc715193e0ffc8634fdba19a2a2464190ab1e063e947ed4bc9a5b23392858d0b11d49301e5398de715123b8c866904f25434a846038bc89bcf28f46f3504f95ce413a950ca730e4242ac9508bc9947a2f2438f504fa09e39c47858d2d1db234c46fb5083a15642c47528a88a383470438d86fb20ed467e514919ea4c3320c93052038e2e3f749018c5a9c5738ac62d51c18df647026d3cda72105470638e91c119ba46ec18493211eea1c54389920f19621c642ab9276a41f483c98f8f6920e244fc0c98b9ca63f4c8466e8cb10e321c4c7ba87150b9e11548dd91c10e3a4c7c8b48193249a1c5c7268f51228608745c5531f8e3a47043898f7519624c8466e91bb06124c7c119837323061c6438a84550b9e49342b287210e4646d481786bb0d821afc83d90692106340c67c85e121323fec2f283ad18b64c9497251838e3a47049908cdd23761c5c72691431c612e767a8871699631c748e08cdd23760c249908f750e2a1c4c64d93070e2e44fc3904de5960a379266eccdd26423dd438a8713227e3dd438a871308aa47048dd932119ba1c7483886fd1a6e45a499b8d17046232c45ce871700660da48c14d29a0ee3ff266ec7131eea1c5466e926b241d33767ba87150e26115466e5083a14e420a66ec6fd154e3dd438a87130e421c8c8dd8cdd150a0a9469485d7205e110c99a8c7d0d9613cc9338a3f1c1629cc990871d2382383c4438edd204622746ea8bf515ea267c935924d236a257c37c86f722d240d46678bc3242a3bc496d90df0dee1be48da87150bae4934221933509462f4485685ab0b4615e48538da70e6240943688c371b81437e86f91bb150a221c76e87131eea1c54811889d1baa2fd44af8ccf1de24b6c81a921515ea31746828a2922a249bc7cd90cd19063c0c7858d2d1db237dc7d290ab20ee2a244b991f31eee3f2c8f391bd1e9234d286fd0a71b4e178486f86e71a6628a48a8926f1f3643346418f031e1634b476c8df71f4a42ac83b8eef0d4e2a244b983b123e63ddc7e591e719ca34d465091bb0e3a477c79650dfa1be316c26682f9074641dc35493251859)))) (q (q (ReplayFast.packedGroup 6 0x1c6439085051b3a173499e93750e321734184850507821bf469f81e300720d7c8e9823b05aa2e1c050814522c6399415f8c850dae3ab473e837117e2061497b8e63209639240b2533da67a1c640f191431a0a1b5c7d38f26a67b426c99e82bc9b3b41dc38d4ff18e461c941e0871f1b2e1c5c7f88725074649f27f8c725054a0f0469b872109f64dcc7f88d4498f3159c63c8d9d266d429e20090a7184a30ac62d4fbf9f7e1c9282ad0d920a94cf66b08f6e9b2f1a446cb933c9d3f47cc8f4d1e90e45309638d8715086e309474f51e9950a382c8f44c7185aa415262ad2cd1e92315283ac7150e3641d43914be997d239ca970c7230e2a11949704d659a8e1a2c6fd51eb970a2e1c12791eaa6874d0c38b4c25984a359288cd0fb2232315a69fd1c117062e2404f8d3e9ab30c241ac8d129f4f1c647d38d59190231c291fc7250e4248fc7b452e18e361c5461592e0a5cf06249735087868a421c82a4fb38746436c7d98bcaa0ff0e9c14b90db20fe2f2e803871a9c9703947254bcd86e60c245e6810717960e046c152f7828a00bc97b9002990b0f041ad82ff06ae3eb408a83a303c61c64642901522f614f47568e991be2320482f8fa718a9417e0a280a120054d0e0f1813f0e3a4d0c087905ea6871c749a18eb099db1c846768dba999312c42518e6897d32fa46644e078e3a0b5462a90270062381a772d19112be227489d8f771dca479c7e38ba6a2f31a341fc84430941349e38c85cd0882349c6bf4ba9a3ce33949778ed49d5729cc90a8a3d1e0a3cf45ec50938e2a1c8c2219245214e3e3a83cd07921264dba70dc2a50c663dea5ffc71b17fe386a618c2d5243935ee2f48be0a43b1a4490e90e2a53f1c8c221929f1af638da7b3c2ff048e3d9a6a5c71b0e3213546a58c311d553f8686d86ef1ddd351638c8d451dde1c6c86d85cd1fc22ea2731c2d51cc6035c37e82bea33b49bc8ce91791ce144c681a9130a32346448e04bcf979e3832975c4b9202d328e78090351972328c99f4e0d97a606c2772c89d0e2a257c9ad8ce5208a4bbe67992ee99c333847728e0d12be3c025e4d0a120522f2288dc09b22354b361d192cc9f7f0bfc9254edba2c23b6c7df92ea98271c5438c83f918263242982d3050df61c92982caf50e3a4c14707918d19be28a48c889250e32267c3c682a505460a8414b8723150a1c845398e0b23fa1c5444e86fd26a22a9c6de871b12e649e46d78e0d24d64854444903f25b639847a88d5f0e3a00e453987211c1628a466f903f25b61c5493588890aae38348c886fd154e2274982823115ea383c4cf86eb0df639f451f915124de0da46988f9b2422498478d90ab151247cc7e58ce525b24a140f1865d1aba3a042b7909c9abf2b9c69890b51e061bec7858d2d1db237dc8b090cd1f3649bc9b1915119ca28fc96c8691225e4a12730d18d150a0a5c53987230e42382c514871d19be267c8c8892523fa22749a88dbd24f2485481f92db0e2a1c6c93588890aae383438c8daf12e61bf455385d1054a1e34982823105aa2bd438b8e611c3a16f437d8d5f19ca42742319363057e3e6c6a390cd1906419c38b87230e2a110c79185d10a0a440437590c71f264b545cf8c5aa0cf2b9c69882f922c2419c76d8d2d1db237dc6f283591f7e47948414e7d8e321b5c78e8f529b7b1bec83b51fda31a1e3438e93050dfa2f1a982d305232247f48c68dbd0e2a1c6438f86d70a0a39f48d24dbd8e361bec83b53058df61c928fed1fd0df61c928fed1fd0e3a28f438f918d19be28a48c889250e32267c57a92b90dfa1bec37b86f9154e0a5c3918a850e4229cc70593050e3636bc2e68dbd24d648b49a4889f08da2b9c91293511d1e34a45f692151de2454496d90b5244136f63908e0b14e6402c8fe871d19be28a48c88925133e22246de9279242a40fc96d8ca9147a267c8c889251b7a49e490a91510e321c6c2e685571c1a36bc4b987211c1629cc38f8f9b1dc649bc6728a5314aa300c6058bed1d1618bc93f8f710dda3f92654d0cd190632a47058a290e3a337c4cf9191124a22246de9279242a40fc96d87190e3617346d7809b201647f46dc8a3d0e3e141485e8f1d1a6249848558a891d4a1014221869121f649647138e689d4b1bac38d8e0d12e646444928719133e227c7458ce51f963a948f98fdb12254d2678e9348a60b1bec83b4ca995ce34c465451fda1de47f49828722a3fb464438c91fd0e361c7c36b8505231a1c5473e91a50df61c928d2c7150e3e0a5c39187211ede118c8d25305a31a4c1439082a50612464438c91fd0e3617342ab871d1b720d7c01c871f0dae14146d792b90dfa1b0460b82d522863d7411d809b1d36340c78d91b9267a0dbc1b8912f1ab63e447c6931518b63df493f8c7f0bd2436c6a592a318ce10bc075904d1ad239a41a3831f18ea3bf47098e50a60b1c7437e93049ef33b6c975cde525d547f637d90769b73464438c871f0dae14148c687170b7a36e437d84050e4a0a5c391872120ee1c6c2ab90b91cfa118c8fe4db99b721bec3924db99b7228a438e8cdf133e46444928911208e1c6438b8e1d267e3de444f927523f6485481f8715201616f451e871f231a1bf4553878d052e1c8c5428a731c164b6c37d90e515ce42d499290770e3625cc6d78e0d0aae478c85c8e6119ca3f2c9b18ee3180e) (q (ReplayFast.packedGroup 6 0x339c8518a8521c23ddc67292930e461be48e0871d05aa28f403b911b0dfa34c457a90a1172a3f2c92f916903224da45298a5522da372c3178c2b0dda3ecc8908d071cce1bdc07c87311aea152c6365369a08e3c0465c921522a22a145538ca526d23e6c93091e923e6481453991c9241a444292fc2f9150a470489383a30dfa2a9c69890a3194a497c757916b24960ec45398bb526c62ef47cd81df24c242bc74f4f3f8e4613ec65284551d7a170479f50e18e461c5c27d8911194a33647da888908aa3af479fcf3f0bd23f845f04e31a1b62f8288dd11b03260644813871ca237446c8e28717194a470495c8723088638c487082a3176a0abc38e8231204e30c438f930518c24c743a783a31fc2043487a81b5212a17a475e90fb1ebe31e48ec511ba0ee1c6a718d2b91c6147168e2871522361c726fbcae71bed3ece5da92b91f6548ce2e09232a38b32d41d191c10e3a0b548e0930503c601dc38e8039268a471408a910920b63d0438d9169018a39b42e7909d0b82488a88dd1c10072078c16a911aa493382c9245109822a078c884905a9d673a7c93052639f9647cc90c9262a427063490982a324f9491e9238eb3176a37ea7bcc71923634704798871c9f6b33647da88889bef34c46fb4edb95ce34c476d5119a2321c52967d16f259e49d2869c9110e2e33648b790d2994b32d4652871ca1e343c47854be98e4201ec1d3829705a22fa26e4cdc9236141f61d9812320f93a767d28f111e2a3bd2832c71703c604248324f3f831a3cfc74e4ef59dea34c47bc4ce399c639ca792c3c123823c9484d91651a223fc2869cf771ba52e265c48297074e0f040c890d298a347048c8918918a23152845d1c121161c727b3c3c11ecd4d7e9af91c099db2e1c5c68cec97a705440a78bd31c253a4674891c099f7038c67d4c7198e21c4a643cc871b4d386e70d90c099ff3d2467f512785c2449a5ffcbf717fd392e72587129fe33fc48e0505f849e417a85bd0b72381329665291c09e770c1c37d8f3aa3eb47d46f34c7598ea4702670cce11acd438615290e09ff31c543488ff91ca638a2818c60f0c2235fa9b9d3730e39368681a8ccf1b4143be4c49029253a066c5c990369eff45147bf4bb5976a0a8465a4bb5976a0a5c8774bb5996a3f768e08f610e3a4ce46b082b91fba470404d8bb501423ccc81882b1056e472c777512786ca07a48934eefa60a04341d18eef1b060ec480d81b3015a390c9648365224d406e05781df03d2406a818c7230e2a110c2e78c610e421c7c348931b08023f8483b90310bd2424a7a5c9250e3241147a54df7a2c23c2e7818f0b1bee3b646965141a38231d48e5810903c60e8c777931d076245027eed0ef054247040c88f609a2306446825339854a43826ceccb50e46110c1b9923b054a367438b93391f2a1c64277823b1f82344487a8e371fba31fc9b7860f1826026c1598e5d17cd304e99c8d9d0e2e3e546098cb504761c8c22182a51c6e4ce46ce87171f2a1c642778d111f823f749b786b721ea183c63f837324763d8c2ab82a30542173416a8fff18b60ba48ad9319222e3c648bc8e2101d630645e690551b4948ee65a8d9d0e2e4ce47ca8f630aae159439182a50e3213bc2e682d50476358491d867d0b62456c61a8715088643ec5cf8f930e461c5c7ca87150886474c38c84ef0b9a14d47f1907b06e6312c87a86b718fe38fc661811725922f7a7c9cc4b253e3f046818fdd1f262edc7794bdf8746360a7b1cf63196a08ec35c85b30e460b5433e915b0e2a110c6b0923b054a367438b93391f2a1c6427785cd17be312c94f8fc11a22340c7ee8f931b49304e38c84ef0b9a1aec83d4c4b9fc21c8a7b1d339196a1c8c1508d9d0e2e3e5438c84ef0b9a3d8c2db90d9189616ec609809b05663d847f08373267232d4391871508860a9411d90790cba358c9698c7f179a4c746755079996a1c8c38a84431b3a1c5c99c8f950e3217342778f6f17be0a947ff869520f20dcc38a82a50476358c9698c7f050a2f3480c86bb18ce38aa609c2d50476351c65a8723054a367438b93391f2a1c6427785cd05aa08ec7f086bb20f6304c37e915a98271c8c6098c2697bf1aec83d4d479a8e19dc15f53398e420a5c99c4d9d9b3a2f7c99c82a31ea136766ce8c9b0e32173401c835f0476078c08a8fa10542341415191430a0a4bb48328fad1f4d367637e82d504762e0c5c3905f01424bb413682bea6eb249c38c919112be323a982d30523813b6637d8ed89f7f1bec39283c11f7d3fc637d8ff09c831bec7df523f8df648fa76dc6fb1db5351637d8d449d571bec75552638df6498a7bcc6fb1ef13c1637d8f049c5b1bec71652618df64982910c6fb24412f6637d8bd89faf1bec7eb4f0b8df63c2a6a4c6fb1a91345e37d8d16a4271bec9094eef8df63bba93ec6fb24f94bfe37d92fea4971bec9254e318df638c2960c6fb258134de37d8d36a3971bec8e5525f8df6497a83bc6fb20ed3e8637d8724a2d71bec8b550d38df6434a768c6fb1da1350637d8d409aab1bec6aa4eaf8df63aba848c6ef0e49324e38b8f950e32436c38a91bf0886324c33e90911f4237c487a8c7f1a79324e7ca87190e2a46fc22185cf1ef60b1487a8d6118fe324c7b78df11a793fc639283c104760b5438f8ff10dfa0d7c01c8e4106124dd469b925f0e46) (ReplayFast.packedGroup 6 0x3b7c39085cd0782141438e823b1fe245a40c8819321b21bf40f186d71a0e3b2c62e8b8720be05147328df1190a39f478e9043019a349c26b90f6a1b31c747f8916907821c7c8e087231b2e08ec16a8505260a257c4928c8f0e364a5c57a8edf0e42382c5398a850b9a25cc687899f0e2e244470e91dd208e328c804921522622e5c96d92191f3643642e0924d1cbe11d49678aa7057a47dc8669339190644bc94e915f1bce47a47d28f071b923b6a86cc7230e3e3b7c3908e0b150a267c4928d0f12e64c144af8911208e328c90a8a730e3a3fc48b4871720122e5c90c8f9b191e44c496d8e1d03220f048e08d9704760b54282871b252e2bd44448fed21b219f45538d07057a3b2c86680312672320c80b912f253a352c8af900b1c96038c0678de71f6e227c8f48f031d2d4366982895f12e622247f687230e3e3b7c3908e0b150a267c4928d0f1222411c651921514e61c747f891690e2e40245cb92191f36323c89892db1c3a064411d91c105aa1c6c94b8af507823dbc86c8e4b222a468c7db915f1bce2a2465d8c831e0628a437e8aa71a0e3b2c8f480311f4a3bd480b8f15019e4d4c78852979ac24a5a74bce971d392e5e4af89731eee244438d85cd133e374c86992cf249a2222687c7231a1e2e4c5cb8d590e39491e6b08759248d343e38e8d0f07821bf469f91c105aa426c38f8f7b014236446a08be917322e5c6759165048e0dcc65e83b31cca324c38d4d0fa1361c7c37e91c122ca1c545cc8b9719d6091c6878719078234f4682930b1a220dcc10d907d1986363c38d923b17cd34f61e0909b0e3e2e641238b9719d6086c69e8b9b2655426e68786fd23823b7c390871d2136459473e8b82a1371c7468787190a0a1bf463583c11fe2352c38e86fd23820f0484d82a11fe2064469f83591c0d352e38c818d0e3617348b491c105aa1c547b78443080a35846a58d9300623fe2702c913208e1c5c492871917de4cfc9128e051111343e18483751a1e3f74126824f06120f0473a8d052581343e6878be51be93f765c98b971fba4d0c5c2830923822fa437e83c11a82436c7a28d650e3631ac2e78d7b23160b5438e518b857a462c6b09105214e2f9a7a2c7151e4a1c727eecd590e394cee44f923311114d0e5c28edf26861c6c8e08be91e3a4cec2e784430d220a847ee8c6b1e8a1bf4792871c9e8b1c7416a8ff11a2231747a280311be24a649348ff8a6771bf438a8f250e394d0e8e08be9172e3e549a14b85a3822fa47b3871e970741dc38d4edf8e3a470437e82971dbe2e0c5c28b8725724cea76fd2b91dbe3d3438c86d7074e1bf414b91c105a2484c68b918b0e36318c7a987229dbf08dc11e92b91a2d4bbe44e871522be4bbc76f51eb8dfa0f0414b91c105a247ac5c4918b049a0bfc97f4b898e2a0a5c1e091c123d60b441d3807b17123b4486d8f0d24fa1c6c391916903263d5c2e78eb9088630ac79092fd1ac244146128c5b2626179c6714f4d852e47047a686fd07820c248f5923f260e4bfc106871f062608e45c68b8705aa0f0437e8d051fe2462c7418d41031a1c5463f90db17c21c6a7a6c6fd23820a5c7a692b91f15353618983771f2a353438b50d9a1b2078c85c871698872e1c5c28b83034a06846214d938322064c9294d7b9af61c8a7a6d1c119ce32946b080a1013e026c7a687151b264704050809f1e9a2e3c63291c10136028404f8f4d194a441c65a4b8f8e3e0de41188043050a2e3c66282b505664b026c9cd931f660de438f8cb520ee441c38d872307f64c6a7d9d1c101361c54050809f1e9a32947d98c59023641dc38d833b22520cf262cd1c10142027c6738c59196a41dc38d8bb51e664ae479d4fb38e3e470465a90770e364ae475d51078e2a358483b83a30e361c8c98d85cf08861a448838fb3184a4c4c96851078e4645a42b385651d5e441c718512998fe38c2799d0271e6644a2673ccb50dfa339c38a92b92382026c38e82d5260a39bc14b8a731452459451e899f238a2444823889f19ae2fd44af9035242a4544542902922621c7c553871709f6428c6338b95194a399c83b89731eee33949498fcb233a3e6c8668ec715ea34c46fb8e2d24c21b2c8af91e923e6300c6058dcb24062f52737cf3b057a409c0c98e6e9ccf32d498283a3238201dc37e871d05aa339c38a809b2572038c73390a112e60724973935ea143339c38a86fd196a470438e9165147a28a4850889f260a47144cf8889237a3f2c488904719ae2fd44af913125720b5454290a3206a4854949809b01c6331c0ef8dad22a2449c8148ed522be467c8a782e505da37148e0871d150a45945148aa715ea3524716514f954e470416a8a8522ca28f404d82bf229e09445398a5315ea2f62673ccb519ce41dc38d4ce79452339a75dc2f901422ed475d92c099cf41dc8e28911208e339c37e91c10e3a459444e8cd717ea3ff44b98ce1133e48547738e0f22364ae486b8a73150a40a45538d3115ea1c5c8518ca5207e4b6c5e4888924d63cfc4af8a3f1eee4544672926f1f963e6c7594bc9913a2a143919029238a244485090a3194a2f2490c8f9b219a498476391e91bee42c48f9915f1f963b5451f895f232239f286bc29705a2435c79d92d699cf4ae451491c50e2e1c7c17c8f3f111240a483b89731222411c982895f1e0232e4670899f242a))) (q (q (ReplayFast.packedGroup 6 0x3c048788ffd2262339490a92db131233cc8a990b5033a06649109151144e0b546cd4d239ef2417c95c8d23124e249495692b91a4624948d88f7922d241dc38d9233113e2ecc38e52ad91124ab4700871c9a4746c483b871b0e3e44ec7c1889f1e7e22228d8d30512be244c8238f0123623de46918d3115ea2b9c38f91bf19ce1c8c70290f09ef346fc7bc8d3105f22bd49828ae720ee25cc38d871f12be339c4cf91c10e464d6c83b871b0e3e0be498283a31d5e1c8c37c90db2382417c04d8f791a622bd4573897312be32944cf8c8f194a0be41d18eaf0e46436c8e0905f013641dc9ba92b926462f8444f8bb30e394dd686d905f1a622bd4573907712e61c6c982895f0e3e32944cf892726ea4acc44f8d7b19da35ec75e4ced99da222487890d318a21c72647c719124a47748f186d70b9a323c68192b90dee4c8c6a28be125361a1c44f92251eee43c4672898b1c1215fc29d8e98a6b71c5c48991b11c0a078c08a90470e3224947bb8f010b9a43c4672915324124d6c93a871d113e2efc1b48bbb22fd2ece982895f224a3c0438f91bf194a1c8c7058a8520be0be457a8ae720ee25cc76f8a730dfa2a9c4cf8bb318a2244466b8ffd22623ddc96d90b51bee43347cd8a291f892f8638d85cd0e3e1b5c3918be11af61a442218bff080a179c7e090fb0942389c96284d522461c7460f82d518f2432a959d375124e417c6988af515ce41dc4b9871b260a257c4cf913b1eee1c748788dd318a24aca82fcd3105f22bd498283a315ce41dc4b9871b12be1c7c652899f23821c5444e91251e02417c9a2871ca0bf3abc86d905f1af61c644938ced236243c475e88891dc93de628284fb1ef14d1683b871b0e2a0be438f8ca50e461a449a28d61220a441a9a2d0770e361c54982872308861c7c34891bf194a382c54281910326409c17c8bb323824d1416a9169113a0e8c76f8a730dfa2a9c673899f2572494c98980311a9646c491988891886405c81b8b9317423e7c7a18ae712be3b74780891119b240d490a8ccf237a437496d90b515ea34c4785916124323082676c92719b644ec7c1889f1d7a2222878d1bf194a1c8c7058a850e3e3b7c539930512be1bf4553899f226240d496d9215216a486487851bfa0ee1c748df8719238233b438d91bf0e322a14391919112be4dd449389731a1e0f044cf91c11c163e5438f8ff11dbe1bf46cb91690eea064c5398af5154e3c9467f83090e2a227438b8911088648cc892913b24ea222465191311eee3f0c6e9921525b64bbc90c8de71f36433464191e91f4a3c1c7eb8f151e224c4c94e8c691fed33b63908ced052e47ac38f92bd1a763efa989c723225e4c4c99c90069f2b08ec1e091c11f2a353438b90651ec21bf47cb8d06a37f1c6c1e08723237e35048b48fe09a8346fc18483c121b6350415082a321b2091c1b9920b0e3a1c8c7398e0b216e29cc542899f20fe2494982895f191e1c6c86c91bf21b61eac9368911208e1c5c70e933f1b424b6c68789731946485451f8b97259e4d6c90c8f9b23821bf455390cd190647dc1e08af5178e1c54919888925de47d48f48fa51e0e3f5c78a921f1e212e5e38d85cd172e1c8c8e086fd237e0c241e090db1a822ed486c82470a0a1bb437887ab20fe1aec37b8e991fda1c5c9268d330e3a0b547b18bc71a8e344438a8e2f00624baa7f6c3090782436c6a082a105460dcc123920a972f46fc18483c121b6350415082a321b2091c1b9920b21b21c8c38d91bf0782436c982907f1ce61eac936899f0b02262c4b987171c3a257c4928911216e29cc2c186fd208e40245cb8fed259e47dc8af8a85154e382c51f91f523d22bd46478cb9242a48647cd90cd1f4a33347738ebf25b6320c7838fd71e2a487c7884fed8e46382c5428925199a267c6478973197248547738ebf25b628fc90c8f9b154e433464187170e362bd42e6924d11123fb48af91f523d23e947838fd71e2a487c788526d86120f046a08bb5267214148e086fd0dae49b46408c3904d63b2c38e526d8b9a49b48188caf1afe30543918e351ab637f439190910dda1bc414b87210cb6340c37b92829bfb4ae484890db05f235028dfd0d9237e1c5438e91c10dfa45928dfd1bf21b247041e0871b0e4637f48b4871d176a0b5490e8d9c9bfb43648e08dfd24860b5438e5243848e470437e92429bfb1c8c6fe8c8118561c6c8df8bb526722ffc22190d9048e0dcc1e083091ce6470494f91c105aa1c7294fd29f21c6340c87a924520b20e146ce871ca37f1c8c5ff871b0886436412383c11ce617348e091bf1b520f048b48e409b5336a486c91c10dfa3e126d4cda919f24b8483a8d6120021c7285bce7321b2091c391871b0b9a0f048e08297216e1c5422191bf1b5236ac1fc8f8f052e0f0486d8d549f1f2ffc67c8f8f22d234da739c3c10e420a5c73990db1aa939ce86c8721216e1c543918bff07821c6c1238443052e47048df8dab07f236a416883a700f639cc69b9169185635cc71b907321ad41fe86c82470e461c6c1e091c120fe3d9c86c507f8e420a5c85b8715088646fc6d5852720fe2ebc69b507f87820c2483f4dab8b9a47046d592472219436686c86fd26e63c9438e53738e3e43641848edf0e420f0482f90db26e6350282fc7230e361c547b78bff1af643ea86cd1c10e361c8c38f92970612) (ReplayFast.packedGroup 6 0x49269248722a4c346fc37e8aa71a62498266dc72319b64c144af899f1c3a244c83b871712e63ddc8df8ce723823b7444f871d1ac2411c67291e722a648248fb92751e622492823d1bf15ea41dc38f8cdb260a257c4cf8e1d1226411c78091311dbe29cc6528e0b25723b7437e8a8525b6227c7fe92150e2e28f455392191f3643ec492927519c249848f482f914523f2c5e791f3032245025e7d1bf0e3e329483b871b23824c1470e871703c63b7438a809b0e3a2f3c73491b51ac2417c01c92b90dfa0b5487d811506d23954966932d0b9a1b5c3dc8f1d19ce494c8138c5d170e315c8158bd31c0e384c26b8bab1afa3a625e7d1c1260a387438b8edd0e2a026c38e82d520ee1c7c95c91bf0dfa2bd44af8913208e3c0466d8ca51c162a1444f90fb124a49d467081e3007204541b48e55179e3b7c5398aa7133e3ff490a92191f3644c496d926123d2379c0588cfb2602404a5e7c3a30072078c0628bcf19f543ee8e0871d1c3a3cc26b0ce1d23821c7479887189dbb1c7483b871b08861c7c34885cf2572329482f8f1d2382387438b81e30dfa0b5401c8edd1ac2115487d8f391cd23184934902724a60af415f9339019e44bc73e922f1ff13b7638f90770e36329482f8edd238241dc38d85cf0f724ae470e871703c61c7c04d8eb523821bf404d8e1d0e2e46247a48d931a0a494c7618dee9d6b1c6436b84051d6a3a44664912c9dbb39f470e8f312381387695c8e1d20be41dc38d871f194a3b744448ebd1e3a1c8a76ece1d20be41dc38d8ca523821c8c76e871d0e3e1a442e78443080a3c746e98e27252e3af416a90171c2a321c31c8c78990f321c5fb91849dbb387483b871b0e3e46fc652905f0e463c7475e84430d223b7437e8ce723821c64493916f12223d2438e82d500723ce481391d7113a411445a88b301fe0e8c17c83692626465c1088c689ba7118c2308c869dbb2bd46528edd1c161c8a76eca850e3e3b7c5398cdb260a257c4cf8edd1e0244c483b8ffd242a25cc7bb871b1ba648646df91bf147a1bf45538f9b19c249848558a891bce2fcc8f98a291f95338638f8edf14e6336c982895f133e3c0489890771ffa485490c8dbf12e6338482f91bf0dfa2a9c6738e58974f25cc4af8ba725dd38768df8ca5147a4c144af907712e6336c7bb871b133e38746e986fd154e1c7c57a87231c162a1444f91251e023ff490a8edf14e648647cd913125b64ae4698926123d2379c5f991f314523f2a70ed2b91c3a249c38c91c10e2a026c44f86fd24ea244438e81e31e9200e48c482d51a0a494c6c992730581396672c90611d55387695c91bf15ea387438f86d719b641dc982895f113e44947808ffd12e633848e087150136402c82f86cb0e363b7c37e8aa7194a267c725935d124a47748f18d8523fe1c7c83b871b237e392c9ae91e3194a47746c2892523824c140f18af51c3a336c4af889f224a3c047fe897319c21c5404d900b20be3b7c37e8aa7133e1a6434d86bd0e462a1475088891faa3d2c7828ee120d647c463580e518e21c728ffd1ff2112368c2ff860321e61c8c5428d47190e4ce48da912f111241ac7ea8f4b1e09392e8df8af51c3a1c7c4cf8cdb20ee4c144af889f224a3c047fe9215226225cc67091c10e2a402c82f871b1dbe29cc51e86fd154e339c65289111c961a6434d86bd0e462a147058ea125b622248ab91bd1e0a48647558f3d1f36418493091e923e628a47e54e4b922246fc57a8e1d0e3e1b5c4cf8cdb20ee4c144af889f224a3c047fe9215226225cc67091c10e2a026c805905f0d961c6c76f8a73147a1bf45538ce7194a47fc6d185ff0c061c745148723150a321c70592db236a22248ab8e4b237a3edc7e592191e0a3e6c79e8eb2a6bb46fc38f86d70e2a417c36586fd23823d249ae8f4923821c5404d905f0dfa1a6434d8c4d18ae317c92a871ca6bb47fc8448da323ad3136652871f20ee1c6c82f86990d361af43918ea118ba1c7437e91c1189a494a750cea126b9336e82f871f237e1bf48e08cdb227646fc82f8cdb20ee1c6c38f8ca52382173c7c1905f19b641dc38d871f194a3af478e87229f0722247c18cd917de249c48886d7080a078c95c8f790e463c7434884432232370434d90fb1c4e39a438e513b8e2a227c805809b244a44ec66b8dd5124e244444486d70e3a4ae416a91891e92475c929908918be3a849985119994a417c38f8f1d1e9241dc38d86fd238242246d1860323ae44645fd8c869d2341dc38d871f0e461a447484cdba0ee1c6c38f91c11226336c66b8cd90a0a227c44484551f6a3f3c2b285671a361c8a7bcd0770e361c7c8e092970e45417e83b871b20be3de48b491b1267643c48048b91236241dc38d8f7922d24cec878900920be48cc4448cd91222380438e4b91913e335c4888e010e3943c6982895f20ee1c6c7bc916923624cec7808d3115ea2b9c878930512be41dc4b98f7717223de417c83a30e36267c9a08ce5180a1c7477090eea6773b7499d9124972346fc65287231c162a147bc91c120be026c6988af515ce41dc4b9871f1dbe29cc982895f147a1bf45538ce7133e2e445c98d231eee4ae467992b9260a257c83b89731a463ddc5c9872323623de48b48d3105f22bd41d18ae70e361c7c652899f24661a44221888926263b7494e8f0119ca43c2679c89f224a)) (q (ReplayFast.packedGroup 4 0x438c5738e0b1c1e2a9c69890770e3625cc2218f7715ea333c873848108f2129479f8c4120d628fc6d08ce51452498a667cae7237e1bf45538ca52382336c38e87231c162a144cf930512be459444e91251e020b5495c8f7b244a40d490a8ccf11121c5483b89731eee30d463a89111752437496d90b515ea37dc866924914524d8a8efc7170072477c0f18369022a395417c8d131ae24ae40c18f7e986b470438e82d519b61bf41df8c34a28b4ae48e08cdb0e3a08c437e8a7322ca2274892930512be3c0470782d5194a267c7bd9145186a28a48a891c10e3a46fc37e8cdb05aa08c415f8ca50e464594673826f1cfa32948e08cdb0e3a1bf43918f1d14522f0416a8f7b1c162a148b2889d224a4c144af8f010e2a2a9c4cf90770e3625cc57a92251e9240d47bb87171222485475e903f11124b6c5d49363249249848f490b1174e249c6e98f6e9cfb39f4845871aa2a328fc9129035242a4544937924920ee25cc7bb8af5237e32943918e0b150a336c38e8e0f238228a45e08ef125b61bf4553823119ce267c93091e923e63f2c672898913163b846e781d1187643546f94f4985420a8c66d8f492381489615082a30dfa336c8e0871d22ca22749128cd712223d267a48e1898eb1c741b48c7505f2470416a83a303c6045489a90871ae1) (ReplayFast.packedGroup 2 0xcb525721bf466d91c10e3a46fc14b82d520ee3dea8dfd1bf257241de38e8cdb238241dc75d871aa37f336c38e8231237e1bf467391c1228a0e8c61a91df133e4c144af91bf0dfa336c8e0871d22ca22748928f0105aa29cc8a292b91ef6489481a9215194a08c43918e1b0e2a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8000840000010000800000000000000000000a0084000000420000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8000840000010000800000000000000000000a0084000000420000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8000840000010000800000000000000000000a0084000000420000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 58, 86, 91, 101, 103, 187, 204, 230, 235, 251] 0x8000840000010000800000000000000000000a0084000000420000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j3.mp hpred)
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
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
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
    exact (j7.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
