import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x19224444809) (leaf 0x12363f272))) (.fork (.fork (leaf 0xb212423809) (leaf 0xb956b236)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x5602c)) (.fork (leaf 0x14227c4e891) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xf05d9256)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1da3946686d)) (.fork (leaf 0x13225c4a889) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xd85a9248)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x2023e440879)) (.fork (leaf 0x1d62bc5582b) (leaf 0x2b5))) (.fork (.fork (leaf 0xf61d439853) (leaf 0x109e0c416)) (leaf 0x1b634c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1a224447889) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x120890)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xee15c1b817)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0xfedf63ea)) (leaf 0x1b235c4b857)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ba2744d895) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xe3dc024e)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ea3946a8c5)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0x1ee1dc2b837) (leaf 0x114e2226a)) (leaf 0x1fe37c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 2 5 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 18 3 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 11 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 41] (by decide)),(prev h 25 5 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(prev h 22 4 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 14 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 59 [43, 27, 123] (by decide)),(inc h 28 6 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x19a2b44688b) (leaf 0x13c848))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x11e88c)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x14620c11803)) (.fork (leaf 0x14e29451883) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xf85e925a)) (leaf 0x1ba3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1b62744d893) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xdedb624c)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1f636c5d89b)) (leaf 0x1622bc5582f)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1348b8)) (leaf 0x1c23746d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1aa2d44a893) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xd159b244)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1722dc1c837)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x103e003fe)) (leaf 0x1c23646a859)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f63cc7587b)) (.fork (leaf 0x14227c4b88f) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1298a2)) (leaf 0x19a3144684d))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0xb155b2b4)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x1021fc3b86f) (leaf 0x11b62f26e)) (leaf 0x1d639471863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 20 5 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 13 3 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 87 [88, 85, 23] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(prev h 23 7 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 0 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 63 [64, 59, 55] (by decide)),(inc h 30 5 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1de3a4738a7)) (.fork (leaf 0x13623c45883) (leaf 0x126e46274))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x11d80a)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x2102202402803004)) (.fork (leaf 0x1822844e899) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xf45e1258)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1de3ac5786f)) (.fork (leaf 0x1b22844c889) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xdbdb035e)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1ea3545a895)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xf61cc31853) (leaf 0x10ce12422)) (leaf 0x3e86e0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1f63ac718ab)) (.fork (leaf 0x16625449883) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xcd593242)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x15a29416825)) (.fork (leaf 0x1722a453889) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x101dfc260)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x2023e47b8b9)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xe65c5388)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1be36c6b8d3)) (leaf 0x1822c457831)) (.fork (.fork (leaf 0xf61cc3583b) (leaf 0x11762744c)) (leaf 0x3846f0dc1b034050060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 19 4 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(prev h 12 4 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 57 [61, 49, 41] (by decide)),(prev h 26 4 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 8 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 23 3 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 15 4 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨⟨(up h 61 [57, 53, 29] (by decide)),(prev h 29 4 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1f23a4738e5)) (.fork (leaf 0x13e2444788b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x11f88e)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xda1341680d)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xfbdf025c)) (leaf 0x1be3646b8c7)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1b627c4d81b) (leaf 0x146685508))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xe0dba372)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1da3ac568ab)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x111e1c268)) (leaf 0x1fa3746d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x16e27c4c897) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xd4da2246)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xea1cc2a853)) (.fork (leaf 0x1762b45582b) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1de1bc3384f) (leaf 0x107607262)) (leaf 0x1be3746d85b)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x149862))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xecdd2254)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0xae13c24847) (leaf 0xb5563234)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x11f637270)) (leaf 0x1e63ac718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 21 5 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 13 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(inc h 27 7 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 10 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 119] (by decide)),(inc h 24 7 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 17 3 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(inc h 31 6 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x11e23445883) (leaf 0x125643274))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xbc5712e0)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x6704e)) (.fork (leaf 0x1822844f899) (leaf 0x14b866))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xf25dd256)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1422644a889) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x12581a)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1da2c45688d) (leaf 0x2bd))) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x10ae0e41a)) (leaf 0x1f636c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1da3ac658ab)) (.fork (leaf 0x16228448889) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xcb58f240)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0xffdf83ee)) (leaf 0x1be35c63857)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1ba2844e88d) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x128820)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f63ac6d8cb)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0xfa1ec3983b) (leaf 0x13683c)) (leaf 0x2023846f8dd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 3 4 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(filled h 38 (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 18 7 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(prev h 25 7 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 7 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(prev h 22 6 (by decide))⟩,(up h 107 [111, 99, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 112 [111, 110, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x19a2b44e88d) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xc3d802fe)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x15222414809)) (.fork (leaf 0x16629c51883) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x12e8ac)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1b62744d81b) (leaf 0x145683504))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xdfdb836e)) (leaf 0x10f1c5))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x17e2dc578a7)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x110e1a268)) (leaf 0x1ba36c6a85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1408d0))) (.fork (.fork (leaf 0xae15429843) (leaf 0xd2d9e33a)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xde19c27847)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x105e04262)) (leaf 0x1f23646a859)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1f63ac5d87b)) (.fork (leaf 0x13e25c4781f) (leaf 0x1488e0))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xeadce252)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0xb355f2bc)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x2022043f861) (leaf 0x1388c0)) (leaf 0x1d639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(prev h 5 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(prev h 13 5 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 27 5 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 9 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 24 4 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 125 [117, 93, 61] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 16 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 64 [63, 48, 128] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1d239c638a7)) (.fork (leaf 0x15a2444688b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xc05792f0)) (leaf 0x1ee2dc59837))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1c22844e891) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x12d82a)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1f63d479873)) (.fork (leaf 0x13e2744d88b) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xdcdb2362)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x14227c4e89b)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x10de14426)) (leaf 0x3e86f0dc1b63486505a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1f63ac6586b)) (.fork (leaf 0x16a2644a893) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xcf597242)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1622b41882d)) (.fork (leaf 0x1d22a452889) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x102dfe3fa)) (leaf 0x1f23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1fa3ec758db)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xe75c738c)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0x1de3ac738e3)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0xf61ac2d83b) (leaf 0x13783e)) (leaf 0x1ce394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 4 5 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 12 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 61] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(prev h 26 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 8 7 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(prev h 23 5 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(prev h 15 6 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1e23a4738a9)) (.fork (leaf 0x15e27c4780f) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xc758730c)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x13a2540e815)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0xfcdf23e2)) (leaf 0x1ee3646b8c7)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1ea3945a875)) (.fork (leaf 0x1422744d88d) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xe2dbe24e)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1722dc5a8b3)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x11361f26a)) (leaf 0x1fa3746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13be70280))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xd65a5348)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x20238440861)) (.fork (leaf 0x1762bc5588b) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1021c436851) (leaf 0x108e0a264)) (leaf 0x1f637c6d8d3)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x85)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xee5d53a8)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0xce15c23843) (leaf 0x11b806)) (leaf 0x17a2d4598a5)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x12163b272)) (leaf 0x1ea3a4728c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(prev h 21 7 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 14 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(inc h 28 3 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 10 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 56 [54, 64, 40] (by decide)),(inc h 25 3 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 17 6 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 51] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(inc h 32 3 (by decide))⟩,(up h 114 [116, 122, 98] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x19226444809) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xb214424809) (leaf 0xba56d236)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x5d03a)) (.fork (leaf 0x1c22844f89d) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xf15db256)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1722644b889) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xd95ab248)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x2023fc4087f)) (.fork (leaf 0x1d62ec5588b) (leaf 0x2b9))) (.fork (.fork (leaf 0xea1cc31833) (leaf 0x10a60d418)) (leaf 0x1f636c6985b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1f63b4758ab)) (.fork (leaf 0x16224446889) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xca58d240)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0xff5f73ec)) (leaf 0x1ee37c6b8c7)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17a2844e895) (leaf 0x14585a))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xe45c124e)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ba36c668cb)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0x1021e43a859) (leaf 0x11562326a)) (leaf 0x1fe37c6d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 2 7 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 18 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 11 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 25] (by decide)),(prev h 25 6 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 7 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(prev h 22 5 (by decide))⟩,(up h 107 [111, 99, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 14 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 60 [58, 64, 44] (by decide)),(inc h 28 7 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x19a2744888d) (leaf 0x12be50278))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xc357f23c)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x12222408809)) (.fork (leaf 0x16629451883) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xf95eb25a)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x144e82286))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xdf5b736c)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1da394568a5)) (leaf 0x1de2c45788f)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x110619268)) (leaf 0x1fa3746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1aa2744c895) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xd1d9c336)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xba15426845)) (.fork (leaf 0x1762bc568ab) (leaf 0x1558fa))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x1318b2)) (leaf 0x1b235464859)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1be2844f81f) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xe9dcc252)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x9a12422843) (leaf 0xb255d2b8)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0x2022043f87d) (leaf 0x11c63126e)) (leaf 0x1e6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(inc h 5 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(inc h 20 7 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(prev h 13 4 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 27 4 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 9 5 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 16 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 38] (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 64 [63, 62, 128] (by decide)),(inc h 30 7 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xd613425843) (leaf 0xbf57723a)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x2402803004003004)) (.fork (leaf 0x1422744c821) (leaf 0x14c868))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xf55e3258)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xdc5b1360)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1be35c4f897)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xe618c29833) (leaf 0x10d613424)) (leaf 0x3e86f0dc1b63484d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1d638c5586b)) (.fork (leaf 0x1a62cc49883) (leaf 0x13666527e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xce595242)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1622a452889) (leaf 0x1538f6))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x1025fd3f8)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x2023e4748d9)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xe6dc638a)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x1021041e821) (leaf 0x1d239c728e3)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0xf61cc2d83b) (leaf 0x11862926c)) (leaf 0x1e639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 4 3 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 19 6 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 12 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 57 [49, 41, 25] (by decide)),(prev h 26 5 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 8 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 23 4 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(prev h 15 5 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 61 [57, 45, 29] (by decide)),(inc h 29 6 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1d239c728a9)) (.fork (leaf 0x15e27c4888f) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xc6d8623e)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xde13c1780f)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xfc5f13e0)) (leaf 0x1be3646b897)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x12789e)) (leaf 0x1101c7))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x1de3ac578ab)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x13583a)) (leaf 0x1ba3546689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xe615429813) (leaf 0xd5da4246)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xf61cc2d853)) (.fork (leaf 0x1762bc558a3) (leaf 0x15787e))) (.fork (.fork (leaf 0x1021c43786d) (leaf 0x132834)) (leaf 0x1ba36c6989b)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x2023e460881)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xeddd4254)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0xb6565234)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x139842)) (leaf 0x1da3a4728c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 21 6 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 14 1 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 10 6 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 17 5 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 114 [116, 118, 98] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x15623445883) (leaf 0x125e44274))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xbd5732e4)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x72064)) (.fork (leaf 0x1822844f891) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x12c8a8)) (leaf 0x1b635469853)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1b22644a889) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xdb5af24a)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x17a2d44e895)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x63e))) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0x10c611266)) (leaf 0x1f636c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1a22c448889) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x121812)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1422741081d)) (.fork (leaf 0x15229c52889) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x130830)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x17a2844e81d) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xe5dc4250)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ba36c6a8d3)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0x116e2626c)) (leaf 0x2023846f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 3 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 12 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 61] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(finish h)⟩⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(inc h 26 3 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 15 3 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(inc h 29 3 (by decide))⟩,(up h 112 [111, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x19a2744680d) (leaf 0x12de54278))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xc4d82302)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xba1340e80d)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0xfb5ef25c)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1b627c4d88b) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xe05b9370)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ee39c5b8a7)) (leaf 0x15e2ac4782f)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x11161b268)) (leaf 0x1ba36c6689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1e23b4758e5)) (.fork (leaf 0x13e2644b893) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xae15429813) (leaf 0x123896)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xda1ac2684b)) (.fork (leaf 0x1d62b4558a3) (leaf 0x15687c))) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x106605262)) (leaf 0x1be3746d8d3)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x110a1f)) (.fork (leaf 0x1be27c4781f) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x12a824)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x18a15426845) (leaf 0xb4561234)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0x2022043e861) (leaf 0x11e635270)) (leaf 0x1d639c71863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(inc h 21 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 13 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(inc h 27 6 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 24 5 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 1 2 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 64 [62, 48, 128] (by decide)),(inc h 31 4 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ee3bc73867)) (.fork (leaf 0x15a2744688b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xc157b2f4)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x11620c05803)) (.fork (leaf 0x1822844e821) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xf75e725a)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xdd5b3364)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ba36c4e89b)) (leaf 0x1622bc5588f)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10e615428)) (leaf 0x1c23746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1d632c5586b)) (.fork (leaf 0x16a2744a893) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x122894)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1d22c454889) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x1035ff3fc)) (leaf 0x1c23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1f63cc758db)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14785e))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe7dc838e)) (leaf 0x1a23346288d))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0x1f63cc758e3)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11a62d26e)) (leaf 0x1d6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 4 7 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 20 3 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 12 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 26 7 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(prev h 23 6 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 15 7 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 30 3 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1d239c64869)) (.fork (leaf 0x14224447889) (leaf 0x13e84c))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xc8589310)) (leaf 0x17a2ec5983b))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0xbe15c0f817)) (.fork (leaf 0x16e2bc548a7) (leaf 0x150870))) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0xfe5f525e)) (leaf 0x1b235c63857)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1f23dc798e7)) (.fork (leaf 0x13a26c4a88d) (leaf 0x14968b288))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xe35bf24e)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ee3cc5b8b3)) (leaf 0x3b85f0b015e2a85308e)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x113e2043e)) (leaf 0x1c237c6d8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x141852))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x124898)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xf61cc35863)) (.fork (leaf 0x1762bc5582b) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1e61dc3a873) (leaf 0x10960b414)) (leaf 0x1be36c6585b)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x87)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x12b826)) (leaf 0x1a233448851))) (.fork (.fork (.fork (leaf 0x18e15c27847) (leaf 0xb8569236)) (leaf 0x16a2cc52895)) (.fork (.fork (leaf 0x13224444809) (leaf 0x12263d272)) (leaf 0x1da394628a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(prev h 6 7 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(inc h 22 3 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 14 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(prev h 28 4 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 121] (by decide)),(prev h 25 4 (by decide))⟩,(up h 109 [111, 101, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 99] (by decide)),(inc h 2 3 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(inc h 32 5 (by decide))⟩,(up h 114 [118, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x15226444809) (leaf 0x13a844))) (.fork (.fork (leaf 0xb212422809) (leaf 0xb9d6c236)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x5a034)) (.fork (leaf 0x1822844f89d) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xf0dda256)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1da3945686d)) (.fork (leaf 0x1422644b889) (leaf 0x13de74282))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xd8daa248)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x2023f44087d)) (.fork (leaf 0x1d62ec558a3) (leaf 0x2b7))) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x10a60d264)) (leaf 0x1f636c6989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1f63bc768eb)) (.fork (leaf 0x14224446889) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xc9d8c240)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x16e2bc538a3) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0xff5f725e)) (leaf 0x1ae34c63857)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x13a26c4681d) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xe3dc037e)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ee39c6b8c7)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0x1021e43b875) (leaf 0x114e22442)) (leaf 0x1be36c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 2 6 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 18 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 11 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(inc h 25 6 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 7 3 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 22 5 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 14 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 60 [59, 58, 64] (by decide)),(prev h 28 6 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x15a2744888d) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xc2d7e23c)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x18620c21803)) (.fork (leaf 0x15629451883) (leaf 0x14d86a))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xf8dea25a)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1b62744d88b) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xdf5b724c)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x17a2d4568a5)) (leaf 0x1622bc5388f)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10fe18268)) (leaf 0x1ba36c6a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x16a2744c895) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xd1d9c244)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x20230440841)) (.fork (leaf 0x15e2b4558a3) (leaf 0x15587a))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x131832)) (leaf 0x1f23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x14227c4781f) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xe95cb252)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xb1d5c2b6)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11be3026e)) (leaf 0x1e6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 5 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 20 6 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 13 4 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 27 3 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 16 3 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 30 6 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1de3a473867)) (.fork (leaf 0x15623c45883) (leaf 0x13b846))) (.fork (.fork (leaf 0xb613425843) (leaf 0x11d88a)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x610a212422843084)) (.fork (leaf 0x1c22844e899) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x10aa13) (leaf 0xf4de2258)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1de39c5786f)) (.fork (leaf 0x1b22e44c889) (leaf 0x14167b284))) (.fork (.fork (leaf 0xea15422815) (leaf 0xdc5b124a)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x17e2dc4f897)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0x1e61ec39863) (leaf 0x10d613266)) (leaf 0x3e86f0dc1b63284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1a625449883) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xcdd94242)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x620bc1682b)) (.fork (leaf 0x1d22a453889) (leaf 0x153876))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x1025fd260)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14685c))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xe6dc6250)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x1021041f831) (leaf 0x1f63cc6d8d3)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0x1f61ec3986b) (leaf 0x117e2826c)) (leaf 0x1d639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 19 5 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 12 5 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 61] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 57 [61, 49, 121] (by decide)),(inc h 26 5 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 8 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 23 4 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 15 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 61 [57, 53, 125] (by decide)),(inc h 29 5 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1d239c728c9)) (.fork (leaf 0x15e2444788b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xc658523e)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x16a2b4548a5) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xfbdf03de)) (leaf 0x1ee37c6c8d7)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x144858))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x12781e)) (leaf 0x38c358670c818e30843046))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x17e2ec578ab)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0xfe1dc39857) (leaf 0x111e1c436)) (leaf 0x1c23746a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xe615429843) (leaf 0xd55a3246)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xee1cc2b853)) (.fork (leaf 0x1d62b45588b) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x10760740c)) (leaf 0x1f63746d8d3)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x2023f460881)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1498e2))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xed5d3254)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0xb5d64234)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x11fe38270)) (leaf 0x1ea3b4748e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(prev h 21 5 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 59 [57, 63, 43] (by decide)),(prev h 27 7 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 10 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(prev h 24 7 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 17 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(inc h 31 7 (by decide))⟩,(up h 114 [116, 118, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x13623445883) (leaf 0x125643484))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xbcd722e2)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x6a054)) (.fork (leaf 0x1c22844f899) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x12c828)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1de3ac738af)) (.fork (leaf 0x1722644a889) (leaf 0x13f677282))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x12589a)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1da2b44682d) (leaf 0x2bf))) (.fork (.fork (leaf 0xee1cc31833) (leaf 0x133836)) (leaf 0x1b632c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1a228448889) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xcbd9031e)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xf616c1d81b)) (.fork (leaf 0x1ce2bc53827) (leaf 0x152874))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x1005f93f0)) (leaf 0x1ae31c4b857)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1422744681d) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x1288a0)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1b235c6a8d3)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0xfe1ec3983b) (leaf 0x1368bc)) (leaf 0x2023846f8d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 3 5 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 13] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 25] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 7 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(prev h 22 7 (by decide))⟩,(up h 107 [99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 61 [63, 57, 29] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 112 [111, 108, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x15a2744680d) (leaf 0x12d653278))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xc4581300)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x19222424809)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xfadee25c)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1b627c4d893) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xe05b924c)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1de39c578a7)) (leaf 0x17e2bc5582f)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x110e1a432)) (leaf 0x1fa3746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x16a2744a815) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x123816)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xa213c2684b)) (.fork (leaf 0x15e2b45582b) (leaf 0x185703604))) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x105e04406)) (leaf 0x1b23544c859)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1be27c4b81f) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xeb5cf252)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x11a804)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x2022043f841) (leaf 0x11de34270)) (leaf 0x1d639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(prev h 5 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 21 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(inc h 13 6 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 87 [85, 95, 23] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(prev h 27 5 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(prev h 24 4 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 16 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 64 [63, 32, 128] (by decide)),(inc h 31 3 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1d239c63867)) (.fork (leaf 0x19a2444688b) (leaf 0x12964b276))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xc0d7a2f2)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x14227448821) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x12d8aa)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ee3cc59873)) (.fork (leaf 0x17627c4e89b) (leaf 0x14267d284))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xdd5b324a)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x17a2ec4e89b)) (leaf 0x17e2c4578ab)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10e615266)) (leaf 0x3e86f0dc1b63486509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1aa2644a893) (leaf 0x13766727e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x122814)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1622bc1882f)) (.fork (leaf 0x1722c454889) (leaf 0x154878))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x1035ff260)) (leaf 0x1f23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1fe3ec758db)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xe7dc8250)) (leaf 0x1d636c6584b))) (.fork (.fork (.fork (leaf 0xa611421803) (leaf 0x1ee3cc738e3)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x1021f43a86d) (leaf 0x1378be)) (leaf 0x1e63ac728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 4 6 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 12 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 87 [88, 85, 95] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 26 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 23 6 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 15 7 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 62 [64, 58, 54] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1f23a4738a9)) (.fork (leaf 0x12223c46889) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xc7d8830e)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ca2d452825) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x12f82e)) (leaf 0x1b235c63897)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ba2844e89b) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xe2dbe37a)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ea3cc5a8b3)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0xee1cc2b837) (leaf 0x113e2026a)) (leaf 0x1ba3344e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13be704de))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x124818)) (leaf 0x17e2dc5783f))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xee1cc33863)) (.fork (leaf 0x1d62ec578ab) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xee1d439863) (leaf 0x10960b264)) (leaf 0x1be36c6985b)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x7)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14a864))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xeedd63aa)) (leaf 0x1e234466851))) (.fork (.fork (.fork (leaf 0xce15c27847) (leaf 0xb7d68236)) (leaf 0x1ea2f45a8b3)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x121e3c272)) (leaf 0x1d2394628a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 6 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 14 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 59 [57, 43, 27] (by decide)),(inc h 28 4 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 49] (by decide)),(inc h 25 4 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 17 7 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 2 2 (by decide))⟩,(up h 90 [89, 94, 122] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(inc h 32 4 (by decide))⟩,(up h 114 [116, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1922a444809) (leaf 0x124e42274))) (.fork (.fork (leaf 0xd216424809) (leaf 0xbbd702de)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x6604c)) (.fork (leaf 0x14227c4e821) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xf1ddc256)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1e23bc758af)) (.fork (leaf 0x1b22644b889) (leaf 0x13e675282))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xd9dac248)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1d62ec5582b) (leaf 0x2bb))) (.fork (.fork (leaf 0x1e61d439863) (leaf 0x10ae0e264)) (leaf 0x1b634c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1f63b47586b)) (.fork (leaf 0x1a224446889) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xcad8e240)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0xffdf825e)) (leaf 0x1be35c63897)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ba2844e895) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xe45c1380)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1da3ac668cb)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xfa1ec3986b) (leaf 0x115623444)) (leaf 0x1be36c4f85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 3 3 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 18 6 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 11 7 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(inc h 25 7 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 7 5 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 22 6 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 14 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 61 [62, 57, 53] (by decide)),(prev h 28 7 (by decide))⟩,(up h 111 [109, 79, 47] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x19a2b44888d) (leaf 0x12c651278))) (.fork (.fork (leaf 0xda14426845) (leaf 0xc357f2fc)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1322240c809)) (.fork (leaf 0x1c629451883) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x12e82c)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1762744d81b) (leaf 0x145683286))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xdfdb824c)) (leaf 0x388350660c818a30842044))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ea3945a8a5)) (leaf 0x1622bc4782f)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x110619430)) (leaf 0x1ba36c6a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1aa2d44c895) (leaf 0x140850))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xd259d338)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xbe15c27847)) (.fork (leaf 0x15e2b45588b) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x105603262)) (leaf 0x1f23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x13e26c4b88f) (leaf 0x148860))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xea5cd252)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0xb2d5e2ba)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x2022043f879) (leaf 0x138840)) (leaf 0x1e63ac738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(prev h 5 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(inc h 13 5 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 27 4 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 24 3 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 16 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ee3a473867)) (.fork (leaf 0x13a2444688b) (leaf 0x128649276))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xbfd782ee)) (leaf 0x1722dc4b837))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x640a813024043084)) (.fork (leaf 0x1822844e891) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xf5de4258)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ee3d479873)) (.fork (leaf 0x13e2744d893) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xdcdb224a)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1ee35c5b897)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x10de14266)) (leaf 0x3786e0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1f63ac658ab)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xced96242)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1722a452889) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x102dfe260)) (leaf 0x1c23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xe75c7250)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1da3ac728e3)) (leaf 0x1e22c457831)) (.fork (.fork (leaf 0x1f61ec3983b) (leaf 0x118e2a26c)) (leaf 0x1ce394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 4 4 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 19 7 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 12 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 26 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 8 6 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 23 5 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 15 6 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨⟨(up h 61 [57, 29, 125] (by decide)),(inc h 29 7 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1d239c72869)) (.fork (leaf 0x15e27c4788b) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xc758723e)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xba1540e815)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xe21a433829) (leaf 0xfcdf225c)) (leaf 0x1be3646b857)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1422744d895) (leaf 0x148689288))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xe25bd24e)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f63ac5d8ab)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0xee1cc33857) (leaf 0x1358ba)) (leaf 0x1ba3544e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x16e27c4b893) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xd5da4346)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1b23542c855)) (.fork (leaf 0x1d62bc558a3) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1021c437851) (leaf 0x1328b4)) (leaf 0x1f63746d85b)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x5)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xee5d5254)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0xb6d66234)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x1398c2)) (leaf 0x1da3a4728a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 21 7 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 14 3 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 10 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 17 6 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 114 [116, 118, 82] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1de3a4738c7)) (.fork (leaf 0x19623445883) (leaf 0x126645274))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xbdd742e6)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x79072)) (.fork (leaf 0x1c22844f891) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xf3de0258)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1722844c889) (leaf 0x142854))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xdbdb024a)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1ba3544e895)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0x10ce12266)) (leaf 0x3e86f0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1f63bc7586b)) (.fork (leaf 0x13625449883) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x121892)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x14227c1081f)) (.fork (leaf 0x1622a453889) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x1308b0)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xe65c5250)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0x1ea3cc6a8d3)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0xf61cc3585b) (leaf 0x11762726c)) (leaf 0x2023846c8d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 3 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 19 3 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 12 4 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(inc h 26 4 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 15 4 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 95] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(up h 61 [57, 53, 45] (by decide)),(inc h 29 4 (by decide))⟩,(up h 112 [108, 104, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1e23a4738e5)) (.fork (leaf 0x19a2b44680d) (leaf 0x13d84a))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x11f80e)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x13a2340e80d)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xfb5ef3dc)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x146685286))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xe0dba24c)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1622bc568ab)) (leaf 0x1de2bc5582f)) (.fork (.fork (leaf 0xf21dc39857) (leaf 0x11161b434)) (leaf 0x1ba36c6685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e23b4758cd)) (.fork (leaf 0x16e2644b893) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xd45a1246)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xb215c2a853)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1568fc))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x106e06262)) (leaf 0x1f637c6e8db)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x12a8a4)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0xce12423843) (leaf 0xb4d62234)) (leaf 0x16a2cc51833)) (.fork (.fork (leaf 0x20220438861) (leaf 0x11ee36270)) (leaf 0x1e63ac718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(prev h 21 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 13 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩,⟨⟨(up h 59 [60, 57, 43] (by decide)),(prev h 27 6 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 10 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 24 6 (by decide))⟩,(up h 109 [110, 111, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [90, 81, 25] (by decide))⟩,⟨⟨(up h 64 [56, 48, 128] (by decide)),(inc h 31 5 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1de39c53867)) (.fork (leaf 0x19a2744688b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x11e80c)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x12620c09803)) (.fork (leaf 0x1c22844e821) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xf7de825a)) (leaf 0x1b2354698c5)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x13e2744d81b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x12681c)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1be36c4f89b)) (leaf 0x1de2c4578ab)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x134838)) (leaf 0x1c23746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1aa2744a893) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xd0d9a244)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xf61cc1d833)) (.fork (leaf 0x1d22e454889) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x103e00260)) (leaf 0x1c23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f63cc758bb)) (.fork (leaf 0x14227c4d897) (leaf 0x1478de))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x129822)) (leaf 0x1ba3346288d))) (.fork (.fork (.fork (leaf 0xc611c21803) (leaf 0xb0d5a2b2)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x1021fc3d86f) (leaf 0x11ae2e26e)) (leaf 0x1d6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 20 4 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 87 [88, 85, 119] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 9 3 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 23 7 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 49, 1] (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 63 [64, 61, 55] (by decide)),(inc h 30 4 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1d239c54869)) (.fork (leaf 0x16224447889) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xde14427847) (leaf 0x120810)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0xfedf625e)) (leaf 0x1ee3646b857)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1f23dc738b7)) (.fork (leaf 0x17a2744d895) (leaf 0x14968b514))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xe35bf37c)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1da394668c5)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x11462126a)) (leaf 0x1c237c6d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1da394668ad)) (.fork (leaf 0x16e27c4b817) (leaf 0x1418d2))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xd7da8248)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x2023c440871)) (.fork (leaf 0x1d62bc5588b) (leaf 0x2b3))) (.fork (.fork (leaf 0xf61d439863) (leaf 0x109e0c264)) (leaf 0x1f637c6d85b)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x4f01e)) (.fork (leaf 0x14227c4e899) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x12b8a6)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0x9211c22809) (leaf 0xb8d6a236)) (leaf 0x17a2e45a8a5)) (.fork (.fork (leaf 0x15224444809) (leaf 0x122e3e272)) (leaf 0x3d0760e81ca31052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(inc h 22 4 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 14 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(inc h 28 5 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 11 3 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 49] (by decide)),(inc h 25 5 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 2 4 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(inc h 32 6 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13ae38d8374849f093c48441a5834a2412273c39f121d138e108820b06a9085610c821489c322bc44f44dd8a8a16c2267c3930a5e15b429544cd834a257c0cf44cb85820af41bb44c78cae197c48d44c5921e22944e988a0898724141e8817d026e066a260c3b9073512fe3de87c1123512be3a784ae897b1e943ce891a89770a0c142835489730c4439484af8ea60de210ac21506a9129e2dd89ab0b690c96192890d116e123a249c8bb115e0e8a248c3bb0735123e34f8833100512361cd848b84fe09f41aa431192161c94188872884eb09d413983548913095412d8376890f35f46c6440388063002242c40317fd120e2018bfc8903100c5fd446b88062fe21efc3df162d11561ef8b1488a70f7c589445187be2c42227c3df161d0fa61f48b08889b0fa4583444b87d22c12224c3e91605111e1f48b0087db0fb4575444587da2ba2221c3ed15cd11061f68ae4887f0fb4571443d80162b6a21dc3f9150910be1fc8a82885b0fe4540442987f229fa213c3eb14c50fc61f88a52884b0fc452843f387e629121fec3f314850f9e51a83fd07ce289a210c3fd1445107e47e86b2820f23dc083408591f6021203ac8f700e9106e352890c882723fc04080df8616037a208c27b06a90dae1b5840f8a7e16e2206c1fb048d102e2df85330b291026286850f1235101e1c484610e16115a070c0e111fd10166098c1503fb07f4484440397ea00045fb440180e201ba1fdc9010b2a261c2c943f594b629741f7c46b12050fb656f839315c10fa657e854b15fd0f96576895115dd0f8658c8b1b025304a42b5890087bf2c2c1e28b0c8153129c054890481a32b2c564894d153d032e55980cb1569002e0058ac515662ad41ed800b07ee0fe456280d114ea2a1454b800b07f20fac56280d1158e2aac5568a9f15262a0c2008a7287b72a244a48a8a81a32ad45598a6b127e29b2005c40301a20fe454383f714f20fd453483f114b20f841ef83e507d20fb41ed800b1b1636244f4400b801627da1edc3db14090fb61f68a0e87d30fa450e43e587ca28b21efc3df14790f861f78a4a81a30fe41fb83eb07e20fcc54d8a9d15122a2c5428a7514ee29ac5368a6514a6291406883e707c228945138a21142a065450940d1946a28bc51880d107f5100e1fc83f707d62abc5588a9f07fe2a5c5428a770803298c52d893914b90ffe54f8a89128a2a2a1fec3fd14220df450943fd87c228521fdc4e711fd0fe653d83c314f90fde1f583f514cd0fae1fb83f907d60f9c1f08a37147228c45128a27144228540c88a1287f30fcc52343f787e229521fac3f507e60fbc52443f587e2295a1f9ca3f000629021f8ca4d0712293a1f7c3df07d628ea1efc3e507be28aa1f2c3e907ca286a1f4c3ed07d228321f6c3ed07de36246c389e687df002c4fa43ed87b6280a1f5c3df07ce28a21efc3e507be28621f2c3e907ca282a1f4c3e907d6361c6c289e487d7002c4f943e987b628021f3c3df07c2285a1efc3e507be28221f2c3e507ce36146c189e287cf002c4f843e587b627fa1f0c3df140e0f841f28d811afe277a1f2c00b13d90f861ed89fa87bf0f7c1f08d831b0227821f0c00b13dd0f7e4fe83db91f627e2005c8f713d50026004898500150f4e004898300150f3e004898100150f36004897f00150f1e00489790015001e004896300150016002892b000d0f160028929000d0f0e0028927000d000e0028925000d0006000892300050e4e000892100050e26000891f00050df6000891d00050de647e88f9122d0dde47d88f712290dd647c88fd12250d5647b88fb12210d2600588f500110cde3e6800a865b1f2400543178d92001a18ac6c3000d0c463608006860b1af400342fb8d76001a173c6b7000d0aae34180028553157c00342a38aba001a143c55b000d0a062ab800684cb1554003425f8aa6001a126c551000d092e2a78006845b1534003422b8a52000a114c52500050896291800284431244003421f891e001a10dc48d000d081e2458006840b121c0034203890a001a100c483000d07fe240800683cf115400141e1889e000a0efc449000d0776223800683b7111400341d98886001a0eac43f000d074e21e800683a310ec00341cf8822000a0dbc40f0005065e2068002832b102c00141918812000a0c1c007080e00120a8c007080a00120a6c0070806001208ec0070802001208dc00707fe001208cc00307f6000208bc00307f2000208ac00307ee0002086c00307ea0002080c00307e6000207fc00307e2000207ec00907d6002a07cc00907d2002a07bc00907ce002a072c00907ca002a06dc3e1001103661ef800881ab0f1400440cd8786002205cc379001102d61bb800881630dd40044091862e0022047c31500110236103800481170814002408983c20002036c1df000101ae0ee800080d3076c000406583b20002031c1d5001101860e9800880bf0744004404b823a0012024c1170009010608a8004807303fc0004035811e0012019c08b000900be0448004805b01b4000402b80d60002014c0690001009e0328004804b018c0024023805e0002010c02d0001007e0028023000d0076002801f000d006e002801d000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x1a36000868c879b0f3444a46cb900624321eec0050d950f4e1e983dc8c93192448246458c8a241224ac3c309291c9e393890a810b020c04241e38002078a396c72912151cae1c9810285370a6c485429d853a242a150c2a112150c661e38318853f0a7c4854561878a1582392c38900dd08c611889068e470df4018422f845e241a104c0050411052e0a58900828b051448040678006019a0a0c1411201051e0a3890082930524480452b872614aa0ebc00703ad09261248908847308e44834237846e241a119c233120d1bf6402890c8df7201c48645938b2624022cac5951201163e2c789008df3202448646f787a623ba128c2511211091e12389088deb22844874009801223c2379c89d121d192e32589048c0f181c48146f18ffe2432377c8a7121d1b8e451890e8c9b227c487439d873a243a321c1a11209068e0d18904899b133448244f789ee23fa2f7c38908ad13ee27d88fe89e313c447f44f989f223fa27ac64d1209110e27a88fe885b190c48243e380120f8a1f9c3930bde150c295409b8886026c56980d115922b2c56a850711fe2ad455c8aa307e62a240548a8a87b72a242588a8a81371b8c2168ab515660f6c2168ab30dc6026c1f98aa5151a10a435b83f5084a0ff43668421143e24bc51043db953e2a8c1ed83f281372a2404d8a8a8ddb241432289b30c91050e0a189008dd7087411183548dd32d342e38b4e81c7038c47f440f8b7e103a253c4a70496170c1bc46e78ebe1d9c48d46cd8d9a28ca216c42d15791afe35f8d508dcb1afc6a746e3885a2afa1fac3f514bd1ade35b8a6e8dc3240c23386df920618c430546dd86da0d8448c46d59a6a223469b46d398ce097463446d18786119c3b584948d9f2e7c31a8ba08cff32cc3aa8cb48ceb17540b78379000a0dda2c2cbdb03962f622c1cbad173e25845d0456d8ec2246a11ac235120d137e4838239125a08d2260c7510e9a246a25bc4c1121d10f61b48121069910be2b6857306e9072e33a8905039619fc47f4427920a06b42c6419d920a06b40ce841582fe05f41aa43ff88fa13c21fcc5490b610fde2c1858506e90fb61be841487d715fc2bb837487d3240c30789a70c150f96385870706e9039e47f80e1127a039a1efc2bf05762462065c793139a1e3a005c3e50d9e0f7c1f483f115f60fb4217842700160fac1fb83f915b62b2456e8a8907fe032c5458acb096e2972065ca6314ee032c5458a8915962b245358a6d0192137c47f40cb950a29cc5418a991556032c5604427884e2a4c21e80d1154d10be21e80d1085e2aac561800b15b91b3e1f08b2487cb2ce459b86cf164e0f9459446cf87e22bdc2268455088b0f8459143f1888a1b3c2168ac307e210bc55646cf95b210b455e8ab3156a2b5c565894f159110b61f88aa9154e0ffc1f9c3e7151d0fc61f3842715290f9e21686cf0da20fc41f986cd07cd1b461fa8a608d9f1adc53846cd8d9a23fc5188439145d1b36517805d14611b265f3800717d11b1e610800518451b1661786db18611b0e66e830d19bd1b0648386c1121a34b44418d2e8d832404696835d1a5d1afe4868d4d0c8e352a2c3cd6d07a635ba21dcd75001235da217c427153210ec35b83f714e9109e217858707ea109a2c3c6b714e50f8658c83e1120a161c58d46bd8a72181a35dc5490cde189a35cc4eb11391ade535808314d91ace5648acb0a3614541bc46ab921609a40f482a08d4b07d410e81e28d47243c38486188b2f108c2cb46a1921a0c1417387fe8d3b0b9c1bc461188c6184234dc60d12051a5e43a88648d2b126420e84148d1f23fc2f58497892e12641ba44dd89ba0dd2236c46507121c44236854c8d17240c45786088d13243440289c1100d1a1e391890a8c0b1814481468582e22462125c5b1049616d2341c07b06ed19ee6598cb50ace1da44854411921e22744e788a484ef09dc208466d90c226d443443a18742243a333c901024e0d5c0a246578fba1f7c1ba45918b2224022b8c1290ae22412116c22d04ca16ca323c8b9120517ae47f84f50bd6190628083788c3322ac3ea88a686a70d3c1a989188c070bac3d484d88c03027404f83548bfb0c8c19083548bf722ac28c45f992161ca44e0872a8bd723fc27a820109e117a624482328a331c94485451790022432289c5170a32246a288c835106220bc41983790a22144c48d45e79a2a20dc68b45db8eca1dac1bc45d98fda217a2ebc905038a171608f84cc80bb0174484451f8a3a147c48d45c18bb6176448d44eb8e3a13aa01bc037120d16ee2a283748b571fac3f483748b532d4c5b445a38a0614142a945a1920a1594326459b8e5a242a2c6c19d12090dae1b4836a8afb34f41e68d3e8ad725740ce456799660b0c65a447f84d60e82041c08308fe23fa2b1cc8b193d157e67383c719d115666ab85588abb0c6c1cd455b92e20e8a294c5291ac115662948d5e8aaf20c4417891a861b0c344844555893a13522a9c8c1117a246a2a8c4f7131613e20c0c1811206153e31786288a9b125c22b45358a6a0de2297c5c10b7114b63ad891a8a53356c1e78d5c8a4f152441045258cee1492279c4f311fd149646285490c3d13ce278899909e5148e4828177033514862b4886a89a3134c4cc84d08a1f08841bc450d9202163c4d7858c833f067c48244b98972242a0cdc19b1209)) (q (ReplayFast.packedGroup 6 0x2ddc5bf48f183fa0ada477c53d0c4e0a1c2dc48ed84060de22edc1c5033d081665985db196907fe10281ff0e59086e2cd821b0a3123a60b9817506a9238e0de819e91ab240c31788d491c32d342e68b4e8dc71b8c4ee86f491a3152444583f903ab07542dc489d8f9e1c643e88ccb0fc2120444e462d8c5a234246bc5391201235648181b3035a1a6c299890091a70df420a48d18c66246a45dccab197922e660181ed180922c648281c5114f04c40cd45238382148a452c58f03b61652451c42f10c122864d18590913f222c1fc489d8fca33dc44a88999a02225e6868d1a912b1db436185290dca11142ac84548baf24140d685d6830305dc1548997030122463188378911b2dfc5c9488188c217ba43fc45d0bdd21f6482819b12aa190a154c53d0c5e189a12fc2a904be189a43dc8ff09fe11cc27b435f86be0d3243bc4690cba134a439c5690b02109c48041ab920a06ac0dd84cc830314f40c0486f8a9211f4466861e840f181c103869a90ab13fc23184d68b4319442d041ed883607b448548538f421ec42ab475982ee1d62427c69f0de115e623884ff09f915d62bc857506e90266181809905b918de23886370c4120fe23284ff09ad153e2a0854e907b14dc1bc481f8df60c5428b481d8a6e1822409c7d70fb20dd2312c4710c6218a44d686248eb302843ac48099066201e41a8378900b07a40f1480383f2078a0bdc90f07760e6c0bcc17b02f20d52400c15902ba132a087c10f0e551dd618f831d06a91da60a0895302851d760ac815d06ed1d6e053830305b91d660df81ad023e069a323c64712191d4e48788ab0fb619323a2c9070f520bdc4854719997a32fc2b38ca7191e325a2b2c9050aca194432546cd992632a2364cc9319491b1e6368c828d8b310c62b46c1988631722c2c5850d891afe5d28bba8d6f2dec5c746b596f62e52227c44f16d10f861f08b4488d72cb45a24449965a2cfa212c4250ed23252212c4050eba3212202c4050d9231ba202c4050d8e3162202c405084a11242358c0a880b101462244258d6a10943ad8bd08d6b1ad43ac8bbc8d6b19d43a98ba68ceb19d43a28b908ceb19d43668b7c8ceb113c3608b6a889f111c2278b54888f0f842238b4088030e24009827508010f8621f83e1165d00c6007800d06fa015c271803080df0e2404e807102ea01ba2c3c5cd02ce19d22a6c71908ba0e242f884790a990c4e47686b4810f0c4c0434077862601da1f3c3e70ee90ff61f38ab907fa1adc568443f87ce10fc2c38aba8afb15f435f476d8eda1afa3ffcd131a411fc66888d208fdf344c68f47e59a22347a3f1ccf91a0d1f8667c8d048fa3333c24147cf9962330a3e6ccaf19851f2e6588cc08f9332bc66047c7991632823ddcc6318f11ee66328c788f6b319463d47af88a6313a201cbc508051eb65e384028f572e745d847a397362ec23cfcb9d17651e765b88b868f132dcc5c4400b80162d823c1c00b16bd1dd655c843e87cf1dd41f38a908eeb2a34552443b9aca10ea22acd63087511366b28d68888b358c6b4409b81362d22210c09b168d002e04d800b16950fc62108b3081371dd42228455089a026c1f88af88eeb108459a477388422cca21dcd67087514a66ac85288d7f352435f46e59a8e1b922becd2b0af91db6694857c890b349c24246c39a4a1212241ccdb0905120666c84808abf335c2af86c319c1157e2af8cea8ed332043aecc6b0d933154363c4051881114e608845288a3303c228444b981a112a362cc090891101623586c50d8e301c2028c168d8f1b1c61246c58d8a30ca201cbd7080511065ea844088532f4c2144585979e1092235c75b08d61b245e6858517b91b263648bea8eb72ee43accba30ea72e343a2cb790d9b2d9c360cb51089f2cf4223c3e1165510fe56783fc87c31adc1f0844f088e2bc4566843e87c30f8458e46b7956e161e5468aa087eb28841fa4487943e0fd221dc4870876161c6b9443b887635ea243c4870d6e161c6b846b7887635e22bec57d1a761b04699457d8afa350a242c4851a721b0469844858afa3502241c4830d863392241c55f19dd120624086c319c512062af8cec88a7114c2408405183d12063638c2c88a71b1461d445188a2114c2028c1c88a71b1c61544518d8a30e2225c44b08a2101460d44518d8e30a2225c6c5186d1126224844b080a3062225c6c7184d11263628c348807100c224858517c911263648bf288831214220858517c511063648bf08853120c214858517c110a63648bee884b1204212858517bd10963648bec88431084229809b15ea112a210c3e116410ff61fe84510892110457943fd87c22c7a1fac4290d6e0fd421283fd08421b3229dc53b1205123648783b7091915b66598cb50cf615b2394c905024e109a22dc90b08ca1d7c39444578712116c22b46a580021a922cbc9010b86165a34ac37d0d2918661c4807f00dd144e30c890e8a2320bc41885130a210f1e1e3875f0fa11cee1c4807104da01ba081c393025a04440814739871215320c0c1770301102e20589008e6b0adc49e82b08c1f13544c784da8c1b1e444cf8798834324142c6895703410e8e481860f132218321cfc90f074625d41cf43a5921e0e944af839e8e670e8c487439b8736243a340c3a5121d182e30589028c1318244814007800e1a0214cc2991215) (q (ReplayFast.packedGroup 6 0x157a4b8c4d7130e1362348c5c30d21195627681c5113d17d62b786550c9e17ce2fa85f306e90a8e151837881e32b2c56480f1136a23fa3ffc90d19f633fc68787ff0eda14a44b885590dca267c361426398ce098c634469390261a4c346499b8cae1a64346426198d2319c130890884c7098c48448eb8e1a09ac4854733921e0e744b9873287af0f5c47589048c9724040a58931029110b6482842d1336192a3f5c57711161fac4334a198e260dd436b878e942f178423d887e895312a454580d1156a2acc4da8097153e10fa50ac4a108ba17845064a13824604941aa4a1191160fac42f4a0f8a7221d428b49b993721812045c08b06ed26765c586cf17262ea244cc6c3139e22623ccc799133a1e3a163c8af058d1c5e163890a8e271c4c38b8374941b1c5c23d85ee84e709cc0f4820b03ed282e48688ad1365282609c800d043200f44ff4583975e160c5c58b92940f068c4a1819a940b1f54501c809105115462a888fe9403029439149ff86aa180439149fd8f4e1e424b2c0a313f508ce48081ad028905b6483823512ca08ca0b4c16902da24624fdc07d0e49024e049809506a927e64e78d0093ef07ec39a49f58102259a4f9c965053912d62328378896712d425983748a77243429d86f093e3231c45449ef83fa1cd24f6c45f0d320dd24b3c2b312ce0ac20f6c1ed120d24de48582a1126e0a6a478c6b111e126964d2890c935720ac4d5882488af242c0ff845693d324041ab89e8934b1b2c4d286f893d71dac4048003059a0dda4f4c047028517a6483820f0bd1279e3b2837893cb05a40b683de8acb159448249e38396189a4f0c7d5118622a22b2c66f0ac9051e0a389df8a7624320b7c90f02ee12420b3cb4d169e059c0b7837693bb0c2c04082ac8c8313fc3204993915a2432221c14300820512077c8ff0886264c27c40ed81da03bc48c48839202243429c88830b1d276e480853910ea163a4bcc1cb038213da4bac49f09ad25b601f81250285245e483822f12da08da44ec3c506f1166e485859b0e4d225624d84f48dab1b544ba897918ee322463889168fa31b544ba897911391ebe36a88948ee725d43e8455f92ea157a243c4870ee5161645c8584889722e4225445191721142210c8b90f5d0fd6243842087e3121c1f843e187ea121c1f0409b890e026a212c3f51172121c2128ca48ceb121c1fa8674880b0fd424388b9080a320a227c48707ea113a223c48707ea111a21fc48707ea10fa068c48707ea03423cec00b0f391e2600587888edb1b543b6457d8daa15f2242c6d509091b0e36a86c28fc725e43f147e192f21f82240c9750901120e4ba8cd10905274e4bc8cf4939f25e467b41f983f20ab2388c6530e21272e096812f06a9252e48281a31296069224cc4990afe0fb231dc13702720d522f5c86d10e2246a2cbc8ff023a10d42f542cf9202165c21185c3059d18e631d863906f1271e18687c3121227160fd82ac81c718c41f440e191fe0c2c07180e100fa015c1aa49c184ae0c6448c4925920206b409381428e2319cc2bd864e8e1f1c3c38883748deb231445586f4859f26942c842c78f4e249210bc2c7059e2462021c90704b6010c11b42138426085c1aa49bf920a048c21349b59596141c56449b38faa202437d49af920a04c44d1c1bf0345267e2f38d1a933324140e080970c85265e1fa8487088e1ba42d449918f4e128c3c844318e8a0bac3cb425784ae096448c4419886210641f6498f98a6242463a8c77131b1b4c62d8c3d188d262629486e50ab225c24c2c6211372187a2f2c5e51205260e31884710c4526061808267055925a618682468f071a6428b400b890e1e0c4c08b3b12fe25a400549818842002a4bfc8fb164d25e667887ed19e5121e576890d0a762bba1fac97907ea10ac24349799202241c243804d07e922e645c890692eb335417b8cd292e335ac21d496987e2026a255c4ab08ee17ba4b1c097024a24e24aec12712af0d8c1a649558dd22ca24a9c8dd0c1924be0d988d70c0d0be6092892e809f1dac3434037809e00dc39142ef85de0be448c495191fe12ac23b84fa8baf241404b85d6929f020c23e82b0929b23143f388a892930dd41f5893e928b0c343e182b6927f12b421b83ec8a1707cc15e873487e7142c41441e186ea14c41f5890306ea195c1f9419583c206541ba493d83f60c0415b493b895612b41ba44cf86ea16ac2a384ce9273015c497493391ba1f6c454492f80761c8a278c195032213c2496c4f703a613c2495c90f118e1b8a0eec50103ba136226ac98d09a924a628185051235249e47f84ff08e213ea20dc90b0836249623485188b37263c2cd469b8d3626343db492391fe13fc23884f686cb0d941a6481d88ee1ce23dbc9030c5e207234dc9030c5e14dc34d460b920a199432e819f023e2402140c6070502182a0fbc1f703c50bde3db82f7120d1ede3db890a924300fc391424d849a16ca285c3051041142628585091235247e48281ad024e067a48ec1c511fd245e643889d993a32ac44e46f58faa1bd2453c905037e229a348c5bf06f10ff6348868c87cf329c65c40d187ce03441fe491580e61d72489c073053d235e0d688d71205244663888fd988e316a47dcb4d02c22d3a47bccb305a632d2450ccff1a15164e450859283ab0fe42a481d491eb2d342ea8b4e91e7) (ReplayFast.packedGroup 6 0x9b40374aa1920a070450d887c8c330d54300848b0c31250615a8941056d2a761ed86e91202059c078844e953724140e080a710f92a2e0e08127035a025c1e881a693570bec18b89aa95130c04484471386ea1c4c346444787b623fc55989b5088d10fe21f83db95122a2c1ed80a911fd11fe1dd847e95330f943064a97945a317a4e6c3550e4f01fc156468792161a1c4e68726887f10fc06889b515692a56515830104cd219643389c910c927b6485859b13da17e2549c88b0fa6219231ec6650c7a228a081c7750205270e41389c3105121be33b886e85d3136426b8971009a19940a142e185c20ba253dc2cd0eca29ea548c1fb077e2772376c9050ca61bb2547c42917522efa4d7c66f135d0636480818d07920f2c0b4814492df0ab44b782ae89c324140e081ad099a069448185e509c11bbe37786f2951b173c0034a878f4e2a1a523c6c1148d294e2a4882c858f0b1c48546df8dbe294a543c4690e5d10a645c84288b0b22e42c24441917211023d6c8b90f59100e45c8402880b22e42024a85918a2942377c9bb0ddd2a0e2f2841509c2240a540c90b06ee132c0f5829e94ff14dc3204a7d80f60ac253dc89d06ed256e4ad890694f318bc3188378922b24140df819a85430a8414e81eb122929de1d483ab14c50f4e1d583d2904724141e8882294eb1cac24584e694e719dc2a48471130909be137870d121500b60898334805700ac01682ac80670adc01982ac84cf0b8c13382dc931f31844c744e1921e1c2427049e39202011c49249d5893626be329864e8fbf1f7c51448f3975a160c36788f2934323fc02d80e69287067c2b589e2914f1d1417582f50f221c2448546398c72240a411c905135e250c45342a3914a0a8c2ca45a19042275441145658bba24143378565134216824f0c8ab13c112d625a890a87f71a4429c83fa94e3025c47f44b5896a12e2526c43714951aa6485874f149917c62f685f106e916fe299862f0b7e1582189c3130d5129be2a1852a94db178c4a64a6b91160ce4433495b86ba243443a89008c9b243c3ed88dd0c99198609280308c6706b448088b70cc1188e45f86330c4522e65e586651791026e45c809b0c0e2d0a04dc09b16b5181e5a68b4f12b62cea0a0cc7f18fa09bc386890a818b240c45686068187031406181408de31bc44ea8516909f243445b86310c5e2024427837894c319bc33b8a61120929a641a890b1012119425c4a678fb624323cac9c90f2907be0f781e28127024c200474b810607f43a5830b05592996484805b060e091a531c15f02b624622f7c45f0bdd298605388fe936321a44d8885e94bf2ca4235890116ae2d6447d8b3b0891297648280a1035a15ae482856b033d296e48587a90e5927f61f289fc94b323240044a57918a178c45689328a47148c4824a558dc2294e14083788eaf09ac1ef82b486a30d441af467f87d616c2296ccb9197619fc65186c888731d5c296405d8872017447f4a518a92222c4104a4587da2912527c26f0e12242a526c69f0b350ba61748918949719dc1fc4a499a321212326c7090c99291e63886d3121129160268906946321d44458520914724142c6894703451936455864c8f5721d4451479f8f561e7c5cf8ba1172e25845c549cf87a217f41cd49bd921a22b428b49998db2218240ac903115a081a3f1c17713311936487864d137a1bba3f0c8ff15660f6c0684637902a155c40488190c6d1dce3b987e28907120c3f1444b89061f82214c42908950fd61fa8b5a9173026c5ae47e3939e1f8a229c9cf1a05114622888b908a63142517c451189928b62288c4a890333342404a2b815628b2102c567121608142e985cf0ad9127e054849f11fd28861b88908896302a425888fe8ccb1994481465583961952503c11b145526ce32b8a309337005451746938d5a1a4a49cc117133523e608680ff0db2284246bc9b312191c4624d8710830317940c04701822e1c0244ac7031441220e1ab888290e7241433988948b2f046c2cb458f812a24e20d9c1ad0366235c2c746f58dea243a34dc69b1205182e329860a8eb315ec439463f87aa1d62267c7d31219123e247890c88030034200446f8232133a139c31d04e51166503890485f3027c17c427b8bc2116423785ee82eb05d4055827b0c3104a62f281290c7e066a03ac3ef00e91a9e0f688f90d4d11ae243846a948709a415c4a418f4e12743ca4a0d8bc2283251fc5570a22196426b4a3d839607044c24a3b8db21b5c1ba4a3991861bba0f0c1e1120524ae0bf892b120528de2118808816b02d448c4a3583b20de2519cccb0901092e445824a945728ac486405980b21c8a518c37507d6150c2ef8a28945f1dd40fb492b921e1c0c45785e3125528b605683549457202429b86ca93b7240420e89da945314c42954499886e1262412c8330d5e2092380c10d0e021ac44cd4a2784ae08e2512c90f07aa0e82371c6e3121d22d645a86f69447072c4684a21915e27c62f189f0943f0f5c1ea87989373133c1ba492f920626e430346619206198429c89b9125d283e507890c941b11845064a1d860e0b72347c375039607040df843707d6092c34744cf822a04042ef84ce9437028c052835493a7195c33642638ee61f82130c26104c62462227c447089e16a447d8b3a933f0d5c12b816c930f32e42afc9d3198e)))) (q (q (ReplayFast.packedGroup 6 0x2422062c665158502d605a890f018a24341a08345068e0d0c1a88367094a240c45b830105ba1e1c24e84a1094623fc4d988e30d321c5c14882df05ca1a041d789188503128c4d940b5816a2422125c5770a861f7a0efc90f076e200c0bdc415073503363d384d2816b243c13c834506820ce41a1834712ae02d42a480c502f6033448689030fa6222c3d38acf08d2109c43e858d0736072c33288cf0c4e0bdc26983f303b2224205ac34706860d041a28339018a243c0bd890502ee15ac2e981af016a0ec413c839a82f7243c13c890d068e0d0c1a08345067224244ab87d3087a15ec066890f018a222c35288e5048a05ec2a4866f03aa10b420a839b119e1aea0c2c4af08ca17e2066c90f04f2240c2f2834106860e741cd8909019a1794062834106720d141a383430bba24142c681af035202d20a1c921120d03160628143149e077c48682790de9050e0628279121d03160ef849f120617fc06288ff014e241446f86ec818b0d04445890d03be240c45b85ff0e72191405683630286031447486a51211050e3ed8525118a29842a4847111de075450240c583be17fc39c824b093e19140568363014224343ed8903116e11a419c8347018a199432c8663030a1a7c551848f106614ec425884710da14c4483814309321c3c45485a30aa61ecc17441859212222c1a28341093e077c2ff87390c8a029c0568363121a1f6c1408ad90496190448180a10e220d1c1a180c50cca068c45b8339030a11a42a6860e830b06141dd84c48503077c2ff87390496190424f89030c8a02843888347068602b41b180c50cca068c46183c11212061605680ab014e0d0419c8345068e1a941808355050208fc0e5849f055a00cc0c28083020a13ec02e824f0912241a140c2d70471031648687db120622dc234849f06820ce41a283471116031417b89df0a0213fc32088091546211c438886d103a168c415882908222a240fe854b07761cac3ff424b921a240c45b8469068e0d0c445853f11ae14dc140884d0d16194c1258287131616e21b1c36312111ce61b489088c0708e411a8603120d19162ff890303be127c48288df0ca615ec32245ff83be0d044878aab015a17fc20a86a5121117fe4818469121a22dc55587390f6e298405388ff0142127c1a083430736278448688b708d20ce41a2888b0fa61524312832f119e0fcc313861f06f2190423b88d105ee0fac42685ff0f051ce61a0834302dd183e44587d3157e23fc32082f70cca068c3078a3b0e011c1623c87050e711c4648687d3116e11a419c83450e22194c42382f715461902555c903093e241447286ec862f0c5c37c49e186d22422477c85b0afe15dc38788a891db23dc1bb82cd99660b3465a481d8e06278235dc8ef0d760fcc476861e88bf117c40e41df83be178c481424b920614dc29f824b0b6e072c1438aab03452b9633281a28c1f072c47f83750d1e10dc30748d7921a046c0a6853711ad2a8e486869f15452b8e35484b4809f1194027451387820eec2894ae18d32146256fc43506f12aae33286048b9b17342ea837885ef0bdc48341df83be11a448149958c82165c21a860f932a13ea126ca3b0f861e6a0efc90f03be240c1268aab121e17941a0834304f2183a555c279121a1f4c1a0834311161e9c2f2839b014e23fc050849f02de29842a488cf10520fcc53988351012190421a8aab09b1183e48783b7073509361b4890883bf24142ee890283a7074c26c81d103b616d20e9c1d303be16d2116c22d0c0a0a1c12642f78c1e01fc17b84d695bb198c32c891a8dc7178c46286e2830b1ffc15681850e55180e026860295b72b6c4824ad98726151456c8a2a816b241c1a88367153a02d22e9c905035206e40d143cd8ba60f322a7c4770a9d285e2508a1695b706a40dd81a295b320840fe81e295af178440e4ad58d321c5a569c85b0aee27f2568c34106720d141a382450d4a1052471c9050352238a567c90f120a09143528414848b241c01f8723048a08d2557c567191d2aae0ed85b28dcb122c35245598dca1562520c9971392290205ac2e10471023e1188235011e02d2520c7a70dfe290254ec36704ad290624e87c30f2d265e37f87c314811ffe0f1802b06a9113e5558a9c87b72aac1ed844e8dab2abc3ff414182822abc36a48b995560f6c4cb47d1955e1f423d7caaf0f5d1b1e0a086c68f8f05043e345638282158a1f0c3db07c110960a083db155622e4212467587b62aac33a40d187b603422d4caab0b511e76555879c80172aac0058b71171114a655785288ab32abc2ac4acd8282321a563caab16dd2b165558b6c8b170504644414380fe162c0a1485990ba21643274ac387d22432560c4370cfd2afe29f88351385289e1708a26912318bc4484abd8f4e23942528790957700fc01842f785ee08c255cc8cd14a1262647284a50c9d1016555814107b6314c20246cb955e15f44c4453b93be1b2c4eb853a956f256c0a24753921e1c243a949bd8a6226f2558c96b045d023643a886480970234025837686130c241f14371866a1f4c1b888688217042c082872a955f354c4678d548f132aac5b787888b072e642c14aad92161bfc3d3872c95572d8c2f28b64955327e46864aa780fe08c2552c659000d2a8e48688330df110ae3d3872e84db1afc2c2407f88560134480406f80fe) (q (ReplayFast.packedGroup 6 0x912433c65707d6219a513c95b14ce219a502ca9f165224042d483db11c21aca4e6c95b13a6243213bc277139925b6271896c93c3228c1c889dc935f09fc47742af80f20b4c15749a9815a09124cdc587169d1c9e13f8726931726cc498c461126125b6245899b06a9255e6388acc847b011c119422f847a08ba204c4091011117e068845f156909164838211048925360238906928f12844fe49318bc212aa203c5e1080d24466598cb511da0b4416481688413095410448ef80fa0ab246fc541106a14dc455c62f0ac1225e4ad8688910316a45c0485d8b521ada42dc4cb0d0521666598cb511ee2072322cd09121a33ec2f386449097312462d481d8ed629ea26ec3eb09b9202e35b826c8fff329c3efcc71159a325a3d9c8ff09fe07fc27d4787886a16ca39cc809104d1c465a68b4f02ce0f0c2e6470f99462e5c4798bc1088228b45c98ba90f72317c5df8c750852162c62387c718b6050237acab5156613b452546ed92da2402322cca3193a1912372cca7130d1a0e15b82b303e21a0a370cbbf08511b2e1bb848904111af62d48b8117251aee02e8a4b11fd1a2e0fa82ac846b241c022825b0469191665587cf0e32098c51987e513f2343468d86c30d9518de4ad88648b231644483463583ea078a309c907041a289a307c7d3135a23242a945ff85ae08c22f9c2df1599164611c8931046d154e43885eb0aae22fc414454b8fca27e444b87ae8a8f07f4156452d9932329c2968aaf197106d60da81448a87151c514452b8dca0d52292c8af14d9129e01e8030893f09e417580a105b912463698c3c88cb1b143634315886e16ac23084aa85cf0c541738826885b177c208c5e106e9103e48382eb04610ff634f880a87ef240c45b86bc87832e7c31a8ba080bf066c02f858c868f26a42da4345847e0ada19cc6ad07f9026613c82eb01310c5e2a1852a85f7103c1bc8435094d0b9613c849084432394337864e811f023c48082210cba240a110c08f1202240c234890d01db088448140e781da039a110c8b7043714e449740b59202170c2118590811f243404788ab0e122374172894c811f243405a870b0e0e023c2518142811f02d4383870b0e1a023c3d3890d120611a410d8909120a243c1a08339068a0d1c1a183670d4a0f0447f89b311c60df40ce841511460e6c332849e8437240c05a87070e160fdc21640b5816a24220a1c9b31205031648688b70d3e0c5c54340b5816a240c2088905121a22dc047890f068e0d0c2a480c5093a128425188ff13661a6436b89390e2e2a1c38081fd12ee0c2c13588f1056a233c0418a3d03362b42062c90d068e0d0c1a0834506721f4c05a89030822241445b8469011e1e9c232852511fe03143c8885b11b2236c4238aa30286179431e821b084e1a642f982f6828724341a3834306820d1419c87d3120622dc05a87a7018a1e444238aa310b6023c208890f08ca149447f843d120a222c110817d05f619940cf81cb07f201740a1855285f724341a3834306820d1419c89570fa6240c45b80b50a9210444828469111624bc17d854a8443228c21382208be7144437c45538dca10522a5c9df0a7206b44f48906843724142f2842704350316486834706860d041a283390fa610f405a8903082222dc234808f121e217442586d90dae2a8c4d985e1110209ec34d837911a2072c30980c509991496486834306820d1419c87d3087a22dc23487a7111619dc56b83c10232043434c86d712722b4c4fe879703aa236446d88470f7e18dc37c4465920a240c45b8469121e05bc0bb856b0a4609ac213866511fe0c4417b8a7f125d10462528abd0bba194c3378858811f1e9c486808f0e1a1c2c3838411120611a42328908893f134c0d783af0099119624f890f06820ce41a2834706860d9c35283eb13660df42168905128e025c20a81a3073619940d781a9075e134c026442d91ca17744d74411811e1c1c385890d11fe240c48483c186820ce41a28343111610f42a4867706a32b044d9408f811e2422110c66503b3240c23482f709a6076452a421b920622dc23487a70bca18f42ef85e10e660bdc49784d306ea14dc0ec819106f229141108231052217e2047c49f121e24341a08339068a0d1c1a1888b12ae15243e9808f120a086c1a880a5012e0bec33288a302fa1b9420a4351843624341a18341068a0ce43e9843d093e02d43d3888b11fe19dc4818469116e2b5c1258a3b0f221e5c42d88d911b6211c3df81d514962a8c36f84370cb226cc2ab826485f7240c45b84690f4e1b8417b84d303b21b7c404869f104e0bec54342658d321be210dc08f120a24341a3834306820d1419c87d306ce127c48780b50f4e179410d80970c7a228c0d781a9120611a445b85df0bc20bdc269892f1476076429b8791108e2a8c1bc82210e6601341d485f8843717940478905121a0d0c1a0834506721f4c21e8549093e243c05a87a7111623fc33b87330c8e240c2ef85e114761e443cb885b11b2236c42387bf03aa0fe42dc8aa3086e09944d9869912721be410d863704d605ba132c90d06f220241328688811f02d455e866f0af61b6436b85f31312194c481404d920e013404740b5816a1c24486835101690d8e0ec84d686a30b9445588dd12990b962f18902816b243c13c80b485bf314c4848907187e1b4c48840b5816a) (ReplayFast.packedGroup 6 0x21143bb877f0f1a2a8c05840ef920623fc498890d116e1f4c4878905120e11a434d87a7093a2424180849f158221243be8a3b15460894320860901de13640e8884e832f065c26c425b987e291c48341e1998a30fc5db86cf16520fc404d8ac71706243c482817717162e5c5d68bc1088228b44af817d02fe24042c08d450f121e7c2018421120e348c498890918a61b4c2718c5f0f7231d42c587c70fa22b3416f8429177e26745bf8ac514be10fc2548a7f0afe078454f80c580020672058c8ff120622dc482890708d21a6c32080ef0162240c0e883790cee1892058c4d9093e0c04484405f987e2ca41f8809b0f122b1c5c1879f080610843678b97175a2f042208a2d188e31843da898f0b161f1c48685e719f634246918cc50fa20b7c566404d920624042c0890f009a0f5c062805f08d22114428890d116e2a8c05888a30cca1ddc46c88db0f1a135c1f4851104ca0faa058c90f009a0f5c062890310a2211448688b71546179c67d8d090efe1e345db89030d9e2dd4480858100be2a7c21f8a5f158a2dfc5948ab311fe26d41ed86b517522efc214846915ae22dc48782791a8a2414483888b1a4624240588301041a2e2c1dd85770a8e23fc11f825b04aa0ab4019808306ee0f1413d45478b220b5c171887d0e2e1a6434744e1907224a213dc6410aa10316487804d07ae211442b8851120611a461f8bb716520fc404d8ac716ea2e0c4828a89158a2dfc2c18bc1088228b466289010b0235143c4879f080610843678d091946348c4868cfb018a22dc2f384e10f4e11a461f8bb716520fc404d8ac7170624145448ac516fe160c5e08441145a33142c08d45121e1e243cf840308421b3c4838ca31a4626d456b849d0f2e2424629830d0da6317c3dc8c750e1e162c5c587c70fa20eec56682df08522efc5d486b504f6228c27286650c66135a13dc8b7120216045948ab307b62a7c2bf83eb08b21a6449c818704f61c5a270c8ff156a228c3328633125e2a7c29b86b307b61ad45d48bbf0852311c4c78c610b161ed43e387d105be2b321f4c9030bc2128436f836386c6134a13dc1fd12dd013648189010b021384482890f07aa017c23483e90e66191c13c839b02de222c48687d304f62dd44818581155624342f38cfb1a12348c026427b91fe228c332892f044a152413d44e189c22aac48144e191fe2ad461f8bb716520fc404d8ac716ea2e0c0688a5f158a2dfc2c18bc1088228b4481890d116e243c3c4879f0806108448387a70a8e30fc5db8b2907e2026c5638b751706034452f8ac516fe160c5e08441145a240c48688b70fa624042c087890f3e100c21086cf120e21243638aa31212314c2f086d318be1a6c3dc8c750d66162c3e3864508522efc4ce8ba909c21ad454f83da8a8f26443cc8791061a12840a1869912721c5c54381fd1212314c13589770da6317c4a087b918ea26742c58bbf0f8e10a432243e992021604487890511161fb452e88ff07d209e41ea805f114619942bb854904f50fa652e88ff11161e2c4868081121e0eec2c087a70a8e240c234890d121e0eec2c086c71212178425085ef0c3a186c30b85a107d207f433289e08a8f26443cc8791061a12c4250852302860e442a389388f1730fc59483f101361e245638b7517061e7c5db84030842297455a80d114be2b145bf8583178211045168903133a2efc2148c4718c21ed44c7858b0f8e191213dc90308d2243445b892f0a6e2af448688b70f4e11a4424878b14762a8c13d8a34957b21a43fe87f70e2e2a1c413882912ee233c4f74a3589a628d426b44e1920a025c2704645998a3514691864505be2b3252ec7ed1202160448789051206222c5618abd07aa2974486846915ae2b0436b83ea957b240c4988abc95872edc4818b75171624042c08d45121e24146848d23121a33ec2f38aab07aa017c54f843f14be2b145bf899d177e10a40584ac190d2256c48387a7093a24243cd820d0f8a1efc17b85490aa50bde23485030cb20bda4a5c66512952af63d3860d0dae0faa557c7e1087e175c54f46c78dae0faa06dc9050c02109a058cc3f16520fc404d8789158e2dd45c1879f176e100c21089030d9e2e5c5d68bc1088228b46238c610f6a263c2c587c71202017c54f8469136a22dc48289071946242462982df06021b4c1068acd193a32ac3d3849d0f9e1c6422587e50f5e346c68689f9090214b436386c50b0a1afc35b83db1566029c45182670cca0c44497885509a2135c29b8a3480bf24140508426809b243c1d780db120a0f5413c8c3f176e1b3c59483f101362b1c5c18b8b172e2eb45e08441145a35143c4879f080610844838ca31202242462983010da608343dd8c5f093e31d454f858b136a11a421f87c714be2b145bf899d177e10a43d382df159a327465587cf0e32112c3f287af1a3634344fc84810a5a1b1c36285850d7e1adc1ed8ab3014e228c3ad805f0cca06bc17084d101620132555c5770f4e11a43068ad714752a2652f843f09521d6454f40e781ce23fa477c30311dd0b266598cb505920b4448c4a7f8fc210fc2c78a9e82ab055459d41a5837a069240ecbc10881192668a88371a2d103e2ee86530c910b4e169881c83f3241c023840e81170edc1aa848b03f1009e0198027011529ee5ab8ac4845f08bc1184a6790c6275c42f4a55813e))) (q (ReplayFast.packedGroup 6 0x2172163c72b121a22dc34c8939103614ea12dcd2304b60264566852d193232742af8ca7195632fc3e78a330906114c36a41dd921201341b783b703ba0f3416f88dd120624c444582c704d615241a8890c858f241c1b786770a92240448281ad06560edc44583a50736191c2f2817d02fe189418a84e312da017c52a82f912b60174551890d0b6619fc2e68699058d0b7e4808903009a0b7c48443cd9202240c02683b707ae242416fc93106620ccc193832b068a1d144838047045e256c3f5890d14760dc20eec90312620134198832b076e241444587a7093a24241b78549068a0f5c4e4879703ba09ac1a8890c83bb1efc46e88d911b619dc2a4849d0f4e11a41d289c7128a0e6c323828f01061794188861f0c52205c16f88910c5a21140ee43518cee24c445b87170d320d420eec1dd07990d163068a3b0bbe092c48643158a921fa433b8931062a19fa19bc653081e26dc27a41cf86ea073c33f42f7921e22bc37142df8c2a074c448422d845a1902163c901129a09ec45b890c84f7052c4ef851684cb241422c84cd013e105211fc907120a0f54054846902ee2a6c47f8279041a0c044868513115e222c3d3849d047e24140bb83d5153623fc48380a9093a1e9c2348279041a0c0448685130fce22bc44582e305ae0b1c52d831110fa1a640e588f90be224cc45e88c104ca256c438886d05ee168c2f586030ec20d12132c7e711f217c447f849d121a22bc43488d710ce1df42368264847f164411f82ad006625040418489078a09ec24e87a7120a1f9c4ad8a2710d22a8c2c0877d0c82135c4bc894a84f708bc03f84d90c821a7c3b28a8684cb165c1bc4225907a1a2202fc123024a017c50941b582b606d20f0c4531a1902a6180820d093d013602689030ca61774252857b04410136481804d11ba1492026c903121e241448380a9121208341ea830108d209e40268d091116243467d87d3116e179c05881e1014e1d6c133886514b61c5c3fa87fd125e19642a48829104e233c307876113dd078661f8b2907e2026c3c48ac716ea2e0c3cf8bb708061084629890712121b4c3dd890f120a08341ea8301093e2a7c21f8a5f158a2dfc2c18bc1088228b462f8c750b161f1c481846904f235143678ca31202222c69188ff156626d456b83db0d6a2ea45df842905be2b3464e8cab10ca127451d87cf0e32256c438886d05ee299c22588db0fca15b43d78d1b1a1a27e4240852d197202646538585192e1afc64786b705c62e2c2c883bb02ee11fc11f828f056d03be0bb847e8187199449740a9987e2edc48186cf16520fc404d8ac716ea2e0c4878905015205dc5c58b97175a2f042208a2d12be1794026890d0fa602c42f38cfb198a35143c4879f080610844838d09194624044458d231212314c06186d318be1ee463a858b0f8e1f4456682df08522efc4ce8b7f158a297c21f80d108be2a7c55a87a71476175c24e86f50f2d02a6026888b1a8a243c5db80c3187e2ca41f8809b0f122b1c5ba8b830f3e2edc201842118a6241c48486d30f7624343e988650bce33ec6628d45121e241448186cf1a12328c4808d2308d21e9c0f083d71392236c0778ab501a2297c5628b7f0b061c3c5e08b8b08820704516887d18be025c0548c75153e1e5c2c587c70fa22b3416f8429177e2ea435a83db0a922b2c56483370a3a154a0f0c90308d230fc59483f101361e245638b7517061e7c5db840308421eec48687d30162219445b885f1476178422f84a10bde297c5628b7f0b062f042208a2d18be31d42c587c70c8a10a45df899d0c3a185c30d88290fee18220cbc659125d055625084a3028503be482849d0f2e195427684e509de21f444f809712ea047c57240c3987e2ca41f8809b0f122b1c5ba8b830f3e100c2108c53120e242436987bb120624343e980b1111621942f38cfb198a1b3c6848ca31a4623fc55987e11262297c51d8ac514ce2dfc1eb88db0b062f042208a2d18be31d42c587c70fa22b3416f8429177e2ea435a86770a9221b4438895b120622dc3e989071652240444584690f4e26d424e879707b61efc54f862d0aa6011c2818659000e08bc30285d113be030a058c5df0a85001654f8b29140a16a4002844e813330fc483890918a61b4c232405f891618d2026cc3f176e240c3678b2907e2026c5638b751706243c482804d02ee2e2c5cb8bad17821104516895f02fa05fc2f28d450f121e7c2018421120e342465189011116348c4868cfb116e179c02f80b104f2084c18180a705ba02641338745153e323c38b84690d3610fc34f869914be1acc5628b7f133a2efc2148c47131e31842c587b50f8e326c65587cf01de240c2348931093a19040cb814281df2ad41ed86b70d7e161412d8acd192e1c64653844b0fca1ebc68d8d0d13f212042968cb911ee0b340b38405167605541f5860b07d102c6662890d0bce240c67d8c3f176e1b3c59483f101362b1c5ba8b83121e24140bb8b8b172e2eb45e08441145a257c6a287890f3e100c2108d091946348c0f08ab501a2297c5628b7f133a2efc2148c47131e31842c587b50f8e1f4416f8acc80bf2edc4818b75121e24140bb8b8b12be05f40bf85e51a8a241c3f08a5f158a2dfc4ce8bbf0852017c109890316ea2edc6a28b8b0fc2297c5628b7f133a2efc214805f121a22dc3e9890f01de) (q (ReplayFast.packedGroup 6 0x3c50444518f5a1142201c40308a110862018420889b14a422644458a52111228ec58b0f8d144e2c58c9c89eb162c64d43f587ea2b1a04dc09b158d11065e1844083332d64562418d83320632277c20d152913b6474861889cb273c48744d194762522207c40f12090cde19b8904895305dc54544a78fc6241224fc14d140d125e086893889271c2c49840b18fb202c2125c5df049511fe22e8ad6883f025425343e98bca18f20eec53b1219041e4ad8a6a80eb1594482404b93be041a017c1fd083d00a6017802900e900d601a804a83b324044838905148223fc02f84691392236446d845f0f4e07742f2892b02fa1054271800104e624340aa88b707d22a4c2fc886d12b6130432c81d883bb290447f8469120a124c23f812303b911fe4518665125e277c39581dc8853240c23280051116285c2148a67121911b609289a887bb093447f8907120a0a1414182d905aa284c2b5822f0cca0f72214c6d70db210a2232c903000a15fc2bb8a1706ea28ec380890c88bf243c46188dd0d46243202fc12500bd09160928244885326cc486406d80da129403688e500da15ec48186530851113e5da86e0885319bc2ee864e882323fc08e8994880b11a445b86990f4e1cba1f4c8b70d510cde2ee833685b70b6c2ff43e791fe11f4466892309ee24b440489c310561504357864087bb01fc26843cd8942128c1ba438187d6133423d8a3c86e316a435a433194260672181c8b7150d0a0648281c102ee21f2126c90507aa0c0a0bac7a7093a0932036c06d000a1f9c46e8895120501b6481890f000a01b447f828102e90c0e0bb8a9a8503241448387a7014e0c0c1ea8469111615241408267041a2422140c90d07ba17e20bac00502ea2432115c8cd0d621fa45284229841618d2109ca3b06ea128c3cb41758f4e1f4c4668a1714a201343a486b105021e5a08cc7950f2d01b64878905000a2404520827907aa0d141dd816f02ee2a6c1d0890d000a0d141dd8a4107aa09e423488b7023201b4180890880db222c00287d3157e240411587d3000a2904483828f052e05d419882e3072608a4109848f05ba190424e87c314561544036808314850cc61c08117079908ae35486410f860cc411583dd15590cc61b8811706610dc624b85510e8211e452d837087bb1cf439f85a08703241c0028a4105c6240424b837108f20e04484820d0b221e9c3e1825d0f36154446d88d90c8214443a786af0d3e0f721c0c9070db616443e185511212190412e874f0d5e1a7c41983dc8233222c00287d3157e22dc5208469120e240438281190f520b8c52d8ae306621d0439b873d0e7e14042d085510a8a125a08cc4690e0a0e0408c83cc87031f4c1f5838106e10f3651d870087031514514437187d6125c1ba843714762a4c522895b045e24221a2c8cd08fa19dc2a489848663046451d8700864f0f9c240431594be2b1217ccc73159902a61ea80a8800b001448182f78bba194c25282218af60882178c0d51231009e01382b6800b240c00282f685bf190424b84d885a3317c63a858b193632ac3e7814104c6316c3f28c470f5e10a468d8bbf1a1a26744fc8b7f14662b1465e8b57040a2d3a163c735056e253c18684f284b710d427d423f8106271a07acacb01ea2b220f1c9450f2d07761eb88dd0919051e18589ae809b1b6436b89b2800b01344808005028e240c4848279065624141ea816f11ba08fa0a3c905000a05dc026833106660cac4808907028e07040ee8005009a051c4838901121224140bb8333076e240c1eb8525038202040c4896106620cac1858a91135e25bc13e83811426243402f87d3116e25b453a88f90726277c23487170c121a6420841dd90fa028c0f18908828f23fc002804d1206077447f87a712060f5c0a341dd92120dbc3d389050656222c2a4814711ba05bc13583511219051e4988344800b241c482800507aa09e4026833106660cac1db8901028e23bc0f18908828f243448188ff120a0014026890904f20cc419583b711160dbc180893d055a152433b8083130a23141d2828f06a100160028908822b04544a340c3828a051c0614005800a077447f804d06620ccc19583b712020c2c4d7890703c7096c13e820b03c5096e4818469076e2414509805f12da105439584931146277c06140d9920a025c023866112da05f44df405f814a2aea002c90912060f5c2928d45120a257c5db8b2907e2026c5638b7517062e2c5cb86cf175a2f0422081dd156a034452f8ac516fe26745df8429145e23fc66287890f3e100c228804d06620edc651890106de0c2c59d89af0892001406c89030d9e0ccc1958bb7120a2dd436d8907187e017c4b18c530da6311c4b68c5f0f7631d41c9872b0b1628ec48689df0f8e11842f087d3116e123c12d86090b0a0b7c44840d9920a025c0d68331076e0c2c4d7836112be0f241eb80d906660c9c1958903120e011c330896d02461cac266810b13be06f448687d3116e0dc447c848f12b60b1c1178a110f520bd417884610bc217e448c860905a20abc44880030d9500160ee8ab501a22ca4026836f1676112448183d70a4a35145db83f101362b1c5ba8b8317162e5c3678bad1782110452f8ac516fe26745df8429145e33143c4879f0806114465180050d6e1afc2c28c49131e31842c587b50f8e096a16fc6bf11ea) (ReplayFast.packedGroup 6 0x2edc4818b750d9e2e2c04d8b83172e2eb440e800b0f4611444848c530736233c0a0890c84131b3c6a28d231a122e2c2f38907187e33ec1d641418e12351438383eb0dfe328c69185491a12179c3e9832b0a6e16844838c3f07e620a466288d911b633ec0fe86d3145a20d441b87bb18be31d428e82d10282323c62d828f188e08243708711096e26722a2c5450cde14ac38587070aea12ec48145458a56151c48285650e160f5c2a283d11126240c29b890c8acb023c29588930aca3314195890c8acb2dd459483f116762d0c2b28677156a0344224819916fe240c3678b8b01362e0c5cb8bad00161e8c5db881d08a2023c691852b0e12351437f890703be34244868cfb0bce30fc1d64565811e14ac4498565198a0cac48645658a56077c4498bb70a8a241c04783f912061c2438587070dfe159421b89b31219159648186cf17162ca41f8809b16ea2e0c5cb8bad00161e8c40e84511a4635146848b3b16862ad4068844903322dfc61f890d19f6179c1d6425f8c3e097c3134561886e0f922a3c52b0e12243a2a2c52b0afe15dc1f24543920a05fc051887c84bf080c12f4537809a299a0efc1df0a6e17744814537920614b40ef432b8f021c1c385878507d6299a0efc90d0a6e14ac383870b07d6023c51081df07ae299c026890283bf240c48485370a561c243838905120e1c2c38689b306fa0cac1db839b03be05fc0be84e28a83072c530887c8a772dfc4ce45378a561c24487452b8a562432296c66f0af612ea004c7c1119619e4004452b81b2193212fc82907e6097c1bc450f8622065a226c4710c5110ee226843a8977194c4c444b794f62dfa14bc297120912ce62d85a910163122257c0af06310ade0fe873d056d104608d841081b3023c06c4481903216ca23dca2f18bd11b665d848088cb122c4fd445f8bfa14aa22ac08312dd111608b837888530c1c1bc42f194e626ac1bc409181220bc2202c44306ed07560ea86b10ae90f9e29b850e87bb15241f943cf888a11521d6c90918a61b4c387439f8d5e16821a8c3bb0e4d0cce47f8abf0f86270c208887b10110cbe47f87c307cd0ca64ce86e0860f17242e5891a85ff0cbc195839a85ef25ec1ce42eb841a287216ac05f04e6105214bc0d1156a194c439428581a21122141cc7509e904ee13c813a820f241408f89a281b3242408388e501b1041e08380050fb6225448142138bba2752083c107120623fc002824b08fe05d209dc3b70735041e08380051116240c2bd8212820f04ec0838908827704ec484410780da0c7448289071202017c20a8106827724041418005111601b40fc836d06c22414483805f041a04ec20a80a710fa06f4481824b116e285451d8a670b0215fc1f588a3139a1a640d786130e2e0eb41d4839e85070a1403680051212290447f890703f22404482805f050624143d3890308d20a5c48184a102aa013434c84970e7a0c0a14bc79102321b6c39b81df04d617e2142c2f712050a0e3f6831d1506041a0fcc34303f109161a181f8845f32b465e416b969a05ac5a7421394ce092c02686d7096628320fcc1f905ee240a0fcc0d9121107de4cd8b4c83b3284c26641d39a2a20dc68b41cf918e24ca0cbcb4d0b9a2d3a083c903000a041c46e87ed1129041e4818901111601b43f68107120e083448283d5063e0c7451581d30f4e21f4486832906c20db400288b7032e00140368901020e241c194836f06c20db444581ce832f11a447f805f037a1dd425d824b142a07dc50e8a3b10ca0b8c1708a670e2e17e41e788db0ffa1d340cb85ea83a707e43ac8636839f127423487a7121a22dc48283d5063e0c74515887d039608340e7805f060e1dd425d82dd03ee0b8c0e983510a7a2b8a0e7c24b092605d446d88d908fa12743e184f30b2e13dc21b8503131610143a784c1095e22442e5853d108214dc2b04107920601b40e789071202241447f831d020e0c7c50d887d037a017c3ba890d06520d841b6800504960e24483848b0742084c1d5829107520a3c0ec421388d21e9c45b87170bf21a6439b821283ef22dc482887d037a0e2402f858107d6163434c81af0e2e0c0c13a875507420ea414881d9852e246439282ff019e27020e7ca410009041e0368005120a240448183d7121a0c7418f87ed1116092c0e7810707ae243412588b7120e265c47f805f0eea0e2451d83eb092e1a640ec41078bb2041c51d824507121dd20ecca1f08d21cc421541cf8962286c506817511fd04ee14181f681b301b41b780051116241c480845f08ca10a446e89c907ae14b409d8047045e0bac3d480d9120e14b4023822f120a06b4195845f02ee129c47f87c3086212c412289bf091903664818907120224141a288ff012e073c0bf80d8839f1524466890510fa072c51e88d108ea11ec48688090fa6092c380882d039e1d1c08c413b80da119421489c90a5a2374002832b08be0f5c482813b02ee12dc48187a707ae01b419783330656001448081d908d20f7209dc4650852272429688dd000a117c48183d700da0cbc199832b000a241c482890103b20d14106846d11fe029c29d890508da0e6c14282d5050612ec1178a130e5604ec2c6453b82fa105425d81f68a5b256c549890c8543242c17a82a0820705f400981028127004c00a8092822b03fc08a4117821a045c34945298022))))) (q (q (q (ReplayFast.packedGroup 6 0x79e2f28415057a240c48281e706290af620a844f02f20af23b4cb4314f5110640e84410a762ed2379c6f312191d8e48583df126d1d6e0bb8106858f1cd416388fe8e07230c38188a88aab19042aa47598fda1f540b746f18de224322e3c90d0fae1e0a0b8c1710b8e240227ec04d13a513c608688ff0cee13443e184f089932e5c5d64089899213f2015c90903f60edc01580888eab243c13585c88b7f14f42df474f921e05dc12a43ff91fe19dc1ff4089863e1dd404480218042091a353c7d3111620a2189c2fd05762502017c6a7062600ba3a4c90102ba0114333474786020e8a325c90111ee0b3442c875d008a192c0a289df112d1d0648584cb14fa2a02137c90f02761c8c1db890b07361e9c13781188957117425547319116294a397c9230e572024122464d83da1932393c7a10231086610c890e8e4b243c1cd8549077d1c8e48783b70ab51c3e487816f12e6156a380c1f510090b96172890e8c2b18544ad8701120d055e029815d02ad1be6022815d0289006e00d890e8c9b07744d286f912b61932382c95b06ae2192315c379112211d4315470195621c0212ac90f0772156a11bc255046d1c064ad861504611bd6443886d10c91bce37c89a70df91b8e3c989d10f21166629c85988dbf222c55f463d9212083431e40898112008c1aa42e985d2241a36ac46912e90fb636c83ec8c4f07f40fd8a848c33242c03986188be317c40a2423783d608da2aec76306f108661db855c825704ac10c89208407189c101861e8c8b18a432286208d9724343e98a0e8d8f170c21985b68d7f17940bb886e8a6714cc45546af88ce1252059c1cb038a2342057c0b3015e0a62348c09b07ea0fc42438b3b155e2c9a01ec09f007a0162275c8dd0e361c74275842f133103f61e5833681f303f407c86dd066d164e2b4888b10c914ee0bb82bd92062dd429d42b1920215a4348859283e707cc15e82b0887b2404486853910ea1a4c217843c833f072c337819e8d4b233c2a489848a170edc135850a8d47243c20a82f68d27243429c8875103d1a3e4828a13084d006e461801b13761bca2afc55f0ace32e2278c47d09e10bde48782f707410ae60fd830b057116862b484c4877f233c1db85a084ef0efc13b468389b601fe03f8906873b0ebc1ce436587761a0a090c12106c90f6e45c83db120119c6480803f0885198647f849d0f86154232ac907041e2a9a327c6650ca616321fac3f5169a026c1f88b29164e25645a74353841e0d4a2a9c9d70aa50a8e151890082eb1bfc0ba405980220162143c2871201073e38a81ce8c07180c48645a9824e16a2016c36f00590e8e1d18908869f083c1a742dd841e0b7209dc13b121d14b62ee852c842719c4109455b921e156c1cd44ab8e3a12aa2e2c27d0b89040e0078102803f24140bb85d2803728e44874019803600640b3401d803e00740b3464d8ed224022fdc1ed03d217ec48546458bca233c44d839a8c7b1224484824f126a094231bc875096d18d60f6829882db0d5c0b64141828224122e5c5cb10c5186e23188088c330b0414e461590ea240402389068c2701c44b2461192020d5c0ef460b920a105450d88b08c0714e445686fa8bef005c008848b07760ab22d1c32106460e5c06d44c58fa6168a255c5f7095507be48785e3118a13120f2c1e503dd17fe65d855e8be3200415045ef89d6295a049c07d012505264ef85390291177e1dd89dc8bb325ac12445cb93b221822e4c90f076e1dd41d245c586421a92269c665035a134a2d4c5810b47222c4324595920a180443e817f03b1162e51d8a988b0b24140d685c48aef0d542718058862f177c18b40599396016214dc90b13e60a6a2bacb7f173223ca0ecc905035a076210dc9030cba086a2b8c4690f4e135a046c571011915960fd8032836b06d4480446192061184076416782ce1ba44804547918a11c4315454586ae257204ac0950e4514d653c8604874709541d1452b8ac61f221a7c34f04b2137a1d1c1f104a10a8e486890301da14e445b84670d12207c1514287920614cc2ca828707450fde23483f6896f243440486fb154614d21a9c25706a608e221ec2a30df500b61df81fb0059102645b841a87e7191c28b43ad88320dd21cec3b312310d0e417883108110cde1d9830885bb0d5c21e42d186020b7214bc6310c21091641589ad104d079e2bd82968163222c05889030bba14b20a0c49b066d02c60a080b106de2422058c2d103ce2414481834307a209141eb870b121a02c451d8a668687243448181e70162179c67d806d176e24040a088fb16520b44557846b14f62e2c1f8809b170a2e5c479881d16ea2dfc367800b0f3e114468487090dfe1c2c51d8d4512120da46918a67120e30fc3c28cc507590cae63a851c85a3243c384806c847b09b4367890280db023c03641e783ce1c2c38383ea84132244233860883cf023c0a0806d06de24220efc23d12010506295854502821c240f3870707d6243448783d70686079c4498537120505062a281410bba240a0a0cbb712061b3c5c58b2907e2026c5ba8b83172e2eb440e8b3b1686077c449852b0a8a079c38383eb0bbe0f945268ab501a211240cc8b7f00161e8c228808f14761c2437f81410bb21e14662820912190506295870d0a8a1794384839d12022ca41f88b3b1686077c44981e7011e) (ReplayFast.packedGroup 6 0x2b22183c31f02150816183820480f701ec16089668c9b0d940f6804280a7122402983768be3193430a4365956e09ea162c90b1202011c2f8421786ca085c16241839742060c5cf47a98d22037422047a384d6132c4b3444d8c6211322a5ca331a8a152a3cec8df06f11766484830d0bb225a23cdc2950b5d0ec60f68762874f0ec41d3464588e2191227bc50909ed0dc61b8869685f30be464b46b996861ae231bc90d0fa618da3ccc9570a2518d637986470c69073e45681ce8f2b11ec27a4793988e1be23c6c88106e11a0e02386828df31adc37c4739921e0edc18d86808bd717ac434416d82da241a175c70911510b8e18d8739121909c613882e305d513d6141898d09e9014e0ae805300cd1e2e1d783a907491e260758b770ae91ab662386ac8b9301742e44777830218aa3adc17f0c751d2e0dd84588d8331243604527918a149a3a3c70d0e120e6a11bc237120d1c9e46d888914b1176e48280970bb51c4e321885d01e207da2b2c3b70ac91c0648386d31211139e0cc84e71651146659d85188df313d4377cc5318b51b8601e8354882723fc02b84128dab1b6452246518cca19442c646c581f60c62159c3bb04f20aca303c05104a510fe29c890c833310fc53d81990c0e112234bc9030d9e2a3a1fec39b121a1fb434b43b58c8e22b41d0428787620ed412b4207850e081c1bc880907f91ae653d897f01a10b2e484820d0e8d0b163ae82c50596298a2e4c05b0b61051e1db81fb028d0c3e1db89c483e70edc0f94059861e016206fc05b01bd161e4818469116e086a068c0d114f6066430382848a33126c5a1819909ce2ca414244c98f3a132226ec68b0d221e7c07584dc80d300440f6858700d2146432385c887c3126c1f044f598ee13d2289cc770a25147663b851c828328bc0a046b7945e318235aca2d02811ab65168c608d4b2eac37043f587ea2e0a34ac3f51709002e1fa800a8137026c5c1469181362e12345c09b00150f6e1ed86b48c870f6c35b446b87b62e0221fc43f08d5121e21f848681a30344235435386a6241a15ac941056903e600a864281cb039407c43f787ee240a26cc70909b1103e20789048ceb1d6c482403d842200f232dc3bb0d49192e377890e8977072c04180d709f50bce25d890e835f0bcc0d7434f869e241a0c1c11b030515e63ea81ee881b2424106840c89931e7c264456f835a15e226ec81d0805132626e840289370344243412186360482109c2130a5a240a075cb8b0d9e1322039c0eb00e6031a109c21307e2026c5db842100161e7c5ba8b828427084c29689028427084c243809b00162edc210879f16ea2e0a134c2690e01084e24d864b01a22ad44728b290ade084c481464b8d222edc325842089372ca448185690cb6243c46e849a8c97002c325879e8cb7034455a84370db21a52325cb7517050b263f388f882cb28ec43541639222058c0b282c88c871dd440146398cb21b9a11ec67504790a6648582f513260a640f68a0e85cb1fb43f382e4880b196c00341eb920207ac1ab84048b8f243445b85c684ab0954487417b82f6243a076c90308ce03b230fc8eb149e243a27cc4b1094a066a250c90f04f2289217cc2f918a61b121ccc30b0bed0e3e48184f907320e3c2f2861f09421c7450a887f01060c2c3a582ad03f623142a4888b0fce208230fc6d90dae26cc48644f989f2240c36c86d71366243227cc8ff08ee1c7447f849d0bca21fc48141d189aa074427c461391fe1f0c1ff45fb86aa00fc2bb45d18f7a1c9a292c7d30d2d136646e85248903203c24044d589aa13622cec5030cb21b522c5c6650ca2190a0c1c1830c711246659876119690a6e1ca83850535095618d825487c7314c48481410f76124451641cd9216162c0474059839a0f8a01dc60106aa1bac01d8058881b2424180840c8b1707b428c45878bf6243210ec90903ea08722bcc1270ad514ee33b857889d310541e88728856b0ad439a8083119e187a10ec21d048d139e59d86e90ed113762ba881c89770e844be84e6893723142f187e708de1ae2246c647115a1cca001c90d196632d447b88ed13d6000c32543f987760fe219bc373066d0fe6135885a87a717442dc40238df22402010c90f002e0c7c0104017802e0044487831d0919008618683550046008219ec6db12b60cf4336439f937a24320bcc57b02f10c560c1814d0b9908863588712835f06bc1e4835b07a5079e24987a70b15063e1358355082a184a0a0c7b518a6317a007c00f1566034418a82bd11fe19cc25d400f801e2ad40688315057a19bc25d40dd96ea15d203cc8cd073e18aa007c00f001a00540f3400f80f2003c00b81e680f3240c2f281410cee2ca41f889010c4a01e42f2849b0ca6088203cc905057a0c5421f8aaf153e2cec0d68097168629ec5a68b4f0b0e063c2c0853b099a03744848b4f0b3a16042f2886f0cee18945a6858700f210fc54f857f07f2107c48343f98cee0d542fb80010d4a11dc26e418f9116025c2f2886f12120c2c07580790cee0fe402e84e901d21a940c785f7083e241a2fbc35509161a2a0a0c67702ee0504481457b861602040fa85f6889310fc224440f894a103a25dc57b0bca12ec48145af87ca03622cfc1610b79065e47a819710121ab4122453b8b5e167c59d8b4f0ed1113e0fe8244857b24145db853b0dc1)) (q (ReplayFast.packedGroup 6 0x242c5ba8b7f06521e4c2b387cb188e0284662826b013e025448486d304d205ec1db8d0918a6078a129c52d120a0234483890d121603fc2f38cfb187e084c48081af023e159c64883371652175c55980d10d2202545db81ab0b0a06fc0e380eb04c2207435a856304a60f5c1e883d51a4633145ba8b7f06521e4c3e5826318a60a660688b7f0652311c62d8957192e08bc0dd8a33130e1b5467f84a30eda1e52129c9070a5a02344808905121606b40d0817d025e24220ebcaa91a461e7a024c04903ad00ee0bf817d007503b64c38aa901d9078e62d8957192e08bc3b981bb994e0d1465141338c020672097c905023e01a4134803d013a0672073c901121609ac482811f035a0b141ac8047035e06ac2c281c70ec60f7c0f682a104f502fe48582f507be01c414f829d03da0fca046c90708de14b4482825302ee208c0468095092628ec0dd80bf0fd2078c04a852d04a6023424981bb017e1fa4000846f14761364482817710460eec0df83d708b2039c2ca8133025e122c30083fd0b16210c15141e3911626c20ddc52d04a611bc0468095092628ec48281771046078c1eb81bb0fd2222c4d841bb8a5a094c046890502ee208c2378095092628ec0f183d7085e26e40dd85ca83c714b4129846f011a02542498a3b0ca21364482817710460eec0df845901ce04cc097848b07fa0e844ec88850c8e243431b89090d9614e443a847108ce18c405486990d120304319893b106214240d086af0da21804390871f03ea078a129c46f011a02542968905121a1f4c29c88b710ea241c09486890d9620bc41881ed0926194449d80bf085e26e425b884f06fa11c42338633053204c406083d10bb6142435789090ebe0da410785c5025a1054230830908e2142412984fb0f7e0644263888286130c8c1a6429988e2124c217846f14761944418882f0fa61eac29288d9101a2044284862105321aba060c8d901810a663af812c837719dc2a4888b127e10dc2c485bc81770bf4362408d811a1fb4485826b0a5a241423780bb070e241c14c8071121200f42fe890d10ea13ac52b40bb811a1fb42968905121a21d405d83d10b2502ee484852d120a242c486808d04d606ec323838506f60ea41d586cb054e07b417781310e9602ea0ddc52d120a2424483803d121a242c046826b05de0c84191841503760e82177c8750b410a9e1b983088377242c17a86010dc21cec03882a70539023648688750fa614b4482808d02ee208c2c9408d812a11bc04687e7118a178c486853910ea180c46e85ef095a1b642b9841910d613dc505408d8a5a241404683d1121a1f4c43a8592811b242c2968905121203fc135890d0fa621d432f8733073612341d583b30d9607b4445808d08b206ec05d856910c902ee483825712160bd41a78353122e0bbc1ef82fd01760c6232fc90b0a5a2414484817d02fe01a448346518cfa1f1439344f79022260a046c131011912461ed8a8e88c3241430080db087b194415143ad87920eac1d04309838e0c22177c90b07be0bbc14f433787e2126c59385d71565094e23884f6840f348c36140bf88de28ec21780be80770c8401d41b19a361212096c66b0cfa246a094c90d0fba1e0a076ccff1a36342c52484650f6902fe49d83ac812b241c47f852d120a025c0e280950bae240405f83d102521334332890d0a7222dc43a87d301da11842e3843c8253243444587d3011902fe2968905121223fc04b81c50e3201f404a85d71202039c370890d000214e445b88750fa6222c37881ed0b8a023443284cd0252199405f40e7920a04b40be845881831e9432f88b4817f2404230842f120214e445b87d310ea081a05cc47b188e19ec62d826312ae1f94248878a812b14b447f85d7120a071404b80c102620f4426688b10cca179404a87e7121a240429c88ad14ae205438e871b08790256060852d120a23fc04b890b038a130c1e888b102fe04c426689090dd623fc02d836903620f4409881c5012e268419b830b017e02544ff85fd03ea0d3407f82530172039a3d5ca3b0f55030629688ff120a071404b89091342030447f852d121a1f4c2eb890111160232060c0c109991dce51989870ee607843f2879e8f730cb421d47b5865a0f3a380cca70e021f7a111c0d112fe088a2a5c7c91176098c2a5479f89461e3e68d878f079d1e2e2518a330f160f3a3cacd1b08761e3e361832c8f172264196468b99fe1a2a229c4530fdd1db62298d0e8dab27e43f7468b93f2343a31accad197d15f665587cc8ab332ac65f44f18d161e7a005c00b0f3d128e6a2876c88cb35142be432d9a8a1562095c78f065a1e42034c4e30255005600a8068877b1a2431a42e38fda0b8a110c22106e900360068464839f128c36a41018bc6073a07fc26b0f1503e613e80f881ef03fc08084f081cb03dc0724059877a01621edc3e107b509a61058268807b003401e446b8f2a24221f0c19908d5088e1f08a7a826b07a430a409580b604d411180948c6b18d437d412b84d21b8202ac0550255081e45282068f5f06a41ef40df80fa037a2a3c8910a8d1eb600c801d0f45089648688b715462024112471981be23fa377c3d504cd1246651849084cf0c04106826689231c642488caa8cf7328c3e687c91956159c64787928a27222c1ee44918dde144a102c67b0922081228dcacb0a36) (q (ReplayFast.packedGroup 6 0x34434880eb103a137402381ad012a18440a58d23007200ec61f831d0d6a34246298a97065601a40468b290a5a24042eb8ab301a22edc1948b7516fd01a61a280b880a714b448280a9121101260ae815902be056c10b40038006243401186d90dae025424989b2800714b4482800307aa02541eb802307a224343e987a70c1a1c1c3858a10808724343e98901008e05141ae866c800714b40468901120a008c08f80950006241c24986d70db228ec484842d072600f4245803b045224340f688b70cae14c428b884914dd000e29689050046025448380030e12242405487a712a500ee0998904800714b45db8337011a2ca448085d71566034448281ad0cea137434880eb103a30fc35a811f120e011c0118095121a33ec45b890905ba02a401e86d31a4633142f387d318a62a5c195800308b2010c4b9848b16ea2dfc194803b0f8602e468481fb06de044408185d9066a277c0a78837156e1bea01dc52d120a023448389011212000c01e804309162dd44b980230e1a06b40d084b10da62edc19b8b290bae2acc068867509ba1a44075881d187e1ad46298a97065624343e985e705ba348c05488b719f6011c04a803b086234240fd836f0222040c19a89df106e17c437d40438a5a02344808905120e06b400186d3176e0cdc59485d71566034433a84dd0d2203ac40e8c3f0d6a314c54b832b121a179c05482dd1a46008c67d809507360edc6848b75007730fc6298cc5156603445bf8329148202e2001c9070da614b45db8337011a2ca448085d71566034448281ad0cea137434880eb103a30fc35a8c53152e0cac48687d30bce02a466282dd1a4600f401188b719f6011c08f809502fa003c20a848b025e311c2f98229191e1be464b81ed03760d9431a81591466000c3e5898704c6114c67f84a30eda1e3a011c52d120a023448081ad023e242c13580690db6008c3f6803b07960f241bf89071212011c17a82c5046e18641ae83590eba052c4ef80390086064c300806b015e1d8c02480528087242c17a826b120a06ac1ef80bf0d5615da01dc0230fda242c135852d120a01a40468901035a047c36c803b120e24241c7838d070e06bc4868adb054e0b142f7835d06b20ec41cf403b804614b4482808d1202047c484804306420c8c01d80da80870234480890b00d214b44828cfb120e24240548cc519222edc19b8b290bae2acc06881ad0cea137434880eb103a0f8c2b185670da630fc6298a9705061f2c131890d0bce272404a8d2316ea0a62011c90b04d614b448280690db6023448081ad023e02ec4838909008e0bd44868269046e1f4c01188ad07060b1430c835d0eba039c0a5827b0c0204140f680af00a5008e648890b04d614b448280690db602ec1e8890712121b4c61f821318a61eec2b1808d120224343e985e704d233ec17a83d5198a348c1e5895f07ae159c19b8b290bae2acc0688691023e02545db80ff036a18041c98a3b038e191c5ba8575103a2a5c14187cb04c60a6408789df020a008c28b81ed0b22010c24484cb1225071e485826b074a11dc33b865a836b14b448283d1011a240448389090da6314c61f83d5198a348c1eb8c91066e2ca42eb8ab301a21a445db8585037e03ac40e8a97050606d205dc90b0a5a2414034808d1202047c483890d0db2242401e8269025e06741c985ef053d01a6485826b0a5a24140468901035a047c48381af008e243403488ad0faa02ec482890d0faa242c480826b035a047c1eb83d107060b144ad866c8177078c1cb838708b22b6c16281c706b20f7c3b182a10175078e0468901120e078c16e890883c701a448688ad0faa2374536871b0e3a284205dc1ed06c901a603487ed1216241c2968905011a2404135811f035a02ec1eb83d106fe0b144ad866c817701a4296890503c6027c04e85fd0175078e296890b04d624140468901023e241c0d682f5008e06bc0d58585084e071c0be817f070a0b141ac83df0d5615dc48441b58a5a24140468cfb192230fc10987bb0ac6242c2b387cb04c6240448685e70bae2acc5948095176e16140df8b75053102ee2968905013a027c3ba8d0901423314485808d1202047c4838c91187e084c5db83371652175c55980d10d2206b433a80eb103a1ad42b1890d0bce06bc2b380951a4602ec1c283a908b22b6c5ba81c716fe09841948793188e1f2c62981e28177348c2968905121609ac0468901023e241c5db83371652175c55980d10d2206b433a80eb103a24342f38cfb035e159c6488095058a0d6448480bb013a027c3ba8d090142331461f82130d6a158c00787930a960d1465140bb88b22b6c1d0839d05fa071c48582f507be1d8c14e8227095d01a62968905121603fc0468907121a2404135811f0fa6094c04e829f07ae0f444af83cb01760eec1d2890900d2043c08280230cd902ee296890504a60a7c1e88d2307ae0284662890b011a2404483890d0bce33ec61f82130ace324419b8b290bae2acc0688691012a2edc075881d0d6a158c5ba8b7f06521e4c3e5826312121b4c62982988047243448582f51202011c0d7826b035a047c4ad86150046077c0da828b052629dc12b80bb15010a7e046890712020a7c69182dd12110a7e2968905011a241c48685e7192230fc1098bb7066e2ca448085d71566034434881ad0cea03ac40e86b50ac6) (ReplayFast.packedGroup 6 0x2ca44828177007a005c480802304fe284c48589071212035430f890d116e1e9c20d800503f604642ec803500ba1f4c2f38cfb198a0ee44da8469191e2dd40c4802b004203f416c864f108a1ecc1b182248057328c62989070da62a7c24381990d2213c45db8c3f08421eec2ba881d152e0a0c1758263120a2acc0b988fd0fbe329c2ac8a330daa0bdc1e7832d040e1a2c4c385ff196623dc16686c9054a059c04c823d1676044c0df802d02ae00aa0c4c907007a240448480d5121a242c3e988f904ed034e177890c806b034c291402b806a0622011c907007a240448480d5120a05dc17f83b907360b444e4890d053e242c45b87d3002e222c011870b07d603f421b89b280472a4448587a703f60ee4482817708d2241c1888797061a271c2ec83510056020c02e8a1305b2008c27d864f04590b4648687d3121623e413bc24b03cd03f648686f5098a236c46c890b0f4e240423480fd020e19942b8883f06c624a413b869f0ffa14d213bc90b0d0e127c2ae40fd9116292a06ac90501fa07ec0bb8017077209e409d84a1041a24f4180831f01aa09dc515812505a2174c1a782e0807b237448587e7007903f61b681c301f90d3e484836104b2094216cc1cb0ce621f2056c3d505b202b4055877507350cde48088750ad20fea15fc567057d069645981a483c3120c0f0430794260c1a193cd19064d0c0e4868903049619dc249833505860a3c351837d13660f9434c8302866b1e9c4a282c70ac204620ebc7e503ad07860f087f105ee10ec19685e7040d0cae1758263194e18d4519864915521b5418e82070f71074e1358738811b329c31a8a331552023417b83cf065a074c10343298a32126c35c43279a3a121218ecd1b08c9081e68d82068613312435b42f79a46128a175c5630af90b1619587c8857f14743e5428d87c2160a129c8810b0509264ab8c9882c717740b1403b92fa00ea028c3cb00a1069646c82c48327069448240ff87a2094a071c0e3120503e6337854081970f5406540f3875a243a004c8db0011030643c80c081cb03fc4874011802203e2033c64f052501460e480e4808b242402f82730a16051c4fb830b03f6284c1aa82c105760afc183848906ee05a4028804500ce092407986dc8013223c004400d84d61c8c17b831f0eea00341468192858b1ec443886f68113092c50a804d0f8619dc24e847d0dc6286421b8089093106960d481a4829f0264685814f19fd0ae636b86d90cde12942fa42b5921622dc57042af92160a7c0268991136505461eb83d102a100560bf817d00290a8620b843307d900561aa801512d902e605c890a84a70c6c129429f921622dc3838ad481e32dd454f8b2903322dfc48080f112050a7620a837d0285013e48587a70d0e013c4f3429989f2228c33282938f4e240c234892f0ae20d8c1f3427b828e09c602f896c816b24044858875116e02d20b5cb4d169e05ac34242378cba08da05ac90b08d2102c05a84b88047241450980230bf508be480865d045d09860fd82af0912181c1bb425f883a21da111c22300d1094e107854480ab029402a42378b86108c2cc422f8ae6276a071c46301c508a65c58a9f0c862b2c564851b0d66089c28f88bf0a2505ce54f819916fe2acc2238172825f04bc47f42278a92232433c825e840b08142b686690b71085e12585ee83c7328c2b388ba837b072c0de83df0569071e3f6872a83772a7c47f8ab3136a190a02cc36700b1033623480cc81e32a7c0b980f106e1056e2a488c507ba056c50141b5893a247427c41ab921e22b42bc41a193ca0dda0adc5e302b5064e1db807d057106163ba8722830729cc501417386e21ba41e08b290921058e46685490cde18aa0afcb750ae905766518567064d03c65658ac901e214540fb415b8a9219dc2a3415985e60a344b3415387520e9a0a8c9050cde103a0a7c6cd0abd052e2b3822e809f013c4854133920a286c29140d18c8220ec270864080d703445bf8a9f17262a3c352818300d5037e47f81c50146037a097c0a5082504460b188ba820711cc2a840e78baa1e1a065c0a704e102fe0e585c881770fac52640b9830a0de2057c85d12aa2a7c42e88e10c861c4c0a886b2812b21d4290408d8bce1b52035c6b30c8501a624384e680a71f5401e4049920e011c4cf40038006243c48687db115a07ba021c3f501d500f645785e3118a0baa011c90502e6245200dc90f0e2a23743f3801a8007000c011890d012a124c0264003920e000c3f680230a5a24140468901035a047c04a8047007a06fc0bb88230c7e19d426683d707960f241c884b101960c343e18909009205141ae866c807b14b448280030fda008c04a849300a600f41eb83d1008612c43d38a110e0e1e42021c52d011a2404482811f007a0f5c1e881ad0086054c2c2403d8a5a2edc19b808d165224042eb8ab301a21a44075881d00d2314c035847b12121b4c2968bb7066e023459489010bae2acc06884dd0d2203ac40e8905023e014c01e800300760f8c19580af013a1dd46848c531a460254486802309b2179c6628cfb187e0d1405c40af8a5a0234480806902a61612035c08d165214b448085d715660344482811f057a054c22c403b86420c8c01d4069804614b40468901120a047c0018909007a136448685e70da6014c6628cfb176e0cdc59485d71566)))) (q (q (ReplayFast.packedGroup 6 0x1f9451980a6819b28cc05940b98cea04f409f82308167243467d85e70daa029e554809185ee081c196808b879e239c21d406b91ba1f9c38d871d0f02284201ec8ff09fe040a01ac6c105f100b647383d513f900ae48687d30449008e14f8142802b28fc3794005800a0bbc4864011919a15242f281cb01661dda002c90d053e092c1e68549121622dc3e987a7111611a400288cd00122ab43a687510e7a20b40538022800b242400288ff06160a7c12583cd0d9e152448588b70fa62414015890f0f4e240448386d3153e121c59481990d222ad42348c8f176e328c00883d707aa257c47c8091198a30fc4d9842d07ca27b436d8389080e1c5c20d831118a607e41d180671a12005430b861d0d4e1fec304401597161e2440e8a97050601aa008cca3053e092c1e686cf0a92242c45b87d31202241c482800511fe242402f86d30056243c54f84871652066434884f1156a222c6478bb7002a1c34385803507d614dc66286f511b2236c61f8421005a17940bc817d02fe037422082bd082a1a6c35a879316ea33ec1758263007a241c271830b121622dc23483b70022022c4fb81ed01061a1c31187650ec22b74149403d9a1208a401e826d14661b043ff8558805b2a7c2438b2903321a442788bb711160a7c48580150e160fac61f84210a6e1de446d88d90fa6241c48087050dea00d4662802b0e1a328c12583cd0a9222dc482800511fe24243d3805f0da611a46478c530f7600b468480390f1233ec40e8a9705060bac131803d146622ec6598cb5040a1d940e2811f0531029e4178adc80d72a7c24381990d2213c461f842118a61eec1758b750d3601ac35988fd0c861f7c1368ca7013215643648a330bfe0782033c30b076e0044138830704c100e64878905038215ec2ef816f014e150c50981fd0072091428882e8805b243c0a3802c802b328c14f824b079a242c45b8905000a23fc015890f12121e9c480890700be1b4c54f84871652066434884f1156a11a46478bb7083630fc2108067198a314c3dd80b901ba110415e80150f2623f46848cfb05d61f7c131808c81732a7c2438b2903321a442788bb70842241c36987bb120a242c48787a7062217e46518901191e2dd414985750cca20744518a97023e048c1418b3b05d633ec224826301e223f43ef8ca70ab228cc01e827b1a11029e2bd8aa080cf2a7c2438b2903321a442788bb7187e1084015890f121622dc482800511fe24243d3841b01b211a418887170bf2328c14f824b079a1b3c480890700be1b4c55a8c8f049a08345c58789103a1ad462982cb152e1c4414182eb00ce179415e8015082a1a6c47e8b751a1207d43598cfb0fbe29946538b3b0ab21094225846d0079019e48280a7116e03e40338907041a0c2c2a487d3111616042d485c90fea103422782468047242c45b8469155a1d3437f87d3111606941b18a3f00462b8a048c115142100b63ba826e8057136448540059216001448788af0fce07ba010c59f0b610016445890b0a9200142b4865d08de12743d384930ca203042b880cd1476097c2d583e506ea219419c85890c8203442994005800a19dc4828021012217842a74021921600ac48284930e0e0fac3d3849d111624344d98537086e1de429d890d116e1f4c48086770a92222c23480210b6216f41bc822502c2047c247895b018600b40a440ab8a02096a015c02b08fe2414048c14d02362404445890b08d224343e988b7053e237c11283eb13660c544ad8437039e293408f80c2805b01fc269402b921a194448587a7093a11fc33b8549111611a43e988b7053e00ac2fc831107d6236432086f5004215c431c8378805711fc48584690fa622dc15a824b1366284418881b705bd0086280843509aa076c2de4005800a0f5c48283d5121624343e988f904ed0016015849d00422404002890b0dfe29044828177049a1e9c3e1890d12161f4c45b86df0d5202e4016864108f2074201ec90d19f6179c0eb402d921629044458469120a190425c84d709aa10d42088665082e076c0e582d9020e068c0558581142616dc00085ba80430084177890c80570bbc48640219212242c3d38901093a00144828177111611a448687d30042070414085430af616742a48a13034619942b88363107e1414112860f14050086010890712121b4c0158ca3000a34245948a9f090e066434889b515660a342788bb7103a1144223890d0bce33ec6628c8f187e314c1f18a9705060bac13187e505ee0f3c1968207155228cc2ac8ca70fbe03c447e40219202127401583bb000a24140bb888b121611a4483827905ca0934250890d0c8e242410683010f4e0a7c01a841b06221cb4016849d120a05dc4458501086a0d8c26a866500fe076c01082d7120a05dc172890705b616444ad835906b616a42e981a3038612ec04882b2805b00b427f885508b607fc3b386590aa21f143be877f0bd500d63c0870b0f0a2842016c90d11160de411288090a7e256c413823505a60ada015c4d9121500862c685810041001624e80048043241416c887d037e16d2002c0d31216001423489010042242c520824d077224140bb888b05ca005c09d84a1063e24343238a2b05b2104437f87a70d522ab425a8a690e7e1cf4011c53f10590086002890b115e1f9c2a688dd0e0617b40ba4005893a0014177890c800b) (q (ReplayFast.packedGroup 6 0x194150804f0e69002e34a800a81a30ca434a40cd8a7221d42b4823714150016002890281971e9c37f811881771e3434b40a3911602ea019cca30ace242436982c4802b33ec04840058a5a0012009c7d3121622dc55f84b8801b24140bf80a30335001e5198090800b004c486801500121524445801b142a00cc0028905120e1f4c080824b009a2424065808b11ce23640068ab90456270c3a183cd07d620bc41885110ba213142ab862d15ba001a009c90105de2432003c7f70fe619a400386050b9e186a006c05f05aa09cc0c2800d0026286a045c7d3119a23e4508866d04421ac43fa8730807307040974015921a0bbc00a81ab1219005600a80330d9e00145db8905121200e4547800f16ea241c480805f061609ac54f8b2903322ad41ed888d15962b2428d80f51716145404083bb1522177c42d81fd003a1e3444584491676047c06f85f7020a043c0e3890c80a333ec2b38ca3058a014201ccbb7153e121c59481990d222dd42648575103a05044838905000a00cc48480cb198a1b4c01c89010ace328c67d8c53008a11ec68482c504c602cc51981e30f3223f461f405184c61e64045403981aa243200ac01505de243200ac901120a241c48681ab000a00cc48480cb198a011468486d3153e121c59481990d22014446e815f09e22edc40e845107c6314c46c89c919f6159c651888b0072211400a8c910a56098c0598a3303c60a0c54b8c3e807324340d5805111ce2404019890516ea241c0028909019633140228d090da609ac54f84871652066434888dd02be13c45db881d08a20f8c62988d90fa633ec328849d0ace328c3678705187e2a5c1628263016628cc0f182830f32324447e84690f4e2a3c15e8039015b2e2c44640158afe243412587d30ca2127423487a709260f941f587970d321efc00a408b83c60332028c90d035624040028033176e2414483808b015a32444848c53008a34245948907019633143698cfb153e121c0cc869109e2159c6518c3f08421eec2958263016628cc0f18283152e20745ba8574808b0edc48481af04d60b540288044815b24340d58033000a24144838909019603e2045c0d5121900ce019890d011623643e988ff08fa1f0c50a88cd0ca212740688661007a1ac41a18730811700cc4868005120a04043e988ff08fa006c24e89071116242435f86770cb6022419780ad0ddd00ce01981ab121900ce48682ef01b233ec482803307aa3314002856719462a7c2438ab311fe26d4111869109e21b3c5db8b29051a2074228890918a60f8c045890d120a00cc1ea88e701f223fa045cc910a56098c0458a8f16ea0f6a045c9070da623fc4da8ab3153e121c111869116520a3440e890d0bce33ec1ea8cc50ace328c23581e314661b5417b808b065a081c3458987194e1f7c47e8c3e81f31f4c47c827681b303544864033921a036448682ef006503661778900815f243429c865d093a046c08e84230a02155426d87a10e8a0fbc1de882f1062155c096862d0b821012019c0f901fa00141358a9f090e2acc47f89b504461a4406c815f09e22edc40e845107c6314c48687d3120e2424369888b0a9200cc47f86770a922edc0028a9f090e2acc4da82230d22057c40e890d0ace328c328849d0a02165c0558c3f061a1efc54b82c5015e233c353882f10622b740d285570c5a2a32057cbb7000a2a7c2438ab311fe26d4111869102be207454b8083111634245948447121a1f4c67d8651093a1b3c1568b7501e207f447e8a51048a1e6445f861d105e078c5c58add089602bc2b880b304da324417c815c8067041c47f86770a92222c0028a9f090e2acc4da82230d22057c2788bb7103a11441f18c531652111c48689070da6159c6518651093a03c423d82c502061efc019863109fe249c2d685a7098a2a942a94033861a222c6848c53121a1f4c67d80050e5607f40198113061a1f4c483877b0efe1df431e847f14220f14222410391fe34246298cfb120e1b4c328849d000a040c089ccc504c602cc51981e30f3223f461f40fd81b224343e98909000a09ac47f888b0a9203f408388ff1a12001454f8487156626d4111869102be13c45db881d08a20f8c6298b29088e33ec48386d30ace328c078847b058a044c48680fd11fe19dc2a4888b0fa6194424e800502061efc3bd877f0ee21df423f8a6710d20fac438886d0aa6045c31683490cb2140c42a8429000d044e6628263016628cc0f1879911fa30fa083c8cf0776060a081c301120e083447f86770a92222c48687d312461cbc40481fd00662604041855109e6140c282805d0aa6093c379848905ce227207ec8ff0cee152444587d30ca2127428084350b2e25442d987bf009a076c2e784d50aa61dbc43440f9800a09ac54f8487156623fc4da82230d2203640af84f1176e207422883e318a62ca467d890712121b4c2b38ca30d9e241413981fb076e2dd41ed8a8f08f60b1407c8cc504c633145db8005153e121c55988ff136a088c348815f103a1b3c4828b7507b62a3c23d890d0bce33ec2b38ca3093a0c0c648828303c628cc36a82f701160cb4103868b130e329c3ef88fd187d03e61db827304ce13bc0be80ac81bb23fc24e86770b2e08fc05540d9921a035646e82c9042d024636a868b0121034e48685e3115a0a5c50540d191fe0ffc21b89b2814f) (ReplayFast.packedGroup 6 0xc400289030a5a241401083d100aa0b7448440218042159c48685e719f6240c018852d176e2a7c2438b7501362ca40cc84c90aea207401483bb0d9e2e2c4468a8f02820edc6848005120e240448283d1194606ec13683090066242436982dd06420c8c1c684ef198a098c3f28c5310961e640f18a3315520c741e7832d036234644508987194e092404c4021800a241c4808031120614b448283d10042015416e89088043243448180310a5a00144828131004223fa014c005120e24041ab8031120614b4482813107a2242416e890d06420c8c02a88ff009e127402b817702fe10542fd803f03161d2433886ed028a1e8c26589df00960584041810911be01dc0438029010a0a6c1e1832506f219dc0554057800a241c4808903006214b448283d112120b74191832100aa013c2778cc5176e2a7c2438b7501362ca40cc84c90aea207447d84470f1a1a5c0a081af0ace09ac48685e701fe34243f68cfb054e1b4c1ab813119462b6c02b8c910a56098c3f2805918a611ac0f18a3315520c741e7832d036234644508987194e1f7c47e8c3e80b3243448188ff093a222c0344057920e001410784d907420ea414a829104ae08e202ac00506460c8448283d1120e0154305404f800a240c018852d120a243409888ff0043222c4858493116e11a414f8005120e24041ab854904960fac33b84d1136601fc0c88021018500c6481800502a2243402789030a92197402b85e501c600c446783b70fa60202018c903009e197402b85e501c6161c485826b0062191c45680bf0d0100c6481804f0cba015c2c3890b0a7201d4483892f08ba242401887ed102609a446940319206013c02b865d0a72242403a817d02fe00144838059064217f43ad80a31436017c031803080b3013c48180750b0e242c02b89070cba1794071853904d2105443a86fb0146202402f8058817f1fb42a480050ad2222c43a823710120b8c2df869d0de50166211850c80af240c02c804f00ea15240028057119e0edc064848d0fda0c8419180cd143624241858907000a083c3f685490ad2222c2968a5106820d2c0fe8247017e066a066c90311fe29cc04040c980ae1f4c0278903076e233c32e8539125e118c2a480818ad2222c43a82371405015e481804f0b0e242c135853900ea19740028907076a24bc1f7808112ca242410780571206197429c8587121609ac1da892f08c6033202bc4e500be04e402b8063140102060278587121609ac48183b50102240c32e8539125e118c06640818ab61fb4051406380fe21d42864059809e161c485826b120614e403a865d000a0eec0bb8759076a24bc1f7890900b2240c02785871216197429c826b077601d40bb83b5125e118c066405981de05bc07983a906420c8c051830b00b202040e089f512ca286c2fb82bb05120a2c31d81a700ae03a403183528147240c32e8539125e118c47f8677011f15a4445869305f501f61908323069604ca027c9030a5a24344808907000a2424107890302a224144458127009e0edc1d983af0776233c2a483bf0d4e07f4182808f035e01f447f830b01460c8419183411436238c12b8250811f240c12588cf0a921a9c4808907000a083c0a889051116049c1ab890b053e1e9c2348065079a23fc02f80c91206092c14f83cd121622dc23487a7105e1f4c4808005024e054404781cd03da1c2c1f2868707d60a4c15086590cc60fa440482270dcd03261a6832106460e2c2fe8a1b0712036401140a3920a241c02f830b035e001409383b3075e083c1ab8269069a0d7c20a88a303520e7454e83df0eae0bb418c80c9019e066a03ec835060a194424e867714e6190440484350902076c2e7885309a9013e48689030a5a013a034c8ff0cee149c0ad81fd0b2e02ac1868454809f013c13589051212001448181511202241c26780690616017c07683210bfa10544b289af00fa189c0ac40699206092c02785671202241c4848005120a03fc6848a9f090e2dd404d80690aea2edc40e84c90bce1b4c2a486cf02a22cec5948449194623fc559867701e2314c1f1847b0066028c67d80f506420c8c2778cc504c61f9407c85e502ee11345c5871304da212c3cc81e314662aa418e83cf065a06c468c88a1130e329c124809881f33314002815111fe028c67d8c5304d6159c4808907120a03fc68485e70da6328c17980f90cee1274125849300ca0a3c51d8707092e07f419a40f9992211ac0f18a3315520c741e7832d036234644508987194e1f7c47e8c3e81eb001467d856704d6240448380ff1a12049c2f3820f0da60d5c5948ca304d20d342ad816f074a05ec0be8b8b06fa13bc0dd879b198a09b46488263109611ac06f40ed920a241c02f826b099e06bc0028127041e0d5c134834d06be05ec20a83670c4e228c3d7873481bf1f943ef81e3194e057407640a3842e12ac08680a2809f240c48584690f4e0a7c4808907000a24240a889051116049c2a4824b079a013c190832300ca23fc02f8a1b0bfa0e244d9829d01b1013e485890309b2092c45b84690f4e0a7c4808005120a049c4838909041e05441ab834d039a1c2c386874707ca05bc051804f11fd036648288a30336134c0e581910cfd019624980a31365013e481890b116e11a42f287b7120a0a7c12583cd0f4e001405881cd03da1c2c1f2829d07d6))) (q (ReplayFast.packedGroup 6 0x1da009c907007e243c135890904d22434001802507a205bc3e9802f0272004c3ad817b11fe1234467867714e6023a017c003120e242401f8025121e0f441358269121a222c43a8569087e018404084150e4a123435086cb055600ba01fc909121e242c01f890f1212000c1e88085027204dc2458549067e049c2b4890b120e083c445846f007a243443a88b70a721f4c2e386cb0df601940f68831105e23fc2e2845f09be025c3ad817b07120974467816513660a8c46d80590b16131c25e802b147a07fc1008779078d00fe4808127120e0f441ab888b008e24944ef8233035a000c48688b70496016c001890707a22404093820f06ae0d3448688b7008e24944ef87d3091e222c0d6817702fa02c40f686f1093e21340308415091600040258065007e234202dc729114612c447f84930ca2019451d870702521a64423884d10e20774095805a810b242c484890f1116243443a88b70a721bc40f685c50103243429c88750b8e1f4c001856907a2241c0308065082a23fc04b80750879018620f86bb0a510096107890106ae049c0238233121e06bc0d682f507a20d341af826901ca0d9c132806104ae0f7c48c823b05fa270407d802503d501fe1e88003035a049c0258a2304c901f620a875b083d004604b83d10e52004448f4077832a0ac203ac05f09d1007664785590e01006600c801d02d60bf41fc406996ea2232021c0031676010a031c8fd00a1013e0fd83128063067c018404b8a920de4448804b009e29c202dc5490aae19a41e940238a7a0aa4011867714e1003628c8bb7001901662e186c708660d1a006ca8f057a1ca40064043976e20745ba804280af0f5c46e890e807323fc01c80970382129c2bd84c301c202f427640558b020e02027c6770c89012e3188549024e06b4394819f0bca05fc0be8629040618943758083119e23fc2c78398807f29c40cf403d8cd214ba018c1810b19008e31788d51285008643e868f030e100200dcca30ace1b92009c139026e063a006c5191676240459386e9050a1af2002c00d000a240c00983d10035004e009890300360032009c90300420014009831b00462432010c9030026001419083230062286c01081770a5a22c2010c00d00261fb4002831b121a00c42a483210646286c4818a1500420034466882511160a0455f88210cde07540b1402192020014010807c8063240c48680130fda001418d88ff093a00343e188cd0a92184c33b803d0666209421a85a50f39004e48687d3002600344818a15119a241c0028909009a092c01180ff120208bc43a865d0ad226cc11082cf0d62012c3fc87308047092c445800d0012152401887d3142a233411586a7104a0f344d983eb105e14441508a031122118c23a8621092a19a421c4013800a2424027854902ee00344818a15119a241c107890d00261f4c080803104aa156c29680091116092c11586a7079a26cc1f58511045e0a8409381af003e280c011828708c600fa027c00d120623fc1a2890d02ee0034481801302021c3a01fc68302d900c633181a48047199432988a280270034009801b1205004e4858903001a1e9c00989010cba15a437f80b51219004e4848907000a03fc48587a7001a1bfc486800d0456240c50a83eb0046004c0aa82a08027222c485846900260036481800d03562432014c4b30fbd00863e988e5057228c2006c005120600c42968905121a0084098890910ea00a4185805b06d2241c32e800d02fe05f410a803f0a72087420a8a0100fe1432014c021121a240c32e800d0bca0fdc6488ca30052159c2968bb7153e121c5ba809b007e2c9c0cc84c90aea207415e81410a5633ec48281770d9e2e2c0dd826d0612241c48486d30506078c225800507a221d447f80e302fa09ac29c85e708de08bc3e981a50ca217bc057880900961bf432381ed03a6171468484ef0fca33145198aa9063a0f3c19681b11a3222844c38ca70fbe314c425400d807e0084481890d000a00c4296890502620f4402781c5001a22c405285fd091a086c23187d30d260cda027c005120614b448283d1121a00844848875120e1b4c5db8a9f090e2dd404d803f164e06642648575103a2acc47f89b507b61b3c5478141194600a42b38587192214ac13585e719f61974237822f0fa6069432885ef015e0864684804b0c8e1234077832106462e2c27781bb198a314c136826308f613d442580de809724343e989030a72086c34986fb08c6201a01fc903000a00c4296890507a2241c01f805505ba242201fc907120600c42968905121a008432e800507a200fc2f280e3121202fc16e403f807e241c002820f121100fe48186cf006214b401088ff007e32445db8a9f090e2dd404d8ab3136a088c2ba881d0992001448383570052159c135890d0a72179c67d865d120a0f4465181210fa634240258b8b111a2a3c0a0852b12121b4c16e887506420c8c0d2865109de02bc66280d304c61f94629846b03c628cc554831d079e0cb40d88d191142261c65387df11fa30fa025c90d000a24141e887d311fe240c1dd83b5093a243429c865d000a24141e888750d261b2c37d81ed106a02e4320874509aa215451b403f8b0e2432014c0211206243429c865d000a00c4296890502620f4448587a708d20fdc45b85e50c0a06d44b88363043e18da010c9071202) (q (ReplayFast.packedGroup 6 0x259c0f983df06b2110c0d081de800f005c0128cfb0052000c487826b076e03740048013121207ec4838273121a179c3698b3b004e2ca455982850a3219dc1f88901008e06b43678bb7198a109c2b5819d00862dd42f2800f171613741088921006e0504312805d058e0b0426581f7088621744ad826d00560c246488c3f00660a0c01a826303c6006c00340159922159c6518b8b01d6207435a852b04c62a5c14181e31466005400d87df11fa2a3c5ba888c804b0024001888b120e00a448486d316762acc0688519004e2ca41f88901121a1b3c00b8bb7198a00bc2c0801d071201bc629853709ba03ac02b87bb103a2dd4012402f9a12243400487d30006241c009802912121b4c59d802716522acc14280d10a32005c2b38ca3120206b41258bb7121e3314266802f00ae23e461f81e7042633ec6488c530f7614ac13180b31466078c1418a97103a03ac12983bb030e1eb2017c027120206b44878d09121a00243e985e70006222c4838013005224243698b3b16522acc1428519002e159c651867707e21b3c5db84270ad6179400787a916ea2e2c26e8625028233ec017826d10ba065c0328c53005900be6848cc506120144629884a805b32440084029921e005c0138901035a2434009809712120c2c01e826b120e0074266802901ae0c3a014c90f120e005c48680271202000c2a481ad0026025c484803f0796257c01e802917160c2c17a804700e62ca41f881af0d9e2edc59d84cd0326035c5ba83f501d620740178a8f111a1da45a68b4f02ce05c40f88756803b1f4c17a8a13026a16a2009c017121a009c48088ff121e00240208a15001b013404b8907008e06b412582f511161f4c04580571212017c00e88650c2a07a4009800d082a00b2020c90f002e241c47f802712020114487801711fe00f40018b3b004e2ad4068851912021b3c5db890900522e2c075881d005e2a3c5ba888c805f002461f890704261ad400b86d30d5a314c017403f8fa600f41358097035e011c0d682f50616004c0f481f5041618542d488a3099a17940e481bd06b2096411d403d82fe024a018c493052a00c201dc90f04e610540c240318c2a13f2017ccc51a1230fc03140258da60bd44878d09098a185461f81e9152e014401288fc805b01c420080cf018d009e00482ef121900965db82bd151e008405640179216243445b824b002e00944858469079a2ab439b80ca804b242c37f86d7092e1a6439e859a802f000c486890b002e0a7c032401d8b0203141f54017804a33ec0018b3b004e2ca455a828501a2146447f8ca300122434125890b116e0fc448086cf191e2edc4878907198a179c3e9890918a61b4c0a38029171603ac26e881d0f76005c02b88f9187e0f9454b828305d6098c00e87df11fa2a3c35e829f0f4e11a41e682af085a115c287401d92160f94487895f1212051c6518901194e18d45198091130e32d4166829f0f4e0f34204802d0b5e1b6c033401798a6241c48486d3004e2ca41f88bb700062ad428c890f120223fc0128147005213743dd8b3b01a203ac40e8b8b00be1dd4185890d0bce002467d828519461b3c6478cc50026005c13e820b001e15940f28b7508d6059c175885d04c609b442587df003a329c51980910bfe1b2404c402596ea0092014c097038215ec0ec40259a1233ec0018b3b004e2ca455a828501a21464651890d1202323c0048bb7121e241c662857509922074014805707960f2461f86b51212314c3698a9705060bac01282630fbe02cc47e8a33017604445a64029976e000c59d8ab501a214642ba881d099224342f38d0919f6009c594828511fe328c48081ad0d9e323c4858009121e241c66284a717162234547814112121b4c629846b00220bac6598cb511ee098c3b581f700520232008ccc50f7611ac17588bb0021009e00482ef121900966518c8f0655004e04b805f0661004613180a6801b150c0ec4009801a243c0048321064618041e889071212083c1a5833b00220cec1a580031116152417a83210646180448683d10ad221d403085fd082a09d4200858d08b2020c0d981cb030e261432a88cf03da0ed43654011920218444f180470076036c2b7816d00ea010429485e5072a0e2c121824111fe21bc013400d921e0024486890b116e0c84191860107a2241c0018549001a242c487800906422424445834b0101003648081ad008e0d5c093803b01b627a40cf82330a5217944ef888b00ba0c942d985d504121732004c907001200340128908801b243c00483d1001a05dc387400d8d9e000c37480090026241c61f8213121e0f445db8cc516762e2c1a288ff156a025c068800d16ea03ac40e86b50d5a15a448486d3121a33ec3e985e70022161c486401199221e4c62988fd0fbe0afc0a5826314661b54008827300fa1c8a008c8cd0d9e243c1e88bb700062cec68485131552004418e8b27079e0a14196885d064e09b40a740098026243c48589090012222c4808127120e06b44f489df01fe08ac01784a911fe03dc24985ab06ea0fac18b402f920203fc2a488cd0456049c0d683d1068a23fc04b88a300aa0044018819f121a179408e80788013243c009890b121a22dc29c88750252000c12580c1001215a437f85490d96222c3e98065007a1a7c37d88ff002220c441784bd098212fc08c85f908ce) (ReplayFast.packedGroup 5 0x240c000852d000a2412000c0010a5a2412000c0010006015c1ea83d9121e1f9c462806b0c95000e0008003121202a44834003921e178c001890b11ba1d4c4864003800202844848267120d0006296890d0002000c36c82168007000406a800d001624044848001115a1f9c00488dd120e0f4409380ff0b46003c0058901024e241c1ab800907a2242410780010b460d34023892513be06b4221866701fe0034456800311161f9c46e8177007215bc22c84b10396229c003890700120f4400589011212049c00f817706ae083c00085a3069a0d9c0d7826b02a60122003c90b0e1201b424785e903da0f0c00386f0801f178c52b8053118a085c2898a4f1216008c2bf826900fd001e4268006801b000445687e711ba1c544f8400b8002222c3f388dd012a1b6410b400983562432003c5cd0b6a0dac56f40018a5a243400980090002022402b8a151212127433b80271202005c487890711161f4c1a286bf001a0cbc3a78273063e180401040018006004c4838017121e009c48081af008e06b448686cf05ea00245db8cc5167609ac0148ab30a32034448486d3000e027404f80b7003a179c3e98cfb00020edc13981fb0eaa00ec3ba8601082a191c1d480570796042c5ba88f90062132461f8c53002a013c3a0818d02d20cf43264001920e000c00480130052242467d890d002e1f4c3698b3b1566034428c85671946092c5db8cc51a12314c000805711f230fc0f3821319221eec2958263016628cc0f18283152e20745ba85748003000c004890d002600a400b800718a63424483890f004e242404e809f19f6179c480801d0da62cec559851900162ca414280d10ace09ac65181af176e057c40e84030032179c487800f082a004400080651921006622c801b077603bc0c381c307522dd44b38019051e02ec016401b976e000c59d802915661464005890f002e09ac068815f103a100c004890d0026001c6298d09120e009c484809d19f6179c480801d0da6159c6518047035a1b3c5c5801b139200943e985491116127433b88b70f4e11a403286990e0e0d94215849f02321a3407382c305e20c3446788f0804b32440088069151d006e3e985e704961b3c66288f9187e079c00a40078006002400980291212243c00b826b093a241c0138901008e06b448682f51116009413981fb000e1604092801d149610541c480710802017429b80c70106015c28382ff0bb21542003c017004a33ec48783b7121a00243e985e70006241c009802912121b4c59d80271566034428c826b120206bc02381ad04961b3c5db8cc5099a001c02b83cb11f2079c61f821318a600540c381b900f6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x88008005000008080002000000000000010008000000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x88008005000008080002000000000000010008000000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x88008005000008080002000000000000010008000000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 87, 100, 157, 175, 183, 204, 206, 219, 231, 235] 0x88008005000008080002000000000000010008000000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
