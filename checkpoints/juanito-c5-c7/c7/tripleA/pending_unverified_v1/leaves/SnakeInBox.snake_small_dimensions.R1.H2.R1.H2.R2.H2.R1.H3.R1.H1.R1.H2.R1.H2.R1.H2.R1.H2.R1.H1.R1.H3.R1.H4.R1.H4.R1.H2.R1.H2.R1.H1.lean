import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1e234466851)) (.fork (leaf 0x2003085e0b816028020) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x15a2ac1682b)) (leaf 0x1422744d81d))) (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x114a27)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x12de544a6))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0xd1d9c336)) (leaf 0x1ea2d452835)))) (.fork (.fork (.fork (.fork (leaf 0x420440780d) (leaf 0x1c236468861)) (.fork (leaf 0xfe1c43784f) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0xb85692d0)) (leaf 0x1622a4538a5))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x2023fc7e8f1)) (.fork (leaf 0x1a626c4a893) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xe5dc4250)) (leaf 0x1822e450841))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x1ba36c698cb)) (.fork (leaf 0xda1ac3182b) (leaf 0x106605262))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1e23a4588a9)) (leaf 0x1c629c528a3))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x110a1f)) (.fork (leaf 0x3105208c11021441004) (leaf 0x14267d284))) (.fork (.fork (leaf 0xe214426811) (leaf 0xdb5af24a)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x1e23a4728a9)) (.fork (leaf 0xfe1e43b857) (leaf 0x139842))) (.fork (.fork (leaf 0x10613f) (leaf 0xc3d802fe)) (leaf 0x17e2c45788f))) (.fork (.fork (.fork (leaf 0x760ac1180b) (leaf 0x11221404805)) (.fork (leaf 0x16e27c4b817) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x2b83703e05d0b41502601c) (leaf 0xf15db256)) (leaf 0x1d2344648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩,(up h 78 [77, 80, 14] (by decide))⟩⟩,⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 35 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(prev h 9 5 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 6, 16] (by decide)),(up h 112 [108, 104, 48] (by decide))⟩,⟨(up h 55 [56, 63, 39] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(prev h 2 3 (by decide))⟩,(up h 84 [83, 82, 88] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 128 [127, 126, 120] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 15 3 (by decide))⟩,(up h 96 [92, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩,(up h 81 [82, 83, 113] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 12 3 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(prev h 5 5 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 5] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(low h 46 [45, 42, 38, 62, 14, 110] (by decide)),(inc h 18 5 (by decide))⟩,(up h 100 [98, 104, 116] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x1b235c698c7)) (.fork (leaf 0xde19c31827) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x760d419813) (leaf 0x15229444885)) (leaf 0x3785f0a013e2684b01e))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0xfe1dc3783f) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xd65a5246)) (leaf 0x1722dc54899)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1da394718a5)) (.fork (leaf 0xe21a428831) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x11d80a)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0x64048)) (.fork (leaf 0x13a2644a885) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x12a824)) (leaf 0x19a32462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ba3546689d)) (.fork (leaf 0xfa1c43684d) (leaf 0x1338b6))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0xb355f2bc)) (leaf 0x1ca2d4548a5))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1fa3d46e87d)) (.fork (leaf 0x1922a444809) (leaf 0x15069928c))) (.fork (.fork (leaf 0xea15429845) (leaf 0xdfdb836e)) (leaf 0x1fe2fc5d83f)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x128649276))) (.fork (.fork (leaf 0x18a12422805) (leaf 0xcb58f240)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1a624c29813)) (leaf 0x1b627c4e89b)) (.fork (.fork (leaf 0xc217c2e851) (leaf 0xf5de43c6)) (leaf 0x1da3346588d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 63 [59, 55, 31] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 10 7 (by decide))⟩,(up h 92 [91, 84, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 56 [52, 40, 24] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 54 [56, 62, 38] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(prev h 0 7 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 126 [122, 110, 62] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(prev h 13 5 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(inc h 7 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,(up h 77 [78, 79, 109] (by decide))⟩,⟨⟨(up h 48 [47, 46, 40] (by decide)),(prev h 19 7 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x1b635c69853)) (.fork (leaf 0xea1b432863) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0xc21742884d)) (leaf 0x1ba2744681d))) (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0xfe1ec3b86f) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xa21342580d) (leaf 0xd45a1246)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ca38c51863)) (.fork (leaf 0xe21bc34851) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xbb56f238)) (leaf 0x1d22c454829))) (.fork (.fork (.fork (leaf 0x1520a413825) (leaf 0x2023c4708c1)) (.fork (leaf 0x1a62cc49883) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x129822)) (leaf 0x400608be1782c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x1ba36c6689d)) (.fork (leaf 0xe21b43584d) (leaf 0x10960b414))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x119802)) (leaf 0x15a2a4528a3))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x1fa3ec768dd)) (.fork (leaf 0x15226444885) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1a615429813) (leaf 0xdd5b3364)) (leaf 0x1fe3045f8bb)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x1f63bc758e3)) (.fork (leaf 0xfe1dc2b837) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0xc7d8830e)) (leaf 0x1e2304588a9))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x11e22c0780b)) (.fork (leaf 0x1b22644b819) (leaf 0x2bd))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xf3de03be)) (leaf 0x19e3346584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [38, 40, 46, 48] (by decide))⟩,(up h 78 [70, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 63 [61, 59, 55] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(inc h 10 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 56 [55, 52, 40] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 3 2 (by decide))⟩,(up h 84 [88, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 84] (by decide)),(up h 128 [120, 112, 96] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(pinD h 0 0 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(up h 126 [125, 118, 110] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(prev h 12 7 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(prev h 6 6 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 76 [75, 108, 12] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(prev h 19 3 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3202403805) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xf21a432849) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1ba3344e88d)) (leaf 0x1c23045089d))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x1408d0))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xd8daa352)) (leaf 0x1f62fc5d89b)))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x1ee39c718c7)) (.fork (leaf 0x3c0400710dc1b034050) (leaf 0x138840))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xc157b2f4)) (leaf 0x1da2b45582d))) (.fork (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x13a25442815) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xeedd63aa)) (leaf 0x1ae33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x1fe37c6b85f)) (.fork (leaf 0xfe1c43786b) (leaf 0x10de14426))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xb5d642c6)) (leaf 0x15229c51827))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1fe3ec7b8bf)) (.fork (leaf 0x15a27446885) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xe25bd24e)) (leaf 0x1822fc58841)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0x1fa3b4728ad)) (.fork (leaf 0xfe1f43d85b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x2883103205409812022842) (leaf 0xced96242)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x13a26c0e81b)) (leaf 0x17627c4d81b)) (.fork (.fork (leaf 0x1c21842e851) (leaf 0xf85e925a)) (leaf 0x1de33c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 12] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 80 [78, 96, 112] (by decide))⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 11 5 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 4 7 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 5] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 17 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(up h 111 [107, 127, 47] (by decide))⟩,⟨(up h 55 [56, 53, 63] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 1 5 (by decide))⟩,(up h 83 [84, 81, 19] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 127 [125, 123, 95] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 14 3 (by decide))⟩,(up h 96 [95, 88, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 50, 98] (by decide)),(inc h 8 6 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,(up h 77 [79, 93, 13] (by decide))⟩,⟨⟨(up h 48 [46, 40, 112] (by decide)),(inc h 20 5 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1e238468851)) (.fork (leaf 0x1c61ac31823) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x820c416811) (leaf 0x19231c24847)) (leaf 0x1422744a81d))) (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1e23b4748d1)) (.fork (leaf 0x1fa1f43a86d) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1961342580b) (leaf 0xd2d9e33a)) (leaf 0x16e2cc53897)))) (.fork (.fork (.fork (.fork (leaf 0x620840880f) (leaf 0x20238450861)) (.fork (leaf 0x1de1c43782f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xba56d2d8)) (leaf 0x1d22c4548a7))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x2023fc708c1)) (.fork (leaf 0x1a625c49883) (leaf 0x14d86a))) (.fork (.fork (leaf 0xf21842c819) (leaf 0xe75c7250)) (leaf 0x20230458841))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1f636c6989b)) (.fork (leaf 0xf61ac3184b) (leaf 0x108609264))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1a2334648c5)) (leaf 0x1c62cc538a3))) (.fork (.fork (.fork (leaf 0xc20840c811) (leaf 0x2023f47d8ed)) (.fork (leaf 0x18e23c43883) (leaf 0x145e84286))) (.fork (.fork (leaf 0xe218428811) (leaf 0xdc5b1360)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x1de3b4758e3)) (.fork (leaf 0xf21dc33837) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x18210418821) (leaf 0xc5d84306)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x6a0940a805)) (.fork (leaf 0x13225c4a819) (leaf 0x2b5))) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0xf25dd3b8)) (leaf 0x3a0680c918c31044048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 104 [112, 120, 40] (by decide))⟩,⟨(up h 49 [53, 17, 113] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,(up h 78 [80, 74, 14] (by decide))⟩⟩,⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 120 [118, 116, 104] (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(prev h 9 7 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 16, 24] (by decide)),(up h 112 [128, 80, 48] (by decide))⟩,⟨(up h 55 [56, 23, 119] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(prev h 2 7 (by decide))⟩,(up h 84 [83, 88, 116] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(up h 128 [127, 112, 96] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(inc h 15 6 (by decide))⟩,(up h 96 [88, 128, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 25 2 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 8, 48] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 67 [65, 71, 99] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 8] (by decide)),(prev h 12 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(prev h 6 2 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(cycle h [2, 10, 18, 26] (by decide))⟩,⟨(up h 76 [75, 74, 12] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(prev h 18 7 (by decide))⟩,(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c04807) (leaf 0x1be35c69897)) (.fork (leaf 0xf21a433849) (leaf 0x1015fb260))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x16a2944a885)) (leaf 0x1422744c891))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x13766727e))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xd7da8248)) (leaf 0x1822e454899)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1d239c718c7)) (.fork (leaf 0x3c0400710d81a028030) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0xbf57723a)) (leaf 0x1d62ec5582b))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x7c078)) (.fork (leaf 0x1aa2644a885) (leaf 0x153876))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xecdd23a2)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1fa3744e85d)) (.fork (leaf 0x1da1c43682d) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xb4561234)) (leaf 0x15a29442825))) (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x15a2744688b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xe0dba372)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x12964b494))) (.fork (.fork (leaf 0x18a13422805) (leaf 0xccd92242)) (leaf 0x16e2cc51893))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x13225c0c817)) (leaf 0x1b62744d88b)) (.fork (.fork (leaf 0xc217c2c821) (leaf 0xf75e725a)) (leaf 0x3b0680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 35] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 23 2 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [66, 74, 82, 90] (by decide))⟩,(up h 80 [78, 76, 72] (by decide))⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 11 3 (by decide))⟩,(up h 92 [96, 84, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(inc h 4 3 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 17 3 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 110 [126, 78, 46] (by decide))⟩,⟨(up h 54 [56, 22, 118] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 1 2 (by decide))⟩,(up h 82 [86, 66, 18] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(prev h 13 7 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(up h 118 [120, 126, 102] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(prev h 34 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(inc h 8 2 (by decide))⟩,(up h 89 [91, 81, 73] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,(up h 77 [78, 69, 109] (by decide))⟩,⟨⟨(up h 48 [47, 44, 16] (by decide)),(inc h 20 3 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a03404805) (leaf 0x1aa34c62895)) (.fork (leaf 0xde1a433863) (leaf 0xfddf425e))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1b634c2d853)) (leaf 0x3705e0a013a2684a01c))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1fa3d45a875)) (.fork (leaf 0xfe1ec3785f) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0xd55a3246)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x1ea3a4728e3)) (.fork (leaf 0xe21b434851) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xbc5712e0)) (leaf 0x3a0580a914c29044028))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x5d03a)) (.fork (leaf 0x16a2644a893) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xe9dcc252)) (leaf 0x400608be1782e0580a0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1fa3846e8cd)) (.fork (leaf 0xda1ac2682d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0xb155b2b4)) (leaf 0x15a2a452885))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x2023f4768dd)) (.fork (leaf 0x19222442809) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xb215429815) (leaf 0xdedb624c)) (leaf 0x1822fc5b83f)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1d638c658ab)) (.fork (leaf 0xf21dc3a869) (leaf 0x126e46274))) (.fork (.fork (leaf 0xca13424845) (leaf 0xc958b240)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x13e23c0f80f)) (leaf 0x14226444819)) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0xf4de23c2)) (leaf 0x1d63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 34] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 22 2 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 122 [126, 90, 58] (by decide))⟩,⟨(up h 63 [61, 55, 47] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(inc h 10 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 56 [54, 52, 40] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 3 4 (by decide))⟩,(low h 84 [83, 82, 88, 68, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(inc h 16 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 110 [112, 102, 126] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(prev h 0 3 (by decide))⟩,(up h 82 [84, 86, 66] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 68 [66, 100, 4] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 13 3 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 7 2 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,(up h 76 [80, 68, 12] (by decide))⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(prev h 19 5 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3204404805) (leaf 0x1c23646a899)) (.fork (leaf 0x1d21e438869) (leaf 0x104e02262))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x202384608a1)) (leaf 0x1c230450899))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x14621441803) (leaf 0x13ee764ea))) (.fork (.fork (leaf 0xe214426849) (leaf 0xd9dac356)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x1e23a4738c9)) (.fork (leaf 0xf21d42a835) (leaf 0x11f637270))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xc257d23c)) (leaf 0x15a2944682d))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1201c02803)) (.fork (leaf 0x117195) (leaf 0x15687c))) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0xf05d9256)) (leaf 0x1ae32463847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1c237c6e8a1)) (.fork (leaf 0xfe1c437867) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x11b886)) (leaf 0x1ce2dc548a7))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x19a2b44e88d) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xe45c124e)) (leaf 0x1822e4588a1)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1fe3c4778eb)) (.fork (leaf 0xfa1ec3583b) (leaf 0x12ce524a2))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0xd0599244)) (leaf 0x1ea2d459835))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1c228430821)) (leaf 0x11519b)) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0xf95eb25a)) (leaf 0x1e2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 12] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 52 [56, 60, 116] (by decide)),(inc h 24 2 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(cycle h [80, 96, 112, 128] (by decide))⟩,(up h 80 [76, 96, 112] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(prev h 40 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 11 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 5 2 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(inc h 18 3 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 112 [111, 110, 80] (by decide))⟩,⟨(up h 55 [56, 51, 63] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 14 7 (by decide))⟩,(up h 96 [92, 88, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 35 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(inc h 9 2 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(cycle h [16, 48, 80, 112] (by decide))⟩,(bitC h 12 1 4 (by decide))⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(inc h 20 7 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x1c234464851)) (.fork (leaf 0x1c61ac33863) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x820c416829) (leaf 0xfe1dc1f837)) (leaf 0x1ba2744d81d))) (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1e23bc76871)) (.fork (leaf 0x102a03) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xd259d338)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x20238468861)) (.fork (leaf 0x1de1fc3886f) (leaf 0x1358ba))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0xb956b2d4)) (leaf 0x15229c52829))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x2023fc7e8c1)) (.fork (leaf 0x1a62cc4a893) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xf21842c849) (leaf 0xe65c5250)) (leaf 0x202304588a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0x1be36c6989b)) (.fork (leaf 0xde1ac3184b) (leaf 0x107607262))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1822fc5c8b7)) (leaf 0x1c629451883))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1161fb)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x143856))) (.fork (.fork (leaf 0xe218428849) (leaf 0xdbdb024a)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1e23a4648a9)) (.fork (leaf 0x1ee1fc3c877) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1821041f831) (leaf 0xc4581300)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x5a09406805)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x18ff182b0))) (.fork (.fork (leaf 0x10c15d) (leaf 0xf1ddc256)) (leaf 0x3a06c0d019231844048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(up h 104 [100, 112, 40] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,(up h 78 [77, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 120 [119, 118, 56] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 9 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 112 [104, 128, 48] (by decide))⟩,⟨(up h 55 [56, 63, 119] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(prev h 2 5 (by decide))⟩,(up h 84 [83, 82, 20] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 128 [127, 126, 96] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(inc h 15 4 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [91, 92, 95, 96] (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(bitC h 60 1 4 (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(inc h 12 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 59 [60, 63, 123] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(prev h 5 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 63 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 5 (by decide)),(inc h 18 6 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x1b235c69897)) (.fork (leaf 0xf21c434867) (leaf 0x130830))) (.fork (.fork (leaf 0x6a0cc11813) (leaf 0x13a25446885)) (leaf 0x1822844f899))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0xfe1bc2f83f) (leaf 0x13f84e))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x124898)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1e21c434831) (leaf 0x1378be))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0xbe57523a)) (leaf 0x1762b45582b))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x73)) (.fork (leaf 0x1aa2744c895) (leaf 0x1528f4))) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0xec5d1254)) (leaf 0x1ca32462885))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1fa3746689d)) (.fork (leaf 0xe21b42682d) (leaf 0x10c611420))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x11a884)) (leaf 0x1ca2a452885))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x13a23445885) (leaf 0x14785e))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xe05b9370)) (leaf 0x37c3f85f8ba16c2b84f03e)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c815) (leaf 0x1fa3c4768e5)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x128e4a492))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x121812)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1322540c815)) (leaf 0x13a26c4981b)) (.fork (.fork (leaf 0x1c21842f85d) (leaf 0x12d8aa)) (leaf 0x3b06e0cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 52 [51, 56, 60] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 9] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 56 [52, 24, 120] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(inc h 4 1 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(inc h 17 2 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 26 3 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(pinD h 1 1 (by decide))⟩,(up h 82 [84, 66, 114] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 70 [69, 66, 78] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(prev h 13 6 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 44, 76] (by decide)),(up h 118 [120, 114, 126] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 34 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,(up h 77 [78, 73, 13] (by decide))⟩,⟨⟨(up h 48 [47, 46, 112] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ba3646a8d3)) (.fork (leaf 0xea19431825) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1621c420831) (leaf 0x1aa34c2a853)) (leaf 0x3705e09d1342504601c))) (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0xfe1ec3b83f) (leaf 0x13e84c))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xd4da2246)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1d638c51863)) (.fork (leaf 0xe21bc28831) (leaf 0x115623444))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xbbd702de)) (leaf 0x3a05c0b015229844028))) (.fork (.fork (.fork (leaf 0x1521a414827) (leaf 0x4e01c)) (.fork (leaf 0x13a2644a893) (leaf 0x14f86e))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xe8dca252)) (leaf 0x400608be1782e058040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x1fa3846e8d5)) (.fork (leaf 0xfa1b43584d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xb0559232)) (leaf 0x15229451885))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1fa3ec6e87d)) (.fork (leaf 0x1922a444885) (leaf 0x14585a))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x12689c)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1f63ac718cb)) (.fork (leaf 0x106a0b) (leaf 0x125e44274))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x120810)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0xda1341680d)) (.fork (leaf 0x1722644a819) (leaf 0x63e))) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0xf45e13c0)) (leaf 0x1b63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 24 [32, 56, 88] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 63 [61, 59, 31] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 10 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 56 [55, 40, 24] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 3 3 (by decide))⟩,(low h 84 [83, 88, 92, 68, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 52, 84] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 16 2 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(up h 110 [112, 106, 126] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(inc h 0 1 (by decide))⟩,(up h 82 [81, 84, 66] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(up h 126 [125, 110, 62] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 76 [74, 92, 12] (by decide)),(finish h)⟩⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(prev h 19 4 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x1b235c64899)) (.fork (leaf 0xf21c434849) (leaf 0x131832))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1722dc4c897)) (leaf 0x1c22844e821))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x14621c42883) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xe21842884f) (leaf 0xd95ab354)) (leaf 0x1f62ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x1ce38c638a7)) (.fork (leaf 0xfa1e43a835) (leaf 0x11e635270))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x11e88c)) (leaf 0x1622b44682d))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x1aa2d44a885) (leaf 0x1558fa))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x12b8a6)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x1fe37c4f85f)) (.fork (leaf 0xe21bc3582f) (leaf 0x10e615428))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0xb6d662ca)) (leaf 0x1ce2bc548a7))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x13a2344280d) (leaf 0x15b6af55c))) (.fork (.fork (leaf 0xf21842c857) (leaf 0xe35bf24e)) (leaf 0x1822fc50841)))) (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0x1fa3b46686d)) (.fork (leaf 0x1f61fc3e87b) (leaf 0x12c6514a0))) (.fork (.fork (leaf 0x10c145) (leaf 0x122814)) (leaf 0x1ea2d459895))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0xc21741081d)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0x1c21842c851) (leaf 0xf8dea25a)) (leaf 0x1e2384688cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(up h 108 [107, 100, 76] (by decide))⟩,⟨(up h 52 [56, 60, 36] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 56] (by decide)),(prev h 11 6 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 58 [60, 62, 26] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(up h 111 [127, 79, 47] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(prev h 1 7 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(prev h 48 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(inc h 14 5 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(up h 118 [126, 102, 54] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(prev h 35 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(pinD h 9 0 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(cycle h [14, 16, 46, 48] (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(up h 48 [44, 40, 112] (by decide)),(inc h 20 6 (by decide))⟩,(up h 104 [103, 112, 120] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x1b635469853)) (.fork (leaf 0xd219431845) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0x1621041882d) (leaf 0xf21a42c849)) (leaf 0x1ba2844e81d))) (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1e23b4688b1)) (.fork (leaf 0x1fa1f43685d) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x2941a82d04e09812c2100a) (leaf 0x123896)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x1ce39471863)) (.fork (leaf 0xe21bc36869) (leaf 0x11462126a))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x11c888)) (leaf 0x1d22c4548a5))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x2023f4788c1)) (.fork (leaf 0x1a626c49883) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xf216424819) (leaf 0xe7dc8250)) (leaf 0x400608bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002403004) (leaf 0x1c23746d89d)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x108e0a412))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1fa3b46e8cd)) (leaf 0x1c62ac51883))) (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x1fa3ec7a8ed)) (.fork (leaf 0x18e25c47887) (leaf 0x144858))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xdcdb2362)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1da3ac718cb)) (.fork (leaf 0xf21dc2b837) (leaf 0x13a844))) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0xc6d8630a)) (leaf 0x1e2304588ad))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0xb21240c809)) (.fork (leaf 0x1422644b819) (leaf 0x2b9))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xf35df258)) (leaf 0x1b633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩,(up h 78 [80, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 120 [118, 104, 88] (by decide))⟩,⟨(up h 62 [54, 46, 126] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 53, 5] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 56 [55, 54, 52] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 84 [82, 88, 116] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(up h 128 [126, 120, 96] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(inc h 15 7 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 4 [3, 2, 8, 20, 36, 68] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 25 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(up h 126 [125, 122, 118] (by decide))⟩,⟨(up h 67 [71, 75, 99] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 12 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(prev h 6 4 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩,⟨(up h 76 [75, 80, 12] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 19 2 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x1ae34c63897)) (.fork (leaf 0xf21c434865) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x105133) (leaf 0x1b23244c889)) (leaf 0x1c22844e899))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x13866927e))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xd85a9350)) (leaf 0x17e2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x1de39c718c7)) (.fork (leaf 0x3c0400710dc1b028030) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xc057923a)) (leaf 0x1131ab))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x2702e03c04005006)) (.fork (leaf 0x16a2744a885) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xeddd4254)) (leaf 0x1ca33462885))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1fe3846f8d7)) (.fork (leaf 0xfa1b42682d) (leaf 0x10d613424))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xb4d622c2)) (leaf 0x15e2a4538a3))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x4007e8fa1e83b06e07c)) (.fork (leaf 0x15a2744888d) (leaf 0x1546a1540))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x12789e)) (leaf 0x1822fc588a1)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x1fa3c47686d)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x12a64d498))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xcdd94242)) (leaf 0x16e2cc49833))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xc216410819)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0x1c21842f821) (leaf 0xf7de825a)) (leaf 0x3b06e0d019a3286204c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 52 [50, 56, 60] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(bitC h 24 0 2 (by decide)),(cycle h [68, 76, 100, 108] (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(prev h 11 4 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 4 5 (by decide))⟩,(bitC h 20 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 17 5 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 1 3 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 46 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 96 [95, 88, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(up h 118 [120, 126, 54] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(prev h 34 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(inc h 8 4 (by decide))⟩,(up h 89 [91, 73, 25] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [12, 16, 44, 48] (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 48 [47, 16, 112] (by decide)),(inc h 20 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xd219c31827) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ce38c33863)) (leaf 0x3705e0a013a2684a08c))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1181f5)) (.fork (leaf 0x1fe1fc3d85f) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xd5da4246)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1e21c436869) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0xbd5732e4)) (leaf 0x2e0580a914c29044028))) (.fork (.fork (.fork (leaf 0x1521a414825) (leaf 0x43)) (.fork (leaf 0x16a2744a893) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xeadce252)) (leaf 0x1ca334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x1fa3846e89d)) (.fork (leaf 0xe21b43284d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0xb255d2b8)) (leaf 0x15a2a452825))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x2023f46e87d)) (.fork (leaf 0x15226444809) (leaf 0x14685c))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xdf5b724c)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1fa3c4768eb)) (.fork (leaf 0xf21dc34859) (leaf 0x13b846))) (.fork (.fork (leaf 0x18a13424845) (leaf 0xca58d240)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x19e23c2780f)) (leaf 0x3605c0a01322584a088)) (.fork (.fork (leaf 0x1be1842f81f) (leaf 0xf55e33c4)) (leaf 0x19a32c4584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(bitC h 57 1 5 (by decide))⟩,⟨(up h 63 [61, 47, 127] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 10 6 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 56 [54, 52, 120] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(prev h 3 6 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 20] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 52, 84] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 16 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(up h 110 [112, 126, 78] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(prev h 0 5 (by decide))⟩,(up h 82 [84, 86, 18] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 126 [128, 110, 62] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 118 [117, 120, 126] (by decide))⟩,⟨(up h 60 [59, 52, 44] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,(low h 76 [75, 74, 80, 68, 92, 108] (by decide))⟩,⟨⟨(up h 47 [48, 15, 111] (by decide)),(prev h 19 6 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x1c236464899)) (.fork (leaf 0xf21a424829) (leaf 0x105603404))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1722dc548a7)) (leaf 0x1c230450891))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3f43f87d8f21d43685d07a)) (.fork (leaf 0x3105209411821441004) (leaf 0x142854))) (.fork (.fork (leaf 0xc214426811) (leaf 0x12589a)) (leaf 0x1f62ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x1d239c648a9)) (.fork (leaf 0xfa1d432835) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x27c2f82003f0740d81701e) (leaf 0xc357f2fc)) (leaf 0x1da2b44682d))) (.fork (.fork (.fork (leaf 0x1560b41580b) (leaf 0x3205404805)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x15787e))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xf0dda256)) (leaf 0x19231c43847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x1c237468861)) (.fork (leaf 0xe21bc3382f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xb7d68236)) (leaf 0x1ce2a453887))) (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x1a22444788d) (leaf 0x14b866))) (.fork (.fork (leaf 0xf21842c855) (leaf 0x1288a0)) (leaf 0x1822e458841)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0x1fe3bc7586f)) (.fork (leaf 0xfe1ec3585b) (leaf 0x12d6534a4))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xd159b244)) (leaf 0x1ea2d452895))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x15229c14827)) (leaf 0x1422744d88d)) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0x12e8ac)) (leaf 0x1e2384688cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(up h 108 [112, 100, 76] (by decide))⟩,⟨(up h 52 [60, 36, 20] (by decide)),(prev h 24 3 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [83, 84, 91, 92] (by decide))⟩,(up h 80 [72, 96, 112] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(up h 116 [115, 100, 84] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 15, 95] (by decide)),(prev h 5 4 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 85] (by decide)),(cycle h [2, 4, 10, 12] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 18 4 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(up h 112 [110, 104, 48] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(inc h 2 2 (by decide))⟩,(up h 83 [84, 67, 115] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 72 [71, 70, 104] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 96 [92, 88, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 35 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 9 4 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,(up h 78 [77, 80, 70] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1e2384688c9)) (.fork (leaf 0x1c61ac32863) (leaf 0xfadee3da))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0xe21b41882d)) (leaf 0x13a26c4a88d))) (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1e23bc768d1)) (.fork (leaf 0x1f61fc3d83b) (leaf 0x13d84a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xd259d244)) (leaf 0x1ea2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1c236450861)) (.fork (leaf 0xfe1c43782f) (leaf 0x13583a))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xb8d6a2d2)) (leaf 0x15229c52889))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x2023fc7e8e1)) (.fork (leaf 0x1a625449883) (leaf 0x14c868))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xe5dc4386)) (leaf 0x2023045c841))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0x1f637c6d8d3)) (.fork (leaf 0xf61bc35863) (leaf 0x106e06262))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x17e2ec5b8b3)) (leaf 0x1c62cc528a3))) (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x1141fb)) (.fork (leaf 0x3104a08c11021441004) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xdb5af35c)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1d2394648a9)) (.fork (leaf 0xfe1e43b837) (leaf 0x12163b272))) (.fork (.fork (leaf 0x10ca17) (leaf 0xc458123c)) (leaf 0x1de2bc5588f))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x3a05406805)) (.fork (leaf 0x16e25c43817) (leaf 0x158880))) (.fork (.fork (leaf 0x10815d) (leaf 0xf15db3b4)) (leaf 0x3a06c0d019231044048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(up h 104 [100, 112, 120] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(prev h 21 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [22, 24, 54, 56] (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩⟩,⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 120 [119, 118, 104] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 9 6 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 112 [108, 80, 48] (by decide))⟩,⟨(up h 55 [56, 63, 23] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(prev h 2 4 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(up h 128 [127, 126, 112] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 15 3 (by decide))⟩,(up h 96 [92, 128, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 81 [82, 89, 113] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 12 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 116 [114, 100, 84] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 5 6 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(pinD h 63 0 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(prev h 18 5 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x1ee3646b8d3)) (.fork (leaf 0xee19c31827) (leaf 0x1005f925e))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x19231444885)) (leaf 0x1822844f89d))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1fe3dc5b877)) (.fork (leaf 0xfe1dc2f83f) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xd65a5348)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x1ea394718c5)) (.fork (leaf 0x1e21c434851) (leaf 0x13783e))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x11d88a)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0x1521a414809) (leaf 0x6604c)) (.fork (leaf 0x16a2744c895) (leaf 0x152874))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x12a8a4)) (leaf 0x1aa32462885))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1fa3746a89d)) (.fork (leaf 0xfa1c43682d) (leaf 0x10c611266))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x11a804)) (leaf 0x16a2a452825))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x15626c4788b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xe05b924c)) (leaf 0x1fe2fc5b83f)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c815) (leaf 0x1da3ac668ad)) (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xaa13422805) (leaf 0xcbd90240)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x420740c815)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0xc217c2e821) (leaf 0x12d82a)) (leaf 0x3b06e0d019a3104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(up h 63 [59, 47, 31] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 10 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 56 [52, 40, 120] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 20 [4, 52, 84] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 54 [56, 62, 22] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 82 [84, 90, 18] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 76] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(inc h 7 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 48 [47, 46, 16] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x1ae34c49853)) (.fork (leaf 0xea19431845) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xe210418829) (leaf 0xe21b42884d)) (leaf 0x3705e0a013a2504601c))) (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0xfe1ec3b85f) (leaf 0x13165b4b4))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xd45a1340)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x1d639c71863)) (.fork (leaf 0xe21bc34831) (leaf 0x11562326a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xbbd70238)) (leaf 0x3a05c0b015229044028))) (.fork (.fork (.fork (leaf 0x1520a413809) (leaf 0x42004)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x1298a2)) (leaf 0x400608be1782e050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x1fa3746d89d)) (.fork (leaf 0xe21b43582d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x119882)) (leaf 0x16a2a4528a3))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x1fa3ec7687d)) (.fork (leaf 0x19226444885) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x12681c)) (leaf 0x1822fc5d83f)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x1de3ac718ab)) (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0x125643274))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0xc8589310)) (leaf 0x1822c454831))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0xba1340e80d)) (.fork (leaf 0x1b22844c895) (leaf 0x2bf))) (.fork (.fork (leaf 0x1be1842f857) (leaf 0xf45e1258)) (leaf 0x1d636c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(up h 105 [107, 73, 41] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 24 [20, 32, 56] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 63 [61, 59, 47] (by decide)),(prev h 36 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(prev h 10 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 56 [55, 52, 24] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 3 3 (by decide))⟩,(low h 84 [82, 88, 92, 68, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 84] (by decide)),(filled h 1 (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 59] (by decide)),(pinD h 0 1 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(up h 126 [125, 118, 62] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(prev h 6 7 (by decide))⟩,(up h 88 [84, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(inc h 19 4 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0x1c23646b8c9)) (.fork (leaf 0xf21a432829) (leaf 0x103e00260))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1722d44c895)) (leaf 0x1822844e821))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xe214427849) (leaf 0xd95ab248)) (leaf 0x17e2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ee39c718a7)) (.fork (leaf 0xfa1e43a855) (leaf 0x11de34270))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x11e80c)) (leaf 0x1da2c45688d))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0x790da1ac35061092)) (.fork (leaf 0x1aa2d44e895) (leaf 0x15587a))) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x12b826)) (leaf 0x19e32463847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x1fe37c6785f)) (.fork (leaf 0xe21bc3584f) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xb65652c8)) (leaf 0x16e2bc548a7))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x1fe3ec5f87f)) (.fork (leaf 0x19a27446885) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xe2dbe24e)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xfe1f43d83b) (leaf 0x12c651278))) (.fork (.fork (leaf 0x102145) (leaf 0xcf597242)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x17626c1d81b)) (leaf 0x17626c4981b)) (.fork (.fork (leaf 0xc216428821) (leaf 0xf85e93d0)) (leaf 0x1a233c668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(cycle h [74, 76, 90, 92] (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 11 6 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 58 [60, 62, 42] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(up h 111 [103, 127, 47] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(prev h 1 6 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(up h 127 [125, 95, 63] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 14 4 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(inc h 8 7 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(cycle h [13, 29, 77, 93] (by decide))⟩,(up h 77 [73, 93, 13] (by decide))⟩,⟨⟨(up h 48 [44, 40, 16] (by decide)),(prev h 20 5 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1ae35469853)) (.fork (leaf 0xea1a432863) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xe21041882d) (leaf 0xe21a428849)) (leaf 0x1422744681d))) (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1e23b474871)) (.fork (leaf 0x1fa1f43a85d) (leaf 0x1306594b0))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x123816)) (leaf 0x17e2dc53897)))) (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0x108a0f) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x11c808)) (leaf 0x1d22a453829))) (.fork (.fork (.fork (leaf 0x6e09c11807) (leaf 0x2023f4788e1)) (.fork (leaf 0x1a62cc4b893) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x1b21842c819) (leaf 0xe75c738c)) (leaf 0x20230450841))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1fa3846e8db)) (.fork (leaf 0xf61ac3182b) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1c2364688c9)) (leaf 0x1c629c51883))) (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0x2023f47d8dd)) (.fork (leaf 0x14e25c47887) (leaf 0x146685286))) (.fork (.fork (leaf 0x1a21c430851) (leaf 0xdcdb224a)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1ee1e43b867) (leaf 0x12363f272))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0xc6585308)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x11e21c07807)) (.fork (leaf 0x1b22844c897) (leaf 0x2b7))) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x12c828)) (leaf 0x360680c918c31044048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 56] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩⟩,⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(up h 120 [118, 116, 56] (by decide))⟩,⟨(up h 62 [58, 46, 126] (by decide)),(prev h 36 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 84 [83, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 3] (by decide)),(up h 128 [126, 120, 112] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 44 [48, 12, 108] (by decide)),(prev h 15 6 (by decide))⟩,(up h 96 [80, 128, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 110 [109, 112, 126] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 104] (by decide)),(inc h 12 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 59 [60, 51, 123] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(prev h 6 3 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 76 [75, 80, 108] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0x1ee35c698c7)) (.fork (leaf 0xf21a433829) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0x1722a44c889)) (leaf 0x1822844e899))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0xd85a9248)) (leaf 0x17e2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x1d239c718a7)) (.fork (leaf 0x3c0400710dc1a028030) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xbfd7823a)) (leaf 0x3543a85d0ae1562884502a))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x7f07e)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1538f6))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xed5d3254)) (leaf 0x1aa33462885))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1fe3846f8db)) (.fork (leaf 0xda1942682d) (leaf 0x10d613266))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xb45612c0)) (leaf 0x1ca2d452885))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x19a2744688b) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x12781e)) (leaf 0x1822fc5c841)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x3e0400790ec1d034058) (leaf 0x129e4c496))) (.fork (.fork (leaf 0xca15422805) (leaf 0xcd593242)) (leaf 0x16e2cc51833))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x16e25c1b817)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0xc217c28821) (leaf 0xf75e73cc)) (leaf 0x370680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(cycle h [68, 76, 84, 92] (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(inc h 11 4 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 4 4 (by decide))⟩,(low h 85 [87, 81, 93, 69, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 17 4 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 1 2 (by decide))⟩,(up h 82 [90, 66, 114] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 96 [95, 92, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(up h 118 [120, 126, 86] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(prev h 34 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 2] (by decide)),(inc h 8 3 (by decide))⟩,(up h 89 [91, 81, 25] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [11, 27, 75, 91] (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 48 [47, 40, 16] (by decide)),(prev h 20 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x1ea35469895)) (.fork (leaf 0xee1a433863) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ca38c32863)) (leaf 0x2f05009d1342504601c))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3e83e07a8f21c83505a074)) (.fork (leaf 0xfe1ec2f83f) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xd55a3344)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1d2394718c5)) (.fork (leaf 0xe21b434831) (leaf 0x11762726c))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xbcd722e2)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x1520a412809) (leaf 0x60040)) (.fork (leaf 0x13a25449885) (leaf 0x1508f0))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xea5cd252)) (leaf 0x1aa334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x1c23746689d)) (.fork (leaf 0xfa1c436865) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0xb1d5c2b6)) (leaf 0x1ca2b4548a5))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x2023f47687d)) (.fork (leaf 0x1922a44c889) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xba15429845) (leaf 0xdedb636a)) (leaf 0x1fe3045f8af)))) (.fork (.fork (.fork (.fork (leaf 0x1320640b815) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xf21dc3a859) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x9a12422805) (leaf 0xc9d8c240)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x15e23c1780f)) (leaf 0x1722844c819)) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0xf55e3258)) (leaf 0x1d63346584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 122 [121, 124, 114, 106, 90, 58] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 10 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 56 [54, 52, 24] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(prev h 3 5 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 84] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 16 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 54 [56, 50, 62] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(prev h 0 4 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(up h 126 [128, 118, 62] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(prev h 13 3 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 76] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 60 [59, 58, 44] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,(up h 76 [80, 92, 12] (by decide))⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(inc h 19 6 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x1b235464899)) (.fork (leaf 0xe21a424829) (leaf 0x105603262))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1622b4548a5)) (leaf 0x1822844c821))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x3105209411822042804) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xe21842884d) (leaf 0x12581a)) (leaf 0x1f62ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1ea1e43a835) (leaf 0x11f63746c))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0xc2d7e23c)) (leaf 0x1da2b45282d))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x10a20c02803)) (.fork (leaf 0x16e2644b893) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xf05d93b0)) (leaf 0x1ce32463847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1c237c68861)) (.fork (leaf 0xe21bc3384f) (leaf 0x110619268))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0xb7567236)) (leaf 0x16e2a453827))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x15e27c4780f) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x128820)) (leaf 0x2023045c8b1)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1fe3c4778e7)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0xd0d9a244)) (leaf 0x1ea2e45a835))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1c628c31823)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0xf95eb3d4)) (leaf 0x1a233464851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(up h 108 [106, 100, 76] (by decide))⟩,⟨(up h 52 [56, 36, 20] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩,(up h 80 [76, 96, 16] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 58 [60, 26, 122] (by decide)),(prev h 31 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(inc h 5 3 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 18 3 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 112 [111, 104, 48] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(inc h 2 1 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(inc h 9 3 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(prev h 20 7 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1e234464851)) (.fork (leaf 0x1c619c31823) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xe20c416829) (leaf 0xfe1ec1f83b)) (leaf 0x1ba2844e895))) (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1e23bc68871)) (.fork (leaf 0x1fa1f43d875) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xd2d9e244)) (leaf 0x17e2dc59897)))) (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1c234450861)) (.fork (leaf 0x1de1c43784f) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0xb9d6c2d6)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x2023fc788c1)) (.fork (leaf 0x1a626c4b893) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xc216424819) (leaf 0xe6dc6250)) (leaf 0x1822c450841))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x1f636c698cb)) (.fork (leaf 0xde1ac3182b) (leaf 0x1328b4))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x2023fc608bf)) (leaf 0x1c62ac538a3))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x2023f47d8f5)) (.fork (leaf 0x12e23c44887) (leaf 0x1438d6))) (.fork (.fork (leaf 0xe214424811) (leaf 0xdc5b124a)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x12e07c0c817) (leaf 0x1e23a454869)) (.fork (leaf 0xf21dc33857) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1821041f821) (leaf 0xc4d82302)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x9a11406805)) (.fork (leaf 0x1422644b895) (leaf 0x2b3))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xf1ddc3b6)) (leaf 0x3a06c0c918c31044048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(up h 104 [100, 120, 40] (by decide))⟩,⟨(up h 49 [51, 17, 113] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩,(up h 78 [80, 74, 110] (by decide))⟩⟩,⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 120 [119, 104, 56] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 9 7 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 112 [104, 80, 48] (by decide))⟩,⟨(up h 55 [56, 39, 119] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(prev h 2 6 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(up h 128 [127, 120, 96] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(inc h 15 5 (by decide))⟩,(up h 96 [88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 8] (by decide)),(inc h 12 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 75] (by decide)),(up h 116 [120, 84, 52] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(prev h 5 7 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 18 6 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x1be35c698c7)) (.fork (leaf 0xe21a433829) (leaf 0x1308b0))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x19a31446885)) (leaf 0x1c23045089f))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x1fe1fc2f83f) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xd75a7248)) (leaf 0x1722d454899)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1e21c428831) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0xbed7623a)) (leaf 0x1762ac5182b))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xf3)) (.fork (leaf 0x16a2644a885) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xecdd2254)) (leaf 0x19231442845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a04406805) (leaf 0x1fa3746685d)) (.fork (leaf 0x1da1c43684d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xb3d60234)) (leaf 0x16a2b452885))) (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x19a23445885) (leaf 0x1478de))) (.fork (.fork (leaf 0xee1642b853) (leaf 0xe0dba24c)) (leaf 0x1101bf)))) (.fork (.fork (.fork (.fork (leaf 0x13216410819) (leaf 0x1e23b4728cd)) (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x12964b276))) (.fork (.fork (leaf 0xca13422805) (leaf 0x121892)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x13a2540e815)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0xc217c2c851) (leaf 0xf6de625a)) (leaf 0x3b06e0d019a3284604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,(up h 80 [79, 96, 112] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(up h 63 [47, 31, 127] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 11 2 (by decide))⟩,(up h 92 [90, 84, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 56 [40, 24, 120] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(inc h 4 2 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 17 3 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 22] (by decide)),(up h 110 [102, 126, 46] (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 1 1 (by decide))⟩,(up h 82 [86, 90, 66] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(up h 70 [69, 66, 102] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 13 7 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 44, 76] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(up h 48 [47, 44, 40] (by decide)),(inc h 20 2 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1ae34c2b853)) (leaf 0x3705e0a013a2684601c))) (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1fe1fc3d877) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xda17426845) (leaf 0xd4da2342)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1e21c437831) (leaf 0x13683c))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xbc571238)) (leaf 0x3a05c0a914c29044028))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x5b036)) (.fork (leaf 0x13225449885) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xe95cb252)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1c23746a89d)) (.fork (leaf 0xfa1b43582d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xb0d5a2b2)) (leaf 0x16a2b4548a5))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x2023f47a8ed)) (.fork (leaf 0x15222442809) (leaf 0x1458da))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0xde5b524c)) (leaf 0x1fe3045f8b7)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x1f63ac718ab)) (.fork (leaf 0x10c177) (leaf 0x126645274))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x120890)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x12223c0880f)) (leaf 0x1b22644a819)) (.fork (.fork (leaf 0x1be1842f84f) (leaf 0xf4de2258)) (leaf 0x1b63346584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(prev h 10 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 56 [55, 24, 120] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 3 4 (by decide))⟩,(low h 84 [83, 82, 92, 68, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 16 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(prev h 0 2 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(inc h 13 2 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,(up h 76 [74, 108, 12] (by decide))⟩,⟨⟨(up h 47 [48, 39, 111] (by decide)),(inc h 19 5 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x1c23646a8c9)) (.fork (leaf 0xf21c434829) (leaf 0x1318b2))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x1822e450899)) (leaf 0x1822844c891))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x14622c42883) (leaf 0x13be704de))) (.fork (.fork (leaf 0xc214426849) (leaf 0xd9dac248)) (leaf 0x1f62ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xf21d432835) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xc1d7c23c)) (leaf 0x1da2b45288d))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x3283505a09c13025449014) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0xefdd8256)) (leaf 0x1ae32463887))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x116a2b)) (.fork (leaf 0x1de1c43786b) (leaf 0x134838))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x11b806)) (leaf 0x16e2a453887))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x19a2b446885) (leaf 0x14a864))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xe3dc024e)) (leaf 0x2023045f841)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1fa3b45686d)) (.fork (leaf 0xfa1ec3585b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x122894)) (leaf 0x16a2cc4a835))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1422741081d)) (leaf 0x3343685d09e1362484501a)) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0xf8dea3d2)) (leaf 0x1c2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 52 [56, 60, 20] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(cycle h [76, 80, 92, 96] (by decide))⟩,(up h 80 [76, 72, 96] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 11 7 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 5 1 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(low h 74 [73, 76, 78, 90, 106, 10] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(inc h 18 2 (by decide))⟩,(up h 99 [100, 107, 67] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 55 [56, 53, 119] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 83 [84, 91, 67] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 14 6 (by decide))⟩,(up h 96 [95, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 118 [126, 86, 54] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,(low h 77 [79, 73, 69, 93, 109, 13] (by decide))⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(prev h 20 6 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x1aa34c49853)) (.fork (leaf 0xd219431825) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x19a32c2684b)) (leaf 0x1ba2744a81d))) (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1e23b458871)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x130e5a4b2))) (.fork (.fork (leaf 0x10714b) (leaf 0xd3da0246)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x1d639471863)) (.fork (leaf 0xe21bc36851) (leaf 0x114621440))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xbad6e238)) (leaf 0x1d22a452829))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x2023f4708c1)) (.fork (leaf 0x1a62cc4d893) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1b21e42c819) (leaf 0xe7dc838e)) (leaf 0x400608be1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b109) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xfa1c43686b) (leaf 0x10960b264))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x2023f4788ed)) (leaf 0x1c62cc51883))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x1fa3ec7a8dd)) (.fork (leaf 0x18e29c47887) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xdd5b324a)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1ee1e43b837) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0xc758730c)) (leaf 0x1822c454891))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1322240c809)) (.fork (leaf 0x13225c44819) (leaf 0x2bb))) (.fork (.fork (leaf 0xfe1842f857) (leaf 0xf3de0258)) (leaf 0x1d633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(up h 105 [106, 73, 41] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,(up h 78 [74, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 120 [118, 88, 56] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(prev h 36 6 (by decide))⟩⟩,⟨⟨(bitC h 36 0 3 (by decide)),(inc h 10 2 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 56 [55, 54, 40] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 3 1 (by decide))⟩,(up h 84 [82, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 128 [126, 112, 96] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 44 [60, 12, 108] (by decide)),(prev h 15 7 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 3 0 5 (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 54 [53, 56, 62] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(cycle h [118, 120, 126, 128] (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(up h 126 [125, 122, 110] (by decide))⟩,⟨(up h 67 [71, 83, 99] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 59 [60, 27, 123] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(prev h 6 5 (by decide))⟩,(up h 88 [84, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 76 [75, 68, 12] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(inc h 19 3 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x1ee35c69897)) (.fork (leaf 0xe21a432829) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x10b133) (leaf 0x1d232454889)) (leaf 0x1822844e891))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1fa3ec758db)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x140850))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xd8daa248)) (leaf 0x1f62fc5d8b3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x1de39c718a7)) (.fork (leaf 0x3c0400710dc1b034030) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xc0d7a2f2)) (leaf 0x1da2b4558a5))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x670ae13c24045086)) (.fork (leaf 0x1aa2744a885) (leaf 0x1548f8))) (.fork (.fork (leaf 0xfa1842e855) (leaf 0xee5d5254)) (leaf 0x19a31442845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x1fe37c6d85f)) (.fork (leaf 0x1da1f43682d) (leaf 0x10de14266))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xb55632c4)) (leaf 0x16e2a4538a3))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x19a2744888d) (leaf 0x1488e0))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xe1dbc24e)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xfe1f43d86b) (leaf 0x13c848))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0xce595242)) (leaf 0x1762cc51893))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x14226410819)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0xc21742c851) (leaf 0xf7de83ce)) (leaf 0x19e32c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(bitC h 24 0 5 (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 11 5 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 4 6 (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(inc h 17 6 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(up h 111 [109, 127, 47] (by decide))⟩,⟨(up h 54 [62, 22, 118] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 1 4 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(inc h 14 2 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(inc h 8 5 (by decide))⟩,(up h 89 [93, 81, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(up h 48 [46, 44, 40] (by decide)),(prev h 20 4 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x1be3646b8d3)) (.fork (leaf 0xee1bc33863) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1d638c35863)) (leaf 0x17e27c4d88f))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1fe3dc738b7)) (.fork (leaf 0xfe1dc3785f) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xd5da4346)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1da394718c5)) (.fork (leaf 0x1e21c436831) (leaf 0x11862926c))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0xbdd742e6)) (leaf 0x3a05c0b015229852088))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xc3)) (.fork (leaf 0x16a25449885) (leaf 0x151872))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xeb5cf252)) (leaf 0x19a32462885))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xe21b43282d) (leaf 0x133836))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xb2d5e2ba)) (leaf 0x16a2a452885))) (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0x1fa3d4768dd)) (.fork (leaf 0x19226444809) (leaf 0x1468dc))) (.fork (.fork (leaf 0xba15429815) (leaf 0xdfdb824c)) (leaf 0x17e2ec5b83f)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c817) (leaf 0x1fa3b4758cd)) (.fork (leaf 0xf21d434859) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xca12422805) (leaf 0xcad8e240)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x3a06c0a813)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0xc217c2e859) (leaf 0xf5de4258)) (leaf 0x1da334658c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,(up h 79 [77, 71, 95] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 63 [59, 55, 47] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 10 6 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 56 [54, 24, 120] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(prev h 3 7 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 16 7 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(prev h 0 6 (by decide))⟩,(up h 82 [84, 90, 66] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(up h 126 [122, 118, 110] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 76] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 60 [58, 52, 44] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(cycle h [9, 10, 13, 14] (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 48 [47, 46, 44] (by decide)),(inc h 19 7 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x1c23644c859)) (.fork (leaf 0xf61b435863) (leaf 0x105e04262))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1822e4588a9)) (leaf 0x1c230450821))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x10f1fb)) (.fork (leaf 0x3105209411021441004) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xdadae24a)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1e23a4728c9)) (.fork (leaf 0xfe1e43b867) (leaf 0x11fe3846e))) (.fork (.fork (leaf 0x10113f) (leaf 0xc3d8023c)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x9211404805)) (.fork (leaf 0x16e25c49817) (leaf 0x1578fe))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xf0dda3b2)) (leaf 0x1d2344648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1c237450861)) (.fork (leaf 0x1de1c437867) (leaf 0x11161b268))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0xb8569236)) (leaf 0x1ce2a453827))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x1a625c4a893) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xe55c3250)) (leaf 0x2023045c8a1)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1fe3bc7386f)) (.fork (leaf 0xfe1ec3583b) (leaf 0x12de54278))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xd1d9c244)) (leaf 0x16a2944a835))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xe21a418829)) (leaf 0x1ba2844e89b)) (.fork (.fork (leaf 0x380400610bc1702c050) (leaf 0xfa5ed25c)) (leaf 0x1c234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(up h 108 [112, 76, 44] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(cycle h [84, 88, 92, 96] (by decide))⟩,(up h 80 [96, 112, 16] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 12 2 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(prev h 31 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 0 (by decide)),(inc h 5 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 18 4 (by decide))⟩,(up h 100 [99, 104, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 112 [110, 80, 48] (by decide))⟩,⟨(up h 55 [56, 51, 119] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(inc h 2 3 (by decide))⟩,(up h 83 [84, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 15 2 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 9 5 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [20, 24, 52, 56] (by decide))⟩,(up h 78 [77, 80, 110] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(inc h 21 2 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x279c57b4f879f063e1c5824f839f06379c5774f839f063d4c56f4f839efe3e0c5674f899ef63e227bfcf7b1efe2af27bdcf7b1ef22aa27bdcf7b1e9e3ddc5498a9515162a3453e8a6914c627045324f899f123dfc7c18f871bce3d4c5a88ddf16662d3c59e8b3b157a2b3c56f8aef160a2c7c57f8b0115ea2bdc5768add159a2aec5598ab50226180c4ca4ddf9f0e3dec7bc8f7f1f063d4c6f38ea11bbe3df45818a93163a2aa459a8abd16322b3c57f8adf15dd3e1e7c38de715e13e1e7c38f5315c13e1e7c18f8715a13e0e7bf8f8315813dfe7bf8f7915553dfe7bd8f7f15313dee7a78f7b14fd3d3e53b8f4f14f13df67be8b249f133e246f38f531f0e3e0c7bc8f7f166e2ce45928ea1163a377c5818af115c22b445608aab152e3df654589cf1519377e5928af513ca2bda750cb25161627a45864f899f123e0c7c38de71ea63de47bd8b2116462c2c5868ea115562b045688ae115e22c0c5828af515de2b7c5678abd1552377c53f8a9301b22a2a6efca771bbe29e2750cf7f1ef62a5c54c8a8d14fe3a8453c4f899f12379c7a98f871f063de47bf8f7b1eee2c1c5848af515e22b845688abf15822acc5558a9715322a2c540801714c629a27c1cf791f062ab27bccaa11ea22a8a7c4cde71f122bca6f3cae51eb62b9a7c4cf531f122b8a7a9cad51ea62b5a7c4cf871f122b4a7c3cf871f062b0c5628ab3155a2a846f38aa29f133e247c38ac69f133e247bc8ab09f133e247be8a9e9f133e247c08a889f133e247c28a749f13374c6e88a609f0f3de47c18aae9ef33df47bc8a9c9efb3e047be8a869f033e147c08a729f0b37446e78a5e9f073de47bf8a9a9ef33df47bc8a849efb3e047be8a709f03373c6e68a5c9eff3de47bd8a829ef33df47bc8a6e9efb37346e58a5a9ef73de47bb8a6c9ef3372c6e48a589eef37246e38a569eeb36844d28d9e9ed73dac6654f739ed633227b8cf6b198d3dbe7b58cc49edb330c7b5c99d19813da60048a1f00153d9e0048a1d00153d960048a1b00153d8e0028a19000d3d860028a17000d3d7e0028a15000d3d7600489fb00153d6e00289e1000d3d6600089dd00053d5e00089db00053d5600089d900053d4e00089d700053d4600089d100053d3e00089cb00053d364d3899f136d3d2e4d2899d13693d264cf89a713653d1e4ce89a513613d1646c800a9e87235c0054f4191aa002a79fc8d300153cf6468800a9e77233c0054f39919a002a79bc8cb00153cd6464800a9e6722d40054f319166002a797c8b100153cb6457800a9e5722b40054f299156002a793c8a900153c96453800a9e47228c0054f219142002a78fc89f00153c7644e800a9e37226c0054f199132002a78bc89700153c56005889500113c4e005889300113c46005889100113c3e005888f00113c36005888d00113c2e42480069e13211c0034f07908a001a782c843000d3c0e42080069e0320bc0034eff905a001a77ec82b000d3bee41480069df3209c0034ef7904a001a77ac823000d3bce41080069de3207c0034eef9036001a776c819000d3bae40b80069dd320540034ee7800e204c0024ee5800e20440024ee3800e203c0024ee1800e20340024edf800e202c0024edd8fe2000a76dc7ef00053b6636180029daf1b040014ed58c9e002a769c64d00153b46325800a9d9f19240054ecd8c8e002a765c64500153b26321800a9d8f19040054ec58c3e000a761c591000d3b062c780069d7f16340034ebd8b16001a75dc589000d3ae62c380069d6f16140034eb58b06001a759c581000d3ac62bf80069d5f15f40014ead800615ec0004eab8ac6000a754c54f00053a9e2a680029d4b152c0014ea38a92000a750c54700053a7e22580089d3b11240044e9b888e002274cc44500113a5e22180089d2b11040044e93887e0022748c42300113a3e21080089d1b107c0044e8b883a0022744c41b00113a1e20c80089d0b10540044e8388260022740c411001139fe20780089cfb10340044e7b8816002273cc0090812002a73bc009080e002a73ac009080a002a739c0090806002a738c39f000939be1ce80049cdb0e6c0024e6b87320012734c3970009399e1ca80049ccb0e4c0024e6387220012730c3710009397e1b780049cbb0db40024e5b86d6001272cc3690009395e1b380049cab0d940024e5386c20012728c35f0009393e1ae80049c9b0d6c0024e4b86b20012724c00506ae001a723c00506aa001a722c00506a6001a721c00506a2001a720c005069e001a71fc005069a001a71ec32d000138ee19580009c730ca40004e37864e000271ac325000138ce0fd80009c6307e40004e2f83ee0002716c1f5000138ae0f980009c5307c40004e2783de0002712c15d0011388e0ad80089c4305640044e1f82ae002270ec1550011386e0a980089c3305440044e17829e002270ac1330001384e09880009c2304bc0004e0f825a0002706c12b0001382e09480009c13025c0024e07812a0012702c0930009380e04880049c03023c0024dff811a00126fec08b000937ee04480009bf3021c0004df7810a00026fac083000137ce04080009be301fc0004def80ba00026f6c05b000137ae02c80009bd3015c0004de780aa00026f2c0530001378e02880009bc300bc0004ddf805a00026eec02b0001376e01480009bb3009c0004dd7804a) (ReplayFast.packedGroup 6 0x20dc4198f48a23b265430c8a250c2d446e0f081eb1c3a3a547a551198236265288bc46503c14456054809b1e8d444e4cb86d50ebe1c52888c2a305320a944d58999125625f2887c9ab12561d444c2897ca21b0bdc4d0510b932a1864518861aa2130a7416a510791f623e47a6510584d6265a881c8fd11fe3d32880c5df0bce26ba824c66f209143fe2b4856d135d43f64018805095143ee4cd89910d9a1e3287cc9930ae643de3cf853aa1eb0a7416850f3867212a2878c20b08c612a2877c2a9053a42dc36a8998a1db42ec25750eb82c605cc85d504b932e412c38a50e98416118c0f050e784d2265a872d0bb0961438e4c989c7003e264a870c86520f1437e4ca885b0c62184a7e7c9a313421e847e750d7a1ae352286ed0d71a95435686a8d80a1b7265442690d98bd6185a86bcd451ec2351a86acd7d1ece35fa838c6a320e1430e4cb82a32185434e1e483a507f94346151899705460a7415489990daa1c4a867c9970e9a1b542f590b51dee3bd4389508fa11e3562866d08f1ab5432e1f58525095943266b283db1acd431e6ca84851b2d43163a687510ea6265c4d590c3898609a273dc4a9095a39ec85d50c184160b4a85fcf65082d42f67388f46a17711e42388f4aa1731d443ca50b78e8a266285ac59d0b663d22859c271132d42c67af84b306c542be25a8242a10326ac294908108f23d2a856c4d5045942ae2f6810d133142a64cd862b0f19429e25889ff0959429619d83faa147268417c8a0b05f542861bf83771e8d427e3ab8794a13b26ac72a8e570a593f264cc89970dce3f2284dc67b031a265a84cc62b0f19425e0db845903c542560f5827f0495424e42588551e91424610b824aa11f35547b18d56a11b1544845c6550d39422631c87290f194076353901ca10f0a8c16a50859336052c16550839d263a7c0f450818a523a5c296507f842e093283ec993015a05d400d507b90b241e64798962a0ef21444308f48a0eb25ec4d55073934621942bc89651e821f943e087e6a0e31a847a6506f9f2e169c2d1811b20db01bc4c94e519bfa418472883f6a0c73d9447390629e0b26ac4bb8f0512f941ae7478f4aa0d3268c3ce88ef10ca419e2b987e2a0cb00fc2ab8992a0c71eb4452506187f20fdc72e8e631e8d413e21a904ea0bf0d1425483f70a1a258c82ec8f508ce268a82dce951d3612ba82cc3fd14220fe282bc4af142612aa82acefb1d633ac47a450539df63d22828c86b1e91413e1a284aaa09b3d2436c85bb0e25412e80b90498cf23d32823c5bf0e25411614c82b11f85410e10384a8a083150c4c9503f8fee268a81ec0a7048540ee21b84392073156c3495037807640d605680e8a06712d425d896aa063196c3288f4ca05f05f40f0502d8c62265403880a5023540ae27a893b135540a60f49027835e40960db8f4aa047266449985f50e89408603b89a2a03f14bc4d5501d8d5206cc7a68f671e95406e1be83751e8d406629689aaa02f265c33786d70e2940564cd81410f19404e0a1814720231e344cd500f8286266a806cdc51ba93d667ac8d2ca0173d6469550099eb234a26efcddf1845401e6ef8c20a00b377c60f50039bbe3072800cddf18353ffe6ef8c189f133e245d84f8b9f162e727fecf8b17353fee7c58b989ff33e2c5cb4ff79f162e527c0cf8116ed3fd67c08b749fe73e045b94ff19f022dc27f7cf8116dd3e1e7c38b649fdb3e1c5b14f839f062d227f5cf83168d3dfe7bf8b169fd33dfc58a4f999f322bea7f3cf9915f1379e6f38aea9fcb379c5744f539ea62b6a7f1cf5315b13dee7bd8aca9f273e4c55c4fe19f262ada7bccf79154d3f7e7bc8aa49e9f3d3c53e4fdd9e9e29ea7bbcf7714d53f6e7bb8a689fb3371c52a4fd7934e24f27eac9a712353f4e4d284d29fa326741864fcf933a0bc27e6c99d05dd3f2e4ce82ec9f9326941154fc79326006c4dc801c9f8b123c28f83fe9f871e544cd4fc18aa215747dfc02313253ef626189969f7709bc4cb4fb9886a0d14231820b09513ede33686751e993ed6168899a9f670fdc72a83fa9f630334053837b01dd3ebe47884391f5b1a647d5c6710cfe3d327d4c9a105b60cdc17b4fa785b60bda7d2c85d12c53e8e49589669f43032401b80f49f3f375c4d64f9d88ee11fc7a54f9b814e091a7accd251eb2349a6efcc151eae305a7c3cf83169a3e1c6ef4f95819e03444cb8f470b8a3d7c7a44f839efe3e0c7ca4f879f063e1c58f4f7f9f323dfc57e4f839efe3e0c5804f9995ea2bdc7cbc0ab132a16c405889929f2b2c6c5978b311d422c527bfcf7f1bce2bb27bfcf7f1ea62b727bfcf7b1efe2b327bdcf931ef62aea7c9cab3156a3e3603c89950aea01d44c94f899f163e245cf4f8b97223d745c94f899f123e1c7c18b8d16f63e447c58b33163a2c7c5858aff01ae2bd27c5cf811f123dec7bf8f531f06379c5c68f91171e2ddc7c78b6316963e2c55d8acd1f1a2b745768b009f232df45bd89ef16493e3e5be8b7b16a627dc5aa4f8d9ef63dfc7a98de716fa2dec5a58b4d16762cf45978b1b1f162aec5668add15da2bf457a8af7021e17ec4ca4f8b967a2cec5be8b7b15662ad408885fd13293e267c08f8916f13e065b58f5516d93e267c48f831f0e2d9c5b48b5316aa3e0457f8b1f1bbe2d2c7c2cb3b13e22cf26efcddf16653e065aa8b5315ea)) (q (ReplayFast.packedGroup 6 0x14fc4c95271854a1d8c4cb526f935210f4270526d932e3d3482486e90e2949ae32e8657048549a642c898312cd499e4d183a92342499617e83051359498e7338e7102453fb67318e6f0245403e4c6900e9f0f0594112824c9fb705d41264f778c6218d41654ea18b4a47127c8c7ff0ffa43c27f4c9a1132a46f403b899313461e7c2a987caa2f326548bc81211f0304247a34f79a0921c527c9c2430492027c8ce8f8fa33226aa7becf7d16553e267c48f8b9f163e3c7bf8f991bce3d4c7bd8f931ef23d3c5488a8b1f022e245bd8fe901ba2c2a7c7cf8f1f063e045c48f9116553e3e7c08b8b1fea2e247c78b5e9efb3df47508fe916593df67be8f4f15223de47c98f7b1ea6379c7cc8ea116213d3e7a78f771fb2294c5288fdb14c626ec5324f819f023e1c7f58b3d16763fb45a989f116a9498661291b1184d497e92f899924c2266c652829f1945497e92f89ab194a1d846515261994a45fc651525f994a45ec651525d9a7a3d7c69f525ba4b626546af83b91ab9496e6af88691ab949666bb8f651af1495e6c291f31b0549566c48f691b1549466d98db524a2494e49a8998a4a336d48a78db2a49f368c4d484bb1b4948866d48dab2442493689f89aaa44348844d4524b876e0ee44b35249843e0912923c5971e91491685d901ea487155432f8692a34b12a40f484ad1cfe05948d2524182ca3d2a725c995023e046c4ef83f707f63ecc725923f9cde3d1a8dbd1b7135148f666687a1199d48ee66e8cdf0f7a1ecc4d75239818603244d652378cae1a4a90dce491c8e390c8e8522782ea078a8dbd1b71e763d0c1c49227132a051c91489670772486c1fe52358cae40ea918c713132d47562aa8992a437265479d834513420d2c7a291d71e8a3cec1a5833b068a26844ca8f4312ce0ee490d8e6f2232277c8ea9230a467268c3cf85770fd147564ca89a3014a46bc8ea52319e763d0c4b584bb236648b405b922f9e8e396c276522d893212840f2522b859e266a914d227132a051c7a28f3b06960d144d08995076e475c0539118a35f26547c68577223202944c950b1875e02bc858521593321d3490a52279e8a3cec1a5833b068a26849138993134646bc7c68579236605d48e051af9e8a3cec1a5833b134621948d7521da3664872913c9a30ae61e7c3f452259dfe3d22911c6db0452265a910cda9098a36aa90fc16702f642ea90ec463233d486e4ca89a3023e04847c689c323a948666df8dc0a42f0404084901aa42b1b5485b521390ca259a8c5c6d5231548464d4838909c5482625f9208a41f2464284896aa41b0a4c4cc520b9c123d1a8f4c0a723d1480690089a8a413132c8ef5207830606247a55135867e44d2902c1d104764462901c20702d607a2900c4b509c147fe23181e8a3fb05d403781ea9d0f12b474384a8a3f707ac4ea81e8a3f302e41b151f7976619ec5da51f58cee26ba8cfd19f03d1475e03b91d6a3e710e44d451f19386047a8f7c9a30fce29243f251ed874e0ec47a351eb870e47a602380e8a3cf14ec4c951e5935644fc8ef51e39ef23e4a8f0c9a90712139a8dec99500de46f28efc97d135547761c283f6a3b7085c8b351d9999a1ebc66751d793463e3403791d58fd2474e3cf8992a3a326548c68f47014204828dad1b5235d473e72c9130a39b26648c68f4704420a328e5c1d903a212b28e4c0a1016e46628e3c9952232047c05b918ca38b16ec2de8f48a38714047a351b79e763d0c444887f236e259a8e0c1e3140607aa8dfcf8d00ee46ba8dec0b5223146ee4bf89aaa3630834369899aa36f3d1479d887f110e46dc8d783b313f246c44ca8077014e046a8d8c631236146e6108846303c946de7c689f9236218c44ca83b7014e44628dac9a3144e1fb28d9c6a9037226628d8c99b0416266c4fc82caa35f1f9c4d151ad92f226aa8d5c0b5132545e64ca80a1020204828bfd17f22f146a632c85550d25469e25684a91d2e46967438f4aa34712ec25a8968a343268c18f89c70645467e4e281e4a33b1d443ab8999042e265a8cdc0b9014646661e483cf1e8d465e4cb8715146a1c328cac06f02ce07828c9c7950f32051416a5191813e091a81dc435207626828c7c141076e04828c6c0ff020a3d1a8c5c9970e9a1c6438a518993320a3c7048292a30f06140c08f4aa30b130c2715183842e09228c0c7cf0fb226ba8bfc2b10ea626628bec62b076e44628bdc2a90576266c8bcc759132d45de03b811aa2eb02fc04e80f2a2e71ec43db9100a2e320d441d8f48a2df266c0a182caa2db26344758962a2d70e8c1e483fea2d3042c8558f46a2cf05ac12551658ea21e4a8b1c291133145864ca811d13c6047a8afc9930a8a288c29e513fa27e248c4cb515d8322065420b515b8ffa20248acc31b1345455e0c78f4aa2ab186c4ca515380de0edc08d515187063d1a86fcf8d00de01cc86f89a2a29f24b428189aaa29b12cc270514b8c620ff28a4c55b0d29451e18e89a2a28b4094149514393561d4449b897ca28344f44df8fbea27f133c4d4513d932637fc703801ca27704944ca5139932637fc703803f1f7d44de4cb91310dc208a44cc51359002268a899c0eb137a03ba898c26d132d44be463912d89c626a2895c291133144a64d182e30635449e0ba8179132644962a88692a2470b6c18d512193560a8c2619018a23f) (ReplayFast.packedGroup 6 0x3f8e6328fe318914b8e6268fe39fc630e286bcfe31879377e6088ddea1bb304c6ef5007981e401a847cc0d200d40166059004a19b30248025003980e400a800cc052005496e92d9000a4c330048004fe39fc6498292dcc031fc73f8c5f352e797d63f8e7f18bcca4b32f447f1cfe3176d43565dd8fe39fc62e927fccfe317513ff65c38ffc9ff72e147fd5257a4ae3fe27fbcb811ff13f8e7f18ff6a4af3f8c5c14ff596c23fd27f8cb5f1fe93fce5ae8ff2a49f493c7f84fef96b23fc27f1cfe31fdd493e5ad8fe39fc62cfa7becfe316853dfe7bf8f7c9fc72c9c7f18b0ea3c73f8c5894f4f9e9e478a806cdc320193f765288fdc9eeb294c7ee5221a4423dd49275255a4aa495c86a8d7524b14ba697492e6a4bb497492d52e9a5d2433292ed25d211d4ba69748d52a4bb49746a852e9a5d2437292ed25d21ad4ba669d92e8a4bb34e492e52efa5de4b8a978d2f125d54bce97992eca6034c0497f5303a606497a6efcddf25c9401e80392faa00b401497e5003a0064c22800d001261549869308bff1ffd3fde5bf8ff69fdf2d5c7f74f7b9ef63e627f1cfe31fcd3dee7bd8de69fc73f8c7f24f7b9ef63d4a7f1cfe315923f845478fde9fbb3f747ec8a66a4a7453c92953cb8706265c991837b1e8e086c26e9130a793156c2b08f9701d13b0603b8ec0a327464c9b24faf91c23eba964c25725914b5e02392d6a2fb18ec8be518fa31e2652998c461266145d62ad9174a35f15e48d751f99ebe47e2858c37d21614ae632b92b8a4ef168c93b52c58b464b12968c8eb25a14ade2ad92b6a2bb3d948ae512782d6449a9e3d16513354226844899aa78b3e5c2db53c39f1a01ea816c63f20594f0627089a89fdb3fb44ca5263a4c6265289fc92d227d4efe3ca899aa1c7438c7df53bd9ec60e829ddcf5b01314ee67b4844ca76f0a544cc53b5851e26629d9cf5d02bd4ec61338996a75f14a44d553ad8e9226629d5c79313353d5e7ab86c4a7531e5c4cd53a78f22266a9d2c78f13354e8e7aa8620a7431d044cc539f8e8626629cec32113454e6e27089a8a73325dc4d5539792ea26aa9cac61913294e4e00e8992a7231c3c4cb538f8e8e26629c6c717132d4e2e38a8996a7131c444cb53878c2a26527e9d2db1fa54e163f589a2a7071f944d153819ed2236a9bfcf5b0b253e560608f94a6fb3d9c45b537b9ec220c29bcc7c713414dde7aa8134a6eb3d841b953738a5626aa9b8c28d13314dbe29889aaa6db1fa44d1536b8fda268a9b4cf6511494d9e166899aa6cb0b4c4cd536389d626a29b0c4e513514d7e27489a8a6bb0b2c4cd535b85a2266a9acc61713294d5e3098994a6ab15144c953538a82264a9a8c11f13294d3e0908994a69b0c7c4d1534b9ebe0d8a9a4c32313454d1e08e8994a68b006c4c953438f9626829a0c7c513414cfe3e489a0a67b1f0c4d0529b9e7e4a6a80ec1bf20394cee105845f03c14ce610e86e7132d4cde4cc8ecd1d9e1d1a99ac17503c14cce0f281e1036e06bc73f8f4aa6630ecc287532f933618c43c9532d867612a2995c0c1013e03ba994c7e313454c9e056803d01d140ae8a7902b13314c9646188bd1e9945d6832855522ea264a991c0bf019a3d1a990cf5f10393e9e4d0838d067200f47d3531f85320a8c98ec999263724ac4d5531993524c5e26192bca5373cb494d524d8e36412434d52dba5b6493298acf5703f94c4e4c58fa4a6230ecc987c33b07ed4c3635188e30d7d44de36a91369e9f3d3c5485261a4c230a2985d26118554c269308c2ca60f31dc63c530598ee31ea981cc9719314c0664b8c9aa4bf497c65352ffa4be32a297ed261185d4bee9308c30a5f331dc63e52f798ee31fa97acc7719014bce64b8c9ca5e3325c64f52ef992e3282976d25f19554bae92f8caca4bb49746a052e9a4ba350a92dd25b1ac14b9e92d8d62a4b349646bd5257a4ae361a92ad2551b194b969308c32a5c7497c6575251a4a236da7c5cf8b175d493e9278da6a44348846d64f899f122f2281cc72720714b864779020a5bf0cec20052dd9cc2395c07752db898a26a296cc1b500c2470296bc03d0096422c4c952d59f1a01dc03789a313261e7c42c87e2a5a723b4474902103c54b4647688e920420782967c5370a6a26ba966c04700921f0a965c07708da0782964c999019a097c963d18d05214b167cb85ad01d200ec4c952c38cbe195c4c9806f205d4b0605b8246a57f197c4c94ef193563bc477a897aa57b139c4d452bb9f36029c12880eea573198c32f906d21d14ade2aa856113264ad605280e8a56737b44d652b18d2a3b1c34952af89c226a2956c6d10d2549de7cb85a124ee090a760cf8d254e45544298ec0a557214c8e252a9a0923d3432a8696a54f3e3403b8612a54b3cb47a652a381663d1a760cec11e914a8614c82d2a53f388c126529d827603bc70982d4a5373b347a6529991d2268a94bc14b07ed4a5632f86570cc6264c03781e2a527412434e52918bd642da947c9ab09e6266289fd13f0a2e25fa75bceb7216d4a3675c8ebd216d4a2e4cb86e50b761c843895289827a4a1e05380e8a50b42bc70d8246a5071c84892528181423d1a7c3c09f1f0d49fe2f185eb1e91418e3329062a4fb1c842d186610daa1c1293dc16703c6389401052798cc2194c8835275843e49d293bc175132549d60b28248a4e7))) (q (q (ReplayFast.packedGroup 6 0x45ca1c899510d24d5a81fd03f1341511e4d5917b275d51168bd89aaa8873a3489f942f1e9551064d08339221950fe6fe8e611e8d50f61649010a877265493f910aa873168c2d3906d132950de6cb8f9d1b2950d66828d03281a1f444d75433976a061c5d9518f836a463a828c86d20a150c606a80d31e8d455e84d9156a85f3d748814fe982ca3fa4a16ce8d1e954fb60ba816502ee264c8d390bd868a42f27f4c16520d63eea891c9a300e6448a914cb3d020e2ceaa06cd050fba340a754d1311d2242ca891d123134547c679a90489d8f441c8f24ec99d923b1c9c54ecb9d964102829ceb920a5463e03081e2a4e7264c9398a2726a9508e8248694a82f18ac4ca80a7282e508c4d484b502f2090a85ec34b067650a44d14f7b9e664d029f7cf8d27dd50ae4cc901d273d508ea1184632855508e31c863b0c5626541db89a923ba2684a0b84b5086e508c7bd9201284e42f480d833b1f1a39c44d1918f23e2264c2a9879f284150ae31c862b282e26a431d942b0c720cec4d1834b0c7618ac4ca83b7135247744d0855b096a46f44c9879f1d521e143b686c90da65034a1485d3282646e485e81e11d3e38647bd817723a310947a5540d8c7618e43158995076e46f44c9855b135212d481591f31ef642f47c6941326a650842d48597269e5034738837d242e47449cf92291da64c92754c6390c7618ac4ca83b7135247744d091bd1326156c25a8a3720761a4c34e8f7b217a3e34a098ea90ba63fa285ec62b132a0edc31d917d26a2028405b90bc9d533aa431c863b0c5626541db91dd1342268c8de89930f3e156c31b8a370c4a40ac8f3935328423b4488c932511be475c99491810fa6257433993ed248e265c7e18efd1df2082c8439074a85726541db84b5284e02849a78e09048d50a64d085530f3e4cf2a13c3f707f639b480d54258432092aa11c99501424d3c7048246a8433e5c05a91e6a83f086412452478b52491a917c0b7245d505e23194169ef70dd47bd4e4b8f3a4da2a06c3fd26c6502c96d89ab280e41d2a0bc62b132a0edc31d9417237a264aa0bd4171352503431d86390c5626541db906f236247744d08553282645f4725833b13461e7ca0f86b5237a479aa0fc23d03c15076212842d1e95506e72d8f46a833231481c54178c7218ec3158995076e26a48ee89a1281a41bca0b806f1326154ca0954178c5626541db89a9146e503431d84b5207645f49a88dff1ce2406c9cd54139f1a01dc0379412a82b268c87bd0f71325504e8f3879f13455046479896ea1ef154c87b540790e2501aa07ce612165503632f89930c56265431d83b72379502e1fe851326c53dee1fe8e5b26c547c63158995076e18ec8f8918e9c23384407b8f7aa813382470093b0a80f21bc7a44de99bd200344d65405840a0b52a01c999280340749c753ff87ae0f744d653d399d633a49e893d2a7fb0d1421d84a8a7d740749f553d399f633dc6868d091f323ffc69a8d3327a6379c6b89254a7f34fe44ca528f8e9a1d5c94753fb834e3d2a9fcd1350ff2408472553f79f1a1ae40f153f589de13e49f9c9ab0ea226629f8c33b1c954fbe35c81e0a7db1d6c3a7928ea7d71b549c74f039c3a3d2c2138e8f095d47761a291dc9dd34ca49b68ee91e063d229f4d07525b64af29f3c4cd25794f968cc8f7ba0360ff279cd3851e724ca2927c9a310b21ffc9945257a0b6114c0f44f7d8ade26ba7fcc66525054c166688ce09edb33446725303a6063db2971d2e3260943566259304a5d7312c9755261a4c230ea92cd25917d14b9e5e78be8a4b72f3c5f750d7974e2ee27fbcba7177d3fbe7f78ff69fc73f8c971d2e321ae496c9739259a4b243547fc8f7d24ad463e315918e9efb3df492752a1a542266a7a7cf4f1ef53dfe7a78f7ea4bb3d3c92e4fe39e9e3f8a971cf4f25c5435e7a790d6a4b73d3c92d52e79e9e4b9a92ccf4f24b143567a790d49ff33d3c7fc52579e9e495a927cf4f249d478e7a791e29efb3d3c7be53e38ed224729f0c8770bf14f7e48086aca7bb250449f53db85860f129ecc2c309ad4f5e16182f4a7ab122c1874f838a0a0afa7bfcf7f1f0549767bf8b44a3c7478c5a04f7b9ef62d027becf7b1ef949469288dbaa44336649105255a4aa364a974d2e924b94f4e9748d6a9eb3344c7ac4fe79a263f9a9e8cd111fcd4f3e6768cfea79b33b46804f6b9ed6336a977cf6b19b14c2e9858cd8a5eb4bd497752fda5ea4bf292fd25f25f93f666228c5a9fbf311462e4ddf97f2377a7f8cbfb1bbd43765fd90dc9f133e245f04ff59f122f7a7f5cfeb1fe93e0e7c18ff0a3c7478c5944f7b9ef62ca27f0cdbd1b813f765318fdc9ea729947ee4f7594c63dd27f2ca651ee9497692e8d6c9bcf49746b44f7b9ef62c427bfcf7b1efd478e7bd91e2a4a336c492852219b3a488292acd7324a94ba669b92e89eb3348c7ac4fe79a423d62805cd1f20153e6668e900aa013346c8044fff9a3240227b5ccbf1ed54c2e65e8f6a9ee732ec7b9530999723dca7b8ccb71ee13dbe65a8f6e9edb32cc7b652ef992a4bba97ecc9325dd4bc664892f0a5e7323c97952fb991a4bca980cc8b26014b966449300a607321c98152f598ea4bd292fcc7325e94bde63892f6a5ff31bc97b52f998da4be2976cc6b25f14c166349304a60f319c9824fe39fc64c1a975cc63260d) (ReplayFast.packedGroup 6 0x3da479a88df1e6e268c03b81e102ca05dc7a5842524124d7aae2d4f12b8955164cb80a729e211a48d184b71e6e412434b954502f219540f081e92b4a092c7a680771c46266499c8f67134624ac499901d275a4e2c9c68f4b13563cbc4928eb920b639ec7a484350f560d2c99f55c7a9e249c414c931f12d2468cae0938f1e76553cae2c6972a8a570e0bc8242ab83087437c8246aa9726a49ae80a70e461c744cb82d52a960e2407755bf8dd6091aadec3bf134556ee93888e12a9d56e693888dd2a9d56de0b2824aab6b05e434b55ab92a63cec46f939f13460efcad55271a2f649c2ad9d453271d56c680e93acab5f155499e55ad87560ef499155ab80ee5412ad4d1f30d25569e1df9176ab4b092c13a81e8ab471164ad0c1b703c9567e13a824aa0833afc820559d886610ac814559b9336052ca9354af895612b421294aeab3305dcacbc165217556562298f4aab2706bc0b281eaab2326ac25b90bb2b21547ea8f869aab23407cac7c4d9096156364d584c304324912ac5d01f092644b2ac4d3571d664d62ac3d19f0fee0d2c87e89a31d0e12b421680731d36445c0b38f4aab0b3a1c256842d2a0d560e0b29506ab030a7c8f292bcaaff01cc99a557d932a15c42d69356a09712a4255845f08a650b2a96d52d209549ee93d8992aaf7265c74c92651e96086489855798e361b548255577898e44b2a0fc165283d55d62149573897e44b2860d0c1133551ae4cc822728d555c619c8465095155be96d912ca1e710d48795569932a15ccab4554fa63e0a64aa7556d8cae5482ab5cd31069634baab4d49b26ad559e72880ea9f4f268421a8fa6a85f50bc7ce547f922a5482aa8c8652aa2268a8a2c99928aa085c8a2545588d65152889d11328fd559666f8a0919b9558e66682e9199d558650883fcaabf027c1258e0501dd517e832855528be03a2aaec99b05464d6aaadcb3d0bda2ceaaaccbb529862ecaaabcbe5203a2f8aaaad1f3255d554e0f19097035e3d2aaa8c3372a99545e121939b02f2545aaa7d2a5266e44447988f4caa9b532c42e83f6aa974c7c12891a3048d515621884b702ee5152aa4cb0b019e2c32aa2d4f12a89551e6828a0f1a05418e4609062aa8b197c34b5543836a01940f25541933608149ae553f82de090aa9ec9a30aee5332a9dcccd0f4e333aa9cc8bf0f4a4da2a9bcd051a060c2418089acaa6b05ac12154ef808e53baa99c109222954c62669130aa5f22ec4608f4caa5b1c6c4cb540193321b7ca00552b9f1a532ca865529933608549ae55279336082c9ae55258e02258aa91d049132d548638d924d2092547e517869caa3b1c6c949551ba63e25a2a8cd3371e99545e8f9950aaa2b4b946998f6f1ffe334c6858ce319e5544e2df8f94a89f12e4a2755119eea14e47ee550fa31a5402851c0a7048e04f4a6390a329da541295dc24302f204f407492af257641948f9950b132d54363089118aa171a6451e8692aa131e6c99455079d363d2aa82d11913e2049aa81d4ed024d540689d89d3269d53fe2df8f48a9fb1a7434988c1209153ee34e8a410d2d53e68c69370a9ef0184081913aa9eb532c42c885d22ee268aa79c38d134153c62aa9065134253be1c680e8a9db0ea41dd8f46a9d724c44939480a9d30a744d550a3a63e0a94a4752a5a66e4a92726c6610ca63d326eec0cb1bba3d1c72690a2a8e30114a3854e78ff2532295fd065007a4afc34954e59f1a4d5aa71cf8d2235538699180f2a9bf34141838d02a9bb4c8c07754db9ec63d1aa6ccf97270d535e727918ca9ab06f44d654d3932e4c8c89884d11e8d53062f794c0a9a338047348f46a99f24ac4b454cd93461fdca4a54cb90d2219c4ca94c9876a268aa63c21b23215216a428996a98b01bc99a54c39f563da48ab53659336084c9b254c1a2d21794a5fcf611e9152f63d19320a977019403689aca973018c03589aca96f1964a2f926aa96b4c7c4b554b3a23a264aa58c0d11e8d52be2288f4aa95b26547cb80ad26ae15c44c954aba0a241d2a54c21b0495529e43294a58676268aa51c8e111e23d32938d27113553b2e4c9879f1d9643e2a50c7a72679527e2aa89a0a93b3e3403b9386a937166c2d78f48a933396c8985035a8de1a544c990652069414e7839052a92f35946b383cb07a63d1aa4ac79f265138d643289a2a15b42b416051e9870e47a26f7c99b029651ea8a3d14722b237bc71a89aca92724ac4b45491843a085c9d0548f843a085c85b548d9e663d32932c0c901864994991548b8b5a264aa44c9951e9249fc2cd9154a90f21644d154858dda411aa41d31f12d152064d5947f853a2662a3ecf8d0ae6445c4d1547b9336082c9ae547988f611cc7a5547781de27340795475815a05d412554738bde17947a45471806e26b2a37c69b14421a5283ec993007a0b6c039907ca8db266410f946b835e4832a34c8dd11ca412275ed3911d7a4e2a812c999049248340b281772049519e2f085e9135d519666682dd199d518e5f281b917c5518649888df12d5517e0568992a3eb19cc8fa545d932a46349a7506fa0de168c4ca545b869650a2a2cc997238a3d24372938ca8af1d448ce899905623eeaa2ac2d9217d514e35486a71e99514610582d4a24715442ad899322462682a27c2d72695448e4d18339224551364ca8571289716849ab54499f1a)) (q (ReplayFast.packedGroup 6 0x532c47489a300ee4464307812729ea54ac1c480ef01d255341fe8e0d1c0241946eb832f1cde39744d68f471bda12e49a592d305ca0b8c0bc91e6a85723a44d1807711ca23b496882d503ca05dc938827b2855576e2aa91e6ab071d443cc51478192030c9918e53228d39f6105954b08d2532c52689a3067601dc2548e87095a45640f081e51cfa560a932ca0d26bd4aee10d92baaaf755ec9328e8f21cd3c1693c89aa9d7b53b44d1526b848e5414a4753f990064fe2a18cb0b28622c32aa5c20b2a9546ae32c91ab24d556ae66682e1199d3c7e74c8f4a9ecb41247b25441934215742a8944105b6264a963d2c713313d96a618fba9e2f08dc78b526da232378c9a755bf843642ca78bc4b7047208cc929909104962664495958ca57702fc898531ba4e23ed2ad2c9a923e622f4a10d4f32735491692289aaaa8b02d41214f279c0244c29a2c2db268950960b29424a7db3eac34d4fad82f23eb2aebc7e10fbe4d4a75ad3531d6a479aaa5d54b2bae56e6476935d05aa23ac47291d1298a264c39485510da256e28a4c337076a0fdaaebd5d72a9623dc47989a313524d7416a9149086e0cec254514991e6268c47b87290d9256ec19d95d3095226848f99148abaf0b5423494c51326552c93895d71352574c4d0855327da05ac21b81e1095212bc7c6807725c20d2c4d188df0f3e50a49a18f271e9a55140b581e100ee268c3cf8f8d086e154c345868f282650842d395a526362662aa2c68f284255129f6d54b08d253144c989a92ba626842a995270e52575c93893ed132e4aec8f98f17117a12a4257833b0696268c46f879f20924c949a18f5d014e4c6c4cc829d135656fc25d84b723463e74494926d25b60e24896526da73249b477c8f49248e4c82adfc99726be4b6c8cb90172b7d4c6e7ae89970dc6465c96d935f096e468c85d931aa5774fb4aa58469298a264c4d495d31342154ca9387292bae4aec7b28f1f25c223bc99e81e103ca268c19f958182ca541e743950709594aee4cb954b08d253144c989a10aa649c405392bb2b023cdc824869702f24b0cad25581853a552c23494c51326154c1c49580a577265c4d0855313324aec79b90490d2e05e432a81e12b8e3d3403b91971e5e268c3cf9378a57726648d192bb0d2e412479d95ab271e25a437c9339048d4fb623493ed23e63c5c25780a72a894fb64d48469263e549c8d1954b298a264cae989a10aa61ca4aeb93ed014e4c7c14c927125761a5caa78f3b2b564e3cae08968a7db3c7497088ef12d207844d193ed266157662568471234957566ec89acabaf49c4234954b071626a4a9387292ba626845168835107a20ecada89a311de237caeb82a3053a2664aea84372b9e12baaeac9972092516449991a3257a4e6c96d91f32ba9575e23489a90716552cae989a1107a56d44d188df11de28b4a9387291356575caec816b086e12bc896939b25b63a3425b9029285e443c4cc55d9932e26ac41d8a2d08d21ca493895d9209247cc257912d27364b6c25b8ebd285e3c148b855b5876a4c3aaecc997135649c423494c513265764ac08f37125241248e286972722195448f8f4cab0311a48d192bd27365604744842d1e6a40a482495b4abb326ac4cc892b23464af496d91e51e6a4a94aead1970d2e4ce4aea55d7a4e24c7c8d192bd2736094c8f291f3086e3cd4aea86972a9e3c7447789692622268aaeac17925860922ae9c4352ba30d1425455cf8a4244b2ae6c4ad141612baae5c83f107a4e6c21a89a09d873afc76190b6ab9326843fb9428ab8f4ce436a824aab8b57144cc51f193524b741bd912cab8b41c49c751d182d64b42851c6b100ee54149cf554baa96428c47588f711e6268c4d48437067612a2851d54b014e05ac968846924060784034806105aa38b44d48437095212bc1c48e39253a03a401a89aca9c31a6c349904920ca53844cb554b9352552c16a935d0d9223ac47088f711e6268c85195bb23a247cc25483391342547c45e9030a3a31b241c49034ab7723c447095bb2a45428e05387230e3a265c7d8931f2346090c0ed90a2aaab2314a799554a57705e49618242ab73237496881792b71552eaa592bb1eca11bc4d484b525c223bc87481e5134605941df83890a1e4abc74f91d0a577552c4d484b5257647cc1c492aea577029c4d4954b26ba11bc16a92bb298a264c25a95c50712254c93880ef257a47c4130829d132e56ac82451f181de4af413091e523e2265a95dc9a9096a029c3be872307124aeaaa5c9a926ba029caa582d52b8e1b4447688e511ba4b44a628179132653c4adcd4fd0d3a56e44cb55c785aa26a40538469298a264ca7895c71eca3c5c78e8f1f25c223bc4b481e103ca268c92981651c5a572449589ab054e42ec25684af06620ce41a08343084a4cf47a5838f037603bc7cf80e8ab930b544cc827504f657241dd8126ab930b5471689a913320a6c0db8f4b1d0e109419883892b91571e23489a92b8e47cc25484af2b960e2495755cba3e611a44d491a30712494c4d484b91c720b5471980a701de03a48968dd71bf24a7429089ad1356018449581e1046657264cc80ef01d244b46eb8df925ba26b48c681b526e1551616a92711352421c98f89ab23464d7c12991e5049a05dca1755c788d253144c9954b05aa49c44d480a72b8e265caa295c52092) (q (ReplayFast.packedGroup 6 0x3cc433e939710de21d41e9887310e23d1c87f8f5b1e9216949c393570c524402b5bd5ff2d6e28eca204ffd9356265447888e120923edc99b899729464c8c798867d1e663ff49cb8039006221bc43a83d310e621c49ff8f4721fe3d447ad89af22e23d2431493791dda4d5aadfc9972b7e5aeab55c33b07124a5c1d683a302963e9cb558215288241247d589972646430ab55c33b07f23a1c25696472d5611c4292851f1e961b24a2090492ca53e9e2a8855b1f4e264a818c9831356263c47588f311c223c447b89a912b2268c81886592d124d9cb5b90fd027a550287ec9950c5a5132818d0312d1243f434b9367a0923eac4cb90c30546037c9b350fda1e6264c7d3883d086e00ec87e84af267a43ac17481a522bb264c875803b015a438c710915d217540c64c98fa7107a05e451d90311ece02b49b289972092582434a90e3042610dc87984af034a43f42388e21267a3d2c174915d896e45729b2c4c305464d948248695042610dc9b380e722594d9615193650d2a3eac86180df26b55106aff86950ab6268421a838528815aee1fb83ad1e8e418426690e6ad7312e47a356b78d361a5c10a855b21e62682b5ac52507f15aceb5396a5214259d2b58cf3120615abe832855513420e1cab3d56701d15ab634a8a3b0d2d5aae1fc852526cd5aa63dd8cdcad43265c23896a0ad4f0e8c1e483faad4b3d1c85083ad07ed5a8e0a190a2ad4342ec8c382191f75519609e90a2aac7558ca328992ad3f028c7a352559ae24952b4ed2db246152ae4d5892b29554ad601d92b4a6930e2c896536585464d927c2c2131f0946868d0934d26923e348f387a713255a6e21b939aa30319cc33b918120915a664779048ad2f366c8639220ad2b230c48a9368ad27337c3dc8cdcad233cc49cb568f932e1b549c6526f870a49bab46d15717655a2e4b3896329d62454aa75689842a084c349568785320b52b42c1d703be12a2b41c8f313455a06704934eacff01bc4c9865f282559f61d8962d231a245cb3991c4acf741249c656799f2e168c83794392cbf597c89d567786ea59d61e783f8ace7266436a9022ace31494255566f8b7a265ab36c9a906ea1304896566b92ca1abc9c75669925e25927ded0491f79599e10d9199210159968248696acc74654ac281e4acc30ed488c565f87624632b2ed61d096a258ab2dc9ab12524712b2ccf9702f21bfc12156558e9a1d44b2a565790fa0fdab2ac9ab2632265ab29c9971cf208647dd909b230e1a52b28c9992c9f1d343a889972c9b130c4d5564ba15e090cb0e886512c559264cb89a9098658fc9af84b72175591e22e842d095159167cb81792c871bfc12556418b422652b1fc9970432092c70b8fbaac7b12ac254845d217558ee88b81e51c325612ac0c1e502ee5602b1cd27105a958de82e84a8a91341dc9ac4e9b9c3a3a6a86dd0db132a526ca44885726ad58d61c3803d01e13ff605680f49bbf45ec15193aa9fc7201c40183f6aa773e5c96285a301d2419434953d3925641d274ac1eb1d2a0782af4c3c907f955160ba9544abcf579caf493d2abcb5794a9d8fe29feb3fd46ef4ff19fea3fc286ecff521b93d3ea9d8f4ea3c754ec8f14ff7abca3fda7bfcf7f1ff94976a9d925ca5c75794a9d92e2a5d357a497450d7abca435a92ad5e724a9379eaf48de6a4b354ecaf29258ac6757945d55631abca2eb27c5cf8b178d4a661da92992c5940be252849d205d3a5674a8e231e95532640194c8aa9f49c4824954f132d58beb1589a2ab87197cae1562d87720edc4b1562b88ca01dc0f2911702ca5612a64c8070ff253241fb562989764b6c8f056278e4637bab12c7a324fd5616ac284a8ac472654a2e918d299654044d188f32a7958868e29230ac3f23ac47681e0ac3b12ec4d4561b9f2e16b41215619a2f626ac3ab8751132e41144cc5451a0221e649389450ac2f3a5ca165615a352264ab09ca2b28bd584621a92aeac1f1ca4391871d257a265c0538f9b04b603bab06c99709923a3c7dd5047a08e265aad7c9a10f3e56bab05c1e103d2379471689acac13419401d8694ac0f265493f9394ac0b029c9a75533932a4d44a999504ac071fe43fd84a8ac03268c19d9158abff084cafec33b1f0941ae3ea87cd135d3aee7099470a6ab264c435886d248e4d548f385dd0f563aec82854a193421554a504e9b9d3641aaafdc657205d57e62d6865f0e094e0e7a09382abef26649cf8a43274157d67c6857903c157cea9e8992abe311e421384aeabdf0b843d089a0a7f706ac9fd55ed9a0a1f6c6814deba7263f1c6f589acabd71e6c9904feb9c323d2a7c2c43709513e264998966a673088c99c89989feb3e2c7fa8bcb1f122ecc4fe8bb49eff54ec7bf8b5516a63e147f555479a2a551c68b55e99a9a0e2c6a755e79b2241746c74f8b9f1657965d08179174554ee546953b13421584545553b951a012c5454f89978a3e227f5d25d1fd55196a32953b134154a63649528aa1b3e34a8655e3866612c2af0c38d2259428ea1580a72146552a73ec38309724c62adcc3892b69428e47989a312a2532c10594f500ee0b5409392712b6a0ddc851837f231950ae105942b2b7239f2aefd2d128d205e434b5557a8c6555c4cc55dd821217cc7a38f61212550ae0538e7d2a9623a4a658951134601dca8281272856080410489a9014e) (ReplayFast.packedGroup 6 0x1544b5754afac8e52baaeec1012bb9515e3ab9456a8873a5ca214e0b9c16384276fc79b1dbd402680489aaadbf5b7c4ca50f5a1ea266aae0d61d2b81517e2ad945ea95b029ca56544f8702513a95fc047257d53c62a894f0aaeb55d44d4547d8ae251f2969c8eb25a55a563309694ad8702ccb615501aa0226529fbc17927ed4fbe0bc93eeaa2354444c9570b93261684b85570f89ee143ab86d2232419576e2668f469dbf3b8476f89930ae6526caed570b8aa2264c2b991e69f231fdc4d084351f214f6e9ed807cae1323a44b15707925642da982ccf319ea4c1467850b1a1623d1ab82c9ab095a0fe47ce940723595c0e4cd86d1130e4efab80c3e726dd5bfe90f84aeadfb1d44b665515a1f2268298bc9a907124c5a818c7d7277158ce26196f69ff749747f98ffb2c66265c630954925da3d3c97d8fef1ee23fdc8188cd517da339c8008cf7187e343c6278f99260e545497456fb91d226044b356f99ed24122b75c9970e9a5baa779d33f1de64cf2abcd579132d5bdeb0e92bc9f7b4adc95e8fbd0d2d40261579008adeb264c2d696f38aaa43e2b78c9972ddf4dcc502936e9feb3fd47ec8f7f2c623e2c5ed8bf5211e310c62b92fd261649747f98ffb2c662f0c5eb8bf1219a310462992f725e24c2466b93cf23c63fbc7fb8bd317da400461f8c4f25f24bec7b88cd52bce334c7b792e5260e43546308c5f24c247dcaa49258addb13649b756eb8daa3c02b74c4ff1e955b9e4779368adcb5b944cd569591de1e74b4a56e58da25b8e3919010adc315cc9ab523daac648f44d156df8c56168c9ab543ba4fe50ec9ac885121695b767cb80a72c49521eb1b9486adb75874283925312d5521e254961d0a121194a438962adb3266c31c96d793361d349d556d5871226a2b67d2db2d9d5b4e9298968ada31944a5156cfa4a625c4b66c9ab22f64062b65c99b0e3e1d5c9d5553d93462164a9e56c9870a2682b63d07b1345424e8498962ad8b30d499c8c36aa1f543c4ca4e5981d23964079515d932e085c8ae56c3870612e49a54eb19e023ac49c650098986407a87ec3b521f94c1667795652609402e685900b201255aab60c9ab07b20ae480c56bfacee47b41fb83fb0792406a85fc019217d5af624189aca6cb492c1ef9253203155069bc8a4926814fc64ca83b527e13c9e7048f26a7e3265403b93f0a1fb265403b93f0a6cf134480c556bad2e55ac69992e89d6f213c4b34eb39d663ada822d045276d3e060808f80ad13402c9748d3320133ffc80495471a0d51064cb874d2881594e26184ecad770d141fc4eed932e1d348e2938c9ea3213c7c453ff94021afaa20d049238a4e42880c99912564e3aa4cce5d293143fea518f4d124e25aa9cbc46520853ede4d483892735419e4d1879f20cd5a6eb4d89a89fc7539c7f14ed5a6a63b549c556b79c023d1ab55c345070e0fdaaf0d5e113513cae7958f2f23bd58464d4838d2c2140c65e98bd5179650cc86b4f01a7163c049c65691840a4d72b12c9950c62589292ac34b07ed379e4ca911922760ef48c65129a0ca03aa72bd39b1cae4d7a861d0c32145499e06480cd017e030c4d194ed24ce01c489493229ffb42047369244a89b26ac261821b043238847a38e55210158164ca813d2c09589642e9356ad435a8425751f989720df41d682e323f159ae7a58425097e4d7ab09c9931ea600447f255cf9616030458655bf9ff658caab9c4252ae5430e86195bf0f06052c9ad50c3ab7e430c4d582a3132e0a744ad89a911d61e0c47988f712ae25244ac89a32bfe0cec1c4814b2b9e47cc21a89a12c26421493882152cd6542aae7d5cf096159ae4cc81790cb259ac4c980ad2b8d430e47588f313460cec47b90c3041612a2861c8eb11e6268c4c1833b13520e240a583f90a4e4a5c1d195b9218623dcaff95bf23e610d44d096132c4a265c38d8721289a41847288e051ffa542c0bc824a9ffb052ca94544da266264c32c95292a15589647588f311c223c447b89a90712052cadf84351342584c8f989a32bfe49c44a4895905420a6499189992c4a176c2ea944d26ae264c35b86b30d324a947fe5625932a03bc8998f97013e264c7a386590ae23d848f39625270d457699191309cfb03b40188992a1870cec1d692969d9f4c94767951eab7f56fc8f988eb11e623dc4d1833b041612a27d3c00f277556fe47088f1135256fc4c189ab1f4e41247d589972186130c1518fbb1cfa4c8c710842d096e4d7a710c2191356130cac68e6d21013e9e47589a911e623dc4d18fa72bfe5ab2871d33d294243ae17489929f4f56fc4c189ab11d623cc47b89a9134641947d38213086e57c487984af134211c42aa8993015a43ac87181a51c423d2c173915c9f4f052c7d355e1886a578299bcbe50d4a2f8a7d3cfa711d626a447988f713460e2499b52e99a6a4ba46f39254ad535aa466f5337a8be40d44d0821521e556fe7d388eb11e623dc4d489a32bfe0cec1c4814b2b7e5ab483296af01d202b44c955bf91e6268c19d89a907124a5c1d683a302960fe447088f1129241247d589972646430cadf80ef24e20a6404f92a5266e5a94a5183d32d213e9e47588f311c223c447b89a9129225644d18fa720620cec1c4814b252e56d41fc83a3075a2654b5589ab2d6e41247db8fab132e4c8cadf927105324a9499b89992946))))) (q (q (q (ReplayFast.packedGroup 6 0x5d5e70882c727555d567c6807700e62654a459624ac833e3403b964126ad3dae6308f7f17823e2c5eb8bf7211e310c62b92ff25e23fc47ec925f26123dac66b925d1fe656fc5de8bd317e643346208c5325da4bec7b88cd519d64f347a78fef21ae496c8008c3f189e4c1c9728f6f19a633a467e8fe71ff553fe0678eff29fe265aba9d64f24615d464c7885912cd5d3eaa089a0a63b130c10b931caceb16acaf556538712594ab5ec4812d795d2e09f974b23da0ddcb3a574d86fe4d2aba5c3fb07ee0dfc8cc55f38076011caf957498af24d5aaf9d5f313415d1e03b9116ae8b18ac3cc5743935210f48965741808e03b2b9fd0bb248a396c9b9528191d625aa960d2c125013df62b58f7cae7b5a444cd563dac7a42ec50984aeae77392472190651cb15ce61059116ae6f087c1265207827a4d728c3d187240e4e2ab82cf8d2e0938868ce824c9ecb263c808542da3620814808570590d204649ab50dfa04e07aab45d3b71d3e44aab96d20d1ce24eda87eccf12aca33ba926d469132d5cd6b9a89989eef0ea41dd9732ab53530ca7d57319c225cc44cd820b26b95cc63808e112e62268cad48f772c3a1bec37c8703122a493487e899500ee18e451c80a72a0244641d483bb1cb24194b964fbdac222682b96c99500ee4464a6583bf2a025cb47de820b2d155cb64d484371cae05acb9694ecad17265403b8fbd0d3a5a2c16a50fda1fa2652926c9a91c2246c49ae876d132a268c92693f108ca01dc86f86392e0a07840f28993047a05940bb94f10da2540488c942d23e6109434b93331e963da40df9049275a265c0808fb129d9493670891b10d924d72b2dc995014e0e0ca2e50b193323c4cae2c9312b893dde78e95a9132a5cc470887010df21becb0e895f12ae2534aa5899b20ba268c7bb90b111c21b247e196191c2226544d4965b23e610dc21684350d361a4c92689a11f564adc4cb84dd27963d94a2b8e20acb7265405389a926be4e6c72b964f0706543c4cc50b19336265470889a927e201dc31c80a72a0244641d483bb1cb24194b828fbd23621db488b81e502ca05dca1684251e964ccc0df938ea85b4d7c257905b28593ef64cd89a91f861a4c8f9935f1cae593c8e38998ae0b081c0b591169eef2654708890b121e23749f880770c72029c88c83a90776538410391d0a38f26548e394ed07760284a8755a9ab5226a4318899b1eee46c470887010df65874b908fb6ab535cc44d184652c3a384438086fb2b5254a44d48e112e423edaad4d61d0e021becad48e1113525c847db55a9922a245cad49731134638444d487030df258748d8935d0eda1e148f0962907123edc74493330da25c1419d842d2a9a0fdc2569027205252741d691a5046a530474b9370ae0b3a248d8933326ba1b44b26833b085a55341fc84ad2052527428f81650bc65c12ad4d731134638444d486f92c3a2664ad491b126ba18c43b6878523c258a41c48fb70d92245c48a86d12c9a4e3c85b833b08ca10b480e85e32bb207a40b29704ab5338444d487010df65874b908fb6aa5b4c5c4cb5291933224cc948564d926224acb26952cae4347cc21b84350d2626841c4945eae6746347a3899902025cd64958751216d5cc6b0e86fb0df21c0448a8e1113525cc4b9a973323624d743b69721132e56a446f96292a595c864d48e1123624d740ba824d27ce5c8431591e10712096c89953e793520dd49f355a9ac3a1c04b9a81752e6256a4126825d23c156a6b0e86fb0df21c0448b89152e6a5ccc4d48e1123624d743b681750f0a5cc4ad491e12c520e2412692dd246244cc07486c926561714a42952d1e925c847de8f63125e484c00c90b0ab5338448d8935d02ea18ac4ca95a90d9201bc7dec1e108be26a4126939b084a3a52ad4c38913515cce70889a92e660e249cd903b206d5cceb9989a11c2226a41c495a8ae4326540ba91bd00de09348f68e09227556a69cd945f2b515cce70889a9070a4c9c81d939aae6b3844a9397352c3a38444d491b12e661db43c2972113420e1421a939aae4326a41c4961d0df61be448b87010e0624544d48e112e62264cb9090f9132a1e7c8f38f8d227644647db91f32a564af47448fbd11ea25340f0933303ca05dca014fbda57a4b6c4d4924b1f7a4b7426684c1132e596c9184fbda4960ec41db89a9231a47b44cc8e091f4624c412689ab02d63ef2b9ad61d0df61c04b988e1113265cd44d089a92e423edc8f984370d255cd64d48385273647cc21e94f10d255c862a985592e415cce8d886c926b95cc64d4838913524e6c0538995015a5cbe21a96f513415cb6704824c9bfb44ec14481e4ae0f409c9065179a8ba45e4b838998ae53419489497291bfa03a2b4fc0b92d3d5cae34991b10da24d72b94d065225203a473092a2ae4f4b741bd92bca1bf46c486f57259e8a47bab91d1b12bea15cc0ba8992ae430e24074571bae36265a9f9c4f109f64fcab8fce8b1c3e3d2ab8ec0e901e602fc850571b8b8a48c286fd0df02ea0782b8cd1d325995c5e4ca91192276498c1de96b69cb303cc72c96b6ae2b00ec8328692ae2726544349606aaf755ec4cb5145a8da4512917c0a1245d510639494409f173e2c5ee56319f162f6a7bfcf7f2c615c46334817f132538460a089950c6605344cd55879006561a6eec0bd1bb93fa67428fe8ad5f) (ReplayFast.packedGroup 6 0xb549ae908724e239b44cb5331a66212aa7c8d61d096a258a855d19926e54cc6246852109d9561e9f49527110a221c43e814b20ba561cb0e84b5266242ac1a58f9113421fdc4d191351f4225a492988f111c241240a5838928be41748a2959b058a39ac38e95912d5a3d74992514585aa4d749388e6c9f430d2cac0947b04165d54aec8e7b1c4638641255135932e453e10590869f234cc482e820b2ba54cc60a5888527d2549c44388030ffa243448489a1134641f499894f11f2251a434a871d2b353e4640189a10296549c9f483892b0e587425a87fd134641f4443888510fa4cc47c8914f085213641048201226a12dc25c905d132e0a8c7d091a324a64514a499121203e5b041f283d52af652ec9a6514fa9e22424486914f132e130c896514fa8d21a5438e959aa66308147c850ab86963e12ac3d05d0416561c4d187fd0fee574c4d055878416052c442905d27d2549c4438f91069612b4ac39087132d561e82e8f91265a10b485d947b02ca0b5412192712eaa39b40f04f91a6ba0b5484392712f4a265a9f4c20b27d1388696d91e0af4705e4a928242ab6f087cadb53e9a7d2052c44297a326ba38844cc82d50532265c4438e6d8d9239b29f4c87d27d2052c4d4888510f65e8c9ae89ab1c4226647c893992b0e5e4c16a8299132e0e2444397a5215626843fb89a308ca4cc499650abac3a584281fc43508ca40fa998d61d05aa0a644cb935d2f4a4af4744834b085a409c25684772349561e82e8903069658dc2568e87085a11dca1788f1204e46927c8c9ab27d221f4442887b13525e8c0a5935d1f2224a416a8e2113320a644cb8389110e4b6cb148921225a258c82e954b2b0e1b247365587932a221444397a52ba610944d093332b0e3e344c9949b2c493e4683a962912d14fa6442887b13525e8c1c484b527d226a425a902b1f224cc44d14e21935624ac4d4887d110a21ecbd18e21096a41d496d91e09c4326ac49589692c5241d2bd1c14b24e20b5493889a91356221443e814b2f463884855935b0ea226648d1914f03864832855d27102964d6c3b597a3135205e48d883892e424e6a710d19d26b55e8e8d892711356052cbd189990ea24d6abd1c14b10fa221c44288812a4e26ac4d497a3132649c41c4887b26b638843ab8751233a1dacb0e84b50972468c4cb824b12c6453c49489712a9644ac4ca90ab272a168c85a86ff264e03bca9d89a1019e1efc9bd50ab932e45a485584cd2ecd5e8e938935b1c421d5c3a8919d2c3a12d425c91a3132e26644b1914f2a9644acbd18995223a42ac26697669c4338849ad53d393561d749e95527813e02cca938f471ec2029c4ca80ad13263e5c4408885110e21f4a5697a713324d5cb038f8d0ae6268cac0880313423abc4cb979d26420b748ad9493290625a44d5925323324d9a8adc46d0766456abced61d27cd3abe43e8887014e2654a568f9726ae3e3405689930ae6268cac087f50aca3abc04f952701663d1c442814b2f3a47d4105935caf4f029c7cb97a72c4a37babd3c09f2a4e02cc7a397a7132e0a648ae84cd13515e9e43e8887014e2654a5680ad132615cc4d18f8d2b021fd42b28eaf013e549c0598f47110a052cbce91f504164d728fac6d10e3a5e943aa875723ea26aca3791f32cd95e760a5979d040a0b5493897a58da239b638e87989cd71d5c162871d2ed5549e0538995015a264c04f80b31f2e221c43e814b1c8a549c4cb94ad26ae3e342b989a32b020e8c40191351cd62684bd183871cda1002ac0c34b04161194ac097389cd7268c442887d100644d44d083870802466473589ab269a41742368fa2af4726544cc8299042e44ac8b4911caa4f549c1d2814b2f46200c89a87fd1342268c1c3846d080239b428784b513515e8e43e8887014e2654a5680ad1326052c1a5820b28f6118cb6e8f8d2b0251f2a93c0a7132a02b44c9888710fa052ca5695270696082ca3d96dd1f1a15cca3e89a302ee0594232950703c9549e43e8887014e265404f80b31f2e21ec442814b100644d43fe89a113460e1c1d18401233239ac4d489072a4e4174953934caa4f052ca9389ab2f261d5cb149398af434b6c8f9935e9e6f258c79b8968aedb197c2cf976caf3f25a4526896aa3d304fc8f4579d93360814842579b99c63ffc67c8d08af3347cc9cd5797840e11c42575795895e12a471c8e8d135a07047a551138546444abc9c98f12c55e463668798a87f03a4a1f80eaaf1f136c13080eeaf1b12d44d4578b9d36407aa1dc99b04164d7279fcf3f1e7a4e3ab75c9952dd650eaaf5c99929824dc283bd0772bd55e264cb90b3140a4412b38d4452ce15e1e15193a8af0b26ac73c84ef24895e0e4cc874d0daa48547a193aca64f0e1c99357819f7e26fc9c9577f9c22052c808577d9c2a582abbdd20d22563a6cb5b8532aef3147c258577787c212b2bbad34f2d6e0ff28ffd1b10d9247fabb9c345070e0edc1fb5771aafe268ab5bce6f1cba5adabb7ce2f135950f670891b128795db636f8704aed71e649d591b105a93aeea3b8ebb01d15da6158917b132e1d8c4d55767932e4c8c8985765a8da4912bb1c38925695d8601d80e8aebf532c1da83b720f2268abaec13d20295c46b8886570495586616291b12c323f0aa22c2c5236240449d48a4728895d6e2d6803b13255d6670882c72751)) (q (ReplayFast.packedGroup 6 0x56140db9027283a12bc746936306ea0fccb3c5301933626ac4c28a330b561664bcf892b125226647a48f61260250f4b3c53019356266c4c285a713264c04b16813f20dd5fae2d18f97287204fc88c57e9a04e3d2c22981e4a6034174479806f02ea0782979c0f92275496e92d90012fca313c98392f31ee24d9497497e31ede4b949808c8325d6518c9739260afcf41247584fd984163daabc0d78113253dae82e88f3095e487cb48c06f03c143be0bd81e0a1bf01bc21a96630956117c90f847921bd49be93789a8ae8726a41c29742ad8b24cc4278964a1fb1ed4aa0523da0921a7a7f2cefd2a8156aead58fe52b56050c837923d2b5643f4b6289ab131a0a744cc82a3132e1b5493881430b4e264c51985a30b5616647cb806f26f644ec87793ad204653ac7a48eb1238a3d8476690d123da3cc47a6866113264d740ba969123624504a0c89a0a47b56ac87e96c513560a744cc82a3132e1b544749271028628cc2d585991ea23d2475891c51ec24344798906f1332168c7cb94cb07624a64bd889151e9a50e4766913b1f024eb2b62c8e92b56050c4c096c5133224ac925906ead8b56ac474814321fa0a648378997130249c451985ab0b324a6492586f529023d248e296c4ab5743f44cd917f146626343688fc2ad8b24849185135a26a5b14ad5923d1ed53fd689a923d2b565b147fa5305a47a4c12adfd5ab2b7d3feeb6295ab247a44d47fd55e5ad8a56acaf24fefab563fba977d23d25dd3db691e8f6ca5c75b14ad592e2a4b356ac92c530ba47a4c2a930d6c524c1437686e96c51fb13f7eb6290dd1fbd5f96b628c3eafc748f46694f8b9f162fd27bfcf7f17855f867c58bf6aea75b14620567dad8a310a9b2d23d19a95f7691e8cd6a01f3dfc5e050fda1fa2634807935aa1fb50e487e8f970b460edc88c81431c225b9287ed0fd0b463e5cbee94cb027e4462be2cd0f2f895f7692988e912cd499693292bcafbf26ac1d897df23d945064c98e07228143f6a1c90fd076e168c7cb813f223143f687e88e92fba050c9b294cb20dd4d964c685a7132628cc2d185ab0b323e5c4b389632c3a1bd403789a9223244ec1d383b1297e3abc4d5936513324b6c26184c12c9e265cb3e9230afbb43f4474813f2fba532c83757dd931a169c4c98a330b4616ac2cc8f9712ce258cb0e86f500de26a4bee8e110b8e446489d83a7076252fc4d58eaf13324d9496d84c32ea53abe4d580ff1d5d5f7e8cc97a6afbb2634b725365a6ca4af2a5fc929297e5ccab2fd65f22315e6eb279027133143f64cd813d26b5579e70c8e1b24195eee0888e6f2f763efa951c09f25454ba689a8ceb19d233f46868f991eb24ba4af38d3321fa5e6abedc16b20515f6621b8213095d5f5e2618fbaafab384431c8e592a015f4e10b97d1814e092a960d2c1048d5f3e8bf93a4af9b085c7cd540fa81e3eeabe5c0a71332085c7dd913122ba4b247338105268d4236394908caf932c2c4f58b0cad1b5a345da51c79c2218e47d891c6af8f338cbe2ccf32d1344d4b4451d980ee0792a19c16b2e8d58c631889910f3154667999518acaf0d2ca659656a517265c4d593d30eba4a2c82856899a165a227f8c9990442266407f912aaac73e342bb91c713453de67bc8996a1bb3e2c86e956313323fc499b8bfcaac73e2ca3190dc9f173dfc7c58bc12ac6265cb1894331795558e7bf8f8b23ee2f0291ed23d1342558c8ec89a2a1bb2fd486e4f159e2a3c4482494faaf87264c2a987a523cd5f061c592bca2cb45944cd57bf865e0cf44d657bd83c2079470c95069eff3dfcad5cb7d1c222dea8ecd1d92b56264abddce071e8d49ee93d8f4aaf733d8493f57b780e65ce28a9c995014a454a805ccf719c6343c6798f5920155a5eb4b9250af6b2194a52954caf6712fc92257b19262259abd7c0732f5b119419d963aadeb264c32f96f4aacb266436a927f216d3f960a183b720dd3d4e7a980131fc9431e89a915b1a1a3e647f38ce9218e366c910956b2bce3ffc6778d092aca338c67c4f259e4a1a5a9bdc5a7132616ac2d185991f2e01bc837937b227559a64279668af5703fc8c6901b2f5313049b151f5874e0ec4037913b01fe09ec8c6901b233e470422f845302ce3d2c21284c726c54d9e99296649c971a5c7259048a2b733ac67d8cfd19de5594673579d84164b0a83bd17120ee3d22757c10523323d1cbd3c4c12031577ea3495df23621a52bb3cf3d12cd4dee0809023297e47b2a40c9331252520281cc8c50d96195c81c553b82ca05dc7a590bb084a12ba9a6ce9f03cd54e648a866b2a7155ee3cf8ee8a1d71e9c8754e6ba3324dba8a2c44f08b63d2aba4c99510ca5d227d0ce791ce63f849289437244144d6698834b1a5d55764cd84c32c9e265c915c71f275153a6a74922aa53f49c498f9074aa4f4d7416a86c924e21e629f4d2db225939b673689a89f5b3eb4bc456b18d265ac4b56558787460f242004e6d9cda1ff44d188031342561c9f49527110a21f40a5907d253e3e447db529fa9e247cc21e929f210a55748d889971f22570ca85529fa9e21b4499889972cba4c5a998c71d2a1651bc0bc86650cbe412412190af2c3a3cda736d58707124fa4a93888510fa052c1a58e6d04160b547c89331095212b4aec842d2176386494f5331869640fc9984e6da7d22214443814b0416) (q (ReplayFast.packedGroup 6 0x1bcbf781052cf241bc8fa8e3f09820f3c73b97ab275e1234b7857fb827e16ac2cc97fb300228cc4cd97b326025fdc4c2898f0b46169c7cb955d287223ccb628f491ec23f1c88c94cb076247b44b28f811262380470391b1040e280c0ea81c7252a45047e0869d0d26268445e88c31d9e41c47d590c5275955762d18f9728725fbac00d7b323625fec4cd97f7130a263c9808a332b56169c4c985a31f2e01bc103820f0406280cbf798011c2204e4a2293a92aba1d344cb8e532ffa47cc2168435092640ec4d0901f275e05e494a855b1d3e0f546f68695283a455c4d68de91c464f1abfeca03132601bcbfe921f2fd64702729ce6f1ce25b32bfed7fd09615fae4c9806f2fde37b409c89f50406083c24a84812fd637ac4d6901b07fe0f3c7295801af663e5c2d185a7132601bcbf78a0323625fec4cd97f7130a263c9808a3330025bfc21684a120765afc3788661252a04047048e01203a4eb49d0917f24a64ec2b7fd06f0762532c2cc85ab1466266c98097f7131e2614bd99801040e3e5c2d185a7132601bcbf791b12ff65bfc7a48f6123da3e0489e8965126205d48e09141227226848b8969521fa1b7432986a70d3a54749d68fab22fe593ca04513d9326237c4a481752382450489c89a122e243f436e86a727415bfe83795ab13364c04bfb898f130a5eccc008f970b46169c4c9806f2fde280c10391b12ff624ccb6285f5242a237c4cb84c302ea5bfc24a913d01ee5afab7fca3309620d141f089a1288e156cb7f513d932e130c1038f970b46169c4c9806f2fde46c451984952d7e450489c97eb134245fcb7fd0230de23b3c34957b3827e5ecabddc4c32259394e1f493631ca64664bdd8dd92811382e07d8e0aa1fb2684b4a90fcaf6716ac2cc97fb2f6623ccb628f491ec228ccad5899b246a5fdc4c293010b4e264c2d18f9700de5bfcb3c906f2fde532c1da83b123da25947c080f71c12381c07e9141227a494c4988fbf13421e842af91711d06580c229845f039e3bf432b86c92d2a4fb277ed245097e3d2a9f6cf5d27664c940c993ecac072684a6584a9095e580c1a4833507c2120c9a18ef3265240644d68eff1dfa1ae435a84c32c9e00cc76792309d07264c4cd92352dfe45044d08e071f7e157c89e87a11c1245fc741845f039e3f3c1798f831342266c32b86c92d2a600c255834b07c24d0cb778efd2881600e4cd917f090642ec15e8f5d27664c940c093ec9d0744f48a084a903da12bc1f7852126c63a0cc0157b3aff65fdc98085990b5628ccad585a30b4e264c7cb97b300de5fbcc02813f20dd46568ca90ec9ed73dbcbf15805933626144c994cb300a3dacbef925312ca4174b7857df886a268421b9695085a47cc1d894cb00de2614bef8e091c02598caa0876f276240ec0bc91c0acc7261482e96632762467a7b5c3b12996264c0378f6b2d8a25947a4925312623d84bef81751f02382470081e103d6450422f89a122e2600c9d8d64f0e9a407c74d93b0b00b0ec4a65899b130a264c8bf980523e610dc216843513425a54aa0905d2cc65bc68cf91951d3e5072aa0c9a10ab65a54b6289651e9245c44988f612a823e043da8f4d0dba194c9d68ecd0d2d598e037905d1292467c8ca9663280642ec1f086d52de160164cd917f0762532c4c9806f1ed65b144b28f4912623d848f68f8102ea07840f5914108be26848b89803934244e4b4a901d275a1b7487ed32521fa3d32bfdd7f72ff62664980899b130a263c09f98019f2e168c2d3899300de5fbc07f96792d7e13041e78495275e5ffe503936eaff7168c4cc93010b3216ac4cd97f7130a263c2d38f972f6650e44cc813f1f8d5bfe0ee96fea46b1b2491a57f989020cd42554fc7afde041407f901b01f2040c479899322325afcada94cb23da0d2c1a28349066a0f844b28f61098226849298f492fbe4dbc78482b326d626b43d0921f1f8d5ece4cd97f7130a263c98095ab0b4e264c2d18f9700de5fbcbd997f92ff6281c27f828703ca470422f8167243e5fd4a0e84ab097e5ff61f593aeaff739dc13d81e52382114c22f8167243e5fd4a0e84ab097e0fac9b757f99f2e168c2d3899300de5fbc07f967920de5afc26083cf299625949298e7726de09ec24781e4af6701bc82e8f6b084a4ccabfbd3011466266c2d185a71f2e5e7c92997f712565ecc8d89619287a40447e186392c9e1d3480f9019092a0f64b5f97eb890612044c9806f041e487cbf78e0701fa5024aea8fbeaf675eccbaf97eaaf67169c4c997b3027e41ba9e3d3b11bae3efabd9c06f2c5a41740ba81e0afef2664bfb979f24a628cc4cd85a71326168c7cb806f2fde03fcbd99619287a5f7c83757b38b4e264c03789992f66109421697f52ebe5faabd9c5a713264c04ad58f6b2c5a04fc8374e779cee117c8774e77afea39dcbd957f7af3e16642d58929027e3d247b09678a60326a44cd89ab130a28cc980961d0dfa5fdc8d88fc320761d449e097f113315fde980899b1356261451997ed2fee4f1c4958e11249641babfbc6fd2c3a5fdc4cc57efafde44eabfbc99b0b4e264c519806f2fe24f04212842d20761b24bfad0272fd25fce0b391c0afe3169c4c9806f0b463e5c1ba837d2cf24634bf7c9f5268d5fb648a86f52c3a56ac2d3899320ba23cc4a6919f232a01bc0f0817b2fda26643a89402afdb) (ReplayFast.packedGroup 6 0x4fc7cb88f30d925a14bf785790b5a18249ff89932ce258d470293b6a3d71bfc8f5523d874e57a28f5c99b1f2e5fec4c289ab135247ac96c923d027e56e44d19695261a43bc8d989930b3e16d42aa879f0e9a1b5439189a9027e56e44d1838901de48cc98a91f3086a10b434986970d9e412446f893127d657b28d9d7fb130a26ac4d4813f2b724c347cb813f13520e24adc89a30e465a54037874d0daa03bc95b9233236647cc216869720923da4498941d27d65fca8d9c9a907123edc89692db2c9a55e49c7823f23664702877c99b130a26ac7cb97fb25b248f4bfd89a9027e56e48f5930d0712268c39196950e9a1b547cb957301d203bc95b923321de264c2cf85b50f3e4c548f98435085a1a4c34b90270d9e412446f89312bdb57b496d96f72d8a25947a496571de557b609f95b91346412446f92312e3603042e08f492d7e460442795eca62b26a41c48fb7225a587496d93152af143be6eb89a9071255cc877966d1f6e3f1c839530d8e9a1b544d196951f2e23cc364956d12621a8c858930d22821d2c7c689f32fdd57b61a591bf245943be212842d00de52fcbfa90ef283945064d185790c1e3a06b9286bea47b26644cd8985135626a4bfd8389027e3e5cab980e901de375c91e81790cbe195c4c9806f007252fc8e081b7204e5074b368fb71f8e3a0291ed7fb133626144d5872323d63e5c6d78db91352403490c925125b20e2409f80ef256e48cc62f89992452497464295b913465a545e591f7201e2f5cbf08d15219235bc658946317e2401cb3e8fdf24be4c2c91e8bfd219a5d4c62c92ff25e24c24bee914123e610d434b8cef20924f3c7b488df2bda50749e894bf13265cbc2da8b551fe656fc5de8bd317da4004bf28c5525da4bec7b8936522b634347cc956b1ffe342467b8ce72d265cdc2cf8f492c3a59a2b9bc9991f2e0594b9b54bf80de52fa8a0d7fb133626144d5872323d63e5c4d492d9071204fc0779233133256e44d1923d01d2375cab996952cda3edc8968fc725b641ccb7a914122fe12e425b8239231a409c9db5141aff604fc1c489991f2e1bdc25c923128ba4cac8f6507380de00e4a5f8e811e965fd4877cf6923625482740c06f1d0205ec98290ef231e078c71389aca47b268c09f89a907124adcb4a872311e61b24ab6923723e659b47db961d247a41cc037965ea46726a41c4813f262e033405f91ed07fa12e48cc52d9933626144d589a9027e0e244cb931701de033405f91ed07fa12e48cc51eb8e465fec4d4813f2b72268c1c48f97086e3edc90891eb2f765d84b3680e901de587496d89a1132e264c02480350086066c0c981a11f8e5a54514859f0b6a5fe491e92d91332593c36a8f79262b5c6c46f96c51e914b6696c89ad03524c5291ec9a313261e7c47985770d924d4c35f8ed3247a3d0c7a289652cae48ca91ed32524793f1e09f83d9017647b41fe555da28a43b2bfbd5af13255c66bb0971901d14c0621b97baaf673fbc86b5801917a4adc3494e77935210dc7db4e3f9c2218e49ae57a98daa4412be2d7c524415c36b868998a43f38441da9118af4f26ac27997a6ab0718e436495829e4f39bc7938f46a1f743ec4cd57338c72560a87dc63921f53d967b2899aa17342e44cd52b39c164aca85cc98521715fee2d389932ff6268c03885a31f2e0ed409f9118ab072624ac15217ad6e44c2b10c4cd06f244b29b1c0bd01e952ae4d58983295543f61c5912c9fb346c480854bf82ce06bc8e0506f933246348375773827e5dcab44cf8d23dd4c16240833509613db67b68cf9260a343cb444f539ea6264a8cac2b713595a267ac9688a0df4b1c71193b4aff75fec1db813f20dd43be03790ef23294c5624182b326295fc69188f312d1d3f968b88fe524615a5eb4b9218a8730fbcb1b57ab88ca4cb28facf7126c94e5e19d9396af8f2684677923b2f8d5fb641e87f711153d9631c8f64a01726846779693201559e62f889aeaf8f33dcbe354c590b25e4ab23c33b2c8d4dee80097e4a7d726643a693ea9e5f3cbc99f5541aa324cfaad5c98512565e7abfdc9a92ff6050c2d389931466168c2d585991f2e56ac8f98437084a10b421a89a10ab6082c9ae82d5246a49c4037906f2fea5fbca6583b11332550437e86f526f61a5aaa0c425086e47cc21a820b246a01bc21697f5133249c4aa0905d298956aebfd820b2ff6050c9ae95ab2ff6050cb3c961d0dea2454bf689ab210e265c8fa97ab13321d34858899713321d3451985a30b563e5ca1c90492fde59cc75857abac3a050c2d18f9728725eaa8fac9ab23ea5fc44cc57edacf21bd4bfd81432fda26142d389930b4616ac2cc8f9700de41bcbf783a7076252fc9255679ab565fec0a185a7132616acb3c89ab1fb2421c4cb90fd13325b148e28143210e265c3a68a330daa48c496d8389225943f64d597fb02860a7416a5679aff6050c2d58599130a5e7c495892913323d247b09678aff726a438197faa6f73e5c2d185a7132601bcbf789a10ab616ac2cc937b20464eb485b8f4922e23b3449890fcafe33e5c2d185a7132601bcbf78a330b565fc488c936325b6130cb278997204658829b1c3b1074e01bc9b18375242e0fbc1ef9733095212ac22f921f03d640749d693a124a65b32bd5d7ef223204141d897aaafe35fc4bd49678a3eb3e5c2d185a71326)))) (q (q (ReplayFast.packedGroup 6 0x50944d18859027e60644b195ab12d2552c4d592532112130c7d890bb248a5bbc8bd8fc3274e18c4b9796b92c1e531c8a856b9932e5cbc25c838929b95f46be8824304365ae2c0dc177096e090ac0cc13f134621644cb89a91332085c848824702ee12e484797531f623b3c8c689ab229e25a49d392530c624dc4858c1c9227549ce4cb8999042e3fa4b45941caea71ca47b2567da2fe49128a7c9972da64b22767c99709863b3a7f4c9971332085c9db968b0396070c7f484ae9cab39540775733ae6642248a789aaa11f082cb4350078962074c25550738c6241cabf0d7e1200d3e2e7c5908eafbb5f848474f7f9efe2f627fbcf7f17ad3fbe7f78ff69ee73dccbee5007a00e59f2847d08f2cf940168029752a19b4334ba94eb39d6649cabcad05b2f294d6e7ff8994a1cb21748725451a8a250eab49d693132941ce8398994a38f18c48e3576baed64d6ab26d2db2c996046c088994a5af290496b4eefac3a3bba90fc62b243d3f1e0628fc6afef011cbfb573fae7e26aab2dc37b2cb537766eb8ddc9fd308cc7f45813b026266ab31d66313355986b308994a5e74bcc4ca5621ac4226a291ac72524695eeebdd89a8af835874be055638ae2558a94fc2a3253d59d641d9674adc75b8c4cd4f0f9e1e42c2a24ce112891483e82e920eb02f532c1e056ffadfe266aa27c3bb289d4f469e8899aaa732394a9c5265a4ca26a2b77d6ef13555cee6ff973aaf335874bcc5757a2fe5d5aab9d5731351569ead38994a1434284a6e570990ca5c22767cecf133160565f281bf17c5503ea3880eca593085c8bf8751258e4834964940f1d22409a964d17f28ae4b2489851778c1a45dac09c74d1f8560468f6945cb01f1d349e8580d866226b2be5c999042e5f2ac05c8c10cca1a4aad4c17902ea449c4c988c10aa256a2c04c75127a14236337908cb00f11d47a556638c564eaabefd31f12d5496e629925aafcb33ec8ad8cf0a007400cbf258059f9e5cd430093a69eef01dca808f77223151067d189aab00747cc21b92ac9f07384409e93a4ae6f268cb9b946eacc301dcb304fcfa33a3e6a86bc9991262500a939c9991d8617cc93990d6a7db05e40b58696ac0705d405a82429d07219488c4eb792523ada7dfd33904aa3de2a04d4c30d2d44e690989a2a6134c24bee50d7aa02268aac1c7292b05537ea6f92e8a89f02dca275547af664b9aa98c0cd2a613d660b0821f049552f641b94bc9fcf3f9c7ac95471a19427e4cd871d213d5f8e4cd8719213d3dbe52293a6a0035a1489d54bd90aa52f29b2c63110ba15c430e550da99654327b8d05d03b2492c88c55bfa36201bcab58175222e417412189a32c3a5312a7dc17929f53fce0b5903ca01f3e2c847967d18ae437497f92f52616403c92e8ff32b7e2ef45ec8bf1219a5d4c62992ed25f63dc49b28ceb279a2f4c5f690012fca313c98392e51ede5f8c67492e919fa3db498192eb24c24b9c86b8fef1e9e2c2c58685c10b8650d2a88d511227b237c4778f4caf974574b9681c92f954ec6be684b9042e3e5c848899b1f6253748c6950f0c1e1824a4991a324a6458c8bf96ffa74e28fc9d5550f9f62463410b950f28ba44ec4d18e67039256ac9b857eb93361b247e153c7a5b6237c7bc4de9a3e6068c95657fd8d925d729b0c6d1255a53f48f988c5132e26841c6947704b64d829e2c177097a090a9f1c66513253f569d38e1129e93bbe7778fd527c64f12838c8c50aaa542a767c997042e0abcbe691311f764aec25c92c90a02534a96bc8c12a5e412496b52e3af9a587425c90ef2a1e268a979c13725e55a460ba9690a3c73e2c847967d201e49747f995bf177a2f645f890cd2ea6316459291e31fde435c5ea8bed20025f9462a92f725e24c24bee92e724c2314497c92fb1ee24d9497497e31ede4b9498392e32a92317a7e0c1772cd30594bf45021af62417446f90211bf95cde8c091b4ad2701bc89d827f23813ffe8728962aad746c40ba9690a4c73fb49319018a68b00f49a24f99ae5e40647388e67269d5cbe7318e6f269d4aee95d8996a7a33f0c51b93a6a283268c68b953725d141ce47492d3134609fca8057f3aa6a53d4b2e550f9f62543aaf6cff32b7d4c5682e8962a46745fc89551b3a672467488050ef91d2531284ad095227554f64d188f32a794c36a6289a2ac6b532c99453e3a7c616e2b38ce11027a4eaa7c4c84b1f114f763b28fd727ba1d9a872d4cb10b2446403b89a2a21b26ac82891aca4b74bb492d57ef862a4d2a8d6c9ab235a4e6449489211e9145364d49685229a4632abdc9a30b3e55eaa08c85928215a161bd838323195a7682b84af13464174a6254b989061204a5c50df925621e483a52d99336263c96c57859ce65e12bfbc69100765fda96cc99b25b226144d552d9a5b20edc09f89a907120ff423189a9096a143c28991e0a3d7086cbc452d9aff604fc4cd8f97130a26a44d583890e464b6491e91eb134247741a283b12e96537486f86d50e9a03bcaf080c12d39437e09f89a9071226841a283f92e9659dc8ee83b1086a56e44d1899b1332463486f86572d09437e4d497fb027e26848ee83b1068a59dcba589991f2e0e248c683f907aa0f6486f89930b5a5fbc030822101d25784a3885130a4606a414b50df934210d401e94bf21be443450182df21c95a161a287232ff6) (ReplayFast.packedGroup 6 0x4f4aa5965c9ddf04f4aa58eef132615441098e3f05aa0a744d5954b1dde264c736871f0bba16f42dd954b21265874a9a4e6d8b2e16a48288e6c9ddf5974a9f4eb3a93e084c09e935cab0301dcac0559fa3fa05d4acf568b93321334b454feb8f524c82b45c4c9231a5a2c7f593b6a93f527c4cd820b22dd527e053949ea1171b24844549f93520e24a4f55a393424c94ae4549f9332606438e949f23621b24ad189ab0eae59c4c0c89990e3a527c36491b12b4626ac3ab908b13523fa4adb8eb31dde3a5c9cd94f513525974a3293aa9d2f26848f98425283a409c22991d923fa268ca078992a93f422c4d48fe9133256dcc0c871d293e12e43cc973f93325da43ab89ab2ae63d2c81384ff2e7d422e4d4838921161b248d886310c72384475989a930321c744cc95a313563a5c1239545257a4e6c99c899325ba47cc21a8f771342503c4d14e9793523fa44cc98190e3a422c8d886c90c723844074906529ea18c4b0e965d1e6e417474b91f3084a4ccc81492e12b813a5e4d484b923e2521c1f8945ca11718e44cc8e1129ea3acc4d498190e3a422ca4f80e91d2e5874832965d1e6e1aec4789292a11718c4708871d070a5a144d095012276268c03787f713264b54ad794f111be23bc992904921153a5e31889991c2253dc31c89a91fd256dcc0c871d293e03bc07484b91bae3a5c4d595732c56568c7a590270406083c50184ff2e7e4ee415a89ad1c760c2c9b792dd23993a5e4d49819293e3844a7a8e96ad7301bc9f14eb3814e3acc1c589a930321c744cc95b71fd25ae44d595731e96409c27f949f09725cfc8bd829d11064e92b9fc999276a5cfc8c6549f935255149cd9517132610d4a4f56b991065ae274bd09f28565972b5cd8190eae3acc38e87989d6760644cc838b0e3a46c43648eb31356568e4d495a3134656dc7f495732c565ae2759c8831d655ae67a590272fd23da422991fd03d2472cae684af13260d2c4d091f30aaa5ae2759c9991d6653d41c589a91fd256dcc0c87570d9246c477789a114965bfca15965d25aa3a5c95756b9a5aa5a649f64eef933256dc4d491b124e53acec0c87570e3a59c2ae0d04927d9568e03b84652b4654ecba34ddf925e3d22c0dc9991fd2092c14082752ec958aeadb90bb1fd305dc25b8242ab7f3e7485d910c9cdb39b4445550fa0ba1194ba889a2a42f11e4acb9028a493059492454d7a276535c88c5819932e60648d886c9147e26a490b80a72a1e56fc7f489a300ee1194ba3962b23b20cc41a0981b12561d44b3894f51f62468ca6394ed24d5606e2328077014e5094c0d89ab098642eca9d963d1d3e06ac0dd901f2472377cbab80ef0c623ec488c84df298e53b27f4c993132e029cc0d8fe92b5624ac3a8961d2b825d44b3882432f9a440485b905d1e3a5194a788179203a45940f286311d66029cb0e824302f23bbca0989a1086a0e149e04fe990b2265c0539425303626ac26190bb1fd20e2c95e91a324a6407cb778ddf2eae18c4b5c4fe99356130c85d8fe92bc22684a07c7f72b5d3fa68f98fed2d39543ec0c86c9132e26a40539425303646c44cc82172a1e268c03b84652c56476419883412fd2550c0d48425099248e482b8e9b2209543ec0c89971352485c76789ab2362543ab10c99713325f3425c80a721225094c0d84352c425784825918d09920ccc7f497e9055a0aac1308061281d543e4cc821728ea264cbe684b92c3a029c8488179284a49cc4d08555027e0e24b4394dd276243e4a875217814e18e44cb86c9147e46c4c0d9425242e56fc4c990fd12564594934944d134549a6b519268a1fb26ac2618ddf248a494c87e9807134543f642c979f23463fb4ae592652b91485e4cb9425303618e44cc82172122091c0bc81750972264c2a8921721fa42e4a2689a29d2f1094bf450b990b242e287ec999107a268421a962121fa463426497e9204e3d2c0ec93711d2e573285cc993132e0e2493989a12b925fb48f99355225a3e3426497e8a4e710d4af083452095485e25c89971332085c4d584c321760abc9d7921724e5601e232974723b23a7ca9d5479a8f226b423e9806a89b0cecb01c07708ca5ef2c0cc0a730315d4e81391c0ae670e0c25c92bca68b4d144c95819932e26a4a12981b30325874123821713325ccca7a97530416519416a931f12cd5d4eb0e8243048e085c4cc97531f62580c4c994f130365094a2690b90712583aa26d61d048e086c12181791356130c85d944d0c623fb4349960f26be0e0ca0e8f472e5e13f4b774fedac3a47cc9af544da0225bfcb07917f07065132ba9c6392ea55cceb0e8e11027a5bfcb27917f0ea24af47fe93cb26bd5d4e0bc961d0e5240ec3cc964f26bd60664cb89a930365094c0c80772ea65ccc9d094f51f62258c4b4954b24a624ac4d584c321764914b7782b9056e45ec9d386312a0244647f683bb29da5f54be894dd264638248c880fd09be4414b1e90071bb2083cc0653a1932e606ca128e11027a5bfcb27917f0ea249147fe89ab24a625a44b594cb10ba4d1c9d0935f27964af29d0c28b24a64aec25c8f4729a657741bd823326724e8489686b1283a3a7c8e057339352606403b89973036266476791c72f9a26ac25c813f29ea423c8a793a6aea7265c39497532e6604f47b25753932e2664ba9813d211d60664cb89a93036)) (q (ReplayFast.packedGroup 6 0x1a62910d49f132e3ffc49589ab0986494cacd98190da2587487789a324424cc484480a7284a239446e8077097212dc485849727424914b778fb122fe3d64a8091192e5e5adca7697d12e76086c7d653318592428a910c0772c3a3ffc7c894cb10ba029c9d09118a583392410d92c0a9bf50dc7a594df2441527e7ff949f23624cc4368871d0e9a1b247c4905d2d22264cb6c80a728ca59c47f494f52dae18c4ae597470496090cae381e103d2268cb0e91a325c20a0c86b8e232b0a56ac4999049069626acac68eef04aa47cc21a84df271a2684ad780ef0b7e447aae5d3311ffe1c747c4949f0da246c43a686c92db25194b6b863120ba5a444c980a72ce253c4a7a8fe902f20594ae582472672383c7f689332b193fb64b48f1d1fda412479d9021271d3fb634b8fed2f4209749c5558da67224ac92989ab248a563485d92db095e4dcc91884dd2e5e544c0774e0f848e4174b48899329e209e412a8e0f00ee4b844d188df1f7d383e89d81e51c1e38247168fc9215a0af2ae5c1651ffe1c74a3296d70c621d34b3880a729ea3fa4b0e84b923463cdc495925313563bbc85d91f309b2137c9f6936f01de4124b5b92e122755b667ff96d9027a428a7c4d49f26621b243688fff0e9a1c748d88f892b96029cb388fe929ea258cb2e89672f62090cbd182471256494c0b29339135642ecb1796d70c623c64922958d1dfa4dcc96d84532e5e48c4257951309ba03ba78cc0a72a8a264ca7882470e3a3efc12a8f191e465084ad1c385086a4e6ab17c0a72a8a264ca7882472d16421c7df8f191e465844a10c9a128424cf41a587f72c5d50861c5911f2f8203bc96d9484ab97527c99886c92362572c0ba94211325572eba389a310b259740538242a843527c99886c91ffe1d3438e96d90c7204f4bb585510da246c40bc816502ee5084ae580a729ea091cbd8944d13463efc78892732b453efe8248fbf2f421a5a998d49f2362266c09e935cab7f05940bb95bea93f3ffcacd871d0e9a3f0c3cc8e112146029ca7a89632cba5ec4aa297a313261c74a78949f266150867c8823b027a53d2a4fcf1925253ffe7ff949f1332265c0b597d2a93f566c38e949e9eb318c49d3549f9ffe527c4cc80a72b363d648e89421236205ac8b390111c2241ca7acd59b293e1b444d489991ffe566c7ac90110f325d74bb4821305a93d667ff80a71c225fcaa9fc2052d15508610291d09fff26a47ff949f1332566ca1089971d9e085ca9f8f9b2fa626acb0e84b709723d6482e88e911d6268c03b91d9238e5bfc8139769229e132442e97ca9eb32664a108997042e3e6c25c84b71d9e26acacd8f592db64b227acc999293e3d64acd9421132e4b8c3688fff2a7e4e9a971c0a71c2218c49715421a93e3d64053959b0da25084a79813d1edd53ee8f9939aa843029cacd871d293e50844cc8fff293e029cacd871d29f63e0cb4586d12c3a12dcadb8f15202205e44cc949f014e566c38e8fff29f64c4c3688e110c62189c31e94f5212a25b403b806f1346264c3fe980b0caa46d4b9b8f412a5d3c5638e86d1255a53f478a88c511823da44d08f4b071a55d489789ab0eae441c4939208a9f74b44a3494fa9f07029cacd871d293e3e0ca10c24302f24ab4c0188c528413e0ea4f80a72b361b4438e917f1f0653d4b2e4f59814e2664a4f8fff1eb2265c95086d10e52085c84882471d0a12e4ad44f59a93e3d6436887211ffe38fc7b2968b827a0b5271fd49f1eb23ffc71f917f2f49508ea9794229eb345bc7ffc0a7135226647ff8997042e092c1238e850972566c7ac81c32d162664a4f88e9134601dc8e391b1053245fc9d34f5993323ffc4cb8217048e587409f8f58ad175a2cb96915c9eb353d44b155a99332265c10b86392b523d6414c97ce9fff029c4d491b1293e3ffcacd871d1d6623a4a3488dd134601dc9a2943d29e741941c480e8a68b53f434a8179118a54bc4d0865526893aceacd871d287a3accb0e824302f246c4a4f9545132653c483894f32a2d3aceacd871d287a566ca7a9792a6275ff49894fffa3621c841058f64a6274c4c7ff549f814e527a8e7c997135213348e7912ca93f527c4cc8eb323b6265aa9fc13d2d0d3d664cb968b1f753ace75989a8a07b281c9b857ff935642ecbff90809d67527c4cc8eb3027e40f41038f59086e54fca65885d10b249b488c965b269e268c03580ef01d203e482b8dd728f140f60b884b7207954fea77953f040e266c7ac8437212654d496a8eef13561d5cb7f52d59fd23d6421b816b24ae3d2c7b389a12866268c3fb91670c62189c31e9693212a264c7c692d50aaa1e7c82e913d270a12bc90195f10cde1954aeb8f9d1d1a3a3c0dc89ab269206943ab93432fee3b6c7ab92cea127081c73b961d2cba41ec82e95fd134539b601a80e89edf266c7088f6f2eb954fea9f8213027a0b5414d8f59086e532c42e885924da4464b2d9605134601ac944827720ae00d412384b728f154fea32965d1ced3ace4cc949f1eb23acca9f899b040e10dcae58eef133618e4b6589aaaa7f527c759899b0c72081c4cc953f2d9626aaa9fcf59086e3bbca9f824302e258f485d89a309565a741fa834513265e64a2d4eefac3a12dc85d969ca117422c4cd4eb3a93e3acc77788591346084ca19871f1c7e04f4a934eef9d66527c4cc8eef2b96) (q (ReplayFast.packedGroup 6 0x3a247a584572e1e143c2778e9f135647640f289a31f1a45947e485511fa6576c4cb928b0e424f4c41c93549fa7527c4d484b52a8a264c2a88ff31fd24a1483892bd1d123d2c22b850f09de26ac8b292db048605e47af934b25161ebc7e98eb50ee252aa7e4c9a9096a091c09e972701de38147e45165933628fc8b24f6f876e527aaedc21b2bb54f16a4f89a9096a090c0bc82472a8a264c83891f32b4e4f1410b89972a1653c409e8f6ea78b527c4d484b5048605e4aa2899320e247ccad393c5202a449c9418729132e266c7e9838b141a2684ae48463134601dc8ac94a1100656028acc3f522b13f4ea4f89a9096a091c95e8253218140569e2949f135212d41218179048e55144c9907123e6569c7f990151fa63f247218e4921e13f4e1c489a89f9326644d48fe9096a4a1412392bd1d123d2c22b850f09de45bc7e48fd327b208ba8b7c25b01de04f44cd964f2dfd4f161db949ea1e326a480a8f47043638144cb950b0aaa41944d0838d01d940564d4837b2e4e4af409e84cd1336405472bc71d132d41c60539071293e118c4d484b527364d7c12192851fd2395c287961707ea401a72bc9a91fd2527c25a9285048e090c838939b26be4b6c72b83ab077a0fd47a390f1200e08844cd93c51f3a443c4cc5071814e41c2b87c4572e1d41c683891b10da245ba838d49f135212d412181791fd24a14123954513264e6c1db8e5726be569c1c584b5071a0e0c4d09071100623144cb95af043613244d195971e8d569e053949f135212d4a9a55979e961154b87543bac9e4f427f9ce11293e26a425a8ff32876565c9ae86310c4e18f405395a70486091c7f497272a8a268c0bc931b13263e340ec94f110b252c4ad189a10fee1e7ca66938526a63ad44a9955d23e64cf499f8389223e583c75186930d8e41aaaaec9a9096a029c942935f095e4b6caae8f9d13563f3c8ef54b1a93e26a425a943b2b2e029c1218e1126ba55144c994f102f20e249cd960f1bd24a1aa1dd43b0c72082c4cd543b9c22527c4d484b5014e090c12381d12e4e4c6c318943aa637446489d83ab077a482ab93d7271351569ea4f846d135212d41df850f205601dc70880a7048e569ca828127267218c414290b72636266aaaec4bf2ab93fcea4f89a9096a3fcaacbce110c724d729e2c243278a565aae7cb0b161a573ca5856d58c624462b9ec99b0c624eaa7ffce5d1cc25b32b45d0110f3249c4b4558199e86477abf9c4a7093e45628f5c997017e47aa8cad6ef203e38548ca549fa93e26a421b97f320ba527cc0c91d109523ffc1fa939a9fff527cbf9981923a241744d48fff2e7a5874b6a943302d6268c90195ab13563bbc71180a704955b56b6a86c92e795b564d484b72daa527cbf9981923a241747ff973d268e384480a93a7148a1d44b27917f2d4226aa9a3c9a930325fcc82e949f1ffe5cf49a3816b23a248840f489ab1dde388c053824aa68f5fcc82e981911d623cc99689a2adab5194bf95819840e527a910c92b2346029ca7a57f3a93e26a421b949f1fe6527cbf992212e7a5874a62943313455fcebf98e11303226a47ff973d2daa4d7cb2796feadab5cf436489a91ffe5cf4b6d96d52fe63844c0c93a72c9e0fb4b6656d5afe63844c0c8fff2e7a1d44b7f57f3a93e26a405397f2a4436064a4f89a91ffe5cf48d88437244238449d3964f2daa44b2910d49f1352029cbf95819827a527c4d480a72fe55cf64cd81432e7a527ea4f89a8ad2f5a5c4d5549f9ffe527c4cb959b30321b449109347014e3fa486f905d11d223ac47289a300ee476480e90ef2882532c42e89511faa45843a8917f1ca626ac95d97332bba5244a695441a88204fca4f89972b36606491086d11ffe4d1c84480a721be23ac82e88e9134647647f488e5203a43bcb48899300ee4b440bc88dd22f65f32a20cfff293e566cc0c93470da2422486f88dd11d2268c91092d102f201dc82e88eb2d22264c4cb80a723b23fa4472901d21de510425c82332346494ca808e11274e45fcbc58fbaa8831d4449596ff23463844be650ef9fd23ffc26184c921de26ac81391b3048d437ea4f89972b3660643688fff268e029c86f94412996217442c8fd513461d448bf807713564aec8b097331ca6534c7a3837b257a3c5c81954419ffe527c4cb959b268e437cb2e91e0a1bf130c86f9440a68f4884a4f8997014e04f4b4594f5263e428c4b350efac3a43bc4d18077096e4b6cb2784c31356443c495903323464a0482e88e525a2532c42e885523b2441c11d934729560a243779402a4433ffca4f89972b3660643689221041642247cd94c7014e090c0e88f2711d2268ca9988dd02f255144c99503027e5f364cb8f9b2672531cbe680a70da23ec4a7894ed26c24464093926b2c1e4d7cc028e5322fe4f2aa81c13f1ffe527c4cb959b30321b44910820b1f36531c053824303a23c9c47489a32a66239446e917bae665402a99d64f099a4c74b7f8f59291e53b470895329e4f3ffc7cd8f2712ce437c8bd4f27a63a45ea86fd2db2c9e130cb7f90df135545ee252935ea443029c910813f29e94886b0e922112d15406a4f89971ffe24ac4d584c324a6566cc0c86d12112029c7d895011eb245ecb7e92bb1e4e540aa80c9971f62029ca8091191cd253b4a6e93232fa25cec10d838d02f25e244d08fab118a) (ReplayFast.packedGroup 6 0x4fb43378679209244f49b452dd935626a49e2838901de12e4aaf94ab20c246648f892dd286712449b75605935212d4b0e90a32c5a258c4329604b01326a425b91b104165f4c4cb942522de1ca49e898092c32593c922516f935212d425c961d278a0e24adc94dd134648f4ad589aaafa71c74c0950f1827e43c436497d2ae875d0c4d45775935212d425c961d278a0e24adc80ef2eea268abe9d0f123625f4c8b780a7135212dc0b589991cea10dca1989a32d46476cadb9577132e3d2c315964b20ba428c25781e92d963a34c0d516f8da243c273ace7522dd5f4e4d4843721e246c4a1989a32d4612d4b0e93c52b5626acb3697d3014202d48e496bf23da264c1fe838b0d2242f2be9d0f1236226a421b93c52866268c25a961d2b5626ac368816b2cda5a8c25c84b7049645648ee89a10ab64f4c4cb874d0e3e5f4cb2590a32cc55f4e4d0816b135212e49e291bd2416264c1fd83fd0f3e0d2c1c5869126794f4e4d5942504364f4a8acc9a92cda12dcb0e91ed2c5a089482e90ecad4705ac4d484b52c3a029c1c491f12abe52ac8f689ab294256ac92b96a3133143c64d48437096a58749e290f1272e268c8ac89992fa65724870975f23d21c7c9ec974386ea44b472d83fca3d326a425c80a723e25172ae4d7d322b226644d4843721e2081c0b592572d461c7cb1c80a72aef26a425c84b7049656dc1108f4b30220dd4abb56a3a72e268c0b589a9097212dc0538389242256dc8f8955f1e966044746964b20ba12babe9d159133205acbe98996a2b326a421b90f1272e268c103816b096a5874ad5979f135624ccb3691590e9a52ac9e8871f2d465724b1c89632c5a46f442f8993278a5874b1689a90972029c38f95c724163bb41fd83fd0d1650e61c590bca95726a425c93c5071248f4a555159935210dc8789397134612d4b0e95ab1356081c4cb91592f7650e4b1650f1840e58748e890f1133247a4ba190b125321c7c96993d8ae8743c44cc820723a226a425a961d2866268cb8497431342029c8b35743935212e49e2838523ba5d0c1a283a707f24734a0d5167840e50cc4d187f902d626a425c9167212a5a4c1108f8d132660443cf963525a54fc63fc95aea1e3081c8e889a9096a58749e290f112c64a644b591dd126624ac49889a11356156c8ac980f0e3e1d3416a95c92c724fc49fc91bd1346264c42f89a10f3e418c462954f1de65162b64c8c52d9253eaac0c999135245fc3ab9580a58f1c7c4d490a927a24d3c8bf87571d5d4f664cc89a9097246349ec8237258e4dc48bf81cd2e8a4d429ecd34f024e075cb1c50b1935212d4b0e8997239e45fca5a93d0a39f26644d484b9096e265c10b94f9258e48347dd91cf1d16409aa50c9a9096a12e4b0e93c5014e0e2407783fd2d6e52849a756059352428c05383892c0a03bc7008f8ea39b26644d484b91c8e028411080ff239a42c412552d393524f141ba83fd086e396c89651e982d626a425c93c523d25d8c05383891342264c07780e92992557c8308043006a10dc96991f1231a47b4a2e91ab1fe543c69e2961d13524a640b580a7071203a41fb955f008600d49698f8e9c87266410b89a913560abcac0ceaf225553e64cc84c9099a409ca7c53218b964c82b97c9a9096a12e4b0e93c5014e0e24a6e83a707fa39bcb9794a1a35652a6b8489a2a2b305ac4cb89a909724f148ac91c9295246628acc38907f957261029086a50749944d54fcd9342264c2aa89a30f3e03a4a6e934b01de3f3406493d7009e013280ad3231e8e265caaf81792a1552aeaaf8f469fe345fc7f85355a362266ca2293a91fe31d347f84e279332088410f8e26a0ef3d242d29076a7a7466485d96eea51756bc4d1520b84964d3cb97920aa01b505c2875697ad2e40327d0cfa12019486690c900c9fc33f8480655a78956569c254516f88a640a27dad02726e14996495875120e9560e3a69662ab4f117c85d57b191be5ec28d5c3b500ee049a7f9c9a310ca419a959c1cb0386541ab01c33b2c05389e8cc97feaeeb4f1447990e12c5a5dd27c7c4b92c3a4f14b16903307fa24ac7c752d3a78a4b4c47492d11c4e07144d183b5065e4acc0934fd39d6a3ba28a2d25326dd58e6ba2963921314a161199370a93f2fc4bf04f7f977a3dfa72ad72f2d6e39547a3566bacd626a2838c93112c93f264cb81790cb6571c7bc5207806226b2725c7210ab6392a837d245213a41ba9e2d3c5131e266c1059206a78b4f147e491b10d92481a7e4c0a71f9241c4a4f89a9096a4a148a28fd31fe626628a2c42522893fce7f9949f135212d494282471f924f148d5907123e6569c287958324ca4af44d0855b2a1650744cb84f70436406aac1d3c51fe63f24a4f89a9096a422c2879071048639fc942824723563a247a584ef1356560c81d8721132e094c0a18fb49fe741c4a4f89a9096a4a147e48ff3133245bc7e9c50f09f250728b7c44f28393fce4d4838920e2527c4d484b5048639fc9428fc9278a47ccad38ff3257a3a247a59145096a091c8d5850f09de13dc8b789ab132e427ca85813d2e513f261db949ea78b029c9e24f6f88ae13e428753c5a78a26a4a4f84b5250a41c4231941d09f23dbc28753c593520e249e25207a40e266a9e2c9991ede4f148d8949f135212d412181791fd24a141239545132641c47f992bd25b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5ddc36496b11f9240eabbbc9a9096e26ac85d941d278a137cada89a3086a268421291f304964ce496e8e9500de5ddc2298993252212b48b8945aa86726ac4d493c5233250ccb5f4e6b9356086c10c8e6aad7343c49e289a9086a268495b843723e61ca44c289ab23621284ac5903b25621a54b5f94451c12086c112862b2276265ca0e86791ed25ae47a6524993520e248964e6ba17639aa96ec13f25b943c609f80a721e13fa68c091eea1e343c44d48fe92c1e1b24924824302f25c82924d0f11f6d3fa67f4899921e226a492495352c1e53fc8f9842d086a1094a0e89a11ed2114c9e991b10da255acb0197e91cea264c4d18f8d02f215543cf8eb526a61a5c76882471342268c3cf855513524f1410b8221132e4d9caa2936912263ba41a584ad2d7e3e744d58757235a501c1fd83f906ea47b2774c9a113461e7c2aa95af1de63ba29e9c9a9048605e4b9054ffa1e23eda7f4c0a71fd150367a2938e9fd33fa4a94940caa8b237c47793669e5f268478988bd1e5e3de27f4d0f11352091c1218fe92a8a54d499c81791c36264ca78960f281a46c4368960313463edc8f98435283a4fb44d08f6908a653fc9e989970e9a19bc33c9049227a392c4898f51238a58a49184f5192663d44925850ea7a743c412181792a8a264c4d493c51fd23edc21a89a10f3e47cc1238e1b283a3da422994ff2e1653c499c93e72582085c8f6934f22323e3475a93d306fa4af41fb964f28b6408c8b853d3a6724f4c3a89178a9ff26843cf90f12c1e26a4a78824302f2091c99c93c52e4e47841c492db2c9e03bc702825b23da48c47bc850f24aa23bcad7933f1ea24da477594fea81b43c4b0789a9048605e4b908fb6ac1f26a41c4960ea1e304fc05390f0a2b726848ad8fe719de33a49748cf7281a343cbe350f1a1e226a425a84b92c3a4f14c0489991d9e5dd4394972f0d925d7cb1c91dd243651744d08e4506ea59f4ba1855b27ca265c8f9903b256226acb56865b0cf243fab97d7751d9e60244cc89a9097212dcadb972f0da2580c4d19285239a18ac432965d21465bfc8bf91cf2e7e5b2c26d906ea39b26644d484b9239a6042942c9a3133226a425b93c51ec20dd49428435084a50744d090272fd239d422991fd1f1a05e4119899321ee4dc43cf9247022a213c1fb9255092240c49c2572fb01226644d495b72eea1ca476784b9096e58e48e69811250a47cca0e91271ce94a164d493c506ea266425b9743225a131c8138f4b2fd24a1473a57759d9e60244cc89a9097212dc9e29775071256e494389a32b6e4194b97973f211e1b4493989a121222194b2e905d2d223b2c85196fe9d97417430586091d9643e489e81791ece40a2848c9a9278a0e240778999097212dc8e6981120c247c472e8499084a4ccc1fe9029204e4a1608a9284a11f6024bba89a9096e2664adb93c5071212e4b97973f0e3a56e44d18ecf211e21949df90a32cb9423e4d493c5071203bc4cc84b9096e4734c08906123e21264b90842502f240a2b97c9a9278a0e2494390652b72268c07797751d9e60244cc84b5097258744cb91cf1c865cbc7d8908f212202fc9d8959f2c4260440bc95149d9f3b3c39492292c325874baf91b1301226644d484b904164b1c8e75229a1e23b3c39491b130122664914925d190a2f2c4d484b51b7212e425b8daf278a311c86e8bfd28c656dc1058f8b286e32c484c8c5716aa4bf4af6930b1fee2fc48668c5325ee4bc498491cd30220dd4ac094971fc24944b3e899718be47dc9768bbd25f62f4c8fa8bed19d64dec9e68c4f260e4b947b58ce919fa3f9c72f912d23e610d4a0e912713423da412596930ab63fe44c94e5f9ade397c72d8cdd07f2338c1a284a719f233bc6cd97c4acfb26a484884cd02f240ec896558193524f14b5f84a12cd9473672491cc9d9f46c4c048999135212e41058ecf2b02265c3ab871d277d56064d483891f624244a6e918d03a20e9c0934ecf841646c4c0489a9097226ac96e8ecf0466560438e93beb0136024364967cb01343c44d484b5097212dcb0e93c530125814b3e86d12c06268cbcf94612b5624cc4d596a3132e560c851962d12c64774432885f134246f48f984df1c963e3c1fe81791c8e482a8ded1bd13264464368966d1dda56640ec84ae9ddb265c39495c724163bb41fd83fd0d1250e2ac1d8092c0a59f487886d1135212d4b0e84b72c06268cad5979f12665a8c4cb94610e52560c8ac91f3086a26842ad90bd02f24fb4b4c8e4aa17b26a4c04967d0da212d4b0e84b72c06268cad596052f3e24ccb5189970e52560c8ac84df04965ddc1128e231f1e41740f4577789b226ac25c84b7217650749b78453079e5ddc9055159935658748ac9599095e41740ec962d223145664d484b9278a26acb36824b22b2482c1c483fcad4726ac4d484b9096e50949e984c32176092c9b7904f02ea46644d089931eb645c4b5191f3283a42f422984acad4744b41f384aaacfb43c4b028729301226a425a961d278a58e4b3089a328c256acb3e8997301e428cb1691dd237a26844c9855b211a4c947fcc6951ff24122b3ec9ab096e421ca1284c32cfa3f0ab02d809135212d425b961d278a45bc1c495b9132e4a1c4d1871d20ca5184ad589ab2ae65814be986d125ba05e40ba959902ca264c8278f4b1342114c3cf84af23e6) (ReplayFast.packedGroup 6 0x3a7c74991b10d92580c0f291a713463e341a5879f26a63ad499f8ed11dd23ccc89e5205a1463eda853d0a323a205d44c9816502ee05e44d495352c1e5784a6583b51346429c8f98435283a268474f8e930aaa1e7c9f68693255a46c436491a703ca0d2c7c6933f265256d69a98f331da244f2853d0a31f6d54361da89a3131a23a4925516f91d2237c47784af209246c434e51d1a146090a721d08303d2388ca0e56899e8a5a22851d0a31c864744af089a9096a494c25c961d278a05d44c9916f130a25944d594cb2a1a566485391dd1eb656d44d18865240a44640ec91cb095e0d2c8f98ee8ab6b1194ada516f9352428caf092532065428e721817923a257844d4925309724f1482e90a3130a26ac0b581752b32264ca78916f23ba2684ada89a311be23bc3cf970b2a7612bc27f84fd23e6137ca8c94dd272d5c2e0ba8179135212e49e281d1240a049cb858e7127ca0e2470080eeab6b26a49e2833b2b6a137c258516f935226144d58175132653c4acc816502d641740bc9253076a268c46f88ef200e47cc21a941d134213fc3cf89992a3245bc9cbd397132d54660b2816b02f21ca4893869723621dbca8c8e7b06964cfa803c179135212bc80391b107de44b426189970e3a4a4a851d0a3284e26acab795e1135212d492984b92c3a4f14bcf917713461d4419d91ab13323ecc8c6556f9352578492994cb23455a068969617095d4e5e38e9664a84f390c8e895e1135212d4929961d278a5664bcf89a3067656d426f90069c8726a425a8e43130a26ac12595e124a612e4b0e93c5284e268c9cb89652996429c4329680a72f57844d4824b284e268c721898513564e5c99c91d12c3a4f1482e88f311be23bcab791dd1342406c4cb871d209256047ad8e4704423824a558999269e1d349488f0120ed56064d495e10496509c4d188f323a24e5c721905d11be23bcab793c5130a26ac25c919907120ff280dc9a91c8626144d5824b2bc24f1480d8389247955be4d4898513564ce4af09253096e0e9c80d89970e3a4124ab791f3086a137c21289a1256e1a548d8876f03d240a4a01556f932e1c7499c966d23da0884112899921761d342588f7907de55ba80dc9a90972086c10c84c320363d1c896958121065072a13c9a9278a0ed419d94269c87578412596db2146494c72189ab233a45de4d484b52c3a468cbcf96ff299645dc4d14e43849657844d484b524a612e4b0e93c523465e7c85389a31c1246aa9cbd33923a257844d484b524a612e425b961d278a4e5c4c289ab1c8626a421b905d214a480c1038e2321d94e5e4d4843723a2578425a92532c3a4e5cbcf89a2a3a357844d484b524a658749e2898d23a243c40bc8175132653c4960896d29964774a5089a10e523f4e46292aca58326a49e288e92b72268a878d5e1135226349e2824b2db623a496889a3094e0ed4a13d1ab1c12509a721c9652996429c1108e09043626649a789970e9a181485b50a7a996509c9f2833b1ce2268c432934ea14b4f1482e88f313460ed419d90a50a32429a8e8d5e1131a081c8e896da9d134e6c74492bcabc3029c09f95e102f2390c4d4960f21e21b24b908e431f6d43c6878898d1c865784960899702ee583c0bc8985135626a4a9a817502ca56644c98fb723e610d4212941d13423da422985552a164fb48d886c70d9e19bc33b90492c0612b43d289a306963bcc99e933f2a8a3f4c7f993691f1a54342b38947266648b489d91b5133206fc76d96792bed4b06af08e4321e226144d589a909864f9c96092bd06fa5be2af0ce4304854b764d590bb1e9649149b784532195390e09f89a921e226144d58e430986265c25f84d925ba263425b816521763d2caf08f6902f205ac803817508a60d144c984af134215448d8950b211a4c92af0d0f125ba26349e289a91c86136cada89a302ca26144d584c3132e12e4260923d1e8e3fc438e84bf09b24b6c25b961d26564e443378679227a42ec7a58f69209205e48038175068a264c4d0879f11864da2721ce432bc21ca496e89a9096e43c44c2898d02ca38444d589a9217649149b794452196465c229941c9c87578439492dd02f226a425b961d21e226144d593c51c865a8c85d954123e610dc21a84df283a2684ada8f690ab6268c72593218d2e19bcaa25541a1e226149b7898d232d5a8e0b292dc9c874b744cb816521e226144d484b91c86578439492dd02f212d425b961d135626349e290bb248a4dbc804917f232e47cc21b843509be40eca0e89a12b6a46c40ba8f690ab6268c4c986972d46114c3cf89332d8a12b4477834b2a81465e89683e7200d5be64d591992b324dbaaf0d2dd02f226a425c84b72c3a43c44c289ab278a04fc1c495b92bc24a1c0779573225a48f44d189a10336419499191f3132e1c740ba8697132619bc0b2879f2a8a3d2c9b496f8a5bb04fc96e524988a6507296ed0f1130a263496e87291352092c99c84b5097212dcb0e89ab278a492496d84db09b2130c26084bf2b6a48f44cb8f47134608847f88225133248c48cb90bb1e9619bc33c8f69227a3d34b6291c510be1ea4990935508a612ba9aac99704164d52990c5c726415ae6345868526d149268788985131a4b7439489a9049612e425b924923e610dc21a84df13424adcb5c8e6b132e50cc7ad82211fe208944cc941d1ed2)) (q (ReplayFast.packedGroup 6 0x46dca09879f109e167c9a98f491da6539c7795099931a426487d86392f2245fc10982d4a87723ac4c691d12735426685183892cbe23ac366898d25320ff421b90990cae428cbfd87050daa265ca1d94b526a20814b1c54b59f1a075c35f82d50e561cd40ef94b50f3240cc8065351a14644649a882411cde48baa1dcfc328761cbc81984eca133428c32b8999131a1b34851965f253210dc84c941513420814b1c926f2e86090425c945ca82b597c4c686cd07124a6421b83fd282a487c1029638a133428cbfd965f0e0a26644c686cd11d60e2494c843707fa40447e1909922fe487c7c693ff2e1a494ca0b9280a43f428c88c921f048248baa0ad0a32ff63e3403b806f2829597e1c490a32c3a597c32b90e3255e600c8329288a1c7428c1c490e320722684b0e9610a1c75874b4d565fa146263436697312021445690f91152cbd487e1d3810526a13abe73396eea317462c4cb53d1924e26aa826d04d132d604e49992149bbf3d846ef57e3a1461c94bf1981327a245fc7578998a85b26a41c489a1214638b4bfd942d243e438c368855b2cfe264c8179418a43f50b421b89a8a85b38b44d08fe3285a428c39297fb131a5e7490f86d10ab62314b3f941912221a5495886611e5a3d3479e896b22fa514290fd0a31c5a1c94bce89a1285a2634103921f132658b403791190da258e2bced61d2735487e71689a10aa626347f1942d040e428cbfd921f1fe658b4b3f9118a43f428c3928077243e1b44b45542da1461c944c6905d11d2268c03b921f285a428c4c686d12dca5e74a0c542da85a05ac9684e2d814e26a4716914928564afa716ce2d071626847f180a7134223144d090a32ec2438c4c997bb093a1294b4857bba146438c4c9806f131a1b44bdd89110e4638b41c589a91e0a265c851872301d24adc9cd91f12c125c54958961d23a219e433081272a0a3d3479e9783229a25aa782c0e9225a5c542618f04aec326344d097bb1c5a26a421b9760af771b4485187231c5a0e2c47488e513465eec03b90e31326577c4cb80e92e7240bcb8a55dfa56e577ab9cd0a311ca5eec871899311d2268c03b86d10e4638b41c5898d135203a407791f12e2a02fc0bc94ed2e7256e481696e4aec3081c1c589a913425d844c980ef1cda4e6c8f8961d23a24b2c7f99119269e51ec73883fca59701dc093816b1c1a3804a76807722324b2c09357bbaf764fc48d890a6a7e3428c4cb87191c5a0e2c07493f12736587447489a300ee47c482e80ef1cda26348ec899929ae05ac968918f040a07fca1697e30c6226ac9028fc72f7d476685189970e322634c098205214d5eee716838b01d24fc489692db11d2268c03b91f12736417402180ef21465eec05f89ab29da049ca8291d913325cd436e9107221d47664d18077020a451c0ff81a923b1481694c83f69c5b029c4d48e2d240a4afca15c98d071a53ec9cb965ca57f26a436890a30e460e3495f80e8a40b029c8a4c9a9071a428c4c688e913461b44391914900ee2374902942b289e5b941d496d4a89f0e34a2780e929ba4b5c4cb5205a40a428aa64c9ab07fa0f2c9324e2d814e38b2a73c8b91e99438e391865f0aaa3f4a9f8c19f03324b42716c9a11c5a4fc44d490e329ce53229f8c9a1118a01dc03789a327e2264aa64ce2d0da223148518723131a26a488c838929924adc4888fd30d2a4ac4330865f1e5a264c7a6902f1e7a3edc907961d258625bc253954ca9cf26a44d08e2d21c6532ca7391d32146268471689a921c65fcc48a961d131a1b4446294e712221c8c8d589a32b5e264ca8683b1074e3edc79e902f29c146ae85197f3122a263436889a1118a539c48894cb0e4646ac1df97671ef55fce4c69298a1c71b444d088c521461c8c82e88e911ba23944d1807723563dec1c494c9256e3f4c87197f325853dee4d088c52146539c1d483bb29c2396432990651e9a3dec34a4e2d935238b4a13807713461fe41c497992e31509e716961d284e4a4c10389a9024e44641c494c92ec63edc73680ef01d25e644c9842b0866066470692cd1fe607ac8758ded27f65d34bdf96b7080138b6a139293135238b403b806f28f6268c4c987f91fe60e249a780ef07fa5c647008e5523e612e47db4e2da84e4a4c10389a9131a049c88c838929925d8c73680ef132638347f9816b259726a41c490a303d64b2c6f689632a9a1834bdf8e2d2a7e5b928e9cf8d00ee01bc99491d31345509e4d494272c3a5c9c1c494e701de5e64b8c89a329da38048d55427931a4a62949c20702d64b42b7ed64f2df939c625c96b6aceb217cb3a5223a4462662815c963205625ba9cbd4cb29ea5aaaa8cd4cb11be56f479b570b9ffe03c2af1c9ad0902578a75ad11910ca258c4b78463205740ac2875603a406081c71784af084e10bc9fd5205a57e03a2853c16b25a14746a65850b12c5583e16a92b72a9e1a5aabdc06f23aa428c7c6806f2cfe55ec4c9547b80de264c7c694f529994ff610393fca147428c4cd814328f55ac6b588fc8a92b268c2bb9494a4571d3491553c58d2a1a4c32d94c2a147029c85151258e524492af0d61d24a65e7cb6d89a3067658da851c13f21454a064c69280a38759b48e1509f930a427a851d0a32bc226a49e295352c1e47440bc817702ea05944c990a723ba26842aa8fd3240a47cca0e93ed0d26) (q (ReplayFast.packedGroup 6 0x2fc88a981123da01a472084b91f995186851902b272e10d44d0813f2b72268cb4a87232e8610b4212899928c226144d592412ebe265c36a923d2e421c143c492d8a47b428c4cc89970daa1d3439191f32e8604fc91e843513424adc05395b913465a54216843702f21bfc329865f2cfe264c8e0901d27d6435c499964d1e9a41248f097f10d2a08e4a8991b11f4d5d7e8158425085a10d44d090a30e4647ccba1813f2b72268cb4a9241130a26ac91e8999256e10dcbaf84c3262e4b64b998239047e59fc99196bf0d2e1c14a6197a8ad7f26648518435134204fcadc89a32d2a10b48e0901d0e4647ccba192b7014e10dc379865f13263e9c8d884a10d2a5afca6191eb218a54827d3c999085a10940f0911b0932114c86296bf1e964eb40808fa6a48326144d58999027e4adc85187030df258a44a396f72c6659fcb27957928063da492091c0a8c3266409f9397086a2684851872323e65d0c95b80a72b72268cb4a842d084a10dc81c979f2b56518492989332e96265c7f8904925b61a5cb2a95faae9726ac09f84351342428c39191f32e864adc05395b913465a542168425086e130cb2a95fb0d2e41247d591eb2e960d2c24c84912d225bbc4c991990f3e5db47af8ef31e9157ee95b90a30dfe59fcafd56558926586480f55fb8cbe264c0bc95fb1d2a417424c824d23a20fda81cc999027e428c3919743256e029cb0e87010e061be481c96f70d2e59fca3296552cd259344cb921524965412a09c985135640ac212842d20da409c09f95b9134610d44d0843721461c8c8f985550d2646c43c492d9282648b4b3b9114a97f1094216906d214610d44d0813f2b72268cb4a843723e6245ca5f89932dea15543cf86930d2e46c4824866f11be4f447cb859f1bbe3e3477496572706259a6efd027027e47040f291151bbe3dc2a5fc435134210b42128437214601bca5f97f5283a46c47b4947ea7a31094216906d204e428c21a89a1027e56e44d19695086e47cc349967f2a8a4d9c8d8922d222a0fdcb3b93d12495445609f90a3222a5fd4b7a506da14605e432f906d2ea5548686b9048acd32664b1996f713564b6c880929b221d417e21a89a12146156cbfd967f085a109482f9753140659a281cd7312dfe593cb7b505f886a2684851855b2ff659fc2168425204e4ccc94a91b120755d7e0a1820b210d4d36216941d248a114c9a65547a60e4354630926123ee551ac09d81323894e5e09f90a30e464e5c32b975f130a26a47db89ab0712587425c91852cda48f489689971e8e4b6c82f964f0daa48c438297fb26555d0e1c489a8aebf4e5c09f90a313523edc1c495b92c3a08e425c84b7225a268cbaf92db11e64384bcf96ab2e865b6c4d090392d2a54847f85397a1461c8c09f89a9071256e4bce89a3272e26147db912d135612e496d91852cda48f482f89971e8e462cb2786d50cf219bc918913d26565b14b3797fb0ba216f4826894b1fd659327f8c9970e9a24c4abc5397a14604fc4d483892f3a56e44d1979f24a6029c7db912d047212e425b92db2a424e5c8f88ff113425aacb1688ef2a313fc607790a32d2a54641fe96b7024e4d3c03796f4aa33265c85187232c5a54648f6904926563fc49c85397a14604fc4d483892f3a40acadc89a32f3e494c8968fb7047212e425b9521132e08fc39180a7272e46c410596192fc6603c8b15397a1465fec09f89a92b72268c1c493971342156cb3f81e120ba258cb168e82aa434614a9094f8a1330f9c2585045a25a26649e084c30992133425c84b71356409c8c6898520894db6bbc83f8a0bf12fc2608999214608e425c84b7231a409c9b88515276d59beb62966f10be2592a90d5ab13555c96b9295209c5b428c329865f1c594e5e09f939720bd54ae4d1979f0f3e15549b395451e6e3d04b2b952b26d938b633092c313263d3422f806f1ece5fd287bc9930cce15dc87b502ba1461c8c81550139c7248e2815c98d214640ac708813d2dc944deb279136a05740ac4c690a30da25b943cc917f04160b52815d02b0c72404c71654bd8b6a52f2a16c1e108be5d4a94cc16702f63d2a817c0a729e959be96d84c3246259bc826502b827e26a41c490132056428c32f899300de40bcbce9298a0574a644d4902b202638b41c486d120765e7294cd2991351477692984f312d54a6609f898d2532404c05391dd28595c2e99c824ca0571c8c8515013a02626a29dac96f24a6428c9da902aa13b4274b8553b5822a07349da502b92de494c88c81cd03be483411c902aa073266409f918d222a07349b85531aa62265a809d0a30e461b344c69013214640e405390990cae0e2436680e920ca48dc7e989a111d650aa81cd0392146426432b83892cbe23ac366898d21f618e4a9381d728764ad488c8fa510ba12d424f902aa56b428c05a8241132653ec892543ba14648d4a1d5039a1320e24b2f9039014e03a48519099014e195c47586cd20ca48dc7e9942b134140e6851898d25320fdc81c8345134142661c4965f2146426495a80a7132653bc07480ef1342012421b8fe32a7a01dca9c91192a0a4b149b25539a9960efc8b64fe393423f8c05386cd131a4a641fb83fd2a724044102968aaa73263494c95390c1a48048b655399326428c4d095390cce23ac366898d22324d3c7c680772d6e1afc4d194951ebe) (ReplayFast.packedGroup 6 0x38e44d681a9090638c424489ab233a4144906913f1f755e4e0668999131e379c4b4979324a64174a3581e5036e06a4ac2941d1bf2404c2574e09a2a6263c851975d132e45fc05390e92c9e38241c491f3086e109421680e920ca1a5434981790cc2197ca6189931f7601bc74a4e098ea2593c4cb8f0922a6263cbae917f21d20e2427680ef1f3212e4991528b86f60e0c3a8964f22a6263cbae917f24c64aec7a34f09a2a6263c318968aa98b494c94789669ecb428c7b291b122a6263c105973120213d968a9898f1eca1b24bfe94c50f3240448bf82d4ac4701bcb118992a98b5cc48514f65a146245c48a9153131e3d948f98435086e10b44d094c52ce23c2437e86f5299a4a2c4cc8e090f3259a44cb97e727d607948dc950eacd30e24b34528b9f2e10d44d0842d084a454c851933325165fd4a7a905d08c6119481f89932a1e167c8da4e09a2a618c485189151eca47cc21a84371e121bf4a6686f51f2e263ca629671134210b448b90e91332382489d91191cd23e04b3497e727d60794231950e9f03428c1c1837b1cb23e0483297832cc95f9e49889332fcd38268a98631214624547b291f3086a10dc78486fd299a3e5c4c794c52ce22684216961d21d2265cb9396690706137489d91191cd24c8c7a38e0922e959a637a86fd122a59a49e486969e13454c4c790a3298a59c47b28435134210b4212843723e624548ea8f0927561e64b4e9039204e4ccc945910923720e2c4d5950f124e583a81cd0a322a6263c7b291f3086e10d44d0891520713c26b9890a2a36b46d4784911ea2eb44148ba9408a98b531438190a2a99b26847c6807700de268c4c988590fee15543cf94cd0d2e4d4c99f88df1da25232af3d17f01d203cc1c184dd20024c8c4cc875124c553168bf8f65086a2684216842522a64754a6289970e9a2664999942d2fd2417423184652bce268c9299750a98b3d9421a89a1298a0e2c8ea842d084a5bdcb2784cd13324ccc2329115134553167b28435134247548a994c5251710b4212843523e64cccbfa8465207e4a2c4c954c59332593c1c496f6ae8705ecbfa4f65ac3a3edab3fc0771346237ca3d51d5a14601bc8ea967ea1d3454c87491b104163d92874d0e922a65d0c41e94c5134138b67ec8f371c595316a629570a1d3454cba1883d134210d41c5979cae87454c31c90a32ff6263c815974323e610d4212842d246a26842ad967f0bba43a48458e1f2ce25bfc3cc902f2ed651344d187f72cea5a54bf6942920a6264cbfa89993026265c843951b263e26ac8dc940120a1387e85191532e8610d44d0855b21d2422c31c97fb0bba48d4b3f917f1c3e1c1482f8707133244dc4cb50e9a362082c7b2508ba14624548a986392ff65d0c21a89a10ab6177491a842d084a10dc8f9898f211659c48a986392146263cb7f89152ff626842ad967f20565dacb4e86972a9e3da4a75902f289a268c46f87f72852259c4c9929921d15a7638090a2a117428c21a89a12cfe10b421b91f322fe387c34b870b132e033ca6190c52166085c4cc4e1fa2fe10b4212817920da26643a687512c9e265c9a680cf218a387c8985743a2a65d0c8d8820b1ec95d0e8a98639131e5d0c84597fd2a4d5d0e09f915320565d0c25a846309520fd49cd5743ae86454c4c7902b2d3a55c44d0940b205e552c4b1540ba2a618e485197fb0ab61774b3f898f275645fca058705205e4ce4383896312d258344cb905d24a61cbca3581e1133255ae0bb97e8a817454c4c786392146404432f89932816258c82e956aa81740bc8a95137819e44daba1d61d1f6d531681584632ba626a2ab8d153205626a421a95711346531482e95d2a2a726a4851872322a65d0c4ae895b076e502cbb9813f071256e44d083f713460d2c8d791ef26521e74b78843724015bc685186572de1502eba1915312b626144d584b5027e0edc1c483f7069656e4bb984630a1e502c250957aa2a7428c391813f2e860edc1c483f722a6128425a93c0a2a75d0c25a8e7722a6428c95c9743076e04fcadc89a3235e43dc05388f307120fdc1a5977313421b24b4a951f30021afc75a8ecd1e8a475a87bd743027e56e44d188f32ee626841c490a3122a258473b91ef2de31b24a8f98010d7e3b347a2cf451e99454eba184b52e86118c8a9813f076e0e241fb834b2b72268c1fe977313424ae4851850f1f6e47cc21b96f1132655ec87b96f50aaa1e7c7cb91190d2e4cfc7c695b4a1ef428cb4880a728be03bcb7a967f1cba5c5aabdc9a3134247ccb7889930f3e56bc2aa8ef32af607940f08e9f1c3250728a9d743027e56e44d1977313424ae485197fb096a454c87b80a51c161c1499c8fda9c17428c91a83892f39454eba190a32ff612d41db84630a1e0e24bb989a10ab659fc0f281e11d3e3864a0e93c0a573428c391813f2e860edc1c483f7066a0d2423190a32572197c9619295132646c410181c522a6029409390a91c1637b490380e89fb3118c85192b91fb24b0a9cbd6b701dd5d0e4d497430d92428c391939723e610d421b89a1246e0e2409f92b6ab8b26643a686d52b895d0e4d490a30e464e5c8f98435086e109421689a1027e5d0cadc89a32d2a029c95b9461204e417c83697210d2e46c48fe8993282660444cb94bf0cde54aac08d0a31346268481391fd2dea029c09f80ef1f62)))) (q (q (ReplayFast.packedGroup 6 0x263c7848f651c621b24bf59193263e504403b89a29c63416c4cb9153131e428c78496711eca029c874902b261a01dc03080691fb212a425789a31c7256f491c8e331c5e120c718848903d25e4c1c4950524a65e7c8f2850709d9541611a920caf27443c96d82351f7556f61c480eea0b7454c4c78f0920b646c41058fc2a0b7265c8a9898f1e1259c47b280a720b61b24bf587990c62464c88c931f29965044ade8968a0b7454c4c78f092ce23d94053902b261a416c21694bd133207840f297bd1c3250740df9793135624ac9cf83f12a095e4e81591531eca4c3482d842d2f7a263c7849671014e265c843932f07e2446282dd02b22a63d949868997131e3c24b3880a721d253d40f2905b2d0f2664b4381b5265e44ec1c4827b01d25e4c077505ba056454c7b2930d095e079471784a91c72263c7849671014e43a482d89a128ee0d1c91c8ded2276049c318973d2b5a5daca3297dea0b740ac8a98f65261a079482d81e1131e3c24b3880a729ea43a4b4589ab299e24ac4b7975d2f56268abaec9ab1c32454c4c790a32ce2029cbae86dd0d4e05d47d891012dea379abaed13d1ece05dc7a5568b83c256642574e0d837606c4a0e4f09827e3c2470681d71c1a1b24b458e0d1e125d743a6917f1eca029c8a9898f00ee53d44d188f327693836784975d0e9a45fc8518f65014e454c4c794f507123f6470681c52002483411c939aa003494c8004e0da056454c7848fd900de264cbae874d1332428c7b2930d0eae26ac05384af1c1a57e490b9599096e5c2a706d02b22a63c247ec8f65014e5d741c4930d0eae26ac87480e91c1a03ba7ecd0a300de264c32f80771fb2268a706c0a71bae0184b5e8e0d018a02ec8f6934e9e1304fc7845001a51e25a2784d75d2146029c8749153131e3c2432b86c920020e240749065034248dc34e91f31e5219bca5190e52cba4e6a800cf090d92428c800935b23e610d421b89a1256e48da9add0011e121b24bae875713561d344cc8f65014e43a48a9898f205603a4077968b1bae446489d92f302064d6cb5ec4a9095e37e4b5e535ba0ba14349ad50019e121b24bae874d1332029cb42913b2d17454c4c786312d153c26bae874d13321d5c8bf8f65014e43a48a9898f20564c3478491b1040e082c101820f202218c488c913b200253dc9798105252a37748f984352a164adc4d04ddd9356029c6ee86790cde4a1c0778dd7135a12042588e3706624dcc4d1913d23b93776a8f869d134241940788ddd2bc54a5607f81051356428c0bc865f252a06dc0d78287283a3bf46f58481096238dc9b94deb932626b46f5803105d642747a34f09a2a63d94bae874d133240ac9868757135607940f081b72a755d76bae8f0903ae3c248a9898f2eba5ff436489972146029c87494b91332588c074906520f65d74a5c86c92089588e8a986c9131e5ff4b4390110c62029c1c6838306f6588c4d054b99e12454c4c7975d2ffa1b2485189971eca029c874902b2c9e1d444d5838901d203bc83280c3019252e483dd1f3086e48daa5cc4ed2972268c25a907aa97352e482b4f09a1465d747849153131e5ff4364843723e648dc21a89a107124ada784d153131e5d74bfe86c92146265c7b280a721d23c241c480ef29da4464318820b2dc553b606680bf2b5a53b4b634f09a2a6263cbae97fd0d92265c7b280a721d23c24931899920024464a7a913b01de56b483c80ff019a3af2931d02b22a63d9498684af09525d7436489971e12263cbfe917f014e43a4b278751071213b44d5926301d203bc24194dd1bf2393c259934f20f6451abaec99722fe428c7b280a721d2454c4c7930d2eba46c4a1e820704164a2c0e881c500de264ca7a929529e21a4c8f98f9913320e2407780cd1c12096c9db920d231a494c4b484b320fd38268f9912c9f334044318899722fe593c3a88f991c1213b425c94dc9c13265c1c193231c124d7a945d1532eba46c4851898f04164044318820f0406081ca1e8f65261a265c05390e9251647cc212842d0942579c83286930d2a198432f906d2986264c4cc90c52c9e1d4406692672caa2164929971712d14a2e8a9975d2362263c10590110c6250f44cb80a721d24a2c4cc900101de0334a6b93c0a517454cbae91b1131e082c8088631014e593c945912ca61b4174232846326195d7609f975c9c5b50b40b2956a9c1308e4898575daeba1db47b280a722a6263c704899929ea38b47e091f3086a10dc4d094bd00ee5334970947aa97b10b421295932fd13f068159153131e3d9470480a7132e43a41c480ef0192030c7e08061297a26849e08345290d3f067048999132e0e2489684c91f8250b2704d0a30712454c704806f00ee264c4d1865f205e3f668f98435086e2684b4a94cca05f593c8964e098ea2593c8518f65014e43a44cb975d0eda0e24074906522fe454c4c78e0923e610dc216902f1fb21a5c9a6909b22ae4914bc296d2a69b265c7dd8219046a4d327ecc1791fb24c540f3934d1c4638747dd4e09ac9e44b2baec99722fe428c7b280a721d2454c4c7902b2eba3c24704899929ea53dc1c480e901de4194bc9806f1326197c82291f3086e1a4a822c99721d2454c4c7975d014e0e24077912d04b64112a5ed0a300de264c0348077133245fc0539153131e40ac8ea947b297a167c82e9637095e) (ReplayFast.packedGroup 6 0x49847b58ce91eda402c981956925d63844a6e8c5e9e873d0c4ca958926b23c2c39e8eab13323f5c8b48943128a4f7c9f086ab1d5a17da955c8632555496692e95ed1efe527c62b8bf1177a3d3cbd98bd517da401462992f725e24c2486e92f526164dec62792f925f647d467593cd2fca496493090d525ca3dac6748f6d26064bacaf28c5f26022f2a855c38922d64c8aaa6d153132a38441c4954caf93384431583891ff74e5c1fe515b817a03bab5ad4a9135a0d24b5a84aca4771c744cb978923d648e48cc834902920fe27f3d4cb10ca268c19d954d21960ffa97ecf8b18ae2d4c4ca955b24ba57b47bf8bf1219a314c97b92f12612437497e930b19de4f3c5de8bd317da4dec62792f925f647d4bf28fe71342179c2ef923b22b63fec7b5900f25ca317caa397c91e9d55564cc9153132a58744cb8fbb2fae5e6c4d589852aaa24aca4990ab22c95c268a98995131a5c22aa8c3f909224ebaa54c335090212b27acd153132a263c7ac4fa987ee0ffc0a49323078e48e2728d3a7148a4042bf2cceb2fc955564cc87511332454c4ca8985292624ac9d390ab8bfe4e7a915d153132a18ac9155189931a4042bebd7d7132d51b64cc89ab204e51b48c490bb21553c26784899529fa0e24aaa8e5123e65e647d494a89ca33c244ca8e5102965542bb8d05d11d623a4bb855518da21c7478489952aaa5d148bf8e510e9a2664a7e838905aa156c4d095510aa2264c020980b28d21a6ca92905d11d623a44d196411f52425c16d9455085249eaa92c6d10e3a3c244ca974522fe15444c989ab2a4a5974a6282432336125c9b954698da21c741c494690d06597481d939ab01715440ba8992aaab53f44d58f09132a1c74368955507125dfca2f980b206a2684aa694692cba5842aaac38920ca1c74368977f145e5554bcc912f134212e4b84943f13460cdcac34e51a9fa1c7436890a9202238443189065071203a40758e513017517c1a289a0a9fb1b4438e94fd3016264ca9a90a3132a05e49f280ad215e41f44d5898d0eae5e94ba2963104863844b0e84b907125c2407789a306764182c05d80b0caa508a83ed4fd02f21b4438e953527ca428c4ca90af131a090cb0e84b92e12268c83e896310ba5dfcab0507d91ca51a4a1186950caa231483e89a0a7cb428c4ca871d0da2027c4c6824b044226643a697a52e8a38441c4955eaa6b194c3309422a9fb1b4438e94fcacc3421447489a311d659844728a4f20ba05acb0f81e900ca54d442e895127ca5acc71581ad035247ac3a695c7271d54d603989931f1a05ac84291532cc20e24b2080ef2a6a4b14baa93572e625acc05f89972b8e1c64afc57bfaf7e26b41ea83f8ad670e24ab096b309720eb4bf75535acc2590403989931f1a05ac8a983892a6a092caaf84b9096e468c99c82832332558480e92532dfa18c486d93ad1ec217b47a383a32b0e0c449de564180e6264c3159640a7cb0e24a65885d2a9a0ff4af4831507b25b0cbdf93e5006a4d8aab0c38923325584b594f1f9d0e3c7c256546ba2fe1d5c3a8946b132d5c7eb8f91309e673ccc99f537f8dbe4dfa718d0650bb203a27b2c6d52ce35cc43825787a2fe5e1a7d4c5510ab6264c4d080411f515e6e264979aa0b745fc14e93a8a2a7428c39191529e13428c39191539352454c4c78f0920b646c41058fc2a0b7454c4c78f0920b65facb388f651c620b5405390e920564c34037807700c23f6425484af132638e4719953d13420e3475d505b9eca3c2482d8e3122a6263c8519671014e43a4815930d00de01dc03080691fb253d425484af2586264c1a58e392eda0e2407480ef1bae493c4d68e331c5e07a4a82816502ee5a02927d0a320b63d947848e312056454c986806100d23f6425784a91c72029c03b898f2ce243a4a7a92c300de264c1a5838901de53c492792e11eaa384c06391930d9e47544d094ef237e1b5c337938ca37f46fcade8f252721475685191d52cfe1bdcb3d524fa472099471784ed047e07a2970c9a31f1a4b843d6924ea37f01dc4d1913d1e9a46fc7a0896eab7b01dc4d18679230244f48df576d93461b54bb6870529e216d4ade95bf03d238bc91c9471134256ccb4a82832fce468c12654718daa0e340749471018e5fc4b4792310cde4b6c89e8f9109d956ce2da86d513425a543cf97e71e5e56ca718d05b22a6263c8518f092ce23d9405390e91c62195c36497eb0f3218c48c99119227639a44cc968501d24194add84372d3647c4a6b55bba46e1a748f995bb23a24e6a734ce6929965fac85186572ce2029c36a827d21863c3c4b1965d077e0ef44d18e5920ca57cca8e96951f7938c682d9153131e3c24b388f65014e43a4815930d1c6207840f28e192b0a5a1cb488999297a06a40da84af1c724bcc318932f2ed60fd414d80e901de4abc8968df91bae3a14bca52f387124bcc07480ef1bf23e7ab48c1e503c23864ac2834b2ce2029c85186d52d2205ac38289930b3e16b42da94f1227637f4adf96732b9a12bc7588f49134247cca0e86791de63da43d292a8ad0f40ac8a98f65261a07944c78f092ce2029ca7a90e92d0e3d947848e312056428c8a9930d20b607940f08e192b0a263cb3880a70daa05d438289930b5a0fc488c4e31a146454c7b2930d2585416e8a9898f1e12416c8d8820b1f85416e82d899722a6)) (q (ReplayFast.packedGroup 6 0x46744b994572262468cbcf977b0712532c42e89a30a3a3c5a9d3c997274e45fc8ce875128ae44c44cc977b0a024c8a746d23b1d1a45fcb7f4e8d932e130c25a9153132a5874746901924a6468cbcf8389299621744d18f1786760ffa746c4b70972265c261966722620f2499156678432599a91dd153132a384431583892746468c91d823701de3a344cb82511e2d3a3674689ab0972454c4ca862b1c2248ec11983890472557c8cc84b72746468c9298e2f0e3a5f4c9df917f2d9a12fca36523ba2a626543188e8d13564e8c8d192531c5e18ac1c48e11097248ec9fe9627013e46641fc849526e65bbc72b9618ac4f26ac1c480ef0496589c9df96191ffe5344919912b132e5bf41e494dca9a303bca688ffaa7fb48ec9fe84b522a626543188e8d13565534b0e93a312c639244d188ef1c2218ac79b961f2346494c82e8e2f071212e40bc823b2b3238c40778fab230a401c4cb97c924653eae8f984a10d32542c8308fab23d548ee9fe84b7096a454c4ca86311d1a26acaa6961d2746258c708862b1e6e587c8d1925320ba38bc1c484b92ba62684a2f923b047e08ec0b2959901de43b4b768e5d23e60f2480a523b9c2212d48a989950c6218ac746954d2c3a4e8c4b18f372c3e468c929905d13560e2425c84b703c207a46f2923b217643b4b7684d9084a46641ec901f27f6027c8ad96b4a477587425a9153132a4e8c4b1905d2a9a07a40f08de51c2218c43158e8d1e6e587c4d594a9096e38bc1c484b9035e38740d981a7133248ecbe993bf22fe55529fec4b7096a454c4ca86311d1a26acaa6961d2746258c72489a31c2218ac79b961f20ba38bc1c484b9206e05ac9fe84372c06480c10395f113425e5c87697f91c463c0c81496f5036206944cc824b2476036486293bea4671c74be99233277d392670884b522a62654318862b1d1a5534b0e93a312c63cdcb0f91a324a6417471789ab071212e4ab0976f1c92027c07794dd1c0a38044cb871d2fa65864895561fa0ba26ac1c484b509725874b8489a32ac20cec724809f22b60fe4ab394dd07b2265c78480432406081c0b583892cc2587c4cc806503525efa717c7790eda46c4aa684b522a626543188e8d135618ac1c48e11097212dcb0e93a312c6468c79b905d121e494cbb789a32e4623bc71783492b825bb424892172b32266489694d9a5b6130c7bc89970e6e5364ae356edadda12baae0c9ab29520e2470884b9079246641ec83cf2546456c71894dd132e37c425791f309b2407cae0960a9be3120cacc89ad03c237940f44e2fa0ba52a41c483f72cee0fe4ab395d92c6e5ef42568e6323320f647068e2f1be24a8c8ad89acaedf52a41c4956106765eb404f915b07f25764256806500da0f64bb7554d896a454c4ca86311c2218ac25c8e8d1356587487089a32ac2027c1c480ef1c0a380472494dd132e3844a94833b0e3a5f4caa697eb22fe40048954e8da2a62654318862b0712384425c8e8d1dce54a419d909f132e4e5c07780bf20c14e5e8a989951c223b9ca94909f132e3a34318838909724e5c9918faf25454e5e1d1930e9f5f454c4ca862b015a3b9c4c986591c220e2489480eb1df22664a94909f132e085c2669105032612d41c4961d274644b47d789629dcf3a3477392531df226648a989950c6218ac1c48e11097212dc9cb909f132e085c9b8833b261e11941fc95670746537499192a32a6213341e883cd055644146ec912d29761094aa95371a2a6265425c862b0c620e24708823b29ba0e8c98753979332454c4ca86310c560e2470884b9096e46c436897ad2f56275419d842507f240a4813823b04664e5c9b84e8d896a3b9c494892724a63be48a989950c6218ac1c48e11097212dcb0e89a310ca5c244b1905d11de5f6c746817902ea08ec11989931c6215cc82089970eae427c38e904923621a5cae991f313424fa43cf8ed52a8941064ca89930ae60e240778999017e41841a5834513423b7c3cf90411de647cc89684c92f1e5c1a746c4b51dce268c8a989950c625874870886512c6494c77c89990c560e2470884b9096e3a348d8820f213e265c10b92f5084a1284813975307f20fdc9b88de32d6e39bc899981727b64f0a97ac999132e085c25a9153132a587487088650c560e2470884b725ea44b44cc84c9204e5d4c9068f8d29b25e3a97ac999132e085c8a98995097212dc97a84cd099245a47da52f5871244b2746c4b52c3a5c2482e8389096e40a421284af1d1a44b2bedc4b522a62654b0e970910ca258c82e90e11df2266425b8437040e12bcbed8e8d242141064c9899529363d248209386a747454c4ca886522e2268a773c4b52c3a468cbcf917113453be625a961d292656ac8b889a2a44f01cc913517186765532a25c9950ae6512a771cee3132a45c483b974f1dfe3be2771c9951dc63b9c2ca96069df326543d887b722e63be49ac93a31ef9403e2dd85bd20ed41c646f90709f1732c47c58c5725fe4bc49848b251a2a268c5e5871d23ee4c949d492f90c5e19cc80757e5935645fc3a694472576466297cd3a91c2240d2821c43720854bde7a584531cf53dfe5a9925d2bda3dfca4f8c5717e22ef45e98bed200a314c97b92f126124dec62792f925f647d4bf28cef21ba4bd498593cf07122c9486483c92332573c7a792592f66551cb0992e725ca) (q (ReplayFast.packedGroup 6 0x478a8d1ce8d131a468c7e48f112f56268a788c4b51d1a26144d58389225a130c4cb871d0d92454c4ca898f131a415cb2792db2cda12e4b0e907111e6259492994d91e22196c9ff86bf2f561cf439a8f43270e48c4708862b1f2e4cac0778e3120c2542c1a58f1b2651415ea6588651346415c7e2932c9f933a344c289ab071244b426189970e3a12d47468389225a593c4c289ab09864b6c4c69153132a5874bd589a310ca41c447989650d9223cc8a9899510ca3f24708862b206e264c32c86bf0e7a1cd49c38f9729365c6c0774fc991e62654432974926b23e5c39e8fc90d7d468e7468985135626340ee9599095d43664ca885321b148ee746898d131e26144d59153132a12e425b8f8d2476468c2bc85711346415cb1e8389132605a419d966d22d644b47a3969f1f8a003c18b9392a34712dc25a9153132a3a344c68985135648ec82e8f8d2c3a5eb422989a310ca259492991a32b4e42ec7a59573097e5c028d1cf8d096a454c4ca8e8d131a5eb44d18573132605d40f5961d096e26144d5923b20ba21944b28e231c3a38948d195552fb602b4bc057db932e4c7cbeb5555896a12dc7469153132a26347c697ad134615cc4c9817503d6468c7128e232c3a26144d5923b20ba21944b295552fb6265c502838922595f6e8a989950ae6264c0569780aaab12d425b8e8d22a626544c68f8d2f5a268c2b9899302ea07ac8d181b31c3a3894711961d130a26ac91d905d10ca2594aaa80ad2f0315cc7c6899904965e04ae389a12d2a59341c4912ca34706cc70e8e23133245fc3bb874d2aa948ee876932d13460594afa4e8d9d1a052c91d4e27a33a26acb3389970e9a389a91dc3892c3a12d48a9899524765af44b1905d1e6e468cbed8e8d096e3794aff8f852fb2081421b95d313460cd41a482d513424384477917f29065204901954f132e05ac74d871d2bea06949ab95892eb63e5cab4824aad7b532c42e88652d793796b0e84b522a62654746923b1bca46c416a9483132e54a43b88a3f2fb612dc4b191a320ba5204ae989a128be55fc4d188ef2e46553c9ab95891f2e38cc19a83492ad2591434b936723e63d7487684af225a3e7496d93992722405c82a94751dbd55a616a89952c3a08cc99c8f012ad241dc4c9929d01d200c4b054e33a0ba58dc8f993ed0d2e07a4b2292a79c465612abfd61d096a454c4ca896320ba3a3491d82d52906265cbed833b2f5a55fc2568f8d254e59044c98e332b123e5c2d7929d01d203bc6eb94bb090238f4243910d07f1379674684b522a62654b0e8de50e3a265ca41820b247d520e98f94832f3e532c42e96bda61e268a6f2d7db1d1a1e648bf820b247d5f6e746923b096a587470887870f021dd49d1896323463cdc1c497db04164174ae982d513424c7ca2f89971d9219bcaa793251e421a4a764c6952a3e47cc992912d25b63b22bedd61d096a454c4ca923b2746258c82e8e8d1c2212dcaff97d9040a10dc4d182d521c2480cbed816b1d3626ac0f081a5054e379401a96bca4773a3425a9153132a5874b8489a324763844318862b07125e94b2e905d11ba45c48d1833b07ee559c1fc83a320ca4744a7e940500865df2a02ce8d096a454c4ca91712346587491d86311c22597446e862b07125c244d187810eea5e9482e88e50676559c83283f707464744a7e9405263e05ac10283f9097212dc1ea83cd13563d1c77c932b1332567481493e91ece4e443378f4ca3a312e44cb94dd263e08dca9892a2aefb5014102816b006a5df28b8c4b52c3a48ecb84917113455976b0e84b51d1a454c4ca97092cba268abd2c4b524765874b8489a322e245b291dce8d041648ec25a9153132a5e944cb8e8d2c3a5c244d191d1290648fe0a582d4a3a3532c42e838902964c3ab2ed61d2cba4744a355499a2fe46644d58757233a1d44a4c923f225548ee25a9153132a48ecb2e961d23a23a34b8489a328d721741c4814b261d48ee746961d096a5c244d19153132a48ec92991a3299621741c4814b261d48ee91d875113321d5c4cb919d22fe12dca35920d2f3606dca0e8389225948ee91d8e8d096a23748bf84b913563c244cb84c32db6468c929912125764662b6dc9ab096a237491d8f091d1a45fcb0e97091346454c4ca885d132e130c25c814b2576558291dce8d22fe052ca024e8d896a3a344d5923b2dfe1d5c8bf919d2db60e247dd8751133212dcb0e8dff13465e7c929920d204e3a2c8964dff9d1a26ac91d84b522a62654b7f919d22fe1d5cb6d8fbb22621d444cc84b9096e587419d8dff1f5221744b191a320ba494c906912b204e3a6c74584b12dca54c4a3a916929653ea64d596ff0eae265c0668fa89bff5b6c91d8e8d13565bfc3ab917f25753ea64d596ff0eae1d444cc8997071245fc7a3972d074606d40d48fa8adb712d48a9899524763a344d596ff0ea21d5c4cb919d22fe12e425b961d09b61364266979b241a5cb49db92532db63d1c6ff91a32f3e3d6c431885313463d2419d9153132a2174a6589ab07fe21c489f96e323621b44b1b56e393565bfc3ab905d132e5b8ca129617120a12c2746d23b1d1a39448d884b9096e5bfc36486d122fe1d5c3a689992bc251b425f9764abc312d425b96db09fe578482e953b084a40a2746c4b7097212d491d899709863a349d39153132a5874b7f916522fe) (ReplayFast.packedGroup 6 0xf3c1e496e720ad55664cb9549188e10d467789a1086e2f2c929958b12ca2f8c47788f32ab22ff4a3a913524b25aa4a884eaf932e26ac8f5978923324c8c75783fe9d3b10dc5e589ab219208647359667283a494c74f8e9d049e25945f18d03176623cc5f697b317fa401492d50ab886a33bc6308c4721ba497c9858b53132a556c92e95ed086e2f2c7fb8b25132e55247a78fef17a62fccbf08c5725fe4bc498493cf0942136426f89ab219235bc25a84b9096e58748b590ab1bee38a415c9105046e08cc10c8e6b0436093c07780ed283a494c28d8e9f1e8e2ecc6fd83ff17c64dd4bd994cb17da376c9738965200a400c6298c4f25da4c1c97d92e523ea3dac8a0831911e64702882c9ab132e12dc25c84d9094242ac6fb82b91c5231848d88435134210dc26f91f316a6265488296ef10ca5b9c1258f97015a4d5c2b98992adcf58740bc823b01da51d483289930d321e7cb7394c2addf12844d590ab188e556c92e95ed086e2f2c7fb8b252a923d3c7f78bd317e65f8462b92ff25e24c2424d8493236210d467789a123e643246b78d172dde027c07780ed049637ec8328dd902f2385ca9b8699283a530c0ea8bfd28ea472cc0a8ff5132601347ee8f750f4a013c00a93d7135a3f2c17f939caddf12844d590ab22d610d46778c4721ba497c98593cf092643246b7956123323d1c6fd83ff2dde4dd4a658de12b162f8c5f6900518a64bb497d91f522823dac9729307189e4dec5fe81d51c4f52b4125558b9d3e3874a0e4df7932e26acb339130a2df3a3491d84a12362136426f8999131e26144d59153132a12e425b916f134645ac6fb958b0c56082c9d4922b1c4e265c9919130ab1712d4746898f130a26ac91d84d9092645bc4d18df7275e0f6425c919907aa0f3c26f958b24a612848b591b1086e47cc4cc84b72c3a5f9495192bb04164ea497c8e11274638c433c972122b603bc4b296d102f24054790820329764fac8e04df79d1a263c25084df130a26ac8b5849b236210d44d0843723e6454c4ca84b91c525114708862b07f2559ca2f96772e4246641ec8df702f24a8caaf915b246e197cbdf89931c1a489a8b7c4b51d1a48ec2508493236210dc26c84df23e626644c789851356454c4ca84b92c3a2194838916f22fe5114708862b07f259dcb9083c9233205e495194dd2abe4cac72686f32fe145be8a9899510ca41c48d889ab2b164ebc929919912ca082c477916f13564ebc8cc97e52576412497c516fa4564aea91dc389247646c474689851356266489684c32c9e265c8b7820b0e3a4ea28b7ce8d130a26ac89684c31332593c96d916f2476263c4c69153132a3844315877f0bfa4c144d1833b14064db2982c9971f1a26642bc85731326280c107820302ea02b4899930503c6571c0748dd724624eb406394d4a2df48ec74684b5130a26ac4c78999131a454c4ca961d22de468cb248389225a4b6c261964f21023844315877f27464db41a5833b068a268c4d09071290a4266b4a9578a90b268c4cb91b128be52144c98ff3040e23bc8248ec8a90b268c4cb80ad2266571c12594852e363de47a487a911de4ca2840ce8d130a26ac1c4912d09862664b27923b132e1c748d8820b27515926501923aa0af4a8c12551a383a608ec11f8e8d131a26144d59153132a12dc8d1905722fe593c3a696492c7e420484c912ca34721944d1833b2b3212c282bc389047646c425a8e8d130a26acb0e912d0986265c82b871d04164ea282bd12d02f246c44c6898f130a26ac8a989951c2218ac3bf80e926da065c832833b068a1a4c34e89a3134219bc8389324a2df48ec74684b5130a26ac4c7966d133226348a98995097258747b18853126617ac86c8f4712ca4e1c708862b0efe1dcc04f905d25220e248c286f7225a557c0748e3126da265c0bc8197067612548b789a2a4773a3425a89851356263cb368999131a454c4ca84b92c3a48ec1c4912d0986593c4cb905723463b947708f6312664364ab28f4712ca3844315905d2abe566425751a39d1a26344c289ab071255cc25b91a302ca565487651a3933248ec8d184b522a63a344c7898d130a26ac1c4912d0986265cb279573096e587492b8f4b2fba1c7492b899520ae2664bd589a320e2130c4cb92db2ff22594a6c96b913420d14827851f07f238449ab93591f2e1cdc91891871d42069406e9740ad731e7446196b926d24e2c99c87372c8a4e1abfcd2572f56268c261899725b65fe44cc905d129258dc47784af03d20d247bc851f0a423c0c0d995c7034a57dc070803501b217b49bb8df0afbb12dc25a8e8d131a26144d5899924760e24ab991a324ae3d2c7ae961d22a626544c7912d20ae5eac4d1907117fa130c62f89972c9e4b6caad8c831b7236bcb4b90c91ade2d4c38e97dd20ba23bcae984af2aae41247bc9579134214849c895c7188e403c7cb9357247e1e147c557dd8986265c38e9153132a415c4cc89a320e23454b27896529b25f741a5834526521e744d057dd8986317c6418b53132a2664aad925d2bda2f2c7fb97dd1fbe497c4cb91f7177a2f4c5f990cd18b24bfc97892ef0e3a593c96d90c91ade12ac28f852107f238449ab93590bbe1cf439b8be524624e2c5f68ea50ce64dec62a92ed25f63dcc750923f19624ea48fa86cf0d021a24675943526d24f343d68f539ea6))))) (q (q (q (ReplayFast.packedGroup 6 0x2f4c5f997e11fbe497c5fe90cd18b24bfc97892ef096e26144d5916f084a4bdc0b281e903662f945f6937b18aa4bb497d8f73279e58744c784df09b21d3438e96b1228a12b42928e0d03c23e341e483d51cf236e46d79697219235bc25c83e305aa32c48fa976f1a2a605c1e193d51fa2340c9748f6b25ca4c1c6278c470daa5b7cafc8f52aedf3a344c689851356263c8a9899509725904bb75145932e10d44d0899907f20ffc70894cb228a07840f4970503663e5cae3824b2bf24e3c2d989932fce5ebcb4a89a2a28b41742469144ad6312d4746898d247649444cb871d13321d348b7842509b226144d59153132a12e425b961d2d62390c82e8499091a119497b89a3044a21948cc9145a28a2592721d339252208cc11c8997086a268421284d909be47cc4cc89ab097212dcb0e8e4303d2388ca0e90bb25ba39ec0df936f28be0cec9d691991346178caaf900f1fca41dab58d339046e48ec92889970e3a26643a684df0d923c3cb588e1102964ea2b58c435134210dc8f9945f2d625c82928d16f2476136426f84b51d1a26344c789851356454c4ca84b9096e58749288233043239acb33941d2176494c7499083095a3f9c19d968312c94946746898d24764944364921922de137c4c289ab131e12e486c97d72f120ae499180c923d612642468eaea3d712e44d591eb23325e24beb84df295237c475796ed069213f4a9d960a9be312446f8814920c14366746923b24a21b248b784d909be263c4c289ab097243640619323019257a41e48491091a12041fc81491be14366746898d247649443648785243245bc26c84df131e26144d59153132a12dc13982b705724364248848d2176120429297bd2bb20fe41ff97051c1a05247cb89ad284a16b4a248e7ca1b348ec26c921904e612d4746898d24a21dbc8b78435134210944cc89851356454c4ca84b9096e587486c92f7095a059482e8465134621944b2925326de0f3c1e4919925465094ae396f52d2a003c9dd93b30bda56c286cce8d0ede1e1425a898d247610dc36786c7147e45bc21a89a109be47cc4cc898f130a26ac8a989952c3a0cec24c89a32e463f9c83890d926ae3e5cb228ee307d65bb4929896511de412434b855b20ca03b2771c9a128be3b8c0775251a43245bc25a8e8d247610dc26c84df23e626644c289ab22a6265425c961d24a20cec24889a310ca41c4ac5922b2fca399caf4827305465e1c97c8e1120925c8489993e2abd326ac131932307924eba733d2512b163a344c6923b0922126490c916f09be263c4c289ab097247acbeb978923325e1c99196ed1c22399caf4558b896a454c4ca8e8d131a0cec4d18865247612441a48335093248648b78985135612e4b0e871d23d65f5cbc4919905724c8c06496ed24a613f44b2941d11e60594b055251a4323a3491d84df130a26ac4c784b9096e494438e872323d65e2475790612176035c0b2824aa4a3486491d84df1d1a26144d5898f097249448f597d72f1241847089786a4a33a344c289ab131e26648b79219245648ec26c84df09721d34928978704c638441fc967701de0f249515251a47e09cc9d480bf1c224182915d153132a18acbc397d7247e48aa90cd16f096a454c5a989951332556c92e95ed1d1a263491d843717963fdc21a8cef1342109426c84df23e6320c6dc8daf130a4864928898f135643246cd8d6f097212dcac589a31a2e0cec8b594311c3a1b2499b9323293e2fc48ab93c51fbe2ed43c187290e3a1c8c5de8cb1164a31848988c4717a63d3c92f82b70572315c5f697b326164bfc80292e725e2314c801930925da313c9e792fb260e47d49728f6b218e537c70b818b049654dc95181492ced4f168d493c51326156c83280ad01d9455e8ab909b08a239ea70ec46525ee3874aec546f8d3651bc0bc8993015a092aac5d16f096a3a3491d8985135612dcb0e958b2d82311cb738cb1054648fab60d23b086a268421b91f3096e0904391969529865b0436497110d355b0625a8e8d247610d44d09153132a5bd4391823f0482261426c961d096e45bcac596c110ca109426f89ab22363e34033805f2dbe3a6c80f936f056e097c1ea95d501d9562e8a9899510ca10d44d0843723e6494cac5896520ba23bc47994c3233e07a44c981790aaa1a5c3bd8698adcf454c4ca886522de3a3491d842509b226144d584b72dce18ac394944b1d36264c80f8175015a5e1c12586c929c65b7ab73c4b522a62654432916f1d1a263491d8435134210dc5e584d909be2664aad8c831b7226146d79697243249444c78d6f135612e425b961d2dce3a6c80f936f04be0f3c1ea83c9254653740768e111bea432c6ec9787232a417436496c517fa114c706968d17c63dfa74dd16f1d1a48ec21a89a1086e47cc4c289ab096e123485d8e9b02ca426c0f486c923521a6c4c980ad2e215b9e8a9899510ca47cc4c289ab0efe1dec39196e7091a42ec74d81651c4e07a2b73d6e7135545be25a915316a626544cc955b24ba57b4746898d247610dc5e58ff7086a33bc4d084d909be47cc6418db9130a36bcb4b898f135643246b784b9096e58748d88493094245bc3bf87830e521c743918cb1164a265c6308c472a9243747a7925f1fde4c2c5e98bf32fc2315c97f92f126124f3c85589a31a2a219474e8eaf2ab25b9e80f936f04be) (ReplayFast.packedGroup 6 0x45bc91d9153132a12e425b90272ffe5d4c82d946d052e17b4b7681651cf6268c23293b30676381a9d9d0192dfa13649d482c92f55381e8cc97791c0e426c9d94e7b932a21948c29358aef3410c34d91f32ef244b2b76cf5d1d1a26344c289ab2ae659b425b8f4b2dda114c1f58e7aaea73d74746898d130a26acab9966d096e46c4ba996ed07d64bdaba9d1b1096a3a344c289ab2ae65ffc91d84b7204e59b48a98995097258740b286c92ea640a48fd8f8d20ba268c432896526ae4d6439f8f972bd616ccadb4f5d9d1a26144d59573247612dc7ae89a306761194b3b8f4b09fe39eab3bce8d1eba268c4c7833b097226144d583f9233259dcb5395732ffe48ec25b902722a62654b5e966d22de58740b2955f0482571c26194dd225a590491a9752ab8f26544cb95c70b4603bc99594d11c0640f49d9874d0cf65a3aae3c705272a571c085903caabf2654125955f1f2e466cb2093571326558cba94f5d896a3a344c289ab2ae65ffc91d84b7204e454c4ca96bd2cda12e4b0e8f5d079246648048165230a4d5c9ac8f97021656dc81e85a30b6641c439f94dd2dd62594b4c8996a0133d7425a8e8d130a26acab997ff22a62654b5e966d22de48ec25c84b721763d2c27f8453201239ec19d8e609cf759b474689851356263473d94452b2139864cb89ab09fe4664ab9902722a62654b0e834b068a2684730817513263b7ca2f911d0f3e57ac93f951f0e9a1ce478086891de5398627f9153132a46149ac8e61021623cc14b94451ce93d7625a8e8d131a26144d595732ffe59b48b7923b131e454c25c84b72c3a0fe41a5833b068a26847ae8f4b09fe5bb27aed027132a5af47ae8165230a4d5c9ac8f971cc256dc82e88f3227a4b1481488bd28be46c434951859f1a15e4ba956ed935642ecb768f4aafff59b491d8e8d131a26144d584b9096e087c11090bb1e96466427f96ed88a64dcca2296ecacdb45bc91d8e8d131e26144d584b9096e38443c29721071259b4ab997ff07fa409c8c2821f044242ec7a591c31e8e114c73293b8a30b48ec25b8e8d130a26ac4c79153132a0e24ab9916f0f0a3844bff83f90676268c1a289a12e4244b496d91852cda1dcc25c8e311f2e02b4a2f90f89c63409c4cb862b1c2238c407794d12a3e092c81e95c71eca48c4b8d80c129b642d281ed03d276d547e0b581652a3e542c7a5866f1ed24c92bffce8d131e454c4ca862b071245bc70887852e4244b44c289ab2ae659b491d84b9096e0f248cc85130a464a8c11094d1204e0a5a8b7d23b1d1a263c4c289ab22a6265425c84b702f245bc708862b0f0a1dcc9d183892ae65ffc1e783c923324a8ca6e82212abe4cac07789970de648c49c68e0325b63cc4896867b1c9a3da481393b328395ffe4d583892ae605e44ca84b5097212dcb0e83f907fa0d2c19d833506920d144d189a12ffe590c056899320ce1e7c82e88f311be40a410384a128be19548c2913d264a3ccc7645643ac86268c0bc8995049603bc37997112ea6409c7c693871cc2417447788df2052480c32993252dea3934101903500be3cc491c8f789cc3268c4b2932924a61cfc3cd95eaafff26ac11b821f044203bc85d97ff1e96398427f8f4726e6399413a8453277145be0bc923b1d1a263c4c289ab22a612e425b83892ae645bc8cc94ad043e42ec7a584ff26e6511482d86c91ce952b68cc83892ae605e4b2194a72ea65d244d1833b07fe532ca569710ac8705e47cb9642a94f3e344ca970526ae529c1ff516f9d1a26144d583892ae605e491d9153096e088404f824b0dfe45bc8d8820b2752195ca2292512fca593c89657e5896e454c7468985135648ec8b781790442027c12586ff071255cc25c84d909265f94b589250a2df05e4110809f04961bfc1c49573132a5ac4a16902908ca3e348a2c9a310ca4d5ab58c6592e22028c4c95251aea6409c7c693b70216455291dd23b23e610dc21a89a124a2265c38e96b1228a1b248d4899322de02b4b88516fa47645143649251132e1c744cc874d22de5c847089759247e4ea28a2d23b086e49444cb871d086a26848f99153132a45141a5833b134657d40bc8175132615549908ff2abeb587425a9153132a3a348a2833b134621944cc9071247612641a596b1086e49444cb871d22de10d44d091f3096e07a4afa93eb1f2e09049ab8e110f0a51bcb90947527c641229f5d153132a268c43289970e3a26643a695c704964a44b4a904927d64074b478f0112924eb475c95091e914516b5884b51d1a263491d9251132e1c744cc874d22de10d44d0842509b2137c4c789851356454c4ca84b9096e587497b8165228a4664712905d08ca268c43290712d8a027cae3824b2dea5a5400790492d1e3c0480790b52656030470893bb0bda442a9fdc99328fa4d5a712c4b51d1a263c25c8985135658748a98995131a48ec26f84d922de49444cc89970e9a1c74b5884b7084a4bdc0b29145233207a40d98e2512964e3c04f95c69c4b12dc74684b5131a26144d5916f2476109497b816503d238949fd8e0d03c23e344c784b92c3a454c4ca84df09b249444cc89970e9a1c74b58914523320f641ea955b07ee38446f9935726b226b47cb85ed017a4eeaaadc4b51d1a263491d843519de494462f8c8322a62d4c4ca89992ab64974af6843717963fdc4cb91f7177a)) (q (ReplayFast.packedGroup 6 0x5c8c3cc55c5886a26a2b8ac20b05a949f6ae989a1265a15548f98696a897265423289a310ca512c0ba8992aaf3085c8955097a0ba119471a8962a7734aac9dc570b841648fab94d2db25465ca42e791272e1648c2b28c3891351488e3709222a6db0e2419d936d09d9511e1bd84c109d94dce4d59373288e13ccb2851a9a54642baa61d4c3216550367cb80ef2acf55cc93b5631a2a626544c696312e8a559a7a0cf4128194cf6832803d267944064cc875d22013b0e7618994acc7598c4cd50758d9241d29a5d25312d13cbe4cd874d277d5f9ebf38996a7f7029c9fd4f0d9e1a3cbaa44c06f29115d0eba1942cab47568c4d44efd9dfa26aa867d3dd219d44e622b9138acc74f74b3152b39c324aca6f4d3dd1bd15d169ee9744ac4b454cb1251f982960b529dcc5c90b9a4e52bfdc5a32ff553a64c0898d29d15feebfd8994a67705ec99d56e982ee12dc12153af93564ebc9b984bf2dd142ee25b8177230546268c4899aad770e14b5d5075a7ba42a2a44cf8d00e652244d14ebf9e923afc8aa4f079e0e3c2c83a4e819346238c74057ff9f1a15c40f050f59336052c87a537f90ca23bc4b15633871258ca8a5ce1122954f76b1f89a89d8b3b14785873127b94a36b1f89a8a7f726547cb80ad27f53b0e4cc8ec32c0e214c7a44ec393323b0c946927f26fd45ae01d816d0349594e21b9652a1430ebc1d290a0a5634ce412453a99c22052c9d4563787fe27b41fd55d1aba258dc2318962a22f05d40399116acc71d44b315489a9122652834c3892c7e55cc4c2898f1f6e39dc8f089ab23e610d4212842d25b64c5c26089a1132e41a495889a308ca0cec8b592a3049a5ffc3b7964f1332409c10f8221283a42ec7a384ff277247e41d6934b13260c4c8d49096afff55cc1c4833b22d64a8c12697ff2af22662bffc389067645ac232963f043e5ffc11090bb295e5a941058e11275155e6ab9824d267258fc918824308ca265c1c492912a2655e433089152bf249f44c980ed2e2a46c436497aeaaf3265c9c586792af2571486b922723f6264c8d89242a56355cc7db8435134247844c289ab09824c5c96d898f071258fc958833b22d64a8c121824d2d2a5bd499c91f91e8e3e1c110941d13323da4b278f78a5632194ab98fb7086a26844c289ab262e478496d8e77085a10948f9963f256202b4121824d2d2a4ce4bc1905d08a6280cb35821f1332593c7f895791e1e4e3cb448e94af0755ccb1f8e771f6e47cc8f092db130a26ac98b843513424ac4056824d2672090cb4a8865132e10b42129783231619bc33c9049227a3da4b35821f1c462664ae281e303d2593c7f88f8d23625c949c7518b8d361dbc9c55783a672265c4c289ab22a61bfcbc1918b271626643b9902723815e0e32986ff2d2a21948a98679209244f47b4966b043e388c4cc978323824fdc2ef862f1fd14ac64cb915313265bd4b0d85550f3e0924b7090f92672188c31787850ee619949c58673256141a621a89a123e605e40ba81652b32264ca0e85551ed2114c349869723624124256834b067641a2a44d27f291147064ca974910ca53948e052b19346219434a92b10cf219dc8c0913d23de4dac3f98f7caf4f0ebc1d289ab23325e9c7a34e75885a39d4a0e5213a0ba118c909552daf36265a8c4c6d123115c3eb6492acac7f0e24b1f95732e1e1ca438e87232a5a265c4d596ff25795c3eb8789c91326029c4ca8f97214605e4ab994c71f6e4a8c21a83a313425bcc4d154c78e3a4f9c4cb50a3aae65c3ca9689ab0e46428c4ca872907121c744cb817513260594b1f8179298e47849f38fb7086a114c4d085552dfe3e5c95190f913460cec91d56ff848e467412d80ef1c22052cb7f523b86064682a96c71d2a59531eab9970f298e3d2c91d871d132d531e73f8fb6ac7f58fc4c289aaac7f58fc261871d132d58feab991e0adc3265443296e0ae1f5c3c8a989951b7255cc6d791e11f6e4b6cb1f8bcb0e521c743918a3f164a265c623824304924f9c98b9183283e531c12d82591f2e02cc0569339263a4a8c4d589991906525c8628bb31326523c9c7898524ca443c76c83cb25be268c68a88650ae656ac90996fb2dba4d5c78e86b11b3635bc31795a30f022ff4216941d1f4232c4aab92fca5bf0e241d1833b25be0ffc0a58f58ac7f55cc73b570fae1e1c744cb570f8e4655cc8578249283e02ccab991e11f6e576c1d2970f283948eeab984c923c144e682e8459227155ceab9923b2c7e085c38e8996ac7f58fcab9923b1d1a26144d584b90e3a1c8c4cb824b055e130c04f915d2332140480c563f9d1a55cc91d8985135612e425b823f04761c744cb82af098658fc7fe915caae70e2491d84b7096a3a344c289ab2ae63d7427f8f4b043e281c929966d22a6265425c961d204e05948b789a310ca461473d896526ae41744798f97205256dc8d8820b0b664ea4a608733276d45be25b8e8d131a26144d5957324763d7427f8f4b02ca409c10f8a072cda45bc4c784b906761194bff90432ef2381c28c909b276e12b4beb820b0e9a4ea2821c465067612dc4d5957309fe3d2c0b29027140e12d4929961d07fe532c4b29043225a563c9d7512d8a22124c8965043867611948219637095a07b4ae9921723e601ccb0a89a0afff46c4364921709593d767ae8e8d131a26144d595732cda) (q (ReplayFast.packedGroup 6 0x4a6c8bf93351352245477597fb0c564cccb7089a327ba39fc7b48e731cf21164760865f0aa253ec87989a1106a0cec93e8f1f234e41248d0899729965c4c9ca899928e655e2a7dd3330aa2197c99a961d07164f74a7d92ac9d834cd44d4838b2c3a10dc9e053359352454c94d978d266a41d4ba290972ff618ac99996e113464f7473f90f3134220d441d95f91d825eb299ad15325364cccbc693dd1cfe18ac4d49097266a59acabe5335a2a64a6cba297fb0c565b844d193dd21e6268441a883b2bf23b04bd65333a5364f74315899326661e64364933525365d0c31593332ff63bacb0388352d122682b03d1531332581c4a78ec2ae874a6c315899327ba4ccc3cc86c907164a6c99a961d0c565fec8a293dd1cfe3a24ba15335a53618acbfd978d228a4f7473f909726694cce94d899307164f7473f97fb0c5626a48a296bd13324cccb0e979d1d1248d4ba15333a53618acbfd978d228a26a49ee8e7f212e05d48c5923503c15af64d4838b2c9e55cc95e5145a2a64a6c7c6807322895e3694d978d210e41d2bc6d78d25364f7431584631cfe5fecb5e865f132638d68a9929b02f24fbc0f0935700e638d288ed1532536445c9f789a310ca4d5ab5ed153253618ac84396e527ba4eac85489a908c639fcb5e96df1f1a5c8cbd689a2ad7b4a6c23197fb27ba532c4b0850f0e0a4fd443283892446268cb5e833b2c8e038c8d292b3238139fe94d91b1041642a2830c3af20c14e1eab991e0a10f26a48a9929b210e55cc231820b270e47cc99187870da239fc88e842d086a1b24a72816502ea264c999850f1342052c1c483b3075e268cb7095af281e3e5ca06834b048e38148305333a34e0d2cad7833b1345447694d966b135139fe94d8e7f2cd626a273fd15326461e1c3648463270e082c73f8999223a4d5c7c69333084a26a288ed29b210e44749c38e7f133249d47cb92772302091c7b18221135250747b783af02965c9c7a3511daae626a273fce7f2ae626a273fd1532536421c99186d10f0e1b2423193870416539473f8175132644742f5918126ae3e34b9197bd0676268a8c0d29b210e082c23193230d921e1ca72817513260e2c3c49181270e4a347cb92772936091c4d48ef51dee4ce421a9231134220cc95e814b253d53968a9824303c23e5ca725087a70e421c21689a8a10f454c94d93230da21e1c36484630416421c8dc91ff233e3e344c985ad2f1a0594b8293570a1e2194a5291a6a10f5e3484389a922a64a6c99187870d92118c9c3820b1d3e507470c81e11f1a59ac9ab4e9fa2a64a6c99186d10f0e118c1058e791d3e541c28794cb26ae5c8c19d89a2a10f4a6c84389ab26461e1c364918108c64e1c10585ad132626a4212902729124a640ba929b13324c8c9c38435134216b44c990870f121b3c36387870d92460423191f304160784bdb8f8d13464e7c8b98389029647bc9e4974f1de24c7c867539fa2a64e7c4aa9358a53306fc0d9941ca9134a6c4cc85ad132616cc2ce90b524fe522449c81e1273e06fc94c5087af1a26a484383892579421e0a59086a9174a6c8139333233e522cb825087a5b64c8c36886c92302118c946820b2e2a421c88485150a4243448898997202e143cae687090cf2268484c83b31345426694d89992d2a426489e96f51fe23d0490e8f3f27014c8e9c393232e3e26a41c492bd21ce3844b8a8fb92352148c25183f8a3534a6c7dc91a91352439c70897150f1618acb8f8389257a4b6c9c389ab2d364444130927901d644a46f4569ba5364e1c8c0971f13520e2495e90e71c221e2c8d48fb913564b6c9468997202e5a6c763891511ca51ac4b7569bae2a26a4a7584a32d3653f27dcd29b235246044d490e71c225c543c5862b2e3e4c8c1c492bd25b63a242319387251a082c7dc969b085a4c444d089a32dea44cc13090d32536265c4d196f527465a547bc9027233e195cab685791d013de64d5899713321b547bc9100a1a74a6cb8a8261132e4b6c869910921a2444c38492912a2546a694d90e70f1618ac708971f230226a49918389257a3a24231938723e64a34105929f132e46a44d5969b085a5c8481a8179296e19e4814899912564e3a8d4d29b21ce18ac4d4971f23024c8c1c492bd0f16384494f8997270e47cc94684c121a646a4b9492a3033a545a873d29b230226a49468799131a41a2b8fd57313514c8e94d9181251a18c44c78798a7e74fd49f9928f132e4c8cb8f90e6a3df052cb8a5181a4e25c2a7f4c0ad215d4e1e8c589a8a8a7052cb8a538f933205e4a5b8243049207a4056933913264e3c3329452af73454c94d8f9725465ee49c353f78daa091aa64d0d3074a532294fd2db07125c2c266826101de4a8c1d283fd07964a7a8e0d57304995c968a9929b27ba59c43cc972326ad462eab98fb69d2b55cc93a5631a53651ac4b15819aae613b294dd15313293de69c58f7925366062763c9811d8d53f69ee86d129fa4194b185153a2a6266c10591531336050c8a9935cad1326a421a83852f393c3e9fd8242acd7052cbc1c3892d795a961d196a49f0f130c4d45075a0ea266a921d28d0f3151ae4d494cb10ca51ac4d15745931a4f7436890a904165d148bf923eaca326349ee86d121525d148bf970aa24f4f74893965129f5489e8c1824926724e2a86bc995210a5c54315917f2dbe) (ReplayFast.packedGroup 6 0x3a2421697e8a4870e244d45213ad921becb9892132022490c105927123f1484eb6489a9122a1becb9887030df21c04b0e92131c5a2664b2791e09c5b26a436891b12e621c0c380961d1c5a3e348a2970526ae264cb30838923165a244d18e89085a268419d8465204e15548d284ad1d324682716d1b11c59484e8d889a9275659ac9ab8f8d24262664716c9a907123a247165213935259ac9ab8f8d0da246c44d491e12f5a59344d192132e495b264d496c9133641a46f7c98d13355b26b6489a920d237bab64c9811356263448b89a90df65cc438187012c3a39dc1c496c9257a4c6496d89972e564a6cb8590f5029649c486896070b8a44a2b95c14b2e554a6e4d4961d07124e6c2ad8435134159aeb35929aaf075e0c94d540da81a4a6a9bfd37f253544e689c929aa2a7454cb7054a7a2a6529a834d0692535484e909929aa297452c94d56f5adea4a6aaf5d5eb25355c16b82929aa0cf419c94d5723ae464a6a948d2912535586eb0d929aabf357e494d547da8fa4a6aa4dd49b253543e687c929aa16b42d494d566190ca4a6abffc85d253540de2b9929aa8d716cc94d57098c624a6ab28c60725355d262d0929aa9d316b494d55518bf64a6a8aad15322a94d668a99358a6af454c9ab4e77a53639dcaa8816b0712052ca7489992e92081484296512e1251ac4c690371346258ca49899320ba26acbff96612c4a02cc04f9560a9d34a6c73b97492aa208140b5814b210a53a4a35916d2c624174ace918a9cef587473b5749886e0814ba497ab13455d260b58437040a5d24708918b26b95d2694d915310ca10dc10296e12e924d5c4c98f8d267645ac88d8e9124215546843820521094aee8a99356a7ef4ce49fb5653a53618c419d89a310ca0d141a4834b132e26ac70893dd2ae6594c261838930324aec248842d2aa2407c1f083cf079246649a592a32e3a5b0cbe08fcd2bde4cf293ac99924ea3a1c8d39024a12f4a6c2319096a7bb4a6c4d4957327ba5ed431593ab224e0e2c83a89992c9e4af283ad29b2f6a41d4b7b93dd21521b448938e7f2536454c4d48e952ace55cc1c5862b1d124e6c21684351cea5fa44d0817902ea5d147c6915f106a20ec4298ebeaf6b26a48a9929b224e0e2c9ee8e7f0c5655cc0a597b50bae4d5c9ca8f8d2536052c1c58fb72c223a2421689a1106a20ec93f89992a4e564cbf45127a53626a431593dd224e512c4cc966313565b5c4cb9573262d512e94d89a90c564f74893918920ea4eac73f96f728965b2c93b89aaad974a6c89396f7135255cc9ee862b275645fcb65919d132e091c85d80db2a6244c4951979b2cc65cb293bd29b2ae649dc9ee862b29ca219495589a3132e5eb419d918303925762a72d15329ca4d5ca9d8f8d2b414aae94d94cb10ca4aac89185dca897454c94d96f71d2a55cc8bf862b20ba512c232845308be09248c189a3233a265c43294c51df9449e89395731351449e94d91271352052c91f93dd1cfe18acb3597450f3245fcb8a5745a536454c31586c902ea264c2d096e126ae268c7c697aca24f48fc3689126a47f4a6cb7b93dd1cfe18ac0a5923f25363c3c12180e52f6948feab989a8adef5bdc8bf93dd1cfe48fc94d91532e8a5874bc689a91cee4f7431597fb0712245c48a96f722fe4ccc73f90a92dca3b5c3678ea90bba27a47db96892f324af4216964f133247144cb96331356442c75c915527de1a5c10b94c29d734a6c4d592db2ff64f74999862b0bba5d1448b8eb920a64d047538eff1e9224a4a338edd23754d0694d978d2e8a245cbfd93dd266618ac2ee90531356442c4d496f72c9e266496d89a1122a45fc73f93412e9e4de41a589a321d612b4a21942f2376253cb209601075a085ca60912aa217454c82e84651346442cba78eb71d7248928e2d29b22a65fec9ee93330c561774bc69745122e5bdc73f870b238a4aac9dc86971e165b7c4b3905d27dd3aa6ba2855b2d122682ba2d15325365bdc8bf93332f1a4f7473f97fb0c56425cba296df272a258c4b4934b1f1a1af4398899927de0784382950502ea08d40bb9027132615442ee89e90e0e3aa2ba2d29b2f1a5d1484b93dd1cfe21944d1833b0952571491a89a8ab8b4a6cbc6886513465d1419d90972dee45fc99993dd1cfe5fec31584a92b8a26a44d0855b0bba27a4955929b132e0cec2548437085a5fecbd797ad13263e3432f95f92f8649f491194c2adef4a6c8a9978d0c564f743cc86c92dee5d1484b93ab1cfe26a4b3596df1f1a454c0a597ad21ae268ab7bd6f72c3a3edab7bd29b22a626a448b862b27ba4eac9998e7f2ff610d44d0855b0bba59ac9ca838902963ae4b7b92db1df6581c7a491091e0d3bee94d862b27ba4eac2de8efb132e266414c94529df74b6c2de8efb132e3e1c9415333a5364f7473f862b26664cd4739879927561b24bce929b22a618ac4d48eeb2ff65b844d1838b08ca10d42168425134220d441e960729160cec94b579da66a0e2cbce4e73a66a26a4b0e9333071639cc9e091f3086e197c36891249ce7454c94d8e7313525fec31593332dc2268c9ee8e7f08ca43cc4d097ab2bfa0cecb239235283a12b432f927d21365af43ab874d1356485c4cc56bda2a64a6c99997fb0c565b844d1883d067645fc99a961d0716265cb5e8999042e4f9c85980df017e5a949874e73a2a6)))) (q (q (ReplayFast.packedGroup 6 0x58ecaa195d900da51e44d580c7233a388491851539f2e53c49919783071258fcab991532e9253a407795a3134259c481b8999252226ac4c2875129263e8c49597b12c5223bc8ef92a527da090a948cf9707125d2407797831f86266499197b1270e265c4cc8f97264658fcab9874d27ee4a44a4d85c5272248c4824962926fd40deb38879f29d240dc7cb93232c3a58fcab982431d2a05e40ba93ed1f86091c9a986931da2085c8d889972a8a258cb148eb713565664a578e5b24913ade99c919d1d6e5c6ca4d55a3886a462a8a9cf9729e2454ab38d1f32315454e8a990371f2e55ccae196710f3e568c4d056719f2e59c40ba91e69f2f5874b1f8f97015a264c958817904625dfc8d886c90da241a40b2817724ea5e0cbd591532d5626842aa90f8af5746c4056899301663e5c4d1833b2f561194bd691a72a0e3c7c21a927d1f1a52744d086872342479c1d187a32f7257aa93ad77f0da24ac40bb816520d246c4118823d015a264c059809f1f2e58fcab98e1102965d5c8a993ab13460cec2329275234e5264b7e577fac7e4ac47e1977f02f25c82958c0ad132602cc04f8f97264658fcab992b123621b243688fc328fa45fc4d197ad2c8e119419d91fb254e3a1c813824913325cc4afc93a322aa59ac39693aaa7474e8cab09493135545fe9588fc3236245fc05689931f2e454c9cd96ab13414a9e232833b254e47ea958d17f1f8658fcbbf9721ac7e5c848c5517f815a264c32c8fc322fe55cc32f92b11442199432a963f275246c4368868d0d024fecb8593ab2746489c9c58f4da5b64782913d2271e9a3f0cab982492646460c4cc9387135646cc4958fa329263cac82e962926fa07a48819299095d489e7e1957325624c8cb1f8f372c524e2c91389991e7e4e1c8a153fb815a264c32c865f0caa1994510917f1f864ea43688681236255cc12492b126460e24b1f97572f064fecb558f0d1e9a3da479b96292716507c129941d30313c367b38f0d08a6117c84b8f4b2c5208649c54f0d934202b44c981e91c4656141a5833b134647843cf82531e193f0e4c69068a7534c8cb1f93a92ae65874bc18fc304165c2ca758f4d2a9e569434a54eb849253ac4b3905d03d209d4789517faae602b44c9865f049202cc04f917f1f264674b8589ab1e1e37bc3b99561134640dc1c497091c220fe41a5914b299658745108655264658fcb5d89a10f3e419c79c913d264a1a5433c96529e1f02cc7c980ad13263e5c8d8876d22a63c3c4d194cb2ffe0cecb1b5323871255cc991908702f247bc8d886c90eda118c94793fb2cb2078488e80b32ffe264c32f8f93294d47be8438179264645fc8f783892ae64a3c05680b31326197c6f782491f263844b84919d07f20ff49b989ab074a1244a2392a2a51f421c0bc932322fe0e2494789972f4e26643a8964f30325e14a0e821923815e9e10b91c0a51f421c0bc932322fe55cc3a68757251e26648e084632f4d421e991908713265abc808931123621b2423195d313421554b0d915313464cb4bd6964706763e344c9917f2ae64aec8f394cb0f4e143cb61928f27ea4fcca9691a4ac37118c991917f2ae63e5cb0d94e9048e05948ce89ab2a7656649fa924926e60f842875311a0224c8c8bf91ef1bdd4046991963f1c221db4b90918aad5f421c4c9932322fe47bcb0e963f2ae61b44b8785551bde26847089709068a5aba6f7d63f1bde4042843c0ad264645fcab98175238246744d58463270e265c3a6928f13325e9e28782212f4d4c8e1c4963f264646c436486d1210e118c83495d32756268470897092622268c9df972312a6517c0ba80ad1fd2467cb3891c12aa21bdc71190b71cea462aa2fce110712517cb1f95732dea43e47cb9551048e523c99c91e111de4f1ab91d3bf26461b4423190872c7e41a49d58e1107125c2498889a32e4646c4ae989a128be55cc89989932dea43e43cf8f972ca250349948247069649547029060a2674efc99186c90da2118c843963f20d24eac70883892e124c444d197232362574c4d093dd2ae605d40568fe92266467cb3891c12aa25944a3586f71c0a388cac2834b26521e749298e752315494e4cc90b724a65f9c850850ea77f55cc8f093230d0205e4843963f0da241a49d58e1107125c2498889a32362118cae989a12ae64b6c9df96f5215e4ac4124922701664e2c4cc94c92bb53c4e4cc8f1312624e3a9dfd2db26461a040bc90872c7e1b4483493ab1c224f741c480ad1fd244cc8e086f304b64e2a991d63f26464efc4c69068a08f411c9488f952461396e1a590669bdf37bc834561d886e462aab0ce112e125582b38d63f2ae6090c8e093392ce15aaeb848e112ae610d41a296bb2d56587472d94cb1cc61b4495195d120965b240b28242a7373e5c05689930aaa43e2b0ec435071a6062909d1b10416404291bc6c9246e5dfca2f5387aae64c5a9c8d39125b64e1a924c4ad249212aaa57c33b295d5b264d49731ae621becb6492132c3a39de4cd86c92021587690987032c3a39dc1c4939b2ad646c43649084aad71bec1c497990e021a4cab58435134155ae0a5945eab27564cab5942ca42726a448a96c92e621c0c37c961d2426266c860820b24e259ac9218e8927364af44cc842d2c9a500c0f581e502ca44e4a0e566b9f1a59ac9ab4e89841626a4ac992432736) (ReplayFast.packedGroup 4 0x4c9c4d096711f2e0e24074906501de05d499197832c3a58fcab98999048641fc8e09731246e265c10f909712c63cdc72686972c8e19bcaa289a29c9b198472690491ece1a548d89593205239d485f570fa9e2264c9ee96711f2e0e24074906502ea4c8cbc1961d2c7e55cc368970f206a5dc4797899920fe4934bd1577184165dc4bd14f2f8da258fcab98f2f262e265aa78cf972c3a58fcab994f122a6570cb8751539f2e0e248a980ef1f864f728a9d1531346119419d8f9729e24c8cbc183892c7e55cc7e193dd01d2375cac395c32d9225a4a4989ab26da47ccb7496470e7657e29b6c4a926da5c249095493a6463f0cbc18f9707124f740748dd72d92524cb2391f32315591e7e193232f063e5c1c493dd01d2375cb64934b08ca0cecb0e963f2dd21a4c8d886c92c8e12b474390292c76550c81381652eaa01b4a8290591c2a51e2b64c3892d925e64b745587a2a6268c7e1846506763e5cb0e94f126465e0c1c4963f1332561c4d5875129263e8c49597992c523c748ef8f35254a1a5434b91b10caa440c2565587a2a6268cab9958725b64782ac3c3890676561c4cc8f972c7e55cc82389970e9a4fda823d573262d4fde4cc899727ee411ab74c46506763e5cb0e963f2ae6090cb748e9502f24acc12386932672085c8d886c9295e)) (q (ReplayFast.packedGroup 3 0x53c4708963f029646247e1943d1cee570c9d59731212e574c4d092a702ea05940bb89932dea53a44d1833b2f5a3c7cb8291a0a54f574c4d097311f2e4c8cb1f91c12672467495395f91356268c4c996712cc23cdaae1c1792b86596412189932e62425c71a54f19f8653c44c9817526465e0c7cb961d071258fcab993dd01d24194993824323825cc4a67919d1e6e41fc9b097712e054c9ea78899327ba4c9c4d08f97071203a4832978313565c3c83f81751f2e4c8cab982432e6225a479b96710cc24e1c7a68ff0ace358fcb0e9671071255cc7cb8243246e1a5c34991b1222e268cb4a93872a4541fea78899327ba) (q (ReplayFast.packedGroup 2 0x570c84b90650d0e574c07689a10aaa264c0ba9117233e47040f089a31c46561499c919d1f1a4514b30979f07d626ac9a58f3726b25b3c9c38ec51e164e242e290b4aae753c40a58e112c7e3f0c9d5943d2eae46247cb95730486091c70d8177233a26ac9c39599132e49243a683eb275e2662ae1d5731f2e) (ReplayFast.packedGroup 1 0x566c4d4932329e23844b1f814b23123e5c1c48fc31bde4f74bab943d1cee4eac36395732e62)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2100000000000000100002000000000100020002000000001120200002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2100000000000000100002000000000100020002000000001120200002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2100000000000000100002000000000100020002000000001120200002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 45, 53, 56, 60, 97, 113, 128, 169, 188, 248, 253] 0x2100000000000000100002000000000100020002000000001120200002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ false
    have hv : Q7.OrbitH7.ext p d 12 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ false
    have hv : Q7.OrbitH7.ext p d 48 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 124 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 59 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
