import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e6394718c3)) (.fork (leaf 0xbe16c2b81f) (leaf 0x13de74282))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xd5da4346)) (leaf 0x13a26c4681d))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1622b41882d)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x10960b264)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xee5d5254)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xb6d66234)) (leaf 0x13623445883)) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x12163b272)) (leaf 0x1a233c64851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x114a27)) (.fork (leaf 0xea19431825) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xe25bd24e)) (leaf 0x14227c48821))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x17e2dc4f897)) (leaf 0xfe1dc2b837)) (.fork (.fork (leaf 0xb615429843) (leaf 0x113e2026a)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1322240c809)) (.fork (leaf 0xde1ac3382f) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x12f82e)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xc758723e)) (leaf 0x1aa2744a893)) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x130e5a27a)) (leaf 0x3d06e0d81aa34862094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(prev h 10 6 (by decide))⟩,(up h 78 [77, 70, 14] (by decide))⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(inc h 25 4 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(inc h 17 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(inc h 1 7 (by decide))⟩,(up h 69 [70, 65, 77] (by decide))⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 32 3 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 14 3 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 59 [63, 43, 27] (by decide))⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 28 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 6 5 (by decide))⟩,(up h 74 [73, 78, 106] (by decide))⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 36 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1d638c5586b)) (.fork (leaf 0xe619c32863) (leaf 0x145683286))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0xdcdb224a)) (leaf 0x17e27c4b88f))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0xf61ac2d84b)) (leaf 0xf21d432835)) (.fork (.fork (leaf 0x1a214427849) (leaf 0x10de14426)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x6604c)) (.fork (leaf 0x1d61ec3786b) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xce12423843) (leaf 0xf5de4258)) (leaf 0x1ea2e45a835))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0xbfd782ee)) (leaf 0x11018f)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x128e4a276)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xe75c7250)) (leaf 0x1d62bc558a3))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1ea3cc6a8d3)) (leaf 0x1021f43685d)) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x13783e)) (leaf 0x19e32c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x13e25c0f817)) (.fork (leaf 0xf61d439833) (leaf 0x153876))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x102dfe3fa)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xced96242)) (leaf 0x16e27c4b817)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1376674cc)) (leaf 0x1f23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(inc h 12 6 (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,(up h 58 [60, 50, 26] (by decide))⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 26 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 19 7 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(prev h 4 4 (by decide))⟩,(bitC h 6 1 1 (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 34 4 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 15 6 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 62 [64, 54, 46] (by decide))⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(prev h 23 5 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 8 6 (by decide))⟩,(up h 75 [79, 91, 11] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 38 5 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1021842f851) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0xd9dac248)) (leaf 0x1ba2f44e81d))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xba15426845)) (.fork (leaf 0xf21d439835) (leaf 0x2b7))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x133836)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x5)) (.fork (leaf 0xd219c32829) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xf1ddc256)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xbbd702de)) (leaf 0x10f18d)) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x125643274)) (leaf 0x1e234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xd219422825) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xe45c1380)) (leaf 0x10d1a7))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x17e2ec5b8b3)) (leaf 0x1021e42c839)) (.fork (.fork (leaf 0xb615c29813) (leaf 0x13683c)) (leaf 0x1a233c6388f)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xffdf83ee)) (leaf 0x17a2ec5589b))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xcad8e240)) (leaf 0x16e2644b893)) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x13466127c)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(inc h 11 7 (by decide))⟩,(up h 78 [94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 18 6 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(prev h 3 3 (by decide))⟩,(bitC h 5 1 1 (by decide))⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 33 4 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(prev h 14 7 (by decide))⟩,(bitC h 18 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 60 [64, 44, 28] (by decide))⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 22 6 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(inc h 7 5 (by decide))⟩,(up h 75 [76, 73, 91] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 37 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1fa3b4758cd)) (.fork (leaf 0xe61ac33863) (leaf 0x148689288))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xdfdb824c)) (leaf 0x3785f0a013e2684b01e))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0xee1cc33863)) (leaf 0xf21dc33857)) (.fork (.fork (leaf 0xc214426811) (leaf 0x110e1a268)) (leaf 0x19e3346584b)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x640a813024043084)) (.fork (leaf 0xfa1b43282d) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xfadee25c)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0xc357f2fc)) (leaf 0x340580a012223846010)) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x12ce52278)) (leaf 0x1ea35462895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ea3946a8b5)) (.fork (leaf 0xde1a433847) (leaf 0x149862))) (.fork (.fork (leaf 0x10ca17) (leaf 0xea5cd252)) (leaf 0x1d62ec5582b))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xb2d5e2ba)) (leaf 0x14624c41803)) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1388c0)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x14227c1081f)) (.fork (leaf 0xf61cc31833) (leaf 0x15587a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x105e04262)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0xd259d338)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x13ae6e280)) (leaf 0x1ba3344e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 13 5 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,(up h 59 [60, 51, 43] (by decide))⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 27 5 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 21 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(prev h 5 4 (by decide))⟩,(low h 72 [71, 70, 80, 88, 104, 8] (by decide))⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(inc h 35 5 (by decide))⟩,(up h 106 [98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 16 5 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(prev h 0 6 (by decide))⟩,(up h 65 [73, 81, 1] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 31 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 24 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(prev h 9 6 (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 39 5 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e63ac71863)) (.fork (leaf 0xbe15c2781f) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xd7da8248)) (leaf 0x17a2844e81d))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xee1cc1b833)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x10a60d264)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x110a1f)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xca12422843) (leaf 0x12b8a6)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0xb8d6a236)) (leaf 0x19a2744888d)) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x12363f272)) (leaf 0x1c2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ee3cc71873)) (.fork (leaf 0xda1a432845) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xe35bf37c)) (leaf 0x1ca2d4548a5))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x17a2ec568ab)) (leaf 0x1021e43b869)) (.fork (.fork (leaf 0xe615429843) (leaf 0x114e2226a)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0xba1340e80d)) (.fork (leaf 0xfe1bc3382f) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xfedf63ea)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x120810)) (leaf 0x16a2744c895)) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x13365f27c)) (leaf 0x1ee35c698c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 11 3 (by decide))⟩,(up h 78 [80, 94, 14] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 25 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(inc h 2 4 (by decide))⟩,(up h 70 [72, 78, 102] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 32 7 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(prev h 14 5 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 60 [59, 64, 52] (by decide))⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 28 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 22 4 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 74 [76, 78, 90] (by decide))⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 37 4 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1e23b4758cd)) (.fork (leaf 0xd619431843) (leaf 0x146685286))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x12689c)) (leaf 0x17e27c4781f))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0xf61cc2d853)) (leaf 0x1ea1d432855)) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1348b8)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x79072)) (.fork (leaf 0xda1ac2682d) (leaf 0x168eca592))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xf85e925a)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x11e80c)) (leaf 0x1a224447889)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x13c848)) (leaf 0x1ba3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x129822)) (leaf 0x1d62bc5588b))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xb0d5a2b2)) (leaf 0x1021fc3783f)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x11b62f26e)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x13a26c0e81b)) (.fork (leaf 0xf61dc39833) (leaf 0x154878))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x103e003fe)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0xd0d9a244)) (leaf 0x1b22644a889)) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1386694d0)) (leaf 0x1ba3546689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 79 [71, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,(up h 58 [50, 42, 122] (by decide))⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 20 5 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 72 [71, 68, 104] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(prev h 0 2 (by decide))⟩,(up h 63 [64, 55, 31] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 30 5 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 23 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(inc h 9 3 (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 38 7 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1021842c821) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xdbdb024a)) (leaf 0x14227c4b88f))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0xee19c2b847)) (.fork (leaf 0xea1cc32855) (leaf 0x2bf))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x10ce12422)) (leaf 0x3883906a0c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x4f01e)) (.fork (leaf 0xf21a433849) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xf3de0258)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xbdd742e6)) (leaf 0x15e27c4780f)) (.fork (.fork (leaf 0xc21642b849) (leaf 0x126e46274)) (leaf 0x1ae35469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ca1b432845) (leaf 0x14785e))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xe65c5250)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1be35c678c7)) (leaf 0xfe1ec3985b)) (.fork (.fork (leaf 0xe616c29843) (leaf 0x11762744c)) (leaf 0x1de3446784f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x13a2540e815)) (.fork (leaf 0x1021c437851) (leaf 0x152874))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x101dfc260)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x121892)) (leaf 0x16e27c4b893)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x13f84e)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(inc h 12 4 (by decide))⟩,(up h 79 [80, 75, 71] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 26 4 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 19 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(prev h 3 7 (by decide))⟩,(up h 71 [79, 87, 7] (by decide))⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 33 7 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 15 4 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 61 [63, 57, 45] (by decide))⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 29 4 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 23 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 75 [73, 79, 91] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e23bc758cf)) (.fork (leaf 0xe619c31823) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xe0dba24c)) (leaf 0x1822844f89d))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x2023fc4087f)) (leaf 0xee1cc33837)) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x111e1c268)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x12620c09803)) (.fork (leaf 0xe21bc3384f) (leaf 0x14f86e))) (.fork (.fork (leaf 0xb212422809) (leaf 0xfbdf03de)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x11f80e)) (leaf 0x13a2644a893)) (.fork (.fork (leaf 0xf61742d81b) (leaf 0x13d8ca)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1fe3dc798d7)) (.fork (leaf 0xee19c31827) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x12a8a4)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xb4d62234)) (leaf 0x15224444809)) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x11f637270)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0xea1941a825)) (.fork (leaf 0x1e61cc31853) (leaf 0x185703604))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x107607262)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0xd45a1246)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x13be70280)) (leaf 0x1be33c4f85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 13 7 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 59 [57, 51, 27] (by decide))⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 27 7 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 21 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 74 [73, 76, 78] (by decide))⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(pinD h 36 1 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(inc h 1 3 (by decide))⟩,(up h 68 [72, 84, 4] (by decide))⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 31 6 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(inc h 24 7 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(inc h 10 3 (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 39 7 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1be17c2d84f) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x124818)) (leaf 0x1422744a81d))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x720dc1a833)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1578fe))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x109e0c264)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xeedd63aa)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xb7d68236)) (leaf 0x19a2744688b)) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x12263d272)) (leaf 0x1e234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1ca19431845) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xe2dbe37a)) (leaf 0x1c62ac51883))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ee35c5b897)) (leaf 0x1ee1dc33857)) (.fork (.fork (leaf 0xb615429813) (leaf 0x11462126a)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x19222424809)) (.fork (leaf 0xde1ac2782f) (leaf 0x1508f0))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xfe5f525e)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xc7d8830e)) (leaf 0x16a25449815)) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x13e84c)) (leaf 0x1ee3646b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 78 [80, 74, 14] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 25 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 17 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(inc h 2 2 (by decide))⟩,(up h 70 [69, 78, 102] (by decide))⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 32 5 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(prev h 14 4 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 59 [51, 43, 123] (by decide))⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 28 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 22 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(prev h 6 6 (by decide))⟩,(up h 74 [73, 90, 10] (by decide))⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xce19431823) (leaf 0x145e84286))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xdd5b324a)) (leaf 0x17e27c4b81f))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0xb215c2a853)) (leaf 0xfa1d432835)) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x10e615428)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x6a054)) (.fork (leaf 0xfa1b435865) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xf75e725a)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0xc0d7a2f2)) (leaf 0x12223c46889)) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x129e4c276)) (leaf 0x1ba35469855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x390360680ca18822024) (leaf 0x148860))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xe7dc8250)) (leaf 0x1d62ec578ab))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1da3ac728e3)) (leaf 0x1021fc3d86f)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x11a62d26e)) (leaf 0x19e31c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x4207c0e81b)) (.fork (leaf 0x1e61d439853) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1035ff3fc)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x122814)) (leaf 0x114197)) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x137e684ce)) (leaf 0x1c23746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 12 7 (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,(up h 58 [62, 50, 26] (by decide))⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 26 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 20 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(prev h 4 6 (by decide))⟩,(up h 72 [71, 70, 68] (by decide))⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 34 6 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 15 7 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 63 [64, 61, 55] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 30 3 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(prev h 23 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(pinD h 9 0 (by decide))⟩,(bitC h 10 1 3 (by decide))⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 38 6 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1021842e851) (leaf 0x14267d284))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x12589a)) (leaf 0x14227c4d897))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xea1942a845)) (.fork (leaf 0xfa1d439855) (leaf 0x2bb))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x10c611266)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x7)) (.fork (leaf 0xe21a433849) (leaf 0x14c868))) (.fork (.fork (leaf 0xca15424845) (leaf 0x12c828)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xbcd722e2)) (leaf 0x19e27c4788b)) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x125e44274)) (leaf 0x1ae354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ca1a432825) (leaf 0x15069928c))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1288a0)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ba354668c5)) (leaf 0xfa1ec3985b)) (.fork (.fork (leaf 0xe615c29843) (leaf 0x116e2626c)) (leaf 0x1be3446784f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x7a0d40e815)) (.fork (leaf 0x1021c43786d) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x130830)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xcbd9031e)) (leaf 0x16e27c4c897)) (.fork (.fork (leaf 0xc21742d855) (leaf 0x134e6227c)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 26 3 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(prev h 3 5 (by decide))⟩,(up h 71 [69, 79, 103] (by decide))⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 33 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 61 [62, 57, 45] (by decide))⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 29 3 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(prev h 7 7 (by decide))⟩,(up h 75 [76, 79, 91] (by decide))⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 37 7 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1da3ac6686d)) (.fork (leaf 0xd619c31823) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xe05b924c)) (leaf 0x2f85009f1342584701e))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x2023e440879)) (leaf 0xfe1dc39857)) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x11161b268)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1da1b43284d) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xd212423809) (leaf 0xfb5ef3dc)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xc4581300)) (leaf 0x1a626c49883)) (.fork (.fork (leaf 0xf61742d853) (leaf 0x12de54278)) (leaf 0x3d06e0d81aa3104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1f23dc798b7)) (.fork (leaf 0xee1a433847) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xeb5cf252)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x11a804)) (leaf 0x18628c41803)) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x11e635270)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0xda19416825)) (.fork (leaf 0x1e61ec39853) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x106605262)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x123816)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x13b66f280)) (leaf 0x1be35c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 13 6 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 59 [57, 63, 43] (by decide))⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 27 6 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 21 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(prev h 5 6 (by decide))⟩,(up h 73 [77, 65, 105] (by decide))⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 35 7 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 16 7 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 65 [81, 97, 1] (by decide))⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 31 4 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 24 5 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 39 6 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ca38c62865)) (.fork (leaf 0xfe17c2b81f) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xd8daa248)) (leaf 0x13a2544681d))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1722dc1c837)) (.fork (leaf 0xf21d439865) (leaf 0x2b3))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x10ae0e264)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x2023fc778df)) (.fork (leaf 0xf21a433865) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xca13422843) (leaf 0xf0dda256)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0xb9d6c236)) (leaf 0x19a2744680d)) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x13a8c4)) (leaf 0x1a233464851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1e638c69873)) (.fork (leaf 0xea1a432825) (leaf 0x14685c))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xe3dc037e)) (leaf 0x16e2bc53827))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1de3ac578ab)) (leaf 0x1021e43a869)) (.fork (.fork (leaf 0xb615c29843) (leaf 0x11562326a)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xda1341680d)) (.fork (leaf 0x1de1bc3384f) (leaf 0x151872))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xff5f73ec)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xc9d8c240)) (leaf 0x1aa2d44e895)) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x133e6027c)) (leaf 0x1ee37c6b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(inc h 11 5 (by decide))⟩,(up h 78 [74, 70, 14] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 25 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 18 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(inc h 2 6 (by decide))⟩,(up h 70 [78, 102, 6] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(prev h 14 6 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 60 [58, 64, 52] (by decide))⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 28 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(prev h 22 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(inc h 7 3 (by decide))⟩,(up h 74 [78, 90, 106] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 37 5 (by decide))⟩,(up h 107 [111, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1da3ac728cd)) (.fork (leaf 0xe619431843) (leaf 0x144858))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xdf5b724c)) (leaf 0x3785f0a013e2584701e))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0xd219c32863)) (leaf 0xf21dc39867)) (.fork (.fork (leaf 0xc214426849) (leaf 0x110619268)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x610a212422843084)) (.fork (leaf 0xe21b43282d) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xf95eb25a)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0xc2d7e23c)) (leaf 0x1a228448889)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x12be50278)) (leaf 0x1ea3746a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1fa3d4728b5)) (.fork (leaf 0xde1a433863) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0xe95cb252)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xb1d5c2b6)) (leaf 0x12622c41803)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x11c63126e)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1e61dc39853) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1318b2)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0xd1d9c244)) (leaf 0x3605c0a01322584a018)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1408d0)) (leaf 0x1ba3544e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 13 4 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,(up h 59 [60, 57, 51] (by decide))⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 27 4 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 20 7 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(inc h 5 3 (by decide))⟩,(up h 72 [68, 80, 104] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 35 3 (by decide))⟩,(up h 106 [110, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(inc h 16 3 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(prev h 0 4 (by decide))⟩,(up h 65 [69, 73, 1] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 30 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(inc h 9 5 (by decide))⟩,(low h 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1de3ac5586b)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1438d6))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xdc5b124a)) (leaf 0x13e26c4b88f))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0xba16c2684b)) (leaf 0x1ea1d439865)) (.fork (.fork (leaf 0xa213c26811) (leaf 0x10d613424)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x5b036)) (.fork (leaf 0x1d21a432849) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xf4de2258)) (leaf 0x17a2e45a835))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x11d88a)) (leaf 0x19e2bc4780f)) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x13b8c6)) (leaf 0x1e635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ca1d432825) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xe6dc6250)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1da3ac668cb)) (leaf 0xf61cc3585b)) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x11862926c)) (leaf 0x1de33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1021c434851) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x1025fd3f8)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0xcdd94242)) (leaf 0x1ae2dc4b893)) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x136e6627e)) (leaf 0x1c23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(inc h 12 5 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,(up h 58 [57, 50, 122] (by decide))⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 26 5 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 19 5 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 71 [87, 103, 7] (by decide))⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 15 5 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 61 [57, 53, 45] (by decide))⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 29 6 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(prev h 23 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(inc h 8 4 (by decide))⟩,(up h 75 [73, 91, 107] (by decide))⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 38 4 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1de3ac678af)) (.fork (leaf 0xea1b432863) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x12781e)) (leaf 0x14227c4e821))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1da3345688d)) (leaf 0xee1cc2b837)) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x13583a)) (leaf 0x1a23346288d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x18620c21803)) (.fork (leaf 0xe21bc2782f) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xb214424809) (leaf 0xfcdf225c)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xc658523e)) (leaf 0x1aa2644a893)) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x12fe5827a)) (leaf 0x3706c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xed5d3254)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xb5d64234)) (leaf 0x1922a444809)) (.fork (.fork (leaf 0xee15c29817) (leaf 0x139842)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0xde19c17827)) (.fork (leaf 0x1e61cc29833) (leaf 0x1568fc))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x1328b4)) (leaf 0x2023045e8a1))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0xd55a3246)) (leaf 0x10f19b)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x141852)) (leaf 0x1d6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 59 [57, 43, 27] (by decide))⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 21 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(inc h 6 3 (by decide))⟩,(up h 74 [73, 76, 106] (by decide))⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(inc h 36 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 17 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 1 5 (by decide))⟩,(up h 68 [84, 100, 4] (by decide))⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(inc h 10 5 (by decide))⟩,(bitC h 12 1 1 (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e6394718a3)) (.fork (leaf 0xbe16c2781f) (leaf 0x13e675282))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xd65a5348)) (leaf 0x1ba2744d81d))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1622bc1882f)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x15787e))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x10960b414)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ee35c5b877)) (.fork (leaf 0x398370680ce18823026) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xee5d53a8)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x11b806)) (leaf 0x15623c45883)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x121e3c272)) (leaf 0x1c234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ca1d432863) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xe2dbe24e)) (leaf 0x15629c51883))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1be35c4f897)) (leaf 0xee19c2b837)) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x113e2043e)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x15222414809)) (.fork (leaf 0xfe1bc3582f) (leaf 0x150870))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x12f8ae)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xc758730c)) (leaf 0x1aa2d44a893)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x13165b27a)) (leaf 0x1be3646b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(prev h 10 7 (by decide))⟩,(up h 78 [77, 110, 14] (by decide))⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(prev h 25 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 17 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 69 [71, 65, 85] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 32 4 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(inc h 14 4 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 59 [51, 43, 27] (by decide))⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 28 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(prev h 6 5 (by decide))⟩,(up h 74 [73, 90, 106] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 36 7 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1d632c5586b)) (.fork (leaf 0xce19431843) (leaf 0x145683504))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xdcdb2362)) (leaf 0x13e25c4781f))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1a233c2884f)) (leaf 0xfa1d432855)) (.fork (.fork (leaf 0xc214427811) (leaf 0x10e615266)) (leaf 0x1ae31c61847)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x6704e)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x14d86a))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x12d82a)) (leaf 0x17a2d44a835))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0xc05792f0)) (leaf 0x11318f)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x12964b276)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xe75c738c)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ee3cc6b8d3)) (leaf 0x3f03e87a0e81b02e03c)) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x1378be)) (leaf 0x1de33c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xee15c1b817)) (.fork (leaf 0x1e61ec3a873) (leaf 0x1538f6))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1035ff260)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0xcf597242)) (leaf 0x32c3585b09e13025c43016)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x137e6827e)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 12 6 (by decide))⟩,(up h 79 [75, 71, 15] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,(up h 58 [62, 50, 42] (by decide))⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 26 7 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(prev h 4 5 (by decide))⟩,(bitC h 6 1 3 (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 34 5 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(prev h 15 6 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 62 [61, 58, 54, 46, 30, 126] (by decide))⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 23 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(inc h 8 7 (by decide))⟩,(low h 75 [76, 79, 67, 91, 107, 11] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 38 6 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1de3b4758ab)) (.fork (leaf 0x1021842e859) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x12581a)) (leaf 0x3705e0a013a2684a08c))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0xda19426845)) (.fork (leaf 0xfa1d439865) (leaf 0x2b9))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1338b6)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x85)) (.fork (leaf 0x1d21a433865) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xca13424845) (leaf 0xf25dd256)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xbc5712e0)) (leaf 0x19e27c4888f)) (.fork (.fork (leaf 0xf21642b855) (leaf 0x125643484)) (leaf 0x1a233448851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ca1a432845) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x128820)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ee3cc5b8b3)) (leaf 0x3e03c8760e81a02c038)) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1368bc)) (leaf 0x1de37c688cf)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0xde13c1780f)) (.fork (leaf 0x10c16f) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1005f93f0)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xcb58f240)) (leaf 0x1ae2644b893)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1346614c0)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 18 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(prev h 3 4 (by decide))⟩,(up h 71 [72, 79, 103] (by decide))⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 33 4 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(low h 60 [59, 58, 52, 44, 28, 124] (by decide))⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 22 7 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 7 6 (by decide))⟩,(up h 75 [76, 73, 107] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 37 6 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1da3ac668ad)) (.fork (leaf 0xd619c31843) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xdfdb836e)) (leaf 0x3785009f1342584701e))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x2023c440871)) (leaf 0xfe1dc39867)) (.fork (.fork (leaf 0xe214426811) (leaf 0x110e1a432)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0xda1942682d) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xb212423809) (leaf 0xfb5ef25c)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xc3d802fe)) (leaf 0x12e25449883)) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x12d653278)) (leaf 0x1ea35462855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1f23dc798d7)) (.fork (leaf 0xde1a433827) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xeadce252)) (leaf 0x15a2ac4682d))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xb355f2bc)) (leaf 0x18624c41803)) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x11de34270)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x7a0d416825)) (.fork (leaf 0x1e61ec39863) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x105e04406)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0xd2d9e33a)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x13ae6e4da)) (leaf 0x1fe37c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(prev h 13 5 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 59 [57, 63, 51] (by decide))⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 27 5 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 21 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(prev h 5 5 (by decide))⟩,(up h 73 [74, 75, 65] (by decide))⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(inc h 35 6 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 16 6 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(prev h 0 7 (by decide))⟩,(up h 65 [73, 97, 1] (by decide))⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 31 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 24 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(prev h 9 7 (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 39 5 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ea39471865)) (.fork (leaf 0x1be17c2b84f) (leaf 0x142854))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xd85a9248)) (leaf 0x1ba2844e81d))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1722d41c835)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x10a60d418)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0xe21a433865) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xf05d9256)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0xb956b236)) (leaf 0x19a2b44e88d)) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x13a844)) (leaf 0x1e2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1ca1b434865) (leaf 0x14d693524))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xe3dc024e)) (leaf 0x16e2bc548a7))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x17e2ec578ab)) (leaf 0x1021e43b839)) (.fork (.fork (leaf 0xe615429813) (leaf 0x114e22442)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x13a2340e80d)) (.fork (leaf 0xde19c2782f) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xff5f725e)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x120890)) (leaf 0x1aa2d44c895)) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x13365f4bc)) (leaf 0x1ee35c69857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 11 4 (by decide))⟩,(up h 78 [80, 110, 14] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 25 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 18 3 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(inc h 2 5 (by decide))⟩,(up h 70 [78, 86, 102] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 14 6 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 60 [59, 64, 28] (by decide))⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 28 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 22 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 74 [76, 90, 106] (by decide))⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 37 4 (by decide))⟩,(up h 107 [105, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1fa3b4758e5)) (.fork (leaf 0xd619431823) (leaf 0x146685508))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xdedb624c)) (leaf 0x3785f09f1342584701e))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x20238440861)) (leaf 0x1ea1d432835)) (.fork (.fork (leaf 0x1a214427811) (leaf 0x10fe18268)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x2102202402803004)) (.fork (leaf 0xe21b43284d) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xf8dea25a)) (leaf 0x1ee2fc5b897))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x11e88c)) (leaf 0x1a224446889)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x13c8c8)) (leaf 0x1b235462895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1298a2)) (leaf 0x1d62bc5582b))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xb155b2b4)) (leaf 0x3f83f87a0ec1b82f03e)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x11be3026e)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1e61ec3b873) (leaf 0x1548f8))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x131832)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0xd159b244)) (leaf 0x1b22844c889)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x140850)) (leaf 0x1ba3546685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 13 3 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,(up h 58 [50, 26, 122] (by decide))⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 27 3 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 20 6 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 72 [70, 68, 104] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(prev h 0 3 (by decide))⟩,(low h 63 [61, 59, 55, 47, 31, 127] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 30 6 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(inc h 9 4 (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1de3ac658ab)) (.fork (leaf 0x10218428821) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xdbdb035e)) (leaf 0x17e2844f88f))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0xa213c2684b)) (.fork (leaf 0xea1cc32835) (leaf 0x63e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x10d613266)) (leaf 0x10e1c5)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x5702e)) (.fork (leaf 0xf21a433829) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xf45e1258)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x11d80a)) (leaf 0x19e27c4780f)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x13b846)) (leaf 0x1e6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ca1d432845) (leaf 0x1478de))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xe65c5388)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1a233c668cb)) (leaf 0xfe1ec3585b)) (.fork (.fork (leaf 0xe616c29813) (leaf 0x117e2826c)) (leaf 0x1a233c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0xea1541a815)) (.fork (leaf 0x1021c437831) (leaf 0x1528f4))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x1025fd260)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0xcd593242)) (leaf 0x1ae27c4b893)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x13f8ce)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(prev h 12 4 (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(finish h)⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 26 5 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 19 4 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 71 [79, 103, 7] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(prev h 15 4 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 61 [63, 53, 45] (by decide))⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 29 5 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(inc h 23 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(inc h 8 3 (by decide))⟩,(up h 75 [73, 79, 107] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1c61cc33863) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0xe0dba372)) (leaf 0x1c22844f89d))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ba3344e88d)) (leaf 0x1ee1dc39867)) (.fork (.fork (leaf 0xae15429843) (leaf 0x111e1c436)) (leaf 0x1d633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x14620c11803)) (.fork (leaf 0xe21bc3382f) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xd212422809) (leaf 0xfc5f13e0)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x11f88e)) (leaf 0x16a2644a893)) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x12f65727a)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1fe3dc798b7)) (.fork (leaf 0xee1bc33847) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xecdd2254)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xb5563234)) (leaf 0x19226444809)) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x11fe38270)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x7e0dc17827)) (.fork (leaf 0x1e61cc31833) (leaf 0x15687c))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x10760740c)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0xd4da2246)) (leaf 0x3343684f09c1362484501a)) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x13be704de)) (leaf 0x1e63ac728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(prev h 13 7 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 59 [57, 51, 123] (by decide))⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 27 7 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 21 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 74 [73, 76, 90] (by decide))⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(inc h 36 3 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 17 3 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(inc h 1 4 (by decide))⟩,(up h 68 [76, 100, 4] (by decide))⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(inc h 31 7 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 24 7 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(inc h 10 4 (by decide))⟩,(low h 77 [78, 79, 73, 69, 109, 13] (by decide))⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(prev h 39 7 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e63ac718a3)) (.fork (leaf 0xfe17c2d81f) (leaf 0x13f677282))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x124898)) (leaf 0x1422744681d))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0xea1cc1a833)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x109e0c416)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x10ea1b)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x12b826)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xb8569236)) (leaf 0x19a2344580d)) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x122e3e272)) (leaf 0x1a233c48851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ee3cc718d3)) (.fork (leaf 0xea1b434865) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xe35bf24e)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x17e2ec4f89b)) (leaf 0x1ee1dc33837)) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x114621440)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x7a0b40e80d)) (.fork (leaf 0xfe1bc3384f) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xb613425843) (leaf 0xfedf625e)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xc8589310)) (leaf 0x1aa25449815)) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x13e8cc)) (leaf 0x1be35c69857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(prev h 25 5 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(inc h 2 3 (by decide))⟩,(up h 70 [69, 102, 6] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 32 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(inc h 14 5 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 59 [51, 27, 123] (by decide))⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 28 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 22 4 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(prev h 6 7 (by decide))⟩,(up h 74 [73, 106, 10] (by decide))⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 107 [105, 111, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1e23b4758e5)) (.fork (leaf 0xe61ac32863) (leaf 0x145e84506))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xdd5b3364)) (leaf 0x1be2fc4f88f))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xbe16c2b853)) (leaf 0xea1942a835)) (.fork (.fork (leaf 0xe214427811) (leaf 0x134838)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x6d05a)) (.fork (leaf 0xda1ac3282d) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xf7de825a)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0xc157b2f4)) (leaf 0x14224447889)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x12a64d276)) (leaf 0x1aa34c62855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1488e0))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xe7dc838e)) (leaf 0x1762bc5582b))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ea3cc728e3)) (leaf 0x1021fc3d83f)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x11ae2e26e)) (leaf 0x1de33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xba16c0e81b)) (.fork (leaf 0x1e61d439833) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x103e00260)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0x122894)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x13866927e)) (leaf 0x1fa3746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 12 7 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,(up h 58 [50, 42, 26] (by decide))⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 20 4 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(prev h 4 7 (by decide))⟩,(up h 72 [71, 68, 80] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 34 7 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 15 7 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 63 [64, 61, 31] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 30 4 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 23 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 38 7 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1021842c851) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xdb5af24a)) (leaf 0x14227c4d88f))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xde19c27847)) (.fork (leaf 0xfa1d439835) (leaf 0x2bd))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x10ce12266)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x87)) (.fork (leaf 0xe21a433829) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xca15426845) (leaf 0x12c8a8)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xbd5732e4)) (leaf 0x19e2bc4f88f)) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x126645274)) (leaf 0x1e635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ca1d436865) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xe5dc4250)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ea3946a8c5)) (leaf 0xfa1ec3585b)) (.fork (.fork (leaf 0xe615c29813) (leaf 0x11762726c)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0xba1540e815)) (.fork (leaf 0x1021c437869) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1308b0)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x121812)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x134e624c2)) (leaf 0x1f23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(inc h 12 3 (by decide))⟩,(up h 79 [80, 77, 71] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 26 4 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(prev h 3 6 (by decide))⟩,(up h 71 [79, 87, 103] (by decide))⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 33 6 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 15 3 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 61 [62, 53, 45] (by decide))⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 29 4 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 37 7 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xe619c31843) (leaf 0x14968b288))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xe05b9370)) (leaf 0x3785f0a013e2684b08e))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x2023f44087d)) (leaf 0xee1cc33857)) (.fork (.fork (leaf 0x1a214426811) (leaf 0x11161b434)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x11620c05803)) (.fork (leaf 0xfa1b42682d) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xa212422809) (leaf 0xfbdf025c)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xc4d82302)) (leaf 0x3485909a12c25049812)) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x13d84a)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0xee1bc33863) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x12a824)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xb4561234)) (leaf 0x13224444809)) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x11ee36270)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x15a29416825)) (.fork (leaf 0x1e61ec39833) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x106e06262)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x123896)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x13b66f4dc)) (leaf 0x1fe37c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(prev h 13 6 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 59 [57, 51, 43] (by decide))⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 27 6 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 21 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(prev h 5 7 (by decide))⟩,(low h 73 [74, 75, 77, 89, 105, 9] (by decide))⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(pinD h 36 0 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(inc h 1 2 (by decide))⟩,(up h 68 [72, 76, 4] (by decide))⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 31 5 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(inc h 24 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 39 6 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ca38c52865)) (.fork (leaf 0x1be17c2b81f) (leaf 0x14167b284))) (.fork (.fork (leaf 0x7e0e41b833) (leaf 0xd95ab248)) (leaf 0x17a2744681d))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x20230440841)) (.fork (leaf 0xf21d439855) (leaf 0x2b5))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x10ae0e41a)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0xd219c32849) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xca15422843) (leaf 0xf15db256)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0xba56d236)) (leaf 0x3182b04e09011a2284200c)) (.fork (.fork (leaf 0xc21642b855) (leaf 0x124e42274)) (leaf 0x1c234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1e638c59873)) (.fork (leaf 0x1ca1d434865) (leaf 0x1468dc))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xe45c124e)) (leaf 0x34c398570a814e28843026))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1722dc5a8b3)) (leaf 0x1021e434859)) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x115623444)) (leaf 0x1de344678c7)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1de1bc3382f) (leaf 0x1518f2))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xffdf825e)) (leaf 0x17e2f45d8ab))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xca58d240)) (leaf 0x13e2644b893)) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x133e604be)) (leaf 0x1ee35c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 31] (by decide)),(inc h 11 6 (by decide))⟩,(up h 78 [70, 94, 14] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 25 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 18 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(inc h 2 7 (by decide))⟩,(low h 70 [69, 72, 66, 78, 86, 6] (by decide))⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 33 3 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(inc h 14 7 (by decide))⟩,(low h 83 [84, 81, 87, 67, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 60 [64, 52, 44] (by decide))⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 28 7 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 22 6 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(inc h 7 4 (by decide))⟩,(up h 75 [76, 73, 79] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 37 5 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1da3ac728ad)) (.fork (leaf 0xe619431823) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xdf5b736c)) (leaf 0x3785f0a013e2684701e))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xea1cc32863)) (leaf 0xf21dc39857)) (.fork (.fork (leaf 0x1a214426849) (leaf 0x110619430)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x2402803004003004)) (.fork (leaf 0xfa1b43284d) (leaf 0x14e86c))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x12e8ac)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0xc357f23c)) (leaf 0x1a22c448889)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x12c651278)) (leaf 0x1ea3746a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0xee1bc34867) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x10b13f) (leaf 0xe9dcc252)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xb255d2b8)) (leaf 0x18622c41803)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x138840)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1422741081d)) (.fork (leaf 0x1e61dc39833) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x105603262)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0xd1d9c336)) (leaf 0x13e2744d893)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x13a66d280)) (leaf 0x1fa3746689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(prev h 13 4 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,(up h 59 [60, 57, 43] (by decide))⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 27 4 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(inc h 5 4 (by decide))⟩,(up h 72 [68, 88, 104] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 35 4 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(inc h 16 4 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(prev h 0 5 (by decide))⟩,(up h 65 [69, 97, 1] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 31 0 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 24 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(prev h 9 5 (by decide))⟩,(up h 77 [78, 79, 73] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 39 4 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d638c658ab)) (.fork (leaf 0xd619c32863) (leaf 0x144e82286))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xdc5b1360)) (leaf 0x13e26c4781f))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0xbe16c2784b)) (leaf 0xea1cc2a835)) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x10de14266)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x5d03a)) (.fork (leaf 0x1d21a432829) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xf55e3258)) (leaf 0x1722d44a835))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0xbf57723a)) (leaf 0x31c2b84f09011e2284300e)) (.fork (.fork (leaf 0xf21642b849) (leaf 0x128649276)) (leaf 0x1e635469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xe6dc638a)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1b235c6a8d3)) (leaf 0x1021f43d86d)) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x118e2a26c)) (leaf 0x1de33c6584f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0xbe15c0f817)) (.fork (leaf 0x1e61dc3a873) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x102dfe260)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xce595242)) (leaf 0x1ae2dc4f897)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x13766727e)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(prev h 12 5 (by decide))⟩,(up h 79 [77, 71, 15] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,(up h 58 [57, 42, 26] (by decide))⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 26 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 19 6 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(inc h 4 3 (by decide))⟩,(low h 71 [72, 69, 67, 79, 87, 7] (by decide))⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 34 3 (by decide))⟩,(up h 105 [106, 121, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(prev h 15 5 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 62 [61, 64, 54] (by decide))⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 29 7 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(inc h 23 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 8 5 (by decide))⟩,(up h 75 [79, 91, 107] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 38 5 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1de33c5786f)) (.fork (leaf 0xda19431845) (leaf 0x1458da))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x12789e)) (leaf 0x14227c4c821))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1be33c4f88f)) (leaf 0xfe1dc33857)) (.fork (.fork (leaf 0xae15429813) (leaf 0x11361f26a)) (leaf 0x1da3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x12222408809)) (.fork (leaf 0xde1ac3384f) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xd216424809) (leaf 0xfcdf23e2)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xc6d8623e)) (leaf 0x16a2744a893)) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x13065927a)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x9611421803) (leaf 0xeddd4254)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xb6565234)) (leaf 0x11e23445883)) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x1398c2)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x620bc1682b)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x108e0a264)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xd5da4246)) (leaf 0x13a26c4a81d)) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x1418d2)) (leaf 0x1d6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 59 [63, 51, 43] (by decide))⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 28 3 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 21 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(inc h 6 4 (by decide))⟩,(up h 74 [73, 78, 90] (by decide))⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 36 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 17 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(inc h 1 6 (by decide))⟩,(up h 69 [70, 71, 65] (by decide))⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(inc h 25 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(inc h 10 6 (by decide))⟩,(up h 78 [77, 74, 14] (by decide))⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3862766c7d91c3d3b2e44e8539012e088a764c5390a761ad2763c11102263872762c89d0a7a026c1114ec392161a92760c53d09fd3afe3ca87991c353af627f8ebb86ae0d5470c4eb98ede228a75bc3450682386275ac07901c93ace1f6808901c93ac61a583491c313abe18b831d1c393ab66858d1a9ccf399c5c44eab9cce2e1a754ce6717093a9e7338b829d4b399c5c04e619cc22a82751ce61153d3a867308a9c9d3f398454d4e9d9cc22a62722ce4515253a6e7228a909d3339145474e979c8a2a3274ace45151539267248a749d2739245394e919c9229c2747ce4914dd3a367248a6c9d17398c5324e899c96283a743ce4b14193a167258a0a9d07392c5044e819cae27b2728ce5113b939fe72889da9ca7394c4e74e479ca6273272ec9bf1cba391c4d84e7d9cba26b273dc8930e3139e644b864e9cef225c2cf4e759126163a739c3e5114d39c643385cd0d4939be3cf88a708020f1a736c3511c3139ae156830a9ae335c470c4e69820e2262733cb7d1c4e2dfa732c6bb0d7a1afc3608e1f0f1e1e4445a4de38366226a721c899020635040844e3d80f201c271fc805100e386a726c5e101422272724ca691c4a29aa722ca8715123906720864d02c62272720c1611135393e53b88f714f1398654a8e2d152d396e52a8a5311de28a272aca3d01e628fa731ce63149e28f451f8e551cc639647258a4f1cb627fc5078a211cc6392c72b8a4f1cb6294451a8a37145228745068e6113f9395650988ed1429396e51f8a3d13ea23844fb4e639cc6396c7258a111cb2280c72a89f31ca2278c7278e411c8a39247268e3f1c7a346468b89729c7b38f44c04e3f9c7e263a726ce4d1331392672489a69c8b39144db4e419c82271a727ce4f13a9396e7258e591cae39447298a25144e284c50a8a0f13fe28044fa89f713de27744e78e5b1c8e390c4d789b11356267c6f1899c9cb726fc4dc89bb01f2396a731ce4b1cb2395c51c8a3b1452397c5108a0f140239864f689e511b2279a72fca29142623a450a4e5d9cba266c710899c9cbb390c4cf4e5b8c3a2262725ca051c56281a72cce571caa27c272bce571cb2392c7238e431382270c4dd89af136226ac4cf8de11339396672989d09caf39444ef4e559caa394c72789d29cab39444f04e53939238a44e54e5193ae388c4ec4e4f9c82392c4e24e419c8a39044da4e459c9239144d24e499c9a39244cb4e4d9c9a393c68b8d1512e1393e71e897e9c9b38fc4c64e4b9c82391c4d94e419c8a39044d14e459c9239144ca4e499c92392c68a8d1312dd392e71e897c9c9338fc4c54e479c82390c4d04e419c8a39044c94e459c8a391c6898d1112d9391e71e897a9c8b38fc4c44e439c8226447218e451a1e34344b44e459c7a25da721ce3f130939067208e431a22343c4b54e439c7a25e2720c9871c7f22544c14e3d912225d271dc0091272002a71cc009126e002a71bc009126a002a71ac0091266002a719c0091256002a718c009121e002a717c005118a001a716c0051186001a715c0051182001a714c005117e001a713c001117a000a712c0011176000a711c0011172000a710c001116e000a70fc897112622c270ec895112222ba70dc893112e22b270cc891112a22aa70bc88d0015385639480069c271c9c0034e118e4a001a707c7070005383638280029c171c0c0014e098e02000a703c6fd0015381632b80069c0719540034e018ca6001a6ffc645000537f632180029bf717ac0034df98bd2001a6fbc5e7000d37d62da80029be716cc0014df18b5e001a6f7c5ad000d37b62d580069bd716a40034de98b4e001a6f3c5a5000d37962c180029bc716040014de18afe000a6efc0070afa00126eec0070af600126edc0070af200126ecc0070aee00126ebc0030aea00026eac0030ae600026e9c0030ae200026e8c0030ade00026e7c0030ada00026e6c5690011372e2b380089b9315940044dc78ac200226e2c55f0011370e2a880089b83153c0044dbf8a9a00226dec54b001136ee2a480089b7313740044db789b600226dac4d9001136ce26b80089b6313540044daf883600226d6c419001136ae20b80089b5310540044da7882600226d2c4110011368e15f80049b430af40024d9f857600126cec2b90009366e15b80049b330ad40024d97856600126cac2b10009364e14180009b230a040004d8f84fe00026c6c27d0001362e13c80089b1309dc0044d8784ea00226c2c2730011360e0ba80049b0305cc0024d7f82e200126bec16f000935ee0b680049af305ac0024d7782d200126bac167000935ce0b280049ae304e40004d6f826e00026b6c135000135ae09980009ad302d40024d67816600126b2c0b10009358e05780049ac302b40024d5f815600126aec0a90009356e05380049ab302940024d57814600126aac06f0001354e03680009aa301ac0004d4f80ce00126a6c0650009352e03180049a9301840024d4780be00126a2c05d0009350e02d80049a8301640024d3f80ae001269ec02d000134ee01580009a7300a40004d37804e000269ac025000134ce0028023000d34c60028021000d34be002801f000d34b6002801d000d34ae002801b000d34a60028019000d349e00080170005349600080150005348e00080130005348600080110005347e000800f00053476000800d0005) (ReplayFast.packedGroup 6 0x3f2e7e589f8a063227404e902f84ca3f42816c8a50e2a1fac3db502b8e8a2282814ccb9099a32ea813c20711f2082a812c4c7097222ca811c7150f7d39ee5f5831f17d93f1e71183451f8d384659386c316513826452829d1c12384473d5021985a1f6c617501f9c5e387280ecb631caa2d8280dcb35166e2c9c5948b1b121a2c4a80ccbeb0efa2fb280bc7dd11694056357889ca027229c1e388e707a1404617688a0a01f039447280e2a01b0ab4243500b82be1212804cecf0a15401e44e8543012a3f42802cf610b362262801c8a506720f6c1b750019dae3f0c70f4fff8376226a7fec15d02b62274376889a9ff7218442e88b49ff30ce41e64ff7879a24741e34ff5852e149c2304ff38fae1f4c45a4ed39da622a27f8c293091e11927f7c0ed119203a27f6c5431fa13fae42a87971149397644e823104553b7e44e85df1dbd3a2e262817d0945395644f8e5504d61bd444d4e558df2226272fc403080a2264725c5df0c553cc679888a89cb300cc0c94e57861e228a731c66d0cde386a7ccc4cb1f313a1e33486611c353a262468efe9c932284396882d0e95391644c8e6911be0432730c393071e22ca727cbeb06562fb27f2cfe51c9e39847228e93150a39247448e871cc6395c72c8e4b14ca294c5338a131cbe39545098a530196279272ac9ed1402395450a8a1314aa294c4fa89f701e2185444c4e55941e27f45068a23146a39545254e879d0e28747458e5b14613a267458e5b1d1228d45268e6314cd393e7ea8aac9fcb2afc55e8fe51c9e2aba7f2ce9315023a6c7518e539faa2aaa749ce931ca639445268fe51d1228da729ca631ca2291c51e8a3f14c229544788a529ca33f945198a311cbe3fa67428a189fcb3a147438a1e9d0b3a147f28fe91ca2394c7f38e5c9fd33f5c4f54fe59f9627ea7f3cfe71fca22644dc859b13753f9e4518fe71fca22644dd859913713f9e44d89bb00aa26e27f2c9b91ec226ea7f1cb6f1c622dc27f0cba91c5e2eaa7efcbb71fbe2edc5dc82cd114d3f7e4508fdf176e229c16a8bb89fbf228c3988bb89fbb3f7444c8c5b081e31627eecc591e6a316a7edccaf1eda32c278fcf1f19b6147466c4f1f9e3e22a2740ccfb1c7233f27eccd031c763412744ce8714463a247e58e5913fd3a1e7438fd91fae3a027eccfcb13f93f5e4f2808713cd3f565518671113d3f4e5ce82af17353f46111889c9f9f05540e081ba9f9b226c0e280431db13f2e4fa8e4d13ed3f265f28bf517ee2fac5f68bdf12462f627e3c07b00e135ce44d81b31ae606da7e2c8a910ca1a0442b4fc38e221d2a7e0c7e70fca22d27dfc6bf0d7a3b5a7dece27058e3ee27ddc5c30b8a229428c83df051e0d9a7dac77f1f693ee614682849f6f17243524fb58f06387a7d9cf951f593ec63ce85c10b6d3ebe19a877d11413eb639d8f289f571ed44524fa9866e0cbc70e4f77913a3ddc7d3c0951c393e966168c2f1e921f844524fa3915221444b088569cdb0d347364fa1845a22727cfc94d10493e7628288a89f370e046cb83869f330ab423e4f978ffa1ffc70d4f958e5a229c1f188a09f270d744534f9183a6075470c4f8f9d8e00e40734f8d828a07040cc4f8b9d8e387401c80ee9f1305741114f8783aa01c27c2c7370e72386a7b0cf6100a2226a7c1c4631f03123c2488e1c9eff1e343c98e1e9efb22943dd89570f793dee6ba8d8309053de63db88a49eef088c1148d751eeb08d470e4f73810a03927b8c7df0fc6387a7b7c20511aa08227b6c4b5106a22827b5c1471dfd3da6248814708c93d9e248814708cd3d96153848f1ec7121c47e84809e570cf47954f6180a616744514f1d8a7a3c727afc89d09fa13b41114f1f99b2336c78f886911493d7644f86ef0d1e1b527adc52706cd3d6647d81b89eaf1ccc3a14f5595b62bc27a9cb2704722ca27a8c93f0c693d3e08588989b0b36146c382009e9b1efc4524f3388423cca706c8a11c1638343a14f1390ea3c4a7a5c89b1e1623f476c4e35998638d46624f49985a0e5c6174f47821a22627a2c7110f7d3d0e19e85029e8321d443d8f049e7f226446e81069c9b027c72688989e7b301c60c4f3b98ca38cc6334f3799ca3cda797cf2f11413ce635c889c9e333c646774f379e3233b2791cf2311493cd63fc840b11453cce28c85089e63142448384fe9e5f1d743ab87449e5b17bc2db4f2b8a32140a794c3c9114d3c9e28f81d70a093c9628f85049def22a429c8ef69e470dac48a836c9e4332542498c969e3f33642948cda9e3b075c2854f1b91421d0c4ad87409e3333a471b8cea9e2f24a41e74f158d321a5c70d4f0d8f463c32789c87b11693c4634a86931c353c3e49383c89e1b1e8470d4f0b837a226a784c89d0d72254c3584f07878e229a782c7770ef222d2774cee911413c0e1e588a69e0321cc43c88b49dff119448a84669def22a40eb8ef69dfb228c3b5895b0ed13bee19c83ce9df3197444f4ef78a36141a77ac48312321212779c31111453bc634788a89ddf38dc2a94eed8806228a775c50311513ba63958ee78e161d0a772c8a31c3e3b5c38f87709dc711842348d7d091e3872770c89b02be13046f14edf913a21f43574edd82be11f276dc3950722387276cc1b711353b5e3bd87751c3d3b56210850a9da714e427f4ecd8faa3b32768c8a707c60f24767c35906b6)) (q (ReplayFast.packedGroup 6 0x445488b8b42a22b444c88a8b2ea227443c8898b18a21f443c8888b02a21f3a348878af29d1b3a547468adc9d2b3f5474a8ac89c7b388c6918eb11c793f5674e8fd515693e3e6968d2b017a3e3a8aac663113d3cb63d185bf1c461a242ed8f2c9e3f21042d14e81911216827edc8870e353a16138826e9d273a4c7424fcb9d26290c7e58fdb14b53a767498e9d1d02291271ace351e3d3f4e7e98f1ea23738d488d51539fa6446a8a8cc931941453e6488ca0a29b324c64f514b9922327a8a4cc7b1911451e63d8c86a28b31247235143985630f28a0cc29187944fe6158c3aa27b30a461d513b980e306a89ccc09183144de5f38bf8a26b2fa45fc513397ce2fea898cbe917f544be7478bd49ccf2d34733512d969e399a895cb25167144a65918b38a24f2c9459d512595f22c32891cafb161d3f967f28ae8a2433f945734e8594863a72749ce931d0a286a749ca17145d3ab66798eac9d2333c47564e9b99e633da751ccf119ed447e88f8ad09ca7447c5674fe5a23e3f945694e9f9d3e2ada88fd11f1ca63a8c74d8e911d262a0a88fce9f1575447674f8ab89d5b33d47564f1999ce3c6278fccd71e3d446e66a8f1ea06b334c81a501d99a240d271accad1c693f4e6558e349fcf32a47f34fdd994e3f9a73ecca51cf9391e62b8e469cff315473f4f3b98a63cec7ee8c5e9e773cec6354e8f97323a3a74bcb971d2d3a665ca8e989fc32e447504fdf9d4a3f7c7f08b8f1fa62e7a7f0cfe117593f7e7ef8bba9ccf2d7c7334eab96ba3aaa754cb5b1d513f8e5ab8ea69d4b44647528fe316aa40745b24fe39fc62dca88ccb3f222f2cac88acb1522272bfc888caef221f2b64746cac51d2b3f545584e9d94b23f2a7eacfdb1faa3a7474a8a7b14ae3a327eacfd515493f6e5208e81942e28aa741c9ab1d053f664d48e829d5b3ab47ec8e811a013f667ec8d089d5b3ab47ed8e8119fd3f6e7ec8d069c6b38d46608fdb196d38d671a8cca9fcf3f9c65f8fdb19693f9e71a8cc89cfb39f465e8fdb196539f671a8cc69c8f391c7ee8c629c8f3cec6374e7f9cfe3f746304e7f9e7631b27ebcfd71fba31727ebcf3b18d13a3e7478fd71fa62e9a7ebcfe117693a3e7ef8bc29d2f3a5c7478fd317493a3e7f08bb29d2f3f7c5e04e999d323a5c7e98ba29d2f3f845d84e999fbe2efa750cea11d323f4c5d04e999fc22eba750cfdf1779399e7338ea1203a2db2750cfe316f53aae7558ea1203a2daa750cfe316f13aa67548ea1203a2da2750cfe316ed3a9e7538ea1203a2d9a750cfe316e93a7e74f8ea11d2229fc74c4e9f9faa2aa27e5cfcb1d3e3a5c7478a7c9f973f545534e839d063f2c7eb8e7f1c8e39f47f3510d989e39cc6264f359e6a103c44c4fc38d76228435f86c10d7a387c7e08fc29fd7146c29585271fd53ee6713872d0e763ee44504ebd915214dc75e4f879c46025c7c350179c4a06140ac813a9f4b30b46178fa5202d442e71185bd0b6d442671185c70b6d441e453835308023fda882ce2300ee01c2881c8a707b63fe2806c537201944067128425028204ea7ddc3591f7543fe71180b9012e01c27d8ce231f6143f671185ef1f613cae79588a8a1f7388c7c34f6b89223daa87cce27051a108c1424e3b9c76223a87bce231e5943d643e887f1dba2272879ce5504d943c61c38919071143be6b18d57070943b66ac8d67070943ae1c588df070943a6716849102aa07040a38176a1cf06544798196a1cb22a428389290a053cfe79f8f4ea1c738ac05b50e18a0e22a286fc4ff1151437628488a8a1b71adc44e50d98d66227286bc6b511394356358889ca1a738c437f50d186ce2292867ce270e11433671b8884a1971da44514e399c72158a864c3d1114d431e1e788a6a18b0f3445350c38daa227a860ce2b0bd942fe3de88a4a17b1ee44524e799c8239e285dce27050942e672688970bc542de3dd88a4a16b38a42d850b38e962282858c749114142be3b988a2a15b1dc445150ab8eda228a854ce250275429e1b288a4a14b0da445250a386d62292850c36f114938ce719841ca13f0db4452509d9c4601c284dc2e911414266710802ea12f06e444d509585ce2282849ce2f058142467168176a11f06d444d508d9c5201a2845c22711394226114889ca10f089444e50859c6209ea841c22b1139420618688a2a0ff0bc4450507d85de228283dc2eb114141e63a088a0a0ef1d0c45050759c72222a839c747114141c618988a2a0df0c2c451506d90ae22a2835ce3b111d41a642888a8a0cf2164454506590aa22a2831c853115141860828898a0bf040c44c505d8a0222a282dc6311131416671185b6a0af18d444c50558c562262829c633113141463168898a09f18bc44c504b9c7615aa7f4c495093222ca728c89d0d7a3c22748ce911ca2297452f8a5514a6396c08c8a3d148628b47f4903394262854826c0c5114d39467288a3d209a40cc8258fe9145e285c7418fcb1fae39fc7238fe71cfa26a446589aaa09b394451e9033145228b47f4904b942602fc50a5049913e252c36a50478a86057c7cc50458192031c70c50439136054c0e08f0aa08322641328049020540fe56a867b15ad40f619c8edb06e140ee2158e18a073042444c5037817a045c0734fe79fce26f2728ce51148d3c7e78f8cdea06b3c7c66e50339ca229227ebcfd713d1) (ReplayFast.packedGroup 6 0x496e63891cf18e548b653b814d14f140a681488a3197648b49665253a4a6496c452510da21a495445052fd99f23ab297dcd591aae03a297cc2ad25ef12fc23e52f58066129c979c14b03254bc645285cb0fc63eaa977c8a90a6e3cca8d4c1c123514bb694991e71c394bae26784c110494ba6153839121d54b9e52a811914a54b9615683fd0715485690a889ca5c7012c96f52e190fa220c86e52df8066426291ad235114d4b7682d8de920a94b6e454887d20c94b6643e85450715486644e85d524314b5e45291730b9a3de2743ce8711354b56018804121314b4e26084a2a4ff20b493f52d1914242c4859858d1eda064a6e3c46308c2371c91352cf8bb243da966c83d11354b2e4109068a593228441a902aa58f228c961889b02be42b48579005099e378a962c28f25814b0e451883d0b2e432a709d02b1c2641da960c2a921754afe95f87f107de228295fc7ed11494af601a9098a5773e0477a523d811e48f295cc8a705a24ade1fe9012a56b11f424282a71b023872919cc03182e309491952b391423b5c70f87132165493e92790b2a5630c8470e52af8a72142a956c08d24794aae91384849c7721e471d52a9810a49da953cc8d19314a960aa84911de94a8e59386c516514a860aa90909f9730446108c329cb7176480a4e939d26396c7e5529f80fe463a94ec03f0b160392741c2df05c2064a7eccfd9007e3a0a94dced724394a665e68bde9a8f03a407290ed1a8e387294bc82120c54a560748d4701c94a4e452807f072a3c8a948cad503922b5a947cc2d074e30ba946ce1d231e00dc8f4528b8902245c24252899c32363c230528798fe3232942c899013a417a941c6c71c3d4a0603e8f80a4ff3db4937527d8a8a14dc832527b95fa2c1293cc03323d149de0a58202a4eb146c2855273900a49aa938cb270d8e2ca27b8cc2d1ee230ba937c14b08cd380686b8e01202938ee41d8e3a9bf33d346fc8f78a4db0aac23e526b8e16433a934c4cf1135499e298848d0901499616982cf1c31498e04890e2a4c3228c85589591d71497e2c990aaa4af495c70d525d99163c848a58c8f193648aa92dcb8b053a2e3292ccf810905495e7138e18a4ab31348be8c4ea4a72e2c8b98b8ca44f1234913525190fa177c76f8e0121ad48ce8a19171228a31148a38e7f2465490e35d9242a49f24f48584f458fbe3d12926c8a10e2a3922925cec7021d492652a8a53248f049c0968e1ca48b0aac7b152438d8222d2920cc15247f309461b523d80e6427291dcc37188948e602691ac9b6736cc459523791463b5c70f871f215d48d61ef8f28a467452c63c922b2463320c6478c9aa45f100c809522d9972133c65d522ba2a63f7478c901d1d463cdc74852299fd23872913c48b116548966f58def20a1488e35f8e1ea443229c862891f1e51487e5828b1aa43b40ac4aa9072a437170c82c52198d7e435a90bc48b0976121290ac6bf0bae435a909c5bf20b1484644e864b0d7a436a907ce051c06436a906d0571286413a905c8a1105a482638a8deda0ee37b485952078a3e4172745c4a71d154816452871510e23de2901c5db20b140c644e854302be40c2900c215042e378a816c8a510e240b28ffc0c1018638628fed173053222928fdc89d012a421c6b28d6101d547e641c88271049422684588fb211147de06080c3232d47d60f081df22f547ce8d88ffea3e314dc2a29068a3df11f41c08e411c9a3c228f6c2af0f9e0e028f5c839105220928d9c519236547a60ca88f50335479e4528295072242828f2c131025e22ca8f1c8a90a7a3c9a8f0c9492185477e0ee81db22f5477612b90c2a3b7227411981531f4147660c08e18a3af2294293814b21a2080c1478f90a3ab10942118e18a3a700cc7b951d19c323e448e351cf901210ec45451cd8ff614dc79851cb827e056c85451c98182468a8c3c3510182461a8e3c13f238b05e485451c3a0f6244c83e51c1913a08d404a908aa37f1c3486751bd854e463a800d001114146ee294851920c946e672a90c2a36f071401d90e69f43227484188e31f413d6644d8f591db146d628f91b38a52418a81dc42920753dce1298f72a363098413388b2a35f22948ce918f00fe3c8a8d6c033018605ec84c51ab855642ea799cf33115146a60a38198a34f3c8c8ce81989adb35b46b590de9e4f3c9c45451a583c2077c70c51a384a601dc07251a1851e42ea8cfc6eb0dae430a8cec1c1038a3b6a8cdc25f218546660ac90a8a32f10e421b8e18a32b12cc0a59193832223fc0c951918336463e0e081c51c39463604290d0a317228414b84b32135462628c850aa30f026c03b90faa30b00ec0e28196a307094c09f8192a30322a443187fb20c545fe2fb9058a2fb0fc43f588a4a2f70b5c16c8e18a2f320044018e1aa2ef20048bac721219d45ce14d8717114145c661b8c391e9245be6108c0b182145b632c889ea2d702041268200a2d312342988486a2cf03b446b80e6a2cb01fc0744fd798ea31447eb5163986231028b0cc0f1845457e6078c1ea2bb2fbc600515b97922f727f0cbc917c13f8e7f18fe0a2b32cb45a05157965a2d1a888d10f162d44665808b169d4f2c0458e4e8d9d1a2bc27eacfd515993a965598acc9d433f54563511795662b1a7efcfdf222e3a847528b929fbf3f7c5e55117a22e3a9c88c8b58a22f))) (q (q (ReplayFast.packedGroup 6 0x48744504fbd88460d341558fbca3c3478444f54378d0a173c2dd917ea387470c4504ea5a23a3a92a1ac33907fa0ab41c4543386724b92981d303113950c638a882d20ed50be25784ab116550b64339064a85721f48324db59b6a22caa14c68720c5509e85d8e18a8471734a11542590c622a2a11c71510e21f02a10c71511414fee9fd8c82a83f311473f541da32e4b02a0dc4ad091611a2961c8a90f2e219c34092daa8331e5ca0c4e879136228c74392c2a1ef170487b4e878e423a1a83ac86f20e9506671f941790ce4ea634093a8a82b10b42178e18a827226481c88cf1e9d50468a29146a81f02ec0bd92dea81b3a547468f5525222b02802d0050b32226aa05c899207223447a354099aae356c103540780fa3fba79dcc3326bf4d7c6218f3aa113422444e54059ac635a410354039abe359410354018d1a1a2c70d52639a6234bc6948f7524c54ffe6988d2f24914ff63778898a7f74d749fccc25247748ec73f53f79f2e1c3c86753f5914640644504fd797d6248c5f64faf9f5e0ca44515163a2c63f5a9f9c659113d4fc644f86e90db2430a9f7c72d1eda20929f6c19b119a06629f5c49102ae4a2a9f4c67f0bba484a9f3cebf24354f9616a82cd11461cc445053e3a44e04940958f80a7c3368470e53df8406358410453dd913a2c4470893db96362cc29ecc527010a0832853ca29214d4c2e8978b49226e3aac79e8e97227a2f448a28be3228e2fd48a58c0522a6305478c8c2525fa30dc79b8c45203a39fc7ee9231a6ba48c27e4cfc926153f3e7e7889aa7af4dfc8c753d5806e07140ce52639d8e498a7bac2331ee94f4e01e825301c54f461a1851f0a154f3e23e8d990909474e1ef80c323a54f36454853903ae43929e5c34905160b0c96053c9822a045c7f48ec6a0372cdc80d8b1116354f1e95192711c3d4cf6593933d165141ee4509011122241ea9e2c1cd039e22ca9e1c09921394f0605c80bb1c314efe61b93bd993631146478e7f27774d7464153b98dbe20dc83a53b79222428a9dac15d25154ece260847ca763130424253af914a0a549d253ada0be239483053ab8d1e4ea643e885aa74f0abc87553a5914a428446b90a4a7470a5470e53a1813a0e1a9cfc0451e7d4e76343886710b54e6e71483a11c394e6601e8192a72f056c23e53959136010c1318f0aa727227484188dd21154e4644d9097119e3ffa9c7c13f271b094c101538b8e4611f26c3cd871cc14e261328de2a70b21f49c25387a092430c72a8f0aa70b4d4444e53838db61b840ca5381813a41829bfce691ab2417a721d3791c863e6c70e537d97b2228c5f88bf320322f1c8ad537b8cca226a70ad0b31bda385470f5379913204440499038a6ef03946af80e6a6eb2b5456b81cb03a238729b9c09d070135e60c98d7903294dc644c904f1282414a6bdc2031af6081a9b7c115022e22ca9b6cda31c39401602a900511454dae645914b22a63c646478c9b1fba407479b92fca6d335946af8200a6cf0f7c45350a79d263a749738a3ca55f146c9574eb7914e3adc91a5365914a4d948535327914a0214993852726cb24948684fdf8a3e434274fc89b02aa070484b52339c5a387a92dc8a71df624847fc52d7914a219c96b51fda3fa2282886d1732602433a814d029221a496c5fb8c0517e248ca916d22d1586226c55792911d3e2b2c56f525da0524972915d02924553f4e8148fd2a28b44348a24fd7a4b644347eb4e7da05239f279dd10d1e754476916911c9fc7494c7f14fd9a45a494c7ec8fdf17c13a669298e98a22b48b47ec9115168d3a5e9298e96a25f494c8974e53a45a394a9b1d22d1d3d3f567ec922d1fa9447e916911ea22348b47ec9110a22748b47ec91129d433f649168ea0a6c33f64916911516813a369168fd91d193a569168fd91d293a769168fd91d393a4e9168fd91d25443e9168fd9221e2c72892d1212249448e8909122a2a740a48a94e35a05238d288dd02922353f9e8148fe69fbb40a47ee5149a4b645228a3d25b228d39fe8868e7e9c8f44346258e46a6bf496c63b535da4b631e29adc5f30bea386a9acc7ef20e94d5e05e83d901d145ce8b9829d11494d56089803701d94d4e2f985f51c7d4d460ae90a8a69f3864736934d85560e029a5c665113d4d2670e8f81052a118a9a3c1931a9206629a2c15f21054d0e4528e1b26721c2c7bc53419ea62cd299fc827105622d299ec6cd0d96387a99dc0eb118e03a285bd0bd12aa42da99cc79b0f3a386a99bc899017a40e299ad32b2667367470e5331807a094c8ca532f914a0ce476d8f22a65b2c9c1268b28a6570e6c1d188b2a6530b1c1658e18a64f22940428527214d4c96454868f10fa41a2991d1f10a864c86347889c9ff3229c1ef8ff8a63f22941ef8f229fef3fdc453531d94aa18f45294fcb914a30347a48fcaa63722742a1815f210d4c6644f89491eb94c5e12980e4a62b0c6418d88b2a62702140438f78a623039c46a80eaa61f01f411a820aa61b00f41f68f72a553149c954530b97b6228c5fa8bf7261339ec5ef8bc517993bee45383df1df54c1e5f88bf31cf62f148ad53059e32407479b92fca60743544a790149cb71bbc3468e5aa6031cac3978e1aa5ff229c8649221059e47fa92ac8a705920f8c787cf0f1e053f964168824a24348b48908fe525222b027f2ce531fc9) (ReplayFast.packedGroup 6 0x21445254a58a865292aacd5332a163a849488f54aaaf455c7545551807a5542aaac03f01c5554e4548865285155460a0954f8966064aaa6c2ab0709368e6d18d831c3935366a08d4d1e953e8644e815f1f41552e22b845921a155263fd8fe4aa8f054409e90a8aa8b22842599094a96f052ca5b53218a6e150c99088a8aa872f647eb8bdaaa8333842a28ce2a24754cc57b9122aa7f2c8480d553d9caa430aa9dc6c304822272a9cc24d04923872a9bc8a727ca413478383fd1f66228aa9ac66b02fe226a8ccc141233154ce575952f15d94d0644e8b13163e4d02a98c8a90a320d0c82e552f913e1a440ec889ca9f722a4a7d90deaa5b11a447c8464aa5745f445055299a9a3872a93c8a707c6543aa92c53d29fd548e2008898aa434eec64751d983064762a8fd1591fc5547614b851908d1546e1c488e30715546657e8f532a2f2c149ed530f8296094c9875515914e431c49090c4a64f0fb49935513828e065aa88c8a7080602f4781550f914e100c05e90c69d2b542c44c8a3f25ce3a5280bc143202d543699c88a49d3b542c74e90a6aa17284c8268a14a9672c1c58d94b2aa1351045f14fab914a1fa42e68faaa4df129c9375507914e0f7ca82c0bd2189540e39987351c35540670c809b070153fe213855d29fb0d3c93a54fb925e3e7298ec6830d0a386a74ece9d1d264c7451f50bd810e021485e54f9a32e0ab49cb54f78076350c0cb5327914a0a5c993545387ae514aa73c09329cd48ce1d087df246553d62a1927d1e222272a79c03f007a42c2771ce1d052a3b8aa76c113298d4dce2a19372a7474e8c76d94ed1c3953c61ca809321e153be44f86dd209153b67c09092a1573cd485554eb97d63ea45f654e99d522cc45a25139a2ae45647548fe328862f3c89a8fc92271539e1d390f0a9cb0cec70c4d7f9afe3872a71c1412651537ea6f8380a9c33daca2f54df924a0e0aa2fcedb25d20e1c0498e1ca273301489c8c15227a3094a088c3728be4daaa6ec1470922117aa6dc14108c1518e8688d632141534e45285cd29a53aae0ae91009d53447c7544e67a23e44ac5908e67166a44bc5a491371d563cf4a20913d17c650445fa914b180a518c9154fe3a23e3f8aa6cd11f1d5544b688f912ca9af447c73354d58a4e052c22f892d08c1534e45288671ef1534670c81412999533e2a18095070948ce9198e1ca99b47547c08efea13303240249098a53f42848518291253d532e287851528d55326156900d1aee11f2a63c03722cd4c2e88f8b0b22562c7c733927b261553160af8488a9870e2c6ae8380a98314dc2a2906ca4632f345f28fc92262301489c8c15227a3094a088c372296507c918922a9f932f947e454bf83ba0d5c04c9104a97b05242488466a5fb304461391432822452c8a98f1925fa3cdc80e8fdd1936323c9dd941f186e45c4a5dd021183949ee59a901b1c2249eaa5cc34f21b952de2938202a96b2fac3c38beca9673d4c59854b18a2e38e2727cbeb17da393c95854af9c5e387aa56c07d01dd4bde97b84bf295735dc24354a99afa11a2a53c5db20a9498e03e9262a94b057c9d954a3846e08c445954a1a4d251caa05c0912815527e6938d211d753dfe5f58f7f17d9527645184cb009e41baa03c111280d526e26588a2a933132ca395497a8aa41a288fcb5304b62d428a4d149223e5254565511fa23e2b8aa4acad515ae2b0c4818ac0a9272ffca2a8bfca9231574a47c3432469523631f86411c3d522e2f88898a91314ac26f906ca90f074c21a9350a90b02141298203290724141005481807e094c0cd547f8e42165470d547d8bbe4b72a3dc3d307ce0f6445954798cce227a84fcd951b2e427aa3bcda31b3e427a75ace1923fe3ad2a3ac2a1217551ce29c8edca8e30fb401e900e9c7b4f0471e546f8bee17e470d546d9146013c201906ea8d7071c0e188b2a8d31fec78a885aa813170482c5405a8065014a0490e2a8cf3e6426582ad125a11faa32cd411a9a423aa31cc15193630946479461986e517ea0f93baa8a3229c19c83fd28a151765578ea515be2b849488ac1222d516e73988a0a8a3229c1629450a8b31bbc2f8905aa8af4d7c7b0cc33186a408460e915ea00b40147b08898a8ab0d4c453545387c222caa28c3db2191513e64c8fe6a89b14ac747544b964e09245945449914a427c46d90a0a88f218c74751278a6e10ec7cc512ba256449c5938b29163e2c4c4868b10a88b14ac43193cc9d1f22a4831895320cd3a662fb85f91c7d40ce51e90331d254d7644d8393071e46748f94d4988ca06640c98d491f0145168a2935c9c8f391c9ae51479c8e451a754cea91d31394e7298ae2a293447c572535da6ba4522929d35d19093a5e74b92531d1e2f5aa21ce9717a5510674b8bd09cff311c73f5269899a228c41f9268a83b3494a0e53f79baa4fda9f3cdd327cd47f66eb88051f0a44348fe90cea39b473c8e652c5859e0d0496254238fd2508aa0bc797282d50fe1a788a6a31b2294293918ca87b21f444e854726894b8e05d92e2a62f16142c39316a877229c1fe82c5218d4946928889ca4e71ccc93951ed8a8a47b28cfd19f113d45de3d09176a8731a142e1917ea39705e48e551a188460aac8d0500b8a72402a71ecd1d1c79503e024940ea79710dc9e550b7a16e229272dce5b113938ee3f98e3aa43b)) (q (ReplayFast.packedGroup 6 0x596624893c9250153d623794f50a56118ab2bc47108de1244af74f838296149ca7694f11f05576e7f295db1049397644e82611cb9595645383e323ee3c3ab27c8a1007a0f8cb2796429ed32d24a6c56519142227c3329331113558ee44c8fbd0802052c3329535113612ec47e84c9236e55d4b1d90312a5e55dab1dc14b2c7622a4347963d2ca23da4a9684611c3a11c4292809326560e0aabbc14b2c76594cb2891cf1ed21184abb8e1d03d64702abbc89d029658ec0c99577006a3e42b29c14b1152418cabc958908da117ab28cff1091e473cabc845eac9f4724994564d8cfa1b74861564b874e48cab09c401113217c41fa866f099212ec29b8e632c2622740eb94a321123e847268375236250242888eef1e2a11b487254b18aaa0f84a585649ac26398ab23d197279959162108f812ae5590e450803d2b75526ea4d889aa69b10048634ebb8a6e386475d934c9a9f530c6a793e0ac832b7cabf5095a12a426ab1fd329235554067369500ac7b473c2368e8f0a56117ab1dc47708de54b2a23c8a90ff6511ab1cc4212ad158de1ab96149e87147c7a15635855a39b49609500ac6712ccab9541d9d76507470c563197e2560ab17ce2d2919425617a9094a2171744885562d91324a3476395d2ac5704bc82d5629865a528ab13d3632292560458593412a7e5004583950b2c4b445c7aa5623810a40f2b10c6ef21ad587e0ed81dd1c31542e749950b259e28fab0ec8a7069e4adab0dc14503354ade95b88a6ac3300fc01e9076a7cb4f94453561787d641fab0ac099070140063f49000ac271a349675611920a421aaecd5d9192d4f0e82293c29ccf2cf4733560f9eaa2c1ab06cfe5104a3db42305453a8a641fab05cf5522313e9e19c8edb1f4d58266168c2f251e48cab03ce7d2c0b40d479b5603979e2f7a919c7e3246558065f89583182157fe89d95832bd936de6d88db703314c1e9839582ab33218cacc55fdab2638bc9e355fb983a2c7c93d8b4929b2510458d8b31226a2f8c5a28bf51d5255f45e6913b1d0b2f7c8145561960e5582879d0f31d0a134aafcc665113d57de7548b07168a558658893dd16365582af6cc1d182e57b2afacc211e753e9e1c5838705463e9aaf9c86310b557c65a28ea8a13b01d484e55ef8716530c9b6523ba73648eaaf6cc25228645c4a08941f22964eecaf5cc8f193657a67ee9304abcf0274820507fa0fe22826e0c52f1b820e2aaf2c52f0a223e72a58c255296141fe83f88cd20f9578e7b68824abc3146c0a584b3282a1182aefc4b32ad15776063809920bd576e7b69568abb3127424f8e1ca0033b5c80055d78b1240aa940d311006e4a0499d4f0f9e1e229a6dacc1318423d846da8c32abab09440ca55d38126504aae0c715105a5702ae8c2631cd1573e0ef9198ab9b3a042c84d6b9ad61182ae5c09d2759572612c83f329613c1e7678f06ab8f386cae2c5db2871529e73d8bc49d0f226444d88a31d0e165c3fa94a6ab870f9c71c55c18c922042adfd15b22b956f63ec90b6ab7722841f1909aab734eb444c54299152219ca1455b78cba227a7bbc8990fea177c82d51dba3b63ddaadac14321513b061a78ec0ab5b1a34ad655b3869e229aad8d36f1c8956be7c295a6ab5b1774a0455ab81c2037c0c955a98d161a347c294011f2e569295fd2bf1e05569e38787fd22e956963879174a89f452c9dd944e9fcf3f9c98252058b9a4812ad1c7e90e2a41da743ce87114556862e085db22fd54eea9d8e1cab3f4a3c70e959d985a0e84617558f83b6563a983cbdb11462f3c5ef9306ab371fdc835544f991e31fc64d8c8d289e4c129cdcc2d185e4a3c9cd8f70a59f170496755998e2a3de2acbc70f1ef1521e09f9486ab2b1c3c8bb5593964e54e45945591ab1e3862743cf851d0d563e09f90a8ab1b0d3c798520791520d0c9035001a43a1624800558b82ae4242ac4c14b22713a1e45187f51d0d4d0e3f49342a15f30b41ce8c2e9d73228c75c893f215d561e33f92ceab0b1e0470f540d9152143429690dc9b6b3d246054da9a03a3cda808d09b202236a46da50a78a1a144c45951398a56218c2305493869e4ae2aa0d54129263c846518ea722322cc489c550baa16429a918d4932a8248c297ed54125f94c2ea49954126154976aa0925324b954cea99950b2819399ea4995411ccd4daeaa0936aa053524caa090289fb3550492e522baa8248aa8aed49322b9447ea99950b223e3f6288ad50b2a66445289dd49322753cf6a498f3c9fab542c7ea5111aa1654cc8885113aa1654cc8894ea1aa163a829b0d50b2a664d82746d50b2a663a32749d50b1d253d56a998f54a21f54cca85910ea24b54cc8925121aa66448457c8b0e9e33550478c4f37aa823cdaac1d49318055606a998af6aaff54cc57a557da9263012abdc8a728a622cc1fa90c8aaef1194abb8d48aaf314ac28d9062aaef11cc8e05575849e070c0cc52058fd24812ab9c14b0a3611aa7a8cf5120b555c645490dd12124172ab7cf2911d64322911c6bd244555b60a090a8aad741348615099806a4262ab4c14b0a3611826dfd0451e0d36ce2328db308c236fc2325305aa82446c9825157aa66542c57e911322ae4454ab3cf531621559671888b2aac7199444d556196662bf488c555f9a7e0c52aaec60f20ed4e6641688a11eda20bc9cc555b90c6) (q (ReplayFast.packedGroup 6 0x322c0a58f2118fa1a3c60e8ca3209a02f444c8b3d0dde17648bf8b49187e486ca6c8afd28823a9c5f1939517ea2d14abe8ea922762f345ef9029199a146c1a788491e3a118c86b849122d64a32919c89f0cca48b4abf889b25222b0c55796710d1e19bc9349651217e052cb1e84cb11461cb4a268e3f2a16445c7aa8b0726c645248919581161644ac4029627225a229ca7a8f651916205480c8bd9099223f4b338f2118fa328c9a992332cb65024885834f124e2264b1d8e4d20022f1471692a3225e578c1a78ccd069a41148e381d3187e57eaaf1c8991d8e504a80ec14b09621494230549b8a42123423155fb967a57eab1ed269239e1084b1e93ef0cca526ab33d6672ce249a4b28889f217e052c80e84cb11461cb4af1944d1916201480c8bd9252223f425d88a71b923c8463e8c1d155e4d8c8a495812246328c33295350cde20547318ac3245a388cabf96272b2224a41df83b506720d346668c3f18165984b28889f2ce2229cac88339181630fc4948ccd069a249c55793632292448cac08665245a55fc585912b0cde49a485f814b203a132c451872d2bc651344028e6325222b0cb13912d0d1e542c88b8f551c46599c645901917b223f47908c7d19464d4cb2d94091c9a2cf45a494d91d2e44dc79e963b178a51045f18bf52afa57b4ac18bf117be2f347548b452ac241048e85661acc2094caa7940f2c262f148e8803f006e2c4490e877b167a5824985563b896658eaac8caaf113e19bcb3892692ca242fc0a5901d0996228c39695e3289a201473192910cca2b0c916957f2c4e53d47b28e232a6a599c5ec88fd114e372491982532cc21004b3495912ca2227cb3890bf1b92229c80e814b0996228c39695e324d2513491982532cce23f45ec9535100a398c3328ac30cde53d4916957f155e4a44b1396611f06302c2008f652cd2553c5e28e23191640647908c7d0d1e30749b191492b02448c6518e990bb250e461f910926aa57fcb2b8ccd167a49142318e1923a2471c58881e72cda4c2aac8d62d092243a4922846303ce5642b36d0e92b3d598680c8aaf26c645248919581161644ac89682530296553c5e2912f226e4a44347950b222e3d545838c8b1e4231f465188991d321764a1c8c3f22122bf475395ff199a4e545a594d928822f8c5fa957d227657b4ac18bf117be2f347548b3d16894e56ab08f53166157fe27b84e3040548ce0a5866f29ea201473188152a6a199434793532cb6548c9195667aca2227cb3888a707860f1485f814b203a132c451872d2bc646ac61f83bd167a4134934944d1916201480c8bd9252223f46e48f2118fa1a3c5579363229256048918ca30cca54d433788151cc62b0c91694f51c46542cabf8f65222e2c2cb138f55225644b45a494d91d2e44dc9198a2904a6030c8ff80bd2a9e4744ac78bc51622558466694412cce2d145f18fe31d522fd45e78fe126fa55f4aff52339eca442c26588a30e5a23f425d814b2cb61704a0488991c9a0e0487884712a5a118c25984b10a5614842939001216e376ca73839d2466463c9ca88b2a9eb4c8c40294f4abc71084af1501d913e199444d561382964c449bb81131f0254b423184b10a424dbab37c48f1d8e4a02ad8d5b1113142fe93487fb1fca1994396949aa89b576ca26567191521084b38953511523724b28889f084214dc6678aaf26c64524651814b0a3642fc453834f0aaa43949e68b3d2a5e07740ed8b112cde594444f88a90842146c93490bf114e4f34588853721ca076c0ee952f167a15541a78f21199e30745579363229256048918ca30e2a199444d8ac3245a132c948957f11462f64585872d203244ac58f8fe519163d9461f94d724f619bc3fe8f971692542cb0994d9222e28a474b8f5504a64cc489b9561178a2d14a208ea917c62f345fa8bdf2afa2fc489d9583182e30948a19171283e391c8a591531e323a6c7568f37203a3f7464d8c8f24a64d7c6da915d22b63f8cb3396691c324914b3091aaacdf31f4b1c941b08c63db42598471091e12345e28665113648b4265957f11464064b35966f1136132c5ec848d08e611c46458f211b923074ac09123080243acb2b9395116639841ce8c0b185e30fc985566f913259bc3f486ef0be259248ee966d1dd159beb308253235659bc0cd5671ab1a229ab37c0331c3159b62c6819aacd7463ca3583f5298559a6a078033076e4ddc6e65667913228f42ec943915fa44649b091592896492285fc8a90a36108429b88a7069e0f1487291ab03b647fa6e6d18f23d14a6e716929aac27388c3379401097615541a78dc90fd217ccb2485c12812584c44c8e4d1d76504c87880491b5a417c13188b31b9a0e9485f50f39f2e20926c4c8a7069e0f148d58665113623f4ac791feac2b1004b0a4f8388020ce47c14dcd867239848784e8591462f6480c8e84aa9f00f4aa7558d915214dcac65663acc637345888c1d155e4d8c8a49581224649a4651840107fa40cc4518bd928ba445c80c957f161644ac58f94d724f644bc5a4913729b251045f18bf52afa44ec8148bdf179a3aa45a295611eaa2b549488d8921e61342b32c3391cc20e2a971d2e32065598e56181b1158157ee58895faacc337241db83bb2502595cb2fc12927c5597601b819aacb7201478892cf1c7d5136a26960cabc749a48e795e32c79) (ReplayFast.packedGroup 6 0x42328acd1591fc540b61ef902cacff0d0ca83567d9e0a21ac3e055d191324dbcae888b2acf722649b79336a73f2264089939eacf3077403b8202acef01dc87f4e2f94aa294c7179248aceb0d0c1ef9220ace702f49fe90c2acdb0a7c85d4f839d8e39a284cc2cb21313e1e03d8f86ac27077c0f09328a69b0d3c9a6518382f2460a820c5dd24354276045909ca57f05ec0bc8e18a6c34d847f15527858a0f8ca9389292a2142660bd9098a1c7020c87155d9abb2325278bcb3d2be159861ad96609ce739cc78b92beacc33b3ca0a95ceab23229c1a795049d532cc4aab4f1d914e0d0c78e5157a2ae52cab14d6291ee93a1e44d88990de63a1a88ad1151d5141e6858895d20f157ee29e91daa4ef146c93b4fa58fd220c47d255e39eaa3a9a8acd1111ea645627d2c6e720e940d69dd8c7f191e323464d8c991fba40d2920d57d2482507aab2d0af2aca3e92b1dc447089a48c60cc88c7032d48b6916957eacc70abca61545da8ba55faac1cbf32b0543ce416866d0cde540c8794d858be21bbcb2651b1858a4adab2bcec72825538ea719184a6ab22a471f94289fb34eec7ec5029a39e1084a145157a2462cc2b1ac543055a0ff4b1a82cf2a01353e6a7838aa2d7229c19c8f1d87b6431a919c8310dce4d62a7acf6525194a0670c9653a6524af269cc2a721d534d620080ff07013cde3fd8fe4ac5f2954529962f249140d671a8e7d1e3240d474d8f371d5958de20496369b4f0d7c86254fd87ea22caa96c46911ea118a9e2d3c51c3940ce37590c2a89b4994b0e5519a332398a71cc4b10a260f9c12e8e38abdb40148d65577806e46de08981c5211946662ec9438aa8319b4731950324d5576e7168e4ea2473844589537da6fa3f8a717ce2f2919572eae58898aa772c9c594823d2a75573e0bc95ceace3099482f55eba4a6452caf553ad813a09949d6501f964e2ca499e8241047a407aa82c4012a0957560e195d4ac7b494c6475523a09a17c4a918ff69cef401473b537dac164562ac2cbeb17da52d4ac25011806a4042b12caaf11362b0c94896249faf560c7eb937caca3594444f963d217e3c8463e9671114e22747a98aaf26c645248918b132252560433295350cde226c561922d09964a44abf88a317b22c2c9a09019225a2cf45a494d91d2e44dcaed88051c7e322c78a954103ae2414666919911fa12cc7de91b72aed46665e2944117c62fd4abe913b233240649b191492b022c2c9a08b4929b251045f18bf52afa2c4c44e8ca3187e57b4ac18bf117be2f347548b45296654647aa9439222e3934a269032a333226404e944caa83227cb1e866f2bb6201478a95412ca242fc332889b2ce222742a18f65191638fc26588a320322f647a98aaf26c645248918b1322525604916957f16164d048968b3d1692536474b91370296526c80e84c9252223f425d8ac30cda54d47908c7d114e30746519199206239748e08899206622cc8c7946f222e0fd48578c3f1eaa52cc5a28ea928862f8c5fa957d227644f4a08952d08e23e04b328c0b29fa0fd471188fd0296369c1e283c32356386469a8d392ca6066a6d3cda7077e4b547364da78a8611c4a8d83811b4e36b472690fd250153f660a8c25186e507c9dd936b29fa3332a96c14b18fa54b423184b30a362f146668bcd29e95136132931aa9eb57b4b33cbdf2c61594e12d9386abb7594444f963d217e550480e86651136132c451872d099223f43379535029659c4453889d0a8649a4aed93ef2a5a594caba8db308e2123ca978f1507ea46648e08e271f02463ca80803121cd5506b38889d1ea62abc9b1914922462c4c8949581113e1994916957f16164d0489696511136132c451901909924a4425d8ac32a6a58f485f814b18fa307493491cf08da1084a1493ef08be333457e951929aa594caba85250a422c145a58c0b2a5e22cca6c9031167a42bc74b9033222e30fc7aa9540ac7b59c445388a9113a108428d93ccace3594444f9671217e052cb1e96671e4231f43478c1d155e4d8c8a49581224649a465186652a6a19bc44d8ac3245a53d425d84cb25221324abf88a317b22c2c3969019225651344028e3f19163d94453950b2c4e445c8968f55160e48cc9988bc5225e44dc78e916b1d3217648ab8c3f24360d3c19c8afd199a302c7538f3d272a2d2ca6c944117c640a45ef8bcd1d522cf45a25157aca2227cb3890bf2cce052cb1e95350cca226c916957f0996228c5ec92690e5a51343378e3f29ea3d9440288a7155e4a4456196270d1e542c88b8f5524663c749b1914922465604585912b225a4cc45e2912f04a628a45838e231916205426488fd09764074a4d86ef1d3217648bf921b22122bf4753939516965364a20915708024dbc9aa935701da595c459946b0066491423182631c3242140f391c6a2af30fc44d9331178a132c451872d099212ec561901d0296526c7908c7d194628f48ab8f3507ea4154459946b200a3d2c8d88d85167a598c28d8ccca2af30fc9988bc504a61324948901d0296526c7908c7d183a2abc7fc90c518161fac1ec946b2902066c83b803701ae1eacb2b8a53185e118c8ab851b1d5248c28b5c253203a052ca4d889908024dbcb16849121d2118c0f9824326ae22ca918cccd24613c7680c8aaf26c645248919581161644ac8969331178a44bc89b8253160e))))) (q (q (q (ReplayFast.packedGroup 6 0x3ab46d48fdd1936323c9dd941f186e309c6088c13181645748ad951f2222295452993ff029604849a456a1913e132c332889aab372204acd54619fc258c4ac1901917b6456aa04c4210a364f32b49c8a712521554a228f21084231f471d913b113e49a4b288dc915fa58e40a5851b1eda36c4a4d952d08e211bc239848f19161244b49889f0996199444d569391462f649f7866f2a6a1994ac7889b2d262f1459e8aaf26c645248908b0922563a6c80c913715862b2c44d92912c822c14590901b1ed251045f18bf52afa1cb481087e9187e5024ad68e631c7e1c2c77493cd1dd637b48598b112a5e1dd458d93c7166257c45e68bdf2c625a2489f941122965184b128e93147e17c437796a0a8c330fc3f490190e5a2f148108ca32b5a398c71f870b199e4f346f690b322a62c443ba8f1922324f1c756951f1b52456c7ee915d1936304ca305409913a075c9e68e3f26a6213ca0495a11c9a40bc44c569384a64a3403e93690402091445983d926760f1485d91fead43183c8615461991e309ca3054459c7644ec44f965124d2372445390bf105a51142aa866f21e619946ea889b11fa132c25d88a30e5a1084b50931d0b8640b4ae28899017a094cb49803f243a5a7c3ba877b2b8a22642e188710e2a17747df921b0da21a943248ecd29f242f4b4e56a1913e44ec4538421217e5a84b289021113e44ec71d8bc50cca226c2658bd911464064557866f24d243cc453944514523a7475292912c822b0c6ea962726c645248908b0b22562cf47b4912d226e51045f18bf52afa58945838afd1d4e4e54af88bcd17be58c4b44913f0e5a108447e95352b1e094c25d8e23217e333c49485550e2a20b46518dc92b521774b4b87f50bee1bbc8bf910b2212430c96e8e231252155438a80bd267e0edc8be940f1bda586470c92b301da51d4b4c52dda5ba415482d9237200a381c7168d89076e0ee48be92df2d02586470c80ed28ea5a6a6c4cd8901ca03a4b0c803f23ca1f9c3d4921d1c6e1d4478288810fa15a5e64590192522388c59e8a29125215545e28aaf113228fc05e92e72d2e0edca0791ab1c315a5e61f969522b645746098c27186e507cb4b9145181645846198f212bd55a8644e851b27995a7e44e853903ae4f340fb9392ad3b0464074569b824e3872b4cce2d1d8d57ae9af95eaad2f094c28f808506e25a5c074814526de370c10056978a3e02141b880e926de0eb4763569595fa444ca8f956726c14cfe71180870b7a03940748033007e4dbc70c921d0a5a3b5c71693c91d8e0a847b14e3b913e1994998889aa88b1fa438a90bf24d243ccad685c1113a1084a2256918a3e4f32a22d3cd288a147c7bc568f913a1994ad3889aad2702f4129931101ca4dbc0f8968c9b4b22740eb9617272544ee450889f2ca2372489d82532a6a199444d88fd099612ec45195af1c46229c2aa89291b4a5a4c4509651113e199444d84cb114644ecad78dd5114e24a42aa84bb11fa54d43378dc92b521774b4794a3078a12ccb214da5913a14e4ad381d72c2e420c0d081af27da46b409f919723563862a51c3e31c46094c01e937701ca4c44043917f11324dbc84c91972b1e5a349948e1903de51d48c85617914258a4b0b94a2ad1b14b428890e4ad275a4c44f904d114259446e4913b0cde199444d84cb0976228c45395af0aaa0f141dc8dd52b5a41fc44e853903ae58a48448e4d28123c54b455629a9460cc4b1455af8cda56bc7314ecb913a09947655693ad26227429c88a712521554450889f2ca2372489d81d72d1a3694332889e9b4b226c47e84bb1cba19b433795352b4e3694b4894a311661fec8449393210638dc72688991caa1fd42f88e3b20b618e431d933f25d61cdc7c28f152811569e9f282cb058e569c7318e232c93465c8e85691913a14e447e81d71cba12ec4508da5294622cc84490830a2206bc9e692bd0136465a6d2c8a107ae431c6d2907ead1b229c450892911460b14b4683e3218d5a4e44f9651114e228489d96932d2224a445093e50e6e592444c840107c6431ab49c89f1146132c332889aab5b17ccad656918cda569c731935b2b595a3e431887d28d15a3645082c505f60ec483f568b884258cc28d846f21c944ee21095deabd3494c6478f2119364544af44e9798164c2a960c359258153e670f8ecd21814a7e45283ed253d39ce73988a69a3f348c68f94f89c7b348c6928e3ca25b44b474b54d7a9ae3a5a897d12d225d3a6ea6b912e9e333c6474d4ea39e323a8aabed57d22755a26abe8c16ab0355f460a4e539ca656028a4d1492b0153665a594d8aaff2b84abf530ba2424c2ab11c3df2c455a1e1a79522a00340044505685a89a229ab3fd67f114d59d6b3a88a6a69b4d344535683a91e229a8d8d1b1114d5416a8288a6ab33566445255ddabba2262af2d5e511513d0e7a188a8ac9b593444f55a58f2a5692b40c037025a03b2a92c1d72a495246a4888a6a8b3516444c53f79ba24fda9f3cdcf27cd47f66ea91fca21b37546eb910caac3107c0be84a725a5549ea9388a69b0b361444f55cf885e573a71cc5551c7152c625b94b0ab0f16fcac35205a40a2292ab7d56f114d54f6826953ca97f02e4a5f52c588464b12939c79b24e5468619d91a0a2af455cab04db59b6a3f2a6d1cd691b4552cea5995609fc700dc08981c50086) (ReplayFast.packedGroup 6 0x57ae01e83e301cd38de3ce879b1cc558e6b1c910aad3705ec72c56818f3a1e6c7314d89a2164574b1c4e078bbe435ab4cc4c11cb94cfe1ec83f52a294b767828eb8a217227c454910b25b61e743cd8e62a6af1cb445052db913e22a444e868f1cba5944a2384c9258621f496d93250a56473c402814b2a5a40744538491091e398c0bf95ad0bba094c946936900fa0804122824d244e435c9ab93fca217130472e4e9594523a52b4bcd2b2d393eae4af8faaad3b34a4696928ca17b2fd4abe54f99816457a79bc72d1e6d486ea8f8e112d2940be7888dfd1dbd59f645484210a6e3baa867d6952222433a774d019178d433e708951e9d0b228c4508bc520322f345fa957d1d095086a1090769e8f1c543a650cd91462f6480c95bea947108428d94a31e6159a69ad964c9d97354c1c050e1914e0f641fc90c4aacb30bc1d29564ad1b0f64913508387c650ea83fc8a10e5a4002743c8a317b639ecb3354a388de54b2960c2cf258147962e088630e2a1fa47bc833923c94bce12992f2ab53100405e9514a3cb1c544318fb10b823934acc91e50f81397644f86651135534e3f494d2a3cb0e5c87855c38a4a570a756c5d51e713c6678c8eaca213024c7a753bfa29630449158c27277d50f6a97868721bd52c60ef8eaaa2bb457426094b0a7430d3c9d05617855e0e126d2c5d920a94f460eb93d0ab4f21c4ade5123aaae448c88a54b19136199444f53a188024e829c2c899205a5642adec5cb2b7937e66fc8e151e994f161d093c49ebf510c5f1524197ea4902aedd5db1efd43fe0f090fe9f5b251479c54878302521a9d0c53d27414e5644c80b927293a4633e92230d493a8e7518e90ad1f4f74af84f258b96175c8605207a40e24c4792505d92624172b24c2c7059659226d7cdaf116556963fe95a4a01f094c0f8900e9ba73a4c88b546997c656565fa9580a17707748cb81dd03b64ca470c8ecf2175514e1ed956e9f4b0d3c7d24f2586863c92b49cc81191a32747ee8e351d465a4c748515d913e457421090bf227656344535095807a0f8c072515da4d2594489d88a1007a457444f88a707c6425443187fb28a64eac451889d2b2a56bc7118dcf2a6a1994a34889b0976132447e8dd32b8a226405e826521325a3c8cb96431eda20947d68f031da213f47af938501ea06340734dd38cca226caca88631b9e51a434c8dd3113a14e445083e3007a094ca5881d72b4e3694b0b8899287a51bc3fa85db1caa442482d80e323ca081a84ac8a7113e4574b28913b212a3974b28889f212a228cad78dcf114e457489d95a90bba528a72ec89d0a72228cad78dd303ae397482680bd018647dc7438f3123963b3a72ec89d03ae2284a588539007a228cad78e2307c64c44a9a8665113612ec26488fd2b4e397483f96171b5e420c45981af2d1a4af48cb51e58a224792a51ce23114254d4332889b0976132447e94a3018647dcac791ff1d9e4ca485dd0bb08f63cc2a51d4b104a6388c1f1803d01ce0394a51808722fe22649b790990a5a1444767919703b6438284ac89f0996199444d562994aa4794529515d913e228401e965122ba58a445388a307c642528aec89f2ca2229c8ae889f0996199444d515d914656bcad694091139514e450909589664252b14d59510c61fec9d5889d0a72229c45094b103ae19b433786651cc64d6c78a889b1f6212ec26488fd1cba569c7269089114208dcb149452ab2b1cdcaca4fa58a6e437a99ed6312b0652d48ad933d2a3d4f161d3839d278944ee250913aad4332046468c9d1fba38d478c8ead2d27581473e8f21193151165e29460a8af4584a2b539581323d3a753cafd160a3a9c9ca513b9b92594444f913b288a108445396932d42228c7d2915d09c613dca96847108e63b2cae28ff31cc53b2e210952d0922227429c89290aaa226405e93c92a6a1994755889b04ca3b2ca138fd107760244b34515d9f4a2274a0488a69fe71c849395669a7523cfaad0cc27186d4ea60218f80a84f503ca134fa5ad26229c4948555288a108444f96511b923e942718867275213dc402952d2a3211c423988992a6a199473191011136388cad680bd091e094cb2c95a1019259a2ad0c3b7284d3e9628d8fa4a0370abc7b14e3b813a504a7d2caaf1f4a28a474e8ea5199e5a4c708913b2d42228c80c872d17b2229c59e8929288a3c842108c7d1c762f1444f9651204249a46518dc926c64524890952d08e211bc2478c8b0922124c77592490cca226c5619625252259045858b0722562c8480d8e9b1ed244dca208be317ea55f4ad086ef2b361fd4a8c8c3f0e423ae477e8ff30c3e28f48878b312be22f345ef96312d1244fca08914b22a63c647568da91fba326c64793bb283e30dc6138c1322ba456ca8f911128122c427f9c7790dde19f48cf90c30dbe3fcc86655a1a5221084a968491091a506c5148e11114640645ec8b3d125215548108899147e02f49e48c3f2b42573c132821903c259ec7a383bb0092509a866cfbf1e0a21ac43b90cc9f4b227cb4996a111465944ad6913b1f4a17343f4867d0e5a38ec731870b0e42433c40a90b31dd21de430093f12c9a1bc47f9967cab432abc9b1914922422b2cb208b0b22563a6c89b8b071642406c7b4944117c62fd4abe8f2118fa2c449ee95f1179a2f7cb189689227e50448a591531e32)) (q (ReplayFast.packedGroup 6 0x463c0be9230ad5f129c8d456ad8b9a1fa43e0545b8fd6516ab55c5430719562e7c08e1d1eea562ab54cf6d10660662b53c3fd2d4b0ab4a6150918a424242b15c08f1c31579644c809321e2359c830564fabde3d8a8abce9d223a2b2cb208b07221e455c7aa5183886a10cc8ff54a5855610cca52537385564dca85dcc9b260b3f7498253cf91363ffc9e7918ea4a322743779250ab93071401b91e8ac871fac1ef8df8aacb55946164d6d8132504a81dd1872075448e8899122aba7226408895d2a6c32c4c9b056719132025cb38551980ee4e327e4c40707f251aab13c0491c3137fe44c8a3f25ce3a82937c41f1f0249ba81dd03b1bfd5a765e290ccac53174c82c54b39c9a189482f550b84b6052c0c9549b8d1e41a2a94d1e91af254a2a51cedb2749577eaef88a6a5eb094c97a5699838a011c7ac55139db64674a895567a3aa3d8a88ac343292d3a9e44c8f81244e010c131811d1cd1545645384012a2951c6042825328e15a565148899147e4b9cb4a55e9991657a27aace9d223a2b2cb2091171eaa3a9c57e9113222a559caab510baa064fdc70d5243a4861e2c7324eeb8a723baa9abcf81247b0a94243530b87fa011c0268e6d2bdd59ae0a4849108c5591645488632c893fb644e815f1fd955ce7b79404ab8712942ab82592b854e360a5938cac8b45e4831522f914e157491752b186564ac2a54d4a908c14f069e08e18a13b075c44e53c1ac3e4f0484e52fba5f6504a76fce411dbd3a5e0af889ca12b094c84a52df81363e0a6d8cf3d22793716134904aa41f0a9418b83149c0b38147d6920eabbf47fc7945209a4122282a02cf75280a387280bc1d3202d37fe70c8f91202d383e0ad8e6ca023099444e542b91521a3ca155633a08a431aa16c8a90d0e50b2b45d1ff218d55a66cf8d952ad135f66be8200aad3057c24150919b7a0802953cc8b1e424a9aae3cebf2b8d44ee0c3913a9b0335dc6c09390a49f493c4504dbd8496091c70e4dbb9b7636f48484e37913a09947c151cb83b6472a86cd2912c81574644c804f1f5e0c94ae854c98a6e53226dfcdbf114d435686a90d912a222726e4c1dd2209362603e80eca45f229c168922ea80b01f4a024f93a00a013c82a4f83913a14e40af8fd0a68b227429c9344abf757ec44e53db960a4f6caf84e4b8dde392a6b9c8991ae63e0aadac18503b6056cada4d1f8a6e347aa05c8990222502a6cdcd951b36420296dc15509224a2a7b7c2331edd40d660e8db522e24d7c73f90349b7f100c6df513b830a38627b7c1491edd4f1e027840328da1df418a53ab8ff64eaaa5ac899017a2264132809d0802390a899cbd9114644dc8998beb17da52d45f1878128824f1ca6ccb3129b152be36294af2a71397672e84cb2275446688c8e9d2c4955763f4955ca27744ec96d8f931b12372444f8e5d1c6e55a4453817f0aaa23f445084b308425a2c0a5958f2c660774aba963f26521234808563fac7e3862ab4c8a324d2227c96d913b1b1212847c98e5d2ad24fbc8e78e0f1bfe05fc3378e631d7e229c71195df11fa14dcac782531b8a36c46e4844b1eca491470c91ff006647a40e181a5231e4cac96f807d076e0eec0778d5921e1577e72e9269113e362489d92db094255a445193ef114e094c59e9291155e4d8c3328ac3159659046ff866f1d7e307461f817f239e406471b8ccf19462f64588889d229231f4aef851b2d2e2f14a968c8b1e423e04248928f2c463a5aab4c2531146406444f92db227636242508e37199e328c5ec8f931b9239749488b11113a2abc9b191492662146c0a58bc502fe1994336866f1f1a5a5c0c9819915863afc0198acb183a229c61f96412b3e1554b118b3d181655a493496a3239e591429b95731a6211c4246966aaad331f4ab48c8b09e2505498580c1247a57628e6ce931d3a28fc6c28a28a5b7227c454913b0f3a1e6c731513b9b12397489d84c125b5362672e8d89239a132c45184b326ad473672e84cb113e473488587990f2a398a885d10b114e0d3cb4c515d900a398aa34d44128d14906a2093bb17c64902b4cd269113e5a646c48f6d239a442c8ae84b3187e228c4509019114e2f1479084b111ea31f472e84c917b220948e790211b62328c9488b11113a2abc9b19149224214dca51851b29361a3c64588052a5a2cf47b2817f0cca19bc73184911586542cad68acb2c4a28a4b2094b32c52094c946969d1616589ca6c95f1265a588c895912f28822f3460591371f922f7c79e95812c6244fc6089411184e452c61b941f2776323c64d8fdd1c6a3a8cb028e7d1932323463f935f18664584866951f2232444457e9519147d473672e84cb114647343968d89096622828e6d10b2d3259447c98d891eda49a444f8e37104a473c29b8f309d23376c3248e90ad4720b439688249b1339742658d88a1bf18f407756398be259326c4d26922165a646c488a32c72229c86f8f932d4602f488388a1105a473441256a3913e227444c86ef1cba442c6c488a71f2638dcb5188a11ada3fdc79a83f51142590c16583e3007a226426484bb04a65634ae490bb2306593c8cb95e5220a17c403b88b31c9a58ac07750dfa7ca1cb4b214d6d8a6e41348fb8d6d21be096ca979672ad4749a488596991b1258e47c9882d239a20926b6c0c1007a35b499491ab23fd35b60bc8d6d0325) (ReplayFast.packedGroup 6 0x479e452833923cd5df60e091e8acdb0a24b36536f8a5649f29a8c14326a157a6a0f935f1c8e57a29e4d3c9092e126c9b7577b8efa0cbc45057798cba227abbbc8a50a324bb2b72c8a500fe5b9296fd2df11395dd632e889ea67b58c499e8becaee74734b1250bb991e453485d507d852241f2bb8c543269d5dbe1f180eeaedb3dacbaa8d312e714c9e99388a4aed73d9470e4e4b91321fd47254ed58a6e3b5276ec83d11360aac76e57698842489c23351898686462294ec3df25395d9e0ad8ef49e4b488c7668f251c3d36be32e889ea97322a42ac94b8a10f35646b29086aa1b021c042950d20b1519644d84c902be51926dccdb91b5d5d960a0842508c95d6e3fd975aaec7229c200916a9aff35fcbb0c1551c395d7e45283df265d45e68bc88a8aebb14dc19e92e8ac8b22a43cd9644a2f345e4badc8652cc95d6690a9236aeaf0f7cb9c57559ed65d1aba9d3df24dd5d460218e44a37746ec15392d8ae9f228c20482ad2939497e451877b24bd3f46a9a9269129a5a62915c89b02f609940249042ae1b5c3445352bb883e4aea935c8a90a321084775508b9c9a177c84553eb8a7210849f55301a60249aab6dcc11184e450ca08914b2db648aa844cd5921114c4605e9310ac2358447e8533dac624cf43c08beaae9b3d246194f9daa5e1a1c95450e3812a438a7e2c8a90ff63f12af9c87d2be5569639b95a4a0bb22a482e8f9cabe71e5c3fd95f2ae971084ba35749855a10241c657479c3a3e04b8150159c82057c80a5745819a034486855fb8b2642d284ed09d2bf55d0e34386dd23715d064028e051c7d5cfe45484310aba5632b9ed0050b2e3a7ab9dc265009e06fab9ccec71ff63872b9bc55b2e695bce45096f321655cd61ff904aae632294b988339114d4aa612992a8ae635cc432e8665113654d42539733114a229c29383df25d95cc6b9888a4ae67051c0e09230ae631974332889b114e0ce41ef92931a5a5ac2b97d2d51c315cb645493392851412682490c311363954027817f1bc55cae7a9927111395ca62c586e30c253fae28d8feb1151455e91c889aa5a33cd41828efc9ca7394c56a914926c62abc4808ad69eab41342fd4e75807e39d28f2c79d23c9590e1f19642ac93057cb245123a2463d52b1fce6d2c7d5a7eb4f88a8a49f493c96852af83ae4aba746ce8d22ad5b2674696c8ae4f398c44f5669acd2227aaaed55d11413a466ef8e90ace74134b3955c190e25702702cdcf1cc55b8eb7188a6ad335a6444d540ba8162262b5ed6bd1135542e371950aaa2b5154a8a4e039c063812725ce4b11314cfe99f88a6ab6b10e4ada50418f324102903d207115156f6ade88a49f4b3e9445454d3a9a62292ad3d5a711495c96332889eae47199444f5691ad2222a2b90c43903be4d42b32c8a920da258c83150ff869643fa7d6c89d1f5a436aa59ce552965405e2159016a4730b4c91c54af8d8e52bab3bc1d52ced48ce4309232ab371becacd5409a81222a2960c437258156b63cc95acab8b1e64ae256d1ada25adaa7ed4fd2cc95c7e210900aae3b39543778fd0a8932294148839128915c6e8c79096ae3346747914d939b22364c23e5717a48a3862af3d5e711313f6663e8fd89dbb49a42a18edc9c7738ec44c5715807e0392b89c5431ec9546e76d951a9ae31fecb694d3d9b2634f46b85071a0e235148374ff582963fd2b88c7fb2aa558a62dc96289feb12cc7fa5445a88a2282b7ed6fd1149526ea4d88a8ae1f3abc7794d7f9ffe350c6bf4ef391463bcc46990709fcf32646668fe6ae1b45eca48570ba7c64592745c4271d155c261ee83d528d535866b08d57210d5c1e6b48d5d210d5c161ee83d5244d5c0e14a952cae0308cc87454838296149ca4194b6adff229414b918c9af300f46bc56fd85164342b7dce63113d597e0238ed8a7c74f8cb2f81231f014596a6391651f015be644c8403009e4dfab7bc15b1c314cce45283df00f25bd499d90a31ace4ccab7ac8a507be01e486856f3927641cab78c28f08c558e6b1c889eac67229c2019632addf35a46ae822eaddb0abc23f4d439ffe350c6f156eb9d8e08ec9b756e984a6052c97988ff0321423e47f908eadcf413486356e5872a428ab71c3df2a1d50aea1588a89ccb228c265804f1cca5272a15d42b12ce4c9287fc07921fd5b868cb96df854a5262b6ecc27228650448a591531e3236a47ee96db9936323c9dd941f2db33d2461b56d78a56147c83656d58802229ab69c82d1f3d53be44f85f129dd5b46b20903f28b95b3e333889ea95752ac23e53b58a724ed291ecec7279248f2b66c55d114d4d5e9ab8e1ca5ef0ab497b5475850e51d2b65cc1d22e2507c6458c7d2776323c8a88f2120695b268ab95f0ad8f4cb49ba56c5a29640d2b61cc3526bd502e132940a9aeb226c70e918f1aea4e428b3c89b231e38740aa93909af335e48b356c1a31e3ffa8b3cec722cd5afe0e0918f1d8e3fee03f933a9e033c047fd53c5874a4f12b57c17d2d5d5af60e081531ffd442644c811122115aee03c933aac9f07040e2918f054e593a71ec0991c795ae672a919a9ff73fec42d5303913a1bbc9814eeb9dd622a2732c91b2101490e92187891cc942966b38d59070d4ede45293b721495ade88e889b15862b2c86c56b5960a4d04590927aad6734bc69480931db60e1ab58c4a70296))) (q (q (ReplayFast.packedGroup 6 0x75c7755583ac62560caa1915aadff22941f696fea713226c02784cb27115f462658e6aaf9f0aa4a4c542b91521e8ca1557cd9152146cb3e4f2f80ee4252af0cd25051a5782967c695259d542e8ef94fe9eb7229403d8f5aaac70eb41d4946aa5830b242ae84a2a787349469193c2abf705f46998d2f1a5613048b3506b82ae12442404eab9d5638627dad3e5218d42d6362823911395dee61687dd185d5f1e84c8e18af2b423c6f1527197b6228c8989137294e5102b69d3e5058a5b4c45052a3a4ca58ca85dd3bb21753e2644e85391f1139ae45183fd1cd550c6a1888a0af97044c971c03701dd381e43e8e06a93b228c201949cad371a648bf54ad822252b281fc89b158240fcbe15517ad6a3da27abc82d0e1a3d5a9d4c45708b656ea9eec26527b93bf680283091df94de644c848f09223b1c2008e4526f24ea2afbd1a51da5517636c86e511693af66938d21115210dc75e5135abde121aa49d493114d366644d900b28e636646bf51cb8872472a898d131226a550c5f152b3a56628f4749945d2bee57e4b124f07914e100c05e8f06a323094cac9803723214acea9a92b2a22f3a7488b57c9914e0d0cbdc52b3a5665f2457e81db03ba545cb4d9265114d5a6e451969b114d545ebe48b3d2be24acc7498a3f03ae227444f8e9d145217c45888afd084254bca8b95f925663a745148e93147e5f240eb889d2a5e227c2f897b50c1e182430886d90dca07740ed92e31c320aa459e95f11622094c57e97cb113648b402784cb160a3a7c58d8b31164e2ca49519271265a078c36497952f8e132c02782a90202067ca4e831527da48c495888a10e5a4b22be3cf4b1f9a0724be3977b0dde164c85a87551f6a1e1431b88b50d5241aabbdd46d114d5e5659e95f103ae2c4457e8b0516362cc4996889b0996013c1549795212e04040e281c9231e527418a97c72ef657eaa8bc8a32f6a184430788a72a2e075c44e889f04a607740ed8907164e4a8c938944b265a078c0f292c1281e558a960c0bd1c323b3c96083e328ea3e2aa8bcb3116362c14afc922cad374f9459e95f11d2628fc74e8a29113e17c40eb8b11113a094c0ee81db120e1084a97932911425ed4308860f2bf2226c9168b0516362cc459392a324e2078c76b92c125925a6cb0f52c191421cb476b92c1259242c4416917308c13e6e0af9794af935f249598e9d14523a4c51f952f1f36227c2f897b49f374acc74e8a290dba227a748c6dd0b9a21c474852b3a8ba227cafb86652c495b5606c8e449c2f54bc8614e138aaa156445955d791421af47df95d69e0f229c93292391e0d48de451872d246d527e224845124615f2ebe581d711395f2e44f84212f96199491695f72c4a3a4c51f8e9d145217c4377961f113654bc59e964d2f6a57c457e825b0dca1b6430886090c1e075c5828b1116362cc45948b270d9249c495185f10dde389c409881b1cc6527c2ec8e13007a4644a3a82c7114d4b06450902b20ee3b5c8b992c11145384e4508e132056387c3c787911bd622d470b8636af975f2c024804b113620f445157cbaf9649a441e88a308120ab483782d3114d56ce76393c9054e3d8abe5c421245a227cafb96251d2628fc74e8a292f9614dc05d803324d2480458895b32daa17c4377952f233648b444d92b301fe2cf46c28f9b2be22bf48c89516a567226c7a5964f0222024c08755d7abae4acabe5c89f11365f2c45187f50bbe00cc2f886ef2a5e5ed4a8586090c22183c40984b31e5d3cce1a18f329e5f3cbc31b57cba472229a9c4c89b02be4e22a51cd331a5a528c45257c983ae2272be3cafd03ae2c1459e889d16222c6caf895fd16615f16453917b20254646593932d03c646429ebc1a327ad5f0e56596409b4b2264a378da51c353bb64168825114e20f477657c1914e4ca4bdfc3e32bbd3c5e59e8f68a7bb4f7478b55f783ae2cf4afb57bd999e13ec66657bb914a39849d257b9a4ca5b8abdbc8a51c3a3b6c15390a11b3e3d8a7ffcd43256a3ffaba5cd311a6634b428c974aa06b30746068c11184e5b648a38fcb1cfe4eec8a69034ab5356a4453568d87ce5a32a63ce611db6094409494c6aa53039c9bb9528a90f521c70c57b5913e1bbc8614d1f8996347abd9c3ab1c655ec658f8b34af5f41c4af75229825e48a2bd6c8a317b24064b3352ef91520cf497757ab9ab635a41c357a988ee11e46f1551b8672546abd3c14f1e155e962e68612af4740149f282ad07fa132c3b0906ea6b31b949ac571d8d1e41b2a2cce4d012a516444e50539132413c8298e4d2e395e8699094c0a88f0ce41a78353288e2292bcfc5450a7a41b2760cec111515e761fa8e32af373c1442f93589aff22740af8d43268a3e0c6ad8d7eaf3300ec0e28194a93b228c154949caf2b5e5444d5797913a1bbc2ef8e00af2b132c6f15793825a038a8e3c159238d568ead188a0a0fb0c5c83e56fd914a021428f96fcaf23401493486791bc5555e8888f532aad48369068898aeb75d6c4544fa787fa3e9ab87c8a3058a5c3aa44c54529115e3e0a5954eaf1712ccbc5578d914a3b6c9db578ba352467476d803b23d15e2619e97769a7f226c0e291e91a7e3d2abc3c5191da9480e3d19202af0b201c71f8f0d24055e0e29585192cc95e06093807f01c5462e45083ed007a462abbfcc7d2775597e44d81c52cbd) (ReplayFast.packedGroup 6 0x3f1aac2cbcf1fc1379e6f39072a2c34584ba64d7d88fe24c424154e5867e539283ed07d114151f6377947c9b07360c6be54c589825312907c4cb009e100c90751778e1a45dab67c1892d9e226a9a3c4a7268d4b0625492c0ad4b14dcb524f7f9efe56144508e7b1145393e72794eb27e9562645182d12e9d525645487a1264950be85e949d2af940ce2f886d920654c5627184e5202540fe74e903f155d470e1f191c2a2d745ac45354619fc25184ac08c112cb55dce5609772acb7322cb6e92fca0575654ac0949daa862f7abbfd77f26d5395e72b891f21014e7e44c8403273d557e44f85432ffe199444d4d4b9a96557a692c3df1ee5349e4518d271a4a4994a4e57519132044cba8524b8ebe1d6485953239d1e418ca979030acdf227404e9031120a4c6aabfc89f09960ab41a78353009e1024abf966f2646473c952848328ce02f4247837d24954c8e454932328cd59beabf834f1152132c1568339114a0d4c02784091caa098c1328269113a1a3ca3385450a620df4991927d285a473c29592a50906123cb37866526a619bc861825b02fe40acb2d814b212e0f048c79369282540ae132889d0d1e39549a990c3102a013c8378315205609a41318eaf06324c54a179495239e099444e868f1caa4d4c32e90c304b656241719194a92b02f412c9406a05722849e3872d0fd2183c815566f817a5a34b37557f82b648e47364e9d9d3a5904abf9495222d60be332889eb05b07ec0ff80e4a5fb302c4528c8b25f95e56bca889ab057461c994509f8966439aa3bd477213e11fac14c89901ca03bc2f8863d1ea1609e10d821f1e156096332865d2662226a8e1c03923854a76042929ca6eb547c9ba960aa31b0f7c8c65823a52259028b5c3fd058a45aa9c0c89904ca4e02b45d68b114d521629394849f4f07140e08fa6b043229419c92ecb03f157429b950b2ac134e68c78d39303b463c1cc839f28d538de44e91a51c6d606e29b82ad2c6d3e260ef8f88b03322a429b8f42a7fb41249fe90c2b02f555c9a05815a22e582ac09cb112c154db6a8e94a926d9604644e8b131ea6603e58d94d8b01b04fcb905343a6862292749ce932c8255fca4a8dd2aee76014565957f207e2abc6e94fab914a1c544388fab240949eec02911d2d6f28fcbfa8a28aa2f4494a8b58099d4a555c89597fd301140d681a88a4abaf1afcaeb558197ee5602b44cbf72d1155f65fb957ca2632fd4b445443a88644c28e6d44317c95106a209130aab351045f255f1966657c2729ce53161154367298b0aa243394c8905149a2922c22aabd14916153a968a49120aa6754cc5834e9d9d3a3a9288ece9d22393a4e7498ea49b33366444e4d7f9afe226a746ce8d2aad373e6e7950ca60323f44518e6b02b64992b5dcd252d7557deafb88a8a7af069c9eb57b9af72229a6ebcdd72601448e7469122a097103482556d385a25b4aa2cc09328b14d460e99350af0f0cf4bc35803869e229a9dcc86d277159166ea9644a55f10849575711ae2222a2880c17922013e1e0638f86a9af197444f4f519ea22262860c5d721813d5e7ab88a09dfb49a477e53c386a24f0a967c79d259d57eeafd889aabc33484af057f98bb21a348bf51c783a6471a702cdd11c094b4693492d09c07380c44e50418cfe4102b68cb3d1d3a44748a48899147e3f5497396d12ff2535c7b498032ab254cc8b68aaea21f226451f92e7221d5566561889b113228fc9739558afe32cf45618e53113a2c44bf891cd29ae5adc93d58079586394c91697f9167a535c7b498072ee6600a9d6c4012759602e45182c51cd54fa63d193e8aa2f44aca8b58099ed2535aa8bd51729ad49ee93d8f68b00f2c2c9a058059d264472c01cb0b160e54fac00c89d16263d4cbd857ff82be519abfec89d16223844bd857fb822201fc07757f9a2422c2c89557f79e1a4c9293dcb0b163e49ea7eac899147e4b9c7ea57f58dde58e2bf9ce5315fa4484584912aafe32c4444e9121225244ac7088afd16115fbe45283432dfd5fb696291fead035a0444f50a59132024c8529060afd7401c8c7510182b6440290dd4bf2651444e889921aad3b5a74450533d97b22f7c451933d1d0e2f127eccc7d227e50449fc8fd8a8cb4f8c44d889d04ce057ca3290871f013e1e1a28f86aa573fbca9580e8aa23229c1689510ace3226420196709f533ea4aa24f1f8bca3c7c73b4f1d914e0b1478e4f6f83ae3dbabf4d6fd1c314d86042851f271f076c9c7521ba4364d82781d0c709ea3c0a794c4f309f23ca2b38c899009e59c2a8ccd251a3a587ca8c57e7a7ca1cb4b7188a2a0f341e445052e39d8e4b8abf2c25302960832841d083114d5f8e453834f2d9a4ae2825c2690a6a156482557e1914e15541ee90c4afb75f6c45257dfae663b1abeed3e50e5a5d8c45057db87224ebabecc8a708023fe2847c26304d25eeab43d687114d3d86a2d9590a2c345847b052cd83ae49d28f0ce5523c15286a5092cca713226c265815f27120994027908eac4b2b0c7299121245a2c2c895889b14523a74b128b072a7e3da489691372afa2fd45f1944126622f12bebcc1d1f955f561a78ed4ae9b303445291612e995aee8ff96baa183172c35f87d921813f5e44f85f126313a1e7438fd72c61438e11a839521c5521ea529486afa7226404990a52825456e454851b0842)) (q (ReplayFast.packedGroup 6 0x226420095dd30be19dc2599099257e052c8ea8f4b21523fc427b918f25864dfc1e195e49ffb229414b84b321324afc8ea8e191e963ff40a094db2eca070c0e297950a463e0426490611b6542a68ea8e191ffa050c854585f914e617c45283392a461bbc44e984f23c551460af84cb2f29613ec2794512a461bbc33b889d1caa40140bf9452a21b0f7c97f545382be3b84a29584f8cee548c377984f1146401472a889d02fe3e6ac27d85f114a4bbcc2f8c0d2a4618a451e98050dde19dc5618acb3046605c59e8f69200a395445294510c36189c32e9807113a2c4c5578dd32522583c58d8e1528863cf40bf90430cda165480c88a706723d2461f815f1f363d2c7708de317b2467465184c91ebe5654c278ccd1fb230742938f2d1e1a51fcba08e63221a4e92bc6c89d2086057c7a58de30992613e0e288a5233a22740af83392e963874a2c984f26363c8c11f9708ab6f2f64b3351bd9132227404e938102be150cb55908723795e9ebd388a2aa47229cc2f88a5067222642009506a8a742fcbca5451914e617c4528339187e19dc80288a1178e51441ed8bd928a618a4a9194d72b6e1bbc44e88a5114e0ce48f188a10dde227445388a507b60ce472a815f2f2a132425d817f20863d2c0e1978d0a2a143c273957b25be603499455b7999a5d6c60e86ef16264a4451e8ac3300a2b2cc118aaf1ba6583c58d91212a1a44acc0b912f113a22947a48c0d1caa057cbca84c119462cf470a817f1ed2510c5e690431e7a40ac5ef913d184a30dcaf497d72c624a4c727578d838a22948ce90a12f1a0a44c27918eaa47617c45084b3114a0a5ca6a5453b0be229445088a70cee395480288990802514caee82c705964ca472a88990802577445283db0672548c7fe95b72cde51246918e892bca463c0bf8f0a9d1321949f493ab0f425c9aadbc29723aa56dc0bf84b32f2a0504a6d91851e963a242648523299a4184a35585b8a6e108486e585f8b9a229c33b8e55200a617c3f4985b128e186c37786212f4a5ca444e8de1007e057c2a1979524d2130426584c90976228c73290bf2d4622a48e7834f1e61399645186ef113a150cc309408b0b73954802985b1cca617c3f494b3105a1b4c38a8871114e226420086dd0ff65414c1f94fd1d2257cc35391e51ce2191ca8195a31bf63784a1154fd91323954b37585bb0b622a2c30c5cd21fa219c0a5974127de05fc3368e632baa464cc30934324e63fcc12e84211d1253f2c30c89f0cde19b4b9654fd855e53f2bd3d74f1a3e4992a11d339284539968028e55114e617ca59882d11321004aee8e6521321cb4bd388a72132100433b8e55200a1fec975979502be056c44e8e6d30c15e9e454834f0a6e465c79854b3914e52cc80286dd1caa19dc453985f0cba31f4bd398651cde1fa4a8296731caa226408c8e449cdf572c44e54b391520d3c29b84211e61541645388990802395480297a52daa02f4c2d8de12a0a52cc1a98fb126a961965619121147e601456598232a1a44ac9488aaf1ba6583ca9f8bc5225e229c44c84011caa41349428b3d2d1e3da4a218bcd239a619472a88a7113210048269285113a17cc2fa8f212bba322c61f935328323074c2d8ccd26aa5cb47378e2524ca45ec6518e84b0cb22a41a7853708423cc2bd3c8a711321004aee8fbd213212cc95f8e1923aa3d2c0a097a7038a3fc470e9863812656e2c30c6ef10e219dc72a90052be61fecaf294c102fe37943368f4b2e5a465cb274fa183ee3e82c2fd5b726622282883c89d0a86057c7de889908024264aee93811c32475495f90871a9a5e9cb898e1cad0f41342fa85f32d0e441c9aa502ba39a40aac2ec7e92f49385659e983a9bf737ec70a585b91325b54ac857a783825e9aa29c8a70672514ab6dc8a5181a5b6ac2cc401114d399645182ad1cc9615e5f68bd928d15b5606996d4b0ab10bca6d5853915214dc21890dcb0a3575412e8e60a0c32264049811b07f64182c27c89d0a7a3582c26c8a5052e146485052438de2490ac25c8a3055a10247325849914a0a5c28c90d0b08f2264a59964cb08b1bb4a5980491135591eb2388a8b08714dc8cb8486a4c75bbc93158418802229a8ecce1923b24bd2a77d4ef145245b45578e9cb07f5a0442d5581913a2c4c7a9937ca61356549849580a7b73d4c9ed583d963660ee7a994e8a177322c89892fd184a3d2489f8c372822507c85d5839a2624bf2ae5c8990802572ac1bc29705e560d620088a6b06704446c45831a04230746104fdf810a3f7a8cac347114d4fd62539732a577130495d52d588423d9275bd6152132465a7f7cfef01da54ac01f9420a1133594844537b89964dea846c1c5008e423276cc3d507ba5c2445984bd1db135b6bfe8afd2d6936fe44c88a707fa36fc8228d6d24c955665e69558af4b1b74bd2505f843a088482f4d239152587c90353b384a6052c25393d582fa4f5289dc51b2d9a5f5471381dd2c3e44ec32e889ea277476497a4e7b8a36226c73d96cd2faa44ec0ee93b2a27710c444d84c1254a0d3c45283df25da5b34bea889b1c4e44ecb6691df2fa944ee89d8d1d1a46355475b513ba27656d496a961ea767228421885372d9a49cc15793b302b645ecab052d5a3fe4b52b2bc8990802595aa75d17b2ac146368c688a49cf70b24b66889f2ac2199444d4fc78132) (q (ReplayFast.packedGroup 6 0x5f3c8d256f79aa65bdaaefc8a707c63b3caef52bda57a53ec8e588a711422274b2a8539069e142c01e982b27514af6a7d88a1257a607475e88a7069e00f41f191cb23925f0471396fa9d7b229c1a78e2323325a0475e8fa508725f02c0ed4fb1142229c1f19591113145b68b68ac29d43583ca998ea1155e45b4561547da8fa2262aa2c8a1007a0fb414b918b1236551284ed1b722cd4af6a7d88a1114e5bf6452834307da472c04296fd23fe4252a2cc8a7086e10e4aef52c1898210c4960501f8ec21d9c4124e758cfa59ca9c2d1172c1d53eea7d88a69dab55e476a50d38dae1ba435d90d29bcf51c4b4e53f3ac1e54cc7508aaf27e62b0a6f5cdeb1bcd57363fd9416ab8f5694ae354fb905a14dc1a7945108423b54a7d844f0ff64bacae6834f0a6e53ec3fd882d25d65e1c45296811daa113c2108487055e4e14aa055cda01622729c2c8a50b8646649c252c182fa4b028d6c2d923595ae6b5c94eca413482483b8e772b9a39d2821c8a7200a410c82685f11ac1410e6fb98032c993b06b299196b02f401493486792f2937de44e88a71bee17c482690051ac137de44e88a730061b746fb981708421a1c76055dfb056577ac0bc6dd3006430abcfcecf255d595621c982b2ca95f46be888a2a8a31cb4bd188a29f435984a7d53ada75a22626b0c89908024a127d3cfa71eb14db6ac18c10a17343fcbdc4f1f9596608aa98d52f0d0e54c2942c89904ca4a12c1ecb13307a22728e1c8a1058a0c748e14df7aa5e430aadbc7570ece56da6f4cde90c3237dc78f90b89d5f604470894d8b023583cc084e8b85a215747455803b0be1a1c454952f30065f32a54c899208a59c470c4de3914a1464259829707b661346f182c529523abc9b6803b05e5514e7a581c3068622740af853928a65e54ba584c90a32463c6b0970721465c24b828eef847e3bba9e6d6312d115e4696d9356adf3463c82296f8b0af1d5c3b39856a2b7456c6b6534588063c72adbcbed2b6d3b0e76181d72689371629984071b89378e14b851928c53b8645283ed00f26122854cf5f261161765e6902aab8f1654ae34ed1b0563b42c1ed60f3079578eb0795e2b0bf05fcc2f985d0dde227485488a70cee3954802815f1f363b846f19791114642fcb5188a9239e4f340eb8fa0b0bf05fc72a90a930ba251c30d86ef0c42617ca2888a51e92303444e88a90ff62194bcf975b183a333433b8ac3224218a451e98051596608ca86912b302e2f1c8978b130c4e30fc802815f1f363d2c77088a317b2328c32e8593155e4a4482181c51ba6407cb078b1b29b2510479e913d1c2a2f348158bdf184a30dcaf497d72c62393ca2c9610a8a322a4b888fb10f36398ac2fc8a10cee229cc2f985d0dde227472a900502fe19b46f285590aaa0d3c313861b215251447a588a3257a427445283db233a613284ec1c5113a14f484e981d231e0a9c1c58ec5ab4a571a84ecd3121394af60e1889d02be14f42ac8555077a0fd41dd946b257a3b1444e9459047e4c6a762d18f054e3fa47b184f11d8a465ac2ed00521526174bad971111521fec432906d0cee229c44c84011caa0d4c2a290a52daa2294974918f02fe3d2ab6ac79b0f3a398ac2ed85d02fe617c45390051caa19dc7a590050aaa15640e388a5233a22941a788992daa02f4ad88e450a1e0354851585d9bca617c45385590aaa401472a90a90cee05fc1a7889908025774bd385371e966174adc95e51a716176b378898ab7319b4ad68ebf2b5d42a661f88a70cee2b0c63e90a92b7218a43778a3d113a2c4cc028acb3046605cc2e8c0d2f1a333432e8b3d300e2abc7b4929102fe374cb078b1b1c2a510c79e8677114a0ce46068e55200a322cbff8f211dc2228c5ec8ca320323d7caca96dd182258c45ef8bcd178a0a5c8c6578db0ba56e437786770c4e186c4538e55200a05fcbc6585dab7219dc310861b128e42a4453900530ba37844a385cd0fd25ca4c2e803f0dde227472a97ff0a86057c451979524d2130426484bb30c25022c31ce271cc556e645390050cee56e47908677158628fcc028acb304654344538899080231f461f8e55200a197455792911ba6583ca9f9863114a30347a483390da63794336817f167a601c7a58f69038a07048ce91bd1ffa2f14a208f3d2fee3954ae557f7ad1e2f34815913f28225fdc45283392fd55fde66697f7104238fc65193e926d630749fd55b99152108429b8f651132100472a817f1e96463c04995b8afef3d2c0e081c511325fdcaf2945f231e3e04bd494892e055faeb6a9776b0c7229c44c84010cee395480288671bca19b40bf93391e9640a493e8f6530c6463a854d0a90dde2274bf588a32fff150cbff57eba1521bbc45397eb2152165433b862130be401483057eb913a22a41a7915aa0c31bbc4508e550966418444e815f0a8643f471f866d02fe5cb47a584f725aa5faa830c8a5052e5352854d0051caa617c33b90a9114e22a445084210a6e3d947de85590aaa226420095dd0966426495f8e191e9644040a081c3231e13848309768a70322647c0811f1d4d42a645090a9114e228433b900502fe226472a8401250a032404e93812bba441c0af8d4d23aa471c8e88e6d2ee2389c15596ab2e023b6c45295ad2df542a644e8ffd914e401472a88990802577433b8fbd1ffa229c7de90051caa) (ReplayFast.packedGroup 6 0x229c343889910ce49f48148f65200a479c20080bd22124cc461f88a1147e60145578e932aae4b9c51495332a7e3a9489593ad16222c6c44e8e1129b244b45e29441231e4a4460e866515863d2c88893dd167a2f34a8f91cd285e3f84ac1916f184a45048b8941f228a3fdc129928c9fef328c96d8e9f219a42fcb65510d9132443445384011fee229419c94f1181a1a1cc2f817f200a1b74ab59285113a384451f9805155e3a4caab97fd16223a9489592910cda19945618dd32c1e2c6ca6c912d1cd20ce47a4868730be1b74ab5840119463074134826327ba5934b349443187e440c86293532a6e3cf44508bc52e0a47c48d9985d237e3f6466697a7084254b47b182af23f939a67348f4b1a9a07048c7945f237614fc2989708a40b219493e8d2d054e5d747c08f63240a3adc45051bfaaa63f948df87632f4d3fde88688a70d0e219c93e85cd30be226436e956b08023794802866d1fee5a1c2f9935326aa4d0caa0834f1b4e4e9ab43d2852c9a22727fbc5cd200a22642009285113a22847fb9687069e611c82c93549eff2ca485a8b269bb337646ed8f7e9bbb37746ef8f7ead7334a46958e4ea21b197480288a7113202f488691e72fb22292886c8a7113202f488688a7113202f4802840122125034343886724fa40a47b2918f275a2c4444e8e11145244747ea90d92aae5ec4752912b155e3a5494892e7147e54cc58d8eaf225a3c8460e8ca318fa19d45618f4b22224f74a218b3d2a3e2f3c8e6942f2d7251148b78c25228645c48a38c3f2fb25b2c97e969d199a472ca5f944ca21b5f6445251bb914a0ce48dd51e7913202f43438867205249f47b291e7257e49149bc81ab035249b28f3c899080202f404c95dd2cae06ac95251bb872246ec8f3508f896600f416e9733236e4e8c48c945ea8374cc445056b9896600f48735789914a1084a649788b0934cc45e25745a6ca5d1406791e8b09b108429b88a50a322264259984d07da0a5cb9998492d72506c067908f2ea150360bf940ca57b111422196f4a81b503445392bd221a4ae480288a92e221fecbad854328aa4adc8d893e52da622846f2866d1fca4ce49348fa711494ae6b889455257146b63cd879d1cc54436a069005114e44348d69486a21b443445288a707be4af4454940d0a86057c8379455200a4eb44518597256a443499352b5914242fcb9e8f59038a4a4c97684432569521e8c39486a21b4af4454906f0f361e74731506fa57a5c428c1d5951dd26172a06d40d114e4af444e9183288e4ae28c1d7a3055a132c1fe88a910ca4014b8887fb1f8a5d6ca2397a125b25a9c8c1906f21025b4c6d08de50cda463c99c9097114a056c886518391521fec3b38fe523622282a06d40d257a22a4b8897310f361e74731525589520b2492a918325a5503661f8a29223a5034451859715862b2c86c95572ffa2f64948889d1d4a2c447089129257a22a46668ca30cba5c44bad8aaf183a445cb078b1b29b244b48bc88a5181a3d24a7d90191e6e44dc79e913d264e2f14c2b8c25186e57a4beb95b7179a2cf4b4754fba6622282c05cb3d2d1d45e63cd879d1cc5503645392bd113202f4bec940d114950ae4548687285645e2badc8a90d0e5d6aa06c8a92e221e6c3ce8e62a53f2f34a388bc4aac7558c94f516f978a51147f09688a4bb333c60e925d26be30cc977916ea2bf5a748af5513914a51aca65918f00fe0ebc851584d914a0cf41f6803d09666134b4b95129f5300f4b9982971f514af695e88a7281a228c91c980b03c253eac05d2bd281a228cc0588a52cea3554b42580ba57a5034451980b1aaa5a12c05d005257a229ca068ecb114659d4c05889d1f2a54bc37795c511421c544168de50cda398c7cb8ebf2a064fdcad38deb0e3a387c701ce032b813b2e4518537069e5f441fe8d1f055a3b2c932580ba81a228c26588a7200a602a7cac8a7281a226445192bd2472349cb0f57a79146606cbd353bf9e7a617489f9411277d503695e940d1f2a3c5c6f2866d2412571c97788a4a81b075c44e5759af2e5d6278bd2bd1e2e075c44e4f17983a3e5495e865d256628a488e8675245a555c9488aaf1586445cb07953f1d4a44ac78b912d288605fca068f95257a19749598a29223a19d4916955725222abc56191172c1e54fc752912b1e2e44b4a2198530cba4cc2c29c8a1178a2f348e6942f30a619b433a8de5114e5a0488591991cf6398ac29c17f0cba614c80c88a7069e164c61f8ca3275244c4b2a92ef181550364528c0d1e923cf489e940d2f7a5bf445357bd978a2f34c2e8c25186e5cc461f941f1c8e20b445388a507be564451e8f49181a0d3c29b8c1d1586322c9488a29200a328c9d497d726be57a49298ccf2f7a323c27387fb217e4544b4996e5203e5cf490091632f6e2c448af8d2d2d3a492459e90cea81b229cb7e88a0b0a7229c1a79853098210c429b8e392ac2129ca06844f08ba0b5c9d8923102b6067c8ff9735267e51aa9d4d0192c6256dc5ef90f317b2388cb42cd1f2d09595660e8c252286333c608917130b63084af4845d08ae30cc91881c52c11442eb408f3723321d8c8854f958cba19d46f28f94a413219478693aa9f2b229c44c80bd2b225f641f483e31f2a2294a18924d11421cf439f92089d5b1afc75656b9adca5eda6b9c8991ae65ae4b9c54fba32e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5f6c976918f028e3e2474f554f89665ccc946954f08823d929b2c4b32e66229414b8fbd07be0ce49b297db25da5bd4a949185019e050494054e3914212ccb9988a5052e462c1ef833925da5bd4a7151fb854e123c23f539d90ce229c7f086870cda05fc3379339205249f49ce85f71d3251bc9aa834f1c7247ecbff94b1114651cc157954123fa228401e84b3305656ea8fdca29223a2abc74e95572522199456191172c1e54fc9ce8b3d1ed2601c7f0861714aa187c51e96c92886229c337866d267217dc9aa834f1d321a1c433927d20523d940bf8c3f200a307444e8b11219e2f3c8e6942f23f655041578f63092212342459331288a45bc612914122e2507c723910b07fa48e4b53876525ca132c68f964f21024a347658dab2c7609447099008a217328c451969d22165b2aa39c15f242e3d94a39906b1ec61324b28949f038a070c8c79335299d47ee99888a0a73b1a1c433866f0cda4ce493e90291eca05fc4538fe1200a4e7444e815f23f62284c08825b233646e49c38621231e50e404a90072e0e38fc9aa954109fa585ac08d291145244745578e9d2aae199456191172c1e54fc9ce9811113a5ffc5ec8fe1114e05fc337866d26721a1c433927d20523d948fd8bc52a123a94895912d2882228c4509019217a164c5898c3f19463074b4b9609227a38543fd8e3f18fa50e4a0886231bd228f452a8e8d179a2f7cb189131184a5b2c8ac969c9c2b4a44514911d155e3a74aab86651586445cb07953f273a604444e97ff17b23f84453817f0cde19b499c868710ce49f48148f6523f62f14a848ea5225644b4a2088a31142406485e8c1d0b265a5cb04913d28a22c4c58d815f187e4014a14834f1c722cf470a8bcd17be58c48988c25186e507c723973d251a4e847f0817f273a2274bff88a3114e19bc33693390d0e219c93e90291eca47ec45094512e7a4a44514911d155e3a74aab86651586445cb07953f30222f645e295091d4a44ac8969441203242f460e85932d2e582489e8b13163650a470a8bcd17be58c48988c25186e30fca0f8e47167a38e41a792ab0d0e187c314919b0c4650e420080bd10ce03dc07f95eb114237947318e3f26aa49ccc1f834f23d94aae130826725554e867a597952e0e070c26493a12555456659e9158a55728f4450815f242e5ffc7b29291155e328c924928d22b20254995969d21e25b2c1fa90bf25555cf6b9e81c1028e3e26b5492eaa3f722740af868710ce49f480283e31f7a00f4a94825b233646e49c38621231e50e404a91fb26aa3e248ff539d8d0e219c337866d267249f48148f6502fe229c7f086ef2332466c7318e3f26aa5a5ca94939d069e38e4450887510f65144939870b055e3d8c248848d09163e04af796a707fe0fd4451946b116647ac3a891e91c623f04a7955299f7a55461f1803d096655448ff95289fc319747f057c79f7a5f1a7abd18f1df618043018f57007a42748734fe18cde3f8433693390cca40144538687221e1b74c2f956b02fe3582a70d4e11c17459c722d26927dd35866b0889d28aa226420088a529e20f7c7da8e4510ca1feca6092e9231e5934b3486010c063d5c01e909e9c8b391470588052cd1382e45283df28aa1004a78826904c65934b3486010c06389c70594d1114a00dcb4b91b701ba09747918e611f5e0ccc85854d1a9a238347b6973329126082722c8a51c8a3d2c06a9718a9135224a2f54d1914a426425994d12e6601e4baf510f8cde3f843369339114a3d2460e8c0d147e2abc74986651586374c94898052aae583ca9f8a29221e3abc752912b225a401445393ad113a384444c92e71622444475494431e7a44f4a2a84012a0e05fc61f8c8b19463c84a38866f1fc219b499c88a5114e0f7c44c80bd28aa1004a78866502fe401434388650ff653049749331114242fc8b38e9f1c5235cc73b8df51d0151c663e9471199a155427b8b3d309a506c71e9101219e4a7c5e297c9288a40ac86690349af31feca769167217e4bac4508f6d1af13a0674085fd1ea951c651f98051d26555c74a960f2a7e3a94895912d16363c8444c92e71452328c8888ea928863cf489e941126d64eeca0f8c37184a6174a388bc49fc3197480286871fc2617c88688a7187e28fcc028aaf1d26555c44c86870dba55ac20092852ffa3a9489586651586374c9488b112c1e2c6c757912d0cda22740bf8ca3183a44248dd86870dba55ac200817f10ca1fecaa9944724fa13ccbd392052c9e5934b3486010c061cdc7ab83e3007a431c84e90e6a37731f479091bb0cda1a1c0bf814b10ce40a493e8f65231e48c42598f6d2c9a59a445086010c061ccc77351bb914a30347a483df1df60ce48dd91af1e964f74b3494431c4e3cf489e9411211e229444c84f7220238f470c803304a647a2847cccd26d64eeca0f8c37184a61745e3908f178942767b682db25d642727e1cfc31e713f860bf8a3f300a2abc749955711324b9c51495332a7e3a948959005114e4eb45888b1b113a3844a6c912d0d0e3f84452833926de1004a78918f017a3d246068f21221a4a446458ca3183a19945618f4b27ba2cf4a21929f219e3cf4815913d184a30dc61f8efb283e45148a58ff7211e51147e5935f2bd2494c6668c8f09ee5a848808e3d22c65f248af536f914a0a54974936f29453fde99888a09fc3) (ReplayFast.packedGroup 6 0x2cf4b478bcd17be58c47e58c3f2bd139fe0bf9431114a3d2460e8c0d17b2228c9e188a1203222747088b11155e4d8c7529129178a199491695572ffa44bc89b8f3d227a4a445618a3f1ba6583c58d94d92a1256546128c37167a5a3c5e68bdf2c623f2c73f8e4711325d746458ca31f9a31f479093bb2296323c64d8fdd1c6a3c64b028e7d254e31fc61f935e9c17382cbaa4fcda862229445193c311422274332889921de229c19c840129e21cb436e8687217e19b48b380431f9a3954a9e964d1eae59a29e1c89d21de4f0c3779638a78750c444c88a70d0e4f0c45282971f7a0f6c19c88992f163d6c95f578b914a0a5c259840106725e2cbcc91a92912400aa18d0ef113a50c43779638a78707e40f693c322025f1aa18caaf26c628fc74995572ffa228c877929117b22cf4b918f691586374cb07968f1ebe4cc44508bc520322f345ef963104a630745579363147e3a4caab97fd167a3da4c049291113a5c8c5618dd32c1e5a3ca2188a1203242f48988c25228245c434386dd10ce60fc43a887b286231f48a38e050fd2229c44c84012ce6574c74794c119163c848a5817f260a4b5cb4b842125aa538296bcf210d0e219ca608c8b0cda05fc98293392d2e4b5496b8e5d22cd50c645087e90e5a20b492694312f3618049f850ef8cba28a488e8aaf1d3a555cbfe929121de22947a48c0d113a3cdc3778bd911461a1c60e8b3d30123da4b3188051d324d2c73197b51586176488b960f2d1e510c7af91831e7a309489e8c37266222845e29019179a2f7cb188fcb30463334426884922fe1a6c86b566384a643bc45288a3266222847a48c1d0cca2cf45ec90192c4a44f46068a29223a2abc74e95572ffa3da45e295092b2a309461b92911586445cb07968f179a2f7cb188fcb30463334453817f1a6b5a5c7225823994630fcaf44e45914a0f7c19c977708425ccc72292a4a1df1974877501b8cda19bc731972d2672375c210901a9d1f0d3c1a98e8ea3331e748cc504f9e6a413a877c17f167a3cdc44e8c3f21de5704c118c7d251e30744518a3d1a6a40645ec8a29223a2abc74e9809226e555cbfe8f6927fe54ccb478f5f217a44f4a088d3125223cdc4538867113a1bbc5888fe10d0e328c33686650cde598c99c8ac31e6a0ffc1fa919920524d5493e90cf2222369471f8e39179e4cf47138dd717be5a241578c251ec65b2c913969d04a25542c11c8a31a6a219c79b889d0d0e19b43379339233240a49aa927d1cc638fc96a8dd7055e3d8c2488253251934d699888a0ab83228c45384012b8234d4b31c8a710ce1a1c336866f267246649aa927d1cc638fc1a796631bad34d645188a70802219c343866d0cca19bc99c919920524d5493e8e631c7e0d3cb278dd7307e0abc8f68d353045570699888a0a1df227479b88a3114e219c34387fb288e5304877872d217e20b438a866d0cde5cb499c92d508424664aa08e63055e389c7b1847d09261154225815b2b8248c48ff964321da463a877d331114143b687690ef2675608e07e8f4a9e6f19740bf8f37114a3d2460e8bd9113a38445888a29223a3a948948fd5147e608caab97fd30be2f1489788a31142406489b8c0d1e7a44f444c92e7155e54cc58d94d92a1256546128c37167a5a3c5e68bdf2c623f2c73f8e471916328c790914b1af231f49dd8c8f19363f7471a8f192c0a39f49538c7f187e4d7a6bccf37114a228cc2f88a11132229c05e84012ba60ce4396868710ca1fec6b894c125d2094c6bc4f3782fe3cda8f3c899017a1004ae988670d0e49f481491e71eca010c7894f378cba228cc2f88a120322f6444e8e11162228a488e8ea522523f5451f98232aae5ff45e2912f226e2cf47b49509217a3cdc7908c7d11324b9c6458ca3183a2abc94895332d1e2f345ef96312d1230948a09171228e30fcb62969d219e19945614f37914e219c44e985f1146228439686870ff6511c6b890bf1e6e20b48fc94c10cda19bc41d972d2672226405e84012ba62284396889d20524b54b2792a522ce4e44b2b8e29006e010cba891b71c82393472a877d1f853a1e5e78bdf1d0d3c4e0d68f12b0bf19749984f13a54a3872869d0d31e253abe28d94bc9fc31a1c7f08eaf30be1b742f890c2a73b0ce4200945eaccf2f6460e91332a123cf45e696672175493e0a5924e9d5f19747574eb587c60a2c75a53bdac6242ea982cca3199a4c1461f93bc9d5f3f8475797ff114616542cb8543273a229c45283df06724a4c802868702fe51448e78e991c7e5c4c711918f1e9639548cd9697251a47a47c090e9006649141078eaaa8a305fc7f08eaf273a229c12997ff1146165c2a188a507be0ce494990052d2e4cbc7c0807928a222941ef83392526553c9b2545191425144976973d251a0a9cb899567088210f472c577f999a5dfa757cfe1113a229c9ce88a507be0ce480286870cda05fc332866f1d5e51441298f891d3238fc2ec8dcf265d3abe514911d155e3a74aab97fd1d4a44ac3328ac3222e4a44588960f16363abc896817f273a229c45283df06724a4c7a48c0d194630744508bc72a8a12ccc059441179a61745ec8fa91e7a2f7c6128bed227a58c48b88fcb29c614646668c3f2bd14cbeb4b88a507be0ce49978f230382051cb998e9f21d23d2c6db84b10992361a7c4d2ed0a4e2292976d6972526)) (q (ReplayFast.packedGroup 6 0xff477d4e958cba3a54877889d0d0e229ca13916b26a6199496286dd1b0a4ff28b5c8a7284e22748778e9522d6361444c833907fa0ab43438867307e530496c961506be0ce4962946702b64a8a8b5cc0d284e3d2460e8b3d155e4d8c74a889d2e4648b4aab97fd1ed2601c9488ac31b0a28fc6e9960f2d1e510c79e913d113243bc4538c3f0dba1a1c6518f21258a4ff4826916b178a61746128c37283e391ca7885450a6e3f14bbf54f1a58a0ce41fe94f1055a132cb0a92e928ce4afc8b3815b24ca5cba9fec899009e0ce41fe84cb21864ff472a815502b605fcaee965f24ca3d2ca2f9633038614fc2988ed8a84f229c74a889d284e4d4c4528807100a3614c208898a84f3a5444e8d85114e229443390ef0d0e5304a1388989d2b227474a86ef114e442445283df067243bc91c84cb0d0e4b1494997670d0e43bc74a889d0dde44244529545114e0ce41ef929324b2576c727921902aa1514a335259855a4964a198ccd1e423d2460e8aaf26c628a474e8b3d3012470caab97fd1ed249c46068f3d227a2f6c6519241114a0ce41ef92932a8a4b1491c83fd055a132c34388651f8a20b4a6092d91f6a3e7ca33839107263fe40bf815502b638749468e19008e597c128825d257a5aec8408dcb1b72121a920cc7d187e420ca088bc524824daa74ad109114a3d2460e8aaf26c628a474e8b3d3012470caab97fd1ed249c46068f3d227a229c5ed929121de227444c8e952f4e612cb078bc52d1e54249848c25186e333444c8ca31e42509c2a28fc518fa451c9b593bb187e507a884c89d114e442487782ad10ce4664a188e8f07fa1a1ca6083811c9a470c9918c3f147a530c3778aaf26c628a474e8b3d3012555cbfe8f6924e22f6c26592911946307479094671c8205540ad8f391ca238bc727970f0d864fcc5e2968f2a122f3485e8bdf2c623b2c4338687298246b4a33815507fa0ab4a6184cb084240349ab964f0896115401b817f032d46b68d694289d9731f485d8ccd201a4c2c76593010a3601dcbf25323af4e4c8c3cd8e62a213219c557936314523a7459e98092386555cbfe8f6924e2229c5ed9291113228fcbd3984b25ce4fcc5e2968f2a122f34a178bdf187e43bc44c804f07fa02f48848ccd099622743438ca3183a3c84a13854529823f148e78c7d254a393c9de500d884240326e0c2ad2c2a02f402783fd0996347c825919730864994a558dc12bde0c54ba88323064e098c709947aa38743bc265889d0d0e470c453833924720f7c962963711321bbc97f92932ece227487782ad2386229cb1b889906720f7c97f929324b243bcaa2866507be0ff419c872d1df60bfc293825302fe4bb2bb3d1cf1d3250c4952817f2336388c9468e19091e5d9a92cc6ef09961a1c82697ed02fe466c212815b2d2e4962a19d2c524720ff415684cb1a3e108471c853729924034bf68e192866537c2458d53298e1564bc352ffac6e22648e188a707be43bc1fe83392a8a0ab444e868710ce4664a18983f0cca530496c94672d4e0e441c7836302aa056c70e97ed25fe4a5499d817f04a209746a6901b1b96489ab1bc89d21de470c4539637009e1994042825302fe4cbab1bd6372aee4664a18933caaef219c19c83fd29e2013c15684cb0d0e509ca6096e3239e0bdc9529577274558de204804f055a132c68f833d084214dca64963729e24d5c01b91b705ee503c8d08e18a387227445291c31f62470c45288a718162274981919928624cf2981c89d21de4c0c05e92e72afe33344338f21155e4d8c5148e9d2aae5ff459e8f693012132c9488b110d0e328c60e8a3f27e65a3ca218f3d187e420c5e2985d179a30948e69141284e1514a608fc5239e31f495294612822433c9b58ac327761bb4908923a9f6322648cc943128521e6c7315431900a398a99ed4290f36398aa13c04f07fa02f4884957f24720ab426594672c2a05540ad92652ace47549ab8d4b284e11449bc964f089206a40cb5303817a55fc84188a0a38743bc45288a707fa219c15684cb113a347c1a79681084214dca64900d2d4e4b941c0964f2bde3e649858e4d1c52470c720872d260600dc29b8e39069e48e415684cb2c2a412c8db926506465074913844908a24cf2981c8990dde4c0c8f7884910ea21ec35d922323d63f047a2533d84a2064294fca291d3a445cb07968f113a2c4444c8a3f25ce4a7c8679111267943be32e90ef114622743439431239e201c3fd88051f621bbc3328e631032205440f92cf2b0e176445288472606435c7008e790ca23f6c7fa88a11f7e5bcc7048eb89f63227445190ef28623ec47a48aaf26c628fc74995572ffa22643fd8f2118fa4d4c402880725222f646518c1d167a5c8cc0396692e4e3da4561817f1ba6583cb4794431ebe49f47118e550d0e50fc29b884d2e96616490994f11c9a463ca6f8f4b0556472cb13527d999a49f4c2088a6a4fb30348c18f3d184a44f461b914726d64eec61f941e9f6322649a98805100e22944539841b082219c34396692e4e388c7d8879d1c9a1aac93e942d23964d3c0649844a863227487794310dde58e2a18d431114a3d2460e8c0d17b2228c9e188a1203222747088b11155e4d8c7529129178a199491695572ffa44bc89b8f3d227a2b0c9488a3f1ba6583c58d94d92a1256546128c371cfe33345ec8ca3183a) (ReplayFast.packedGroup 6 0x2f7cb189689184a30dcaf4941f1b6a391cb4e90cf14a649748e9851f0ab21554b3e842127c63ad6922961ea3933a5445488a722e200f41ef930d04a6472c8e991c923ee3ad4b1f5171983a302c557936314523a74aab97fd16224a443328ac3222e583c58d889d1c223a9489494d9225a4cc45e291331e7a228c450901917b25424aca8c25228205fc74a88a7194630fc454834f167a22a429b92d51146228480c8bc5113a38445ec8ccf183a53a45e68bdf2c6230448b88c212bd230cc94782532f9a4a34c16c1e921d1403e05e803d07c622a48078f2f305a465c872574380863d2a8c1cbd911463d7c8c1548b84ca522cba14e959d2a5ffc72157df869e0d4c8c04fe1914e02f49a64d4da7ca1cb48c554b5913202f4b2b4e438cba390ca5a8d4d114e0ce474a85f12e86150c0af8fe12fbe34a46978095072a4e748788f351ffe438abefce9502be150ca5a8d4d02fe17c4ba186652fbe49a472188a32ee2228439688a706723f84b9988f527de473cb89918f2b16094c69f573391465ccc8498d2d006e50e2849ce1d1f023b6c1538295212642ac1c54d4d9c86229c19c88a32ee2228474a8fe10cda19bc0bf8d4d012a0e54a6790f1055e3cd41ff83f525a2534c03f83951a6234bc69483df0672150c0af868725264ce4b9691b3205238e4805903d242e429ca4f4d4d9d2a057c2a19771114205fc72188a70cca228c3968fe11a9a3a540af85432ee222840bf8e43114e19bca5a88a30d0e39548fd92690342350447a93ef239e3a6471f97132336388cb4b928d23d23e048748033248a083c8e28e189a83052c91851fb84ce098472a817f0cde199433683df0672150c0af868723f6463c7ac8d41096212b49ae8d451dea108421f843d274a473cb964d41a31e0f7c9189733028238749468d410082466cb5d85f72b813536bef92691a9a23d49f791cf2e26463cac5817f04a634fa6a6c15f0a865f7c25d84c924d2228cb998d4d1a5a0a9ca8d93a29a9b5ccc1ef918f1c3a4a347a59231006e3534020825d04a261440a096bb1a8a5e7470c551baa3642ae3be90aaaf3b47549224d459f024f8c9138d452f395dc632e9330a9ef1bbc6d254d39032207c86550fd808238627ffc63d26e2421aa1cd18f0296065abefd1fb2d8152d67218e950a86229c19c97012969390e32e8e951c865f7c33288a528721b74343817f0be246e404a8fff1c9a43f43cd8e629fff22940a58e950a86057c81497131ffe463cb288f4b22e6534c45084b329ee562aa1cc6870be21b748dc854302be3614b0857df914622947218e952fbe393404d94390f361e7473157df914a5f7c3cd879d1cc550e6a1c9771100a398abb8d029114e3a542a194292b9e0d3c71c97711c324afc0199473055e426abefd7df1146229472188a710ce3a542a1815f1fc240a4b8991ed26e60ffc4938fed1c4205ec06180331c7e50e46f982532a5244148f488a1070a463c0e182af26ee5a349688ef49fdb390c45197df23da201473188a51146390c4539373124e3cd474a902910ce150c0af8e23287237cc1298fed1f7a0aac76e926d248a22841c28fb92ca242dc92f844908a2592c01b91929fdb2294814815f23a14dce4518e432fbe47b43fd8c7d1d2a2294814971326e628f4453886719463fb4710817b018600cc71f94391be6609c6668253220a43c4b898aaf26c628a474e95571e423a946058c8b17b2228c60e91e92d2e54a40e0918f2a76567c4508bc524924ddc80c9533076a30fc7334fed9d2a150c4538fed1d2a229481488a702be0d441a691d09fdb0e041559187114a40a40af91d0a3db3a542a1815f114a40a490b9713114e3f84a14834f1c7247b41ff83f51fda05ec0199473055e0dcc853909f23d2228412892d1244e402a7f6c8a72ee238e41a795cf02be469470c8fed1c4609848f9922703563bd28f6c8a5114e50a41a78e952b9e1a1c433983f23da3aec68e8033304e426a853d18f038651ac91390a71ddd5dc671c834f0a860aac0bf9472a137398caa091fd11420f8c25993292135609e019817b069e43c445290292e2650e46f98253220b47a4a94918f11420e9c85b4ebbab9e0d3c2a18381055647fc75d91a522095f7e9b98e43114a4664bef879b1cc55706ae08e18afbf466437788a3114e219c74a8fe10d0e40a4bef919928615f7ec1f8e8f28521ab4bef8f3507fe0fd482a95c123e605ec95f809b209a573c74791a5220a3862befce952852573c814971323325f7c04a8213231e43a470e809b0cca570470c92bf0082609abefce950a86057c81492172e26228c8cc88a710ce1a1cc1f8e8f285247b487897df2b9e150c7478381055647fc71c90f1307e47b41308267042a084499590e91c3a4414bb892bf0082594caa088a0afbf1994bef817b266e4f3cbca96ef1a7613dc80957dfab9e150c1c082ab23fe46948829770a3e7229c71c854328e60abc2a1815f242e199499b900b091a51ac8f955c19c4e398a99bd65123fa398a9b9c8a51c863a54132966f26e61e6c8cc8e62a6e73a548cc88a7017a100404e886728623a3ca1493732b9e4cdc0bd95c0a66f46948828eba9c87226445384011d2a027413288a50a8602f49bc94552e02390a9bcc899017a09949bc809d08024cdc2a1815f2052479cb8992171dea5f7cb2b84c9096243a411d967aa1df))) (q (q (ReplayFast.packedGroup 6 0x3a54bec889928565f6474a88a31132229c45292c111421cb472f904d0be217e4a0688a311321fd444e86ef0bbe4144a4882d705b20f7c33e90c91b4a38946fe970d1f5a3ab4b5d86bd0c823b9272fce95113222747258d85281950aea1585950bf2392a864c8a322ee348abecd7d911495a0e74a975b114e0f7c37782d11d2a0d0cb4190c9209a5fd4a068e5ea0034004ad18607218156febd68c10a60f30345ed93071822309cb6c91432bd25d34adf96b92f113aa6514911d15965904aab97fd222e583cc078c0d16222c6c44e8e11147e4444754918317b24484894912d226e3cf4452929f2fd2379e51490cf1bcd42b68cb97cf1c315fa6608974d184e5b648a195e89d6322941f68eb12fd158ce451881d1046432cacbc7211cc54fa69a993e91c7d603e44e8b111c22603a9f3c5f327cd3e0e44e853902be46947c18d991afe465c6a894769f433e844545699899605fcb4c4e73ab8a5694731520fab5a569473156e791323a54b7382c50806229490785cd10e256b4b7c904d0bea39cc336935b1d7e565a7c3c8a91f0e147cb2356e791320f6c1a186dd058a4f2c20184cb2dce41240ad9632a4c3498445156f9ae46132c44c804f0dba59348248e5502fe398c0ad8f4b1c4e5be2930d261215a0abca50538991524b148d2926aa487228436e880b101a203cb7992430d495b7e265889908065b7cbe7815f2ce24e249eb92bf2e755b6e451901917b2542485e8c8b1e4231f46678bcd2f5a44c4b6d9021277e4bbc60553b98fde4ee292ace630e4247226e0cb3d28125a3a8e4c66d1d7e5502befd7df114940e644c8265013a02f420093c920713a56a6b8e94ae6f099cb9b4ef98926204274ace951df252948e488a6a98b107c2a182a7091e53128e4c17d25ea40eaa34cbc51142228c5ec901928d13be677c91c91d2a37040be92549b83229c74a8dc12e6144d670e82a72269370644e8dc12b124664a18866f2e5a607c74a572d8cda5cb2ac4cdc110ce472474a86871132562420080bd2ba654043fd8665298257eca8a88a108623d84bb58ec1249954568c0879d0f36398aa80c8a11d2a2264ac49019167a22747088b11155e4d8c7529129178a3a6c51f8e932aae5ff47b494411b821a1c8e488672a022f64a8490bd080202f4ae992e7191605f49488c1d18fa3c842539515094e05f49fa841f1132100405e95d3098214dc71c834f20965dacad98d3900864e5491881412f89545666692972a2a3cc461f97d92b5644f46058a29282256547508c252d1e513a760c77d1fc5513e61b8bcd283e5eb4608944eaa030b44ab051c99d2a5cc46e091c9113a466474a96cd286219bc336972ca393226445380bd1d2a24842008efb1b82229443396cd0d0e4a5c3ce879b1cc53cc6ace96b0a4ab495445355ab829656aab24cbcd2f5940067489000afb3229c05e97d89b8322a46e08e952c9210c429b8f309b833a54454855d114d513eafa944eacdf19f4377919aa9df53bc916537d96224df2c24cc112f5a61245e65011a02259ba74acdaf1d2a22a46e0853d2392229c8238d1f055a10dca805169914e0f842aa90c8aa030ff491c95009b833a54454853723920ab4265889d1b821bbc33e8421201a519c96d91691c82229c1fe834f25ca3b041c095ef1c9a3ce43618fa5038a122c2ac93e3006e42346d588b304a25a5c0d490849f4b3e946a99684a26344c4a4e9688aeaf34c46978d29017a5d5a9c0c4cb113210249c0900c9d8322a42aa851330b537068e48e951152229c29b8899069e48e46e05649869e229a7a1c03d07c617c40af88a9069e14f40eb9187010a094c7a191cb2c9210dc8fb968b01de3cd431e905302fe401476051c99d2a229ca0491c8a43751bcbda582d829622a428c97cd305a4d228e4c65d23923a5445488a7069e2c4444e8e11155e4d8c75291290a6e2f644518ccf1946307459e921b11422f1480c8e9b226e5fd451f92f11d2631f4aab84211e42456c7b49509217a599c6058f2b25662f345ef9631187e42eab33c8a32436228480c8b3d162222747088aaf26c63a948948bc51d364724bfa8a3f1d263a54aab88a9114e0d3c978915b1ed23c8463e9291199e328cafc8ac31ba6583c58d968f187e599a978d2f11e92486c450882d17b22cf4588889d1c222abc9b18ea522522f1474d88a3203244dc39691c90dba3a5445488a7069e4a4429b867d199e328c60e95f91b0a2b0c9168899147e374caab84012eba5accb0797fd231e5a3c7b48f5f179a42f45ef913d2c625a246128c37187e57a47e58e9110e21fa480095a32bae3edc0a6817f29014bc690d88a1105a228c39691c90dba3a54453889d0cfa229474888710fd21c5480095a32bae38ac7db92f1007e053444e88a9069e14dc6c28899080243ac87882ab054e02648c792bf033607ec0f6967caec75d8c16393292c3e3f1a90dd1c9114e0f8c36e889d0cfa59cc74a88a91b0a22649a691cb243544ce95997cca3932abc9b18a291d3a555cbfe889d1c222c4494886651586445cb078b1b29b22f648e48bc52a123a94894912d2266228c4509019217a229c8b88e95194636d474a88a722e222a41ef80bd0a6e3ccc2108e390ab23cac8e996591d6936d651e8c3f167a3d2460e913d1146228480c8bc514523a7494891172c1e2c6c454834f0a6e2f6466794e9179a) (ReplayFast.packedGroup 6 0x56c99997b89d6350343fd91cf114a229c758969111393ac675888a1007a228ca0687ff0ffa229c45283df1d2a467ca3786ef0bbe59bc7548eb12ec62282754c0853051467e75888a12ec62262758d40d0ff6473c45388a52d22228c396867d281a1ffc3fe8e951d6251bc37787f5233e486c40c86df2b36497cbac88771e0a1f3c75c4eb191461cb4758867d281a1ffc3fe89651d524d6cb268e6311424ee42df924311393aa644c92e72fb22cf494888a30cca2b0c80c940d0ff6333c61f8ca31d5219745574eb191461cb433e940d0ffe1ff44528e95007a3ac4a3786ef0bbe1fd43378d85233e486cb378f9710321b7c759917f2b36497cbac88770f924b72758c8a71d2a5d6ca0687fd113242647318e2323963ac2a06ce952eb6229ca069271113a5f3cb4c8d1f23fd5a6633288a51d2a5d6ca06967524e22274453969927d55f3e21b97cea11342247fd5271914e3a54bad92712ac64f04a068899114e3a54bad88a52fea19bc265923906860f7c332817f0cda4824129851f010a43ecb235271914a0d0c1ef91cb1fbe0a3c8ff5563981a19f4a0693c11132229c74a97d92eb622946d794ef147a601459e98092ac6555cbfe8f6924e23cf458897f514522abc3378bdb099630fc1a183df2522328c3328ac32d6e583cb4790a91f3e2f140bf866d2412333c98390cf04a63f7c28f80852146367492484591f19377660890cf2c623774b174f9fa81a229c74a975b114a0d0c8415563a81a132c45392391d2a5f64bad88a506860f7cab1889d0a723e7c74a97d92eb6229cab193c1281a199445293cb058a00f444e84cb299648e444e88a527964694162815f0a7222643fa84cb06860f7c416872d1fca407c0bf8fd11f0639541338f1d018241348fb91ff2dc24154a4c900b2a8e422c18082f90606368c70e91691eb242247199512a997532c06091f723fe4afca4c972105f20c0cb92907a9f3f2284416872d1fca3e7c0bf8fd11f3603048fb90ad2dc252640ef95471afe387418082f905fa0c0c133908920263d642aa97b32a253e6e0af84cb114a0d0c1ef96750aaa15647cd815f0a72132c91c88a506860f7c16782ff05fa46947ac9499232e01e49569477231d3e6e86383f7060e0c047cd8f591afa09847f49512a7d714e426592390686573c9f59389084242b49ab84f725595c960c58f58a9972294b3a85592a6a3c76452834307be59d478e85552995558e9e0940d2fb23a5444c87f5114e22941ef86ef2ac6503474a975b114e22949e088992fea5c949e582c5007a177c37787f509960d0c1ef907d281a3a54bec975b114e22949e08343105a407c725904d210541f683e9083018241348ff92bf2cde3ddc7c9815b2f025c6aab1c8a10cde5fd4416872d1fca407c33687591c963694826870d20e600fc7b954cb87ee0c1c7ac95132996558ac1bc4b3306d4f06a0684cb114e48e474a975b114a0d0c1ef80bd0806013cb7182cf2da605fc74f93c11d2a5d6c45388a506860f7c17b8fe32eed4f068e582531fbe02149e08d9b25c6459aa06c66511463a54bad940d1f0e22643fa88a72d7a228469a8f43114e3a54bad96bd1f0e2264bfa96fd11413d0ea9a8f430d0e13cc27b8d9924d25bf436e8f2d0be219b473190c31f0a1c84c0190ca9b333a54bad88a71b32522cb7e4f439132229474a975b114e3d0cb7e4f87914e3a54bad88a507be34d4b5e88a1017a3e1c818961326993e1eb5e88a11d2a34d47c3886527561e8c3d08e629f0f229445390991f0d5af669a8e952eb6229ca0688a3114a0d0c1ef882d0e5a4bacb5e84e309e6402c042845321a15af645394091a6943ee94a90fb2666086cb5e4d359d2a5d6c453889d1a6a228486e8d352ec6228286ec8992fea5bf2bb1c8a7017a3a54bad9099114a472cbb14d35914e3a54bec975b114619740bf82531a6950364538e952eb622941a1940d114243741ef94591d2a5d6c45388a50a724f4286ed40d1142228c4538e952eb622941a183df113a39d48629235059643749db93ab0f461e8473153b79142229c74a975b114a0d0c4518e75246a0b2c1638d22ac732abc9168e931d3a1bb4b1c8a3ea1bb228445283431d2a14ac432853706ee43749db807b232d503645188a71d2a5f64bad88a506860f7c39696a324d220f4a0690090a7255bc44c90431d2a5d6c4538539114a0d0c8fa8f26a087410c061904d23ee50f476e91771cc6480c7dd95cf23fd3b7645283431dba57da821ce95114622643fa975b114e057c29c90430e5a22941a183df2d8245dc0bf866d1cc651bc79685db010a415499d94771caa421ab60c539114a0d0c7935009a81a4022843d0872d8155be0af853904ca43fcb3f956f2f2a364c69d80fb234a465c71b91f51da5481e9599206ad6f374cb5b91169ceb229c73a8e94a0133a54452889d23ea4bbab1cd639145147d69d5866d0cde3c32a06c8a510ca4bba73ac0bd209a39d472586dd28195f060bc815b272159264508bc52c913b864528343058e3b84be057d9914e5f6474a855d2eb55f66bec8e9508625d6abecd5611d2a229cbec975b05b2130429c900b23ea573c2279008abe71bdc86150ada47242b2821d04328195f664538e952fb21574bad57d9914e5f6444e8e950cfa57ccb9f57d9913a229c45297d92a225a0c44c551187be5442becc8a3113a)) (q (ReplayFast.packedGroup 6 0x3b0c9f2900102be3a54bad88a72e3e2264b6f80bd281e228ca478fb31142577c1ad835923a13b0e7618fab201e2282761ce951d62228cad28ec31d2a3eac45090012eb6229c05e909923963b42761c8992b8a398a861c5cd0dba21c474a975b263a386c86186471caa3b0a7d5d0012e3e3a54bad8fab2dce3a547028eb11d8a3ac474a97d92e3e229cbad8fab06860f7c800939302be21c477691cf0ff65a7a776d67f1dda5a8c934956e9d8b22643368ec4adcf228c8169674a0035c7c7588e952eb6229c44e867d200224a46c2920f1132228cb7388a10e2a3eac70297e70cda22843f4887124163a4475f8ecd2d59400674a88a72eb65c7c36e889d0cfa59cc800948f2fea5732a47d3e5291e3eaa800c89d27265c7cbfa95cd9d2a228445383e32eb6564444c5393ae3e1b74453867d2ce63ac474a975b1f564e4cbad8fab068620b436e867d2ce65734800923505960b1c6915393acea228ab8fce951d625f64bad88a72e3e48e426593931142543c0af97cf234a5b7cae28fa1125240b47e890f29f433a54bad8eb12e3e132c9c988a12a1e229cb6f95c502be14e47d087fb0f2e5504731842127153f46336866f1d7e14e43378e631fa220648e496ed27164ab48cb4fa19d2a5d6cb8f950f114e48e4be791a50a723e82a81c7352a063e5c3238ef8adbf5f3c91c88992dbe52a2a87ceb12726228438a882d1d2a21c4453889d0cfa543cae286ef2d0a19bc7cb8e032c8619b4a8156438cda3afcb2156859d2a543c9c988a11d625714b42866d2a055a164538e952eb65a1444e93931142543c758867d0dde57143378f971c0624a491085df1d3e20b4b8f92391cc64724713871d239647fcb458e191e6a468c03b803f26764874a4692251e495a1674f8e952eb65874b8f550f9d3e4e4c45088992a1e1cb4ba7550f9d624e4c453889924420fa474f88a10e2a20b4b8f84cb21660ab49e35221914e3a54bad922112525c7c74f950ea4435c7c4538e9f1d2a5d6c20192392026472c7674e9f9d623a5444e95cd0cfa4e4c4508715105a5c7c453923910e25d6c9f282cf0cda19bc75f8e9f2b8a1bbc7cb8e032c864884494961f2f99488691080c12d0948861a792209d3f22749c986651d2a3ac4336866f1d7e05fc453971f123e4f9433e88a1105a132cbad8899017a013c74f9381076e36fc01b803f118e487497d92b122ce0a9484095af1f7e388c82085dd084249943698ec9272d36fe05e8d1f234649929c0c899114e02f4b8f891f059e3a54265975b1b8a4e041f383b31b7d4e0674a88992b225d6a97dc89902224bea91ed3c9099648f40aa928a9b7f347c6df95d3270140b674a88a72eb65f3cae791feaddb19bc7cb95411f025bb2807ce95114e5d6c162961cadbf02f4b6f5393a7263a5475895c5114e5c7c16283e32eb6403c494902d077a398c7138d1f2d1540b64538e952eb6403c49490832e3d403eb8f8e952eb6229c162961ca7273a54b8f975b2a4e2262b8fce951d62228cad2971f2b8a398ab8fce952eb6229cb8f939320623a5475888a3201e2284bad88a711325694336866f1cc63afc2e1902d2b2140c62ac8555113202f429c8401206240e4af384f1248a46929c9ce95114e5c7c75895cd2811403e74a975b114e5c7c807853902be226405e81d7212a07d49c9500f91323ac445390991d2a5d6cb8f85392b9a403ab8fceb11d2a228cad2971f2b8a398ab8fceb11d2a228cbad88a7113202f4b8f88a1105a1c5439691cb04a6501c89783e9076e4934b0c940f0efa60cc7f184211f0214dca5f9716a25f229c74a97d92eb6501c2ac85551d624084451971f114240645ec8a29223a3a94588889d1c2244a49488fd52c82555cbd88bc5225e44dc3328ac31bfe583cc079509217a226459e968f179a5eb4898913f239630fc05e92e7147e57346678ca30cba2abc867969d1826309c61b95e90a6e52fc8b08c0b23a6465c70c96592489501e74a8eb1113a229cbad95cd08425632b8fc899114e426401e83e3017a3ac474a889d2b9a5d6cb8f8555125215648e58253212a501c797900f262238647c7903703fa07d48cb93290a5a4f24a3a946b25423872b8fce952eb6226445383e32b213be638a882d10e23be4b8f55df886e10e4aef4e759e7a44fa763ce9f1d8d5b7e21c96de9d8f5d5c1ef918f1d8e5f04a06d6bb1c313ac64538eb1281a3a54bad88a523965fb2a06c8a7281a1fec8e788a52d223a5444e88a71d6202f444c975b114639d4a06867d209a1bbc40c959b103e05fc1e297b50dbe1b5c36d825b0fea51f48e788a506860f7c8c585192d2e5d642a288771e0a3ae41578f631f02114ca3156fd979a5bf45e24eb1a81a473c7589047268955b618082fd218d4d164538e952eb622947589675281a1ffc3fe91cf113a4d14a37866f1b0a59bc0bf8f971c4615642aa923907be4b1470c815b2ada13a4b855345913a19f44538e952eb6229475884cb281a1ffc3fe834311324d1436e935b2092398c0ad8e232f715c2eb85928aa68b229c74a97d92eb622947588b3d11324b9c9488a3f1452227493d8fd52c823a84b4795572ffa603c9a28bc5181a38445888ea522523a6ca208f3d30ba132ca0687fb199e30fc1ef8ca32dc64c1ca8f865d155e44443328ac2adc7229428c975706865b8c26582fd05ee3f8c7c08d7d02aa) (q (ReplayFast.packedGroup 6 0x22742658f212522229c1ef8c3f1bba51845ed90cf2ada4922763c4cb2472013c7634ddda6c6555cbfe8f692a126024a208f3d162222746458dd32c1e5a3cc2e8bcd2dba51845ef8ddca49349247bdcf7b21d15f86b9888a7114a0d0c44c80bd0806013cb3a97e10ab2357485c8f3f085e4f249da4d5d913a19f4bad88a7114a0d0cb98889908063574a9397e70a3231f421084cb2e9648bcb91918f2f825f2471196f52df245cc300860320f241dc7b68f6725625d52917d2911e42108444c9527178a229c45280bd2cea2cf444e8e11147e60147528b1122523a6c2ac8343245e328c20197e125ce0f7c6068c3f14525d5cb7196bf1faa2f6c86c95571d425ff4c07968f288261745e68f3d17be48f45f58bed1c9e574496d814702aa36ea91ed6311822596c66784f709d6440491e96d0a5634ac47f14d5d913202f4452811100fe504c6ae931eada35aecbe4573191465d6c45288a71d2a5d2cb9896d12fe25fd433287f5113a05fc9a084f729163cb4a298d7f1cc61c8477e5341914e5cc459e88a506865d6c28c84212da25fc432e8aaf26c6199491695572fea4d047b48c0d114640645ec9807226e3cf444e95cf1d2a1fd42f886dd0aba328c7908c8b0e5a0f7c61f8c7d199e3bac9598e172306600cb6e926118221df4bd68bcd178a00f4c159836afe3229cb9897f12062226445297f121fe0994bad95cf2da2229cb98855d2e961084451851906863a54b918e05245605fca5a93e9246e463cba18e0aa96b229c775821929695fc651f980511325b444539731167a157465188a52eb65d2c94884211916228c80c872d17b214641a183df181a31f474a889d2e46381456197f1159644dcb208f3d2aae5ff47b4817f0cba19b455796b72c1e37049f48f0d246e463c70580432d2e3d2c06e8e5521a259a48b991749b833c8460688a5187e229c6678dc123065b7460897ad179a5fbc5e256d1914e2294bad84211d2a5b44ae796f10cda19bc9c286871e1a39148ff8e271cc6176c7dd917e9c8b3a54337866d2eb62294453851908425cc42ae96d12de2199472293851e1a13dc343817f0a720f7ca3292692112497c01b8d24a8cb14e4ae7974b1c72108428c83df201635fc248946522ca395499d96bb233601fca37918f2e8e389c87e8f58a2cb51948b24e45914e2294b98855d2da25d6c2ac96f10a7210840af92171c72228c28c83431d2a19f46d7866f02fe19b49c28f0d1c8a5a5c12d825124361c848fe97ba9c8b5d6c452834311463a5491b817f0842146492f88191c8948de45283df2525497e45187f50e5a497cba397551c5a4fbc91b943722b94e16b4888a6a7230a3c95f56f1ab9e5d2c210851907be226405e90ff2d7e09940bf86651e9648ac0219738a457051c91584912de23862b68ca29223a229cb988b3d0aba328c2ac975b1c72108464588a320322f64452851906860f7c6068e95113a19f4b6886ef0cba1fd42ef866f29de555cc0497fd226e3da479e93910cda19949c284f709d621f46d28f0d2202405486b8e270e4247f48ff92170d86428487494c6a70b2abc514929115864e14b7e5391981a228c80c8bd9145244744539731167a227433e96d10cba53bcc0491371e7a555cbfe8f69155e3a542ef87f50dde157465188a52eb65d2c9488c8b0e5a0f7c05e96bf02fe199456191172c1e5bf443e9015272249a4bacd25f2eb15bf67908c0d114a30fc4538c7d199e37048c196fd2b7e5b72b68c89d162228a488e88a72e622cf42ae8ca325225d6c7908c8b114640645ec88a5181a30fc63e8899147e3f54b6892e72c8244dcaab8ea11e7a5ff4c07968f23065b6444c88a72e6202f42ac975b1c721084452851907be5962b6ccaaf2dfa5eb46088c272db2450ca0f91472776452c6478c9b1fba38d478c96051cfa4a9c63f935f2e9a379c3328ac2acb33dcc0a59659031e119ab98d7310dba108445388a52a62228c396851906863a547028df72e625fd445388a507be564444c4df7913a37dcab892331d3a17c481987f51e5a57cc930866d1c7e1ddc3bc8f0d1e013a7645383df2b222262b98c8a7114a0d0cb9892af11395cc6b9888a7114a0d0c9578ca314524474752865d155e3a74aab912b2eb6108445285191d2a229c1a192e12a625d2c94888a320321cb45ec83df2ffa05fc33686650cde2b0c88b960f301e44b489b8f331e1a59fc37787f50bbe405486b86c321d248546d2872123fa417485090c5233a5d126d2c6ef0cde19b4332817f114a51bc6d28085200a59bc997505d8e4247f41bb90a09e67229428c88a7068630fc799905d240e35ac5e296daacff229c45283df2b222262bcbce0527d1485674a88a30fea227437792152f2e229c1ef80bd2cfe0404b9c8e292eb2605c7724d6b8842229428c88a7068612cc14b8d6b2a3a615423a90f92f7d35ae4528519114e0a5c16f8d6b1dc15d6e74a975b114e3ac4b8f9001281e24a4b6f95c52fea17c473990c31146132c816950321062282739ce952eb6400475896df02be14e473988a30996483c3ca93f708424e2a907ce952b8a398a739d6df1d2a39cc75856df9d2a5d6c44c8eb12e3e229c80096df1146483cad2826502be14e43378e63263a4f9c7269610a81f3a54bad8eb1281e571476190012e3e5fd42f890c311464f94b0e50c39d2a569439c90c2a81f) (ReplayFast.packedGroup 6 0x3534b5c975b181a4b0c9578ccd115230fc51496dd145244749488bd91e4231f474a8b3d29ae5064c178aaf2aae2b0cb1291172c1e3a64a9f8bcd1ed25eb48158c112cb6208465156dda9ba353401b975b114a30349619809255e30fc0e292911d2a228c3fa815f1e42322c454868718fa5b740be84a709824e0c3328d43212e46e480285f72c655376452975b09660a5ca6a4d4d914622946a68e952586602495788a90d0e5374450978329163cb40bf97412cca21749198f2d0be21b7445187f50d0e40ccaf98e631e0a1c8496357839452447475288a329ba228480c8bc5181a4a4474a92c317b25d6c79092af1152333461f8c7d167a535ca0c8aaf2aae44ac74d91371e7a5e0cc178ac3222e583ca9f8f6928d23a645e697ad1822596c4108ca2af073034a6e8a29255e22a4a6b975b114a229c1ef92911e42322c3438c3f18fa3a54bc196dd02fa4fd4c104e999d32535ca0c8b3d0d0e60f433797b50d465e12b6ec8a91146228480c8bd9178a2cf488e8ea529ae5064aab912b1d3644dc79e8aaf199a328c3328ac3222e583ca9f8f6928d25b7460897ad179a60f499294950f46398aa6ec8a52eb60a5c25988a7255e602474a88a90d0e0f7ca6e91cf1ed60ce4b8992931c39537645288a707be5e0ca6e9820a5874b0c8088898a587602495788a90d0e3a54961887d114a56a44538899017a4e7cb38940b0806013c82f9791239e1094a4b97b8ab533a5495792c3114a229c19c8e95255e4b0cad496ff114156a64538e95255e4b0c45288a910fa1a1c6668c3f0cba56a48ca911525963034451901917b228fcc0292912c82555c55797232a7e3a948958b3d1ed244b489b8f3d2eb631f4651979714524b9c3328ac2ab534abc44c88a71d2a4b0c45283df2b523a5495792c3181a228c80c8bd9147e601445492912c82555c32e8aaf2e4654fc752912b167a3da489691371e7a333461f975b18fa328cb64979714524b9c3328ac2ad9322a474a9325292a1e8c73152e7955e30344528f21191622649738a3f2d92460cc2496dcb0133a54957889d301222a443e86870bbe1bbc86b88a90d0e1a8434e96651d325ed2c04ce95255e22749619809264e2282c04c8a71d2a4abc44e92c3115221f43439809114a0ce444c80bd1fd60214bed931f06f20deca3381552cad6026451901917b2229c74a92af113a4b0c45283df06722264ad48ca32eb63c846458a3f300a30346668c3f18fa2cf4948865d2c822abcaab98092e465ff489b980f2d1e3cf48c196dd21323042b20d6412c7245b45655099af5a2f349988bc4a55f4abc45090992ffe228c74a97312fc25714bba8ff31cc55dd684c9409114d4abe45392af21325dd4ae7834f02be108429c92171d2a0f8c7de803d096660ac8ff90c706fe0fd49338e132a6a5752957d099114e0d3c95754198cca48b283ac6df106241d284cd7e1113a19f474a97312b8a229c84c9419017a59cc36b86df24aa347cc3191fea4ab41344508e95113a1bbc33e95c511461fd4396866f1c9619b492a947f10325d6475c959b10ee3c12a0cc537114e426445084211c723a54bf0889d0bbe1bbc33e94190ab2361493d84cb2472347c7cc900d1c8240549f18fad0f961f14a06869f0d4242da93dc89d114e506493d8b3d0cfa5f846d794ef301242645e295572ffa3da4a20975b069e3a54b98943122662f348e6942f199e157465188a11e4230fc63e88a33072227445394192fc23a54b9894311b0a156429b84211c720f7c7958253239607740f891d301d238649f19244b0735eb480c9838a81b0f7c962940ca8335f84b9888a708423a54ac6889d2b8a19bca0c5431ab8a50c4a0b50999b5e4cc2bf0d7e11142229c44c90992eb612cc01e83e3017a1084129814b2396578475794ad1fe2386403b8f8aafc3229cbf084210a72057c90b8e391dee156471d4ef7afc2229c74a8ef72e6219743cb93789def5f842108ef69c77226405e8401013a5c4c71d96572dd643a2bf0c8a7113202f4bf085550ab25fbc20184cb2ba640347c08fe31d4d5fbebf78bc5114e5f8459e8a3f1132227432e8aaf2c724a44b91968f179a2c44c028ea51c2244a474d95572ffa3da4a20855d19465d6c79080bd2e6230fc63e8e9511462f6439690192a1242f4bd691310802574c29b92d5231e094c0a5974b25fa333c3cb886723ce56f4b1696a929024a6a7f1c3231fc55d2e12989292eb6108405e83df010a5d2cbe5982cae475c8cb07574b810a5d6cba583df0a36052c1298421017a3a54a0b84f72f2e4f64a7697392eda03a46de8243095a045c70957e1914e0d3c44c88a7017a197421097311d2a100429b92d504a6563493a879703d2479c874962caf2f5e5c74a579189965e42bf7c65d26615c8e6e9972315855cc6b9888a12fde229ab98d731114e2294bba92390a320d0c21084cb258a5f8429c95cf234a402c8c490ad2fda4facb7a81c502fe527abf0d7312eb62294bf09775114e0d0c2108de3178a5d2c9628aaf26c64a4459e8c0d18fa3a5444e867d0dde3614b1c95572ffa3da40bf866515865adcb07968f179a47347638a3d1d165fb40ed91009d1722746c28a290bbe229c96284211d16328c91c8e39167a0d0c1ef96750ab23774667887d09ee13ac80a9101251638649f196ba9bbb4d8cc0495572ffa3da4a208f3d1622))))) (q (q (q (ReplayFast.packedGroup 6 0x38e49b1955730124a447b28afd2af2094c0a593312d6a4aec5e28f6928d23cf476a84f70ab257fc9ef8087187e50448a58f7904a610848b9966b2a6a4a327bccf790fd21f9c7e08a291c62445caf192991bb25804a0f8c212a4245047e98f192c0e32649438f3b215e5da4ab24ed598163c34451889f1092457c32e8aaf26c6199491695571136602457e96b5167a4aec43e8c1d26623da4a348f3d178a254c42584210a8a229c56191eb10863a3c7908c7d20322f64645887b10ea3b5496692b316224a646ec9601228e30848a58c3f167a227ca0f952122823a8c64c92871e765674bbd91171ba628a451f945d2089457e45385452d9a457c44d950b2ac1457e332889eaa33146ca8c559d983a3cecb61959d22bd4deea9a969711353c3644f865d1e1a4dec44f4f0d8a8a2124421887d055a229c74783fd25b23c34129964f1df60b4c1678f452c3e44d46ce8e1d006e108493a8e391e06403289ac421114e3bec16982cf2c3e21f442188491d1e151478682532c9e0ff41568487226a00dc98a901d1e0649d27a2c42129553c0e1db85591e054c56b6995352b92226a781c25327c603bcafc80771136347c70c4efb90fa210c42488a71d1e151478682532c9e0ab41fe92d910963bec95b8f03262a22942aa84f709e61564a2d83d9113e3d14453884310fa212474792b7113e151478697e32c9e0ff477d88a51e06516c27984f7262a420c15692d9109600fc01b80db2ca222944508843109645cc6ce8f4d20f238743ee964b1bde35ec3c88df120ea434ab28d6512eb53d167a28253055a45cc7a69313074a4f140a294ab041a090c81253c5a78a54d48f44f458cca226c68f9239108621f415688a707fa212474792d90a8a3c34bf182532c9e3bec84188a110962294781945b1e8a4adc44f84f309ee5074c0d96512c6a01dc44c94c90dde44d48f78e2924464a0c813564f9d1e0ff415680c123ee227ca9a86651136347c2658f632c9e4994a6495ef1a9647a2786c843109221f42a28f0d114d6026c04889ea94f580ca5350a9a152550caca54a7a79a529cac154bba83e476eaa68dd89ee3199444f5129913e6024332889a9bb34a6460e8dd89d2b2f64a848c0b183a4a648c1968928224eeca0f923f1d2a44a2b5ccdb12b2a5ae2b04c4ad03393d167a288a4a49f22843f4924e9bb736c4c2e96b9a82248fcb5c4dd99bb2376c89456b9a83e4eee6458f212775447eaca911ea7f33ba49fc5129983a302c452923f22525ae4b04581bb03650726eccc0b30ba4a6460588a5247e44a46ec8f70a23f447cb0091db29754abe6c78e5cabeb30747a495f4b063507cad0d5a130624abaa86d7732a19578eaf1983b302657c2995d32b299d391ea0f8e46ac7b4a1ca0f963d2822453a8a6d41f247e44a4ace914c9c8f391c9614ee997b2228cb018ee8a9775044a0f93baa6db56149b65689ad1252ecabe53bbaa424eec8a94e8797b23a1a8a9d153228236a28a6d58526da308274ace292b3d3f76943914f9932453c7ee8e949dd34f347749582ac6358c4774914c9baf4f34b008dd723b6446a88fcf492d113a56b038fd31e313a8e7e996071d45375e7a48e74a2375044a0f911aa58758f48a792c31e32375c7909140a23754849dd911b22823a52891d12322262f3c88f5429a23a50a481f5773aee6601478f4fdd993a3f7288dcc9b2235450664d8fdcac0f328cb0352c399464b0a8a9cca322a53f4e6518fd2a17b42f48a0557daafa450279ecf3d228144f685e913ca27f42f489f5689aafa44faac1d5832d114536ac18c12ac6358c46094e579cae228a6e2c4c91b8944b6896914ca5773da4a8b914cab7319bcadc57b5a8025ed2695cd2f1a56055495d548b913605546c08ef4b02b226c5619814aeb7532489a554d983a3d2491f4fd79fae28fac0ad2913029386e4548e1b20d14d6642f883726b1386e4b39064a047229443190229e233c4470d4f0d9d1e5a9a817c89d0f4240bc78656a3855a132c23f524ba4965a8a8edcf492b4158a6ad68e62a9ef53dc44c5283a16a4a0a8e0cd2923813c467888f0d2c51470644e8d31238223ec8ed50458be25ed2753cea71ec55cde26197369c0f381c44e57d391321004be994c3055641129a8c17926a14e469c894d4aed312b4bb453759146132c02682d31cd5355e0439276ad733084b5c96009e9f4da47a78d5b1aae0802ba9c14b2ea5567657e928f2b3a4dd47bf944b27353a1e7438c109fcf326c7f3503fa23a40faa72ce1929ca55327f3d3bb1fcd59266059468aba7226420095d29d0f3a1cb244da99b523c627eecca31fb937360668dcca9bb0f8c99483d29fbf45cc7ef55c58a3649faa14d2912f853a566eb8f189bb330846ec9600a29b2f6445191371dd251029ddd3bb22994abe6138c38a28330948a05129984a30e2752cea5225144968929128a2573a948954d4da24a44aa8a9cccd22a536a66668da8a587333c8a9511b999e446a6ebcccf1b5141660439058ae6f1504b9b4dc58ab23712c2dd85b11513f7e7ef88a49bab37546eb5611ac222272b22c665113d4d4621293509ba33744b2250a9a152460ac04d8092ffe4b0c6a692af11523a543cb9429100a57147314d4d9d2a4b0c45187f53012057c95788a91a9a0714a6e88a12eb6522c3328f2d02fe350c78595971df95d6ea6e8bc51142) (ReplayFast.packedGroup 6 0x2cf45618e531c2248b4a8b96b51ed2511c9988bc5288231f461f929129ca21f445295fd2bc64b92962d80904a60214a5b82ad07fa48e4a3392c52dee537aafed1231136384499888a10e5a57f444f8253155e2b0c4a98dd3222e28fc5148f5d27e24b3c372817f1cc63d04385924e9a57602457e8c1d289634ac0aa84912e025a8c5888bd9243e5424a74957da5324f34abe941129764eeaa23c89f29ca254c337866d26a63844a9a88a7288e448c44d8253114a02141ef954aaf271824bc95353a6724602afec89f187e229c59e91231136602457e8ac31ca6384491696b51ed2545c9488253155e539443e8545209a57f42f89353113228fcae98dd32bc6510c6d894472fba151443e94e5167a448c44d8e1130122bf45618e53245a5ad47b488a7187e227c82695fd0be22264ae98aaf147e374c94895e32a2e510c6d885f312a6374473157dd914a02141ef97dd25d25f2c70e81452a6a4e626d8d2913012094c57e8c1d18fa4cc44508bc5203255646d893d525ca3d2404283df0672520c974913d2f962c4470e95932822582c0aa951f2776519c9fc55fda09a30fc4538b3d2246226cc048afd1586394c708922d2d6a3da4a8b929104a62abca72887d183a151451491172bc6510cafe889f209a229ca7289530ff6469c84a930d2ab622948318dd10f3a398a8d3c8a7288e448c44d8e11209a094ca72895311421cb48d3808507be5c54a1095352a95469e44f854512a621f4a729123209a229ca2388a10e5a469c44c85f7114a374473155fd98fa4cc44508bc520321cb4aac8db12bfa151443e94e5167a448c44d8e1130122bf45618e53245a5ad47b48c3f2a2e4a445578a29222e578ca219331114240644538f6d102e60240a58253232600dc63e9331178a36c4aac9291183a5334aac8c7d04a62bf460e8077230e2c44b058f3d18163d24a5b94d5227a354c1b08295282250d4ac9914d27755336a66928f227a50449dd941f247e4cec8548339181553360a58253232600dc7c0803326622f1463e94cd23aa5e449228e95257e3e32afed5fd30124cc45e295591142052c7908c7d145230fc453929104a62abc57e8c8b098205f4b5784a725e64d1c9ea959f24b600fc9ff932d227a302c90e9411215248fca0f95211fce4a1c79d8c212c024a648898bd9147a0ab416893c6abfb4b947a4808507be520c89e92952e2a2c44a08921d2c164eec3bd941f2bfa48fca8f958527994b96c048c1d18163cf458897ff2e023a5299dc07d1a5e052c129933b1a5e359c9b492e50a4e3a5299dd6a726760f7c74a514daa3e4fe279ed55921523cf4a08914d27755086450882d23021e94a1051a78ff6226c41692eb234e229c129975729da4ba4a9a9166a34f22946e891810f3a398a9ccc89b04a6459c9cc92eaaa972294aa5814b234d4f560a582532d5e107c25393d52ed536c6c04814b1e424a441298afd183a322c4528c0d1e920214a41985d1b622c44aa694112c16507c9dd9521083e129c9ea8fe71eca564c943951f26da57d2708c65d113d3f5ea1497731fae28a2752cea52256384457e9148a4b7229cae1841f010a0f7c92d8eff27c603a2a56c0bd29593a1e15594c2a247199444f5793806e5e4a979c4a725e54f8e1ff93e2a4df149c9375113a226448c743955faabe2c42a72d4e51136227c8d988a10cba4cc28d9d1b31e1a1cb445154e58cca227a8d9d1b30cca227a8d9c89b113e19748d99331114146ce8d9834f114d46ce8d994e5113202f445354e5a9ca226cc04884912a6212cabc8421113e46cc826887d0a8a4c6445386ef1c7205fc8ee91cb02965a5c8ff8e270556491473184911f02176482c95ef04020fd41ff8245244d5396332889ea36b389ca7b51b3aa6a46cc0428953109621248da887d067a094ca7285452b32226cc048eb52b32226c8d9808510fa0cf412994e51092229c1ef882d25d6552444f93591e1a228c4a985f11eba4fc430786111e823d1c7ef874caa932264ae9975d2a913ad645383df23a620b494a92eb1d6a588c6a3814b054e367cb3c98429a8f4a540748e1d1a8e500c155961e9d6b60246bd8d8309f63ad2aa4d7cb22cd5666332889ea367539445287152366094c44f8f0d1146210c424884b10fa15144538e8f2b3220b40a5954929ca46cc416814b114e094c2a296cd1e1e229438a83e92c32129c8c9819328f2226a787cf0f23be53faaa4c6652a9219b485f866f11361d4c3ab874f02fe472c6ea95412b92388ca7b98351ec2226cc0484f709e6138ca4593df2ed53d867b094dd204637e4a738e2d084253d2accc8432366539444f884b0a8a20b445388a50e2a5664452814b114e094c8be87e90cca226c0bf95c926ee42549f68e8300fa0704794976aa6ef2294129921d007e52049bb92d5231d5666acc931321663d1c3069094a367197444f54e5913e2124425887d12a61514a7288a52366457c32e91eaa2bf227c332889aa9cb227ca72915f1092254c42591b310fa227c2a2865d23d55396332889aa3d710847b29809010a4d84129814b2a3247ac100839526d2356ca729367006603ba8f5c14b04a6463c8f58f6d27225aa28f5d2eb02fe4a94946515f88423c8463e8b3d113e3c34451901917b2210c424884b10fa3074645887b10ea254c2a28c0b114e457c8f5865d0cca2abc916889b1586)) (q (ReplayFast.packedGroup 6 0x364472083850bba43526c4d58f23fe00cc6c480ef20fe0f646e38dc5113249441ff97aaa46360240a5851b2a32229c71c91cb113e5ba469b9231007e00cc809921d2b1e3cd47e48757236949fe93f866f0cda4baca9a969722ce53ac45088a7113e524c332889b0e5a602428d927f25d6052c44e92db2396094c03e93df040213f4277824d1ad23d8c242931f055e3904b4095411cb643542ee97d2a2cf38748c7916721d23f3c8f488990492395401990daac1b094ca9a928ca7df123424894eb1142229c44f95252926199444d98090e5a19740a5851b2a3238e444e868f25b6472c12993ef2c1a54d492b96e91a6e527c946803300fa4f7cac78ecf2bfe08042778e271b1a404ca9c8da31ab6398c7e483850bba588444c5573913e55cc332889aaae71084ab99047113955ce2109573113637346988d2d0a6e5e42ab9c665113d373644f8dcd114e094c1a795733012146c453814b1e9e4e3cc0488a72472227c0438085114a5a04bfc958f1c4e398a9c7c8a7301254640a5851b271e57fc93292b69e9f2264201804f1e9e226402788a708066024a8c9239282a38e4265958f23960aa46e282cf1e0e3dec18a84eb1c3a0c8c7534dcd8cca226aab9d8090a36229c44f868f25b64134b3980bd0186030412986cf1132505432e866d0cde052ca9a95cf2ae6436ca9c820100fa3732ae7d31902fe5a5aa49d4932a32229c45195cf2cda199444f566d9136472c02392652fa1573e44f95cf0cca226a6c4d3691b11573e45395cf0842524ca8c88a32472472c265958f1d9e4994154966d114e227cbcf889d0dde524c0a595190a36094c3478f7b1c3a4f7c277847d1dbe559aae7d4931146229c44c95cf113e199444d55cfa472349cac75573a472094c0eb851b2ae65464ae79661282a3bd2bcfd79f09e65f5444d815f0a723e64451579fafaa228c44d88a72472472cbcf57d58cca227aa49c89f3012199444d54eb913e53ac32e9330a9d757e444d56cd8cca226a92bc0372dd1563ea8c91cb1c31436e86d90d71c821764ac79256aa4b549445396cd2b6960fe43187fb307d56d6c0495b52a3253aaa92c89f0a36549444e889b2d9a229ca49834f2faa477c451913b20263cd4200889922aa165c32f94f69e773cec810959cacef0d6cb3b5525aa4a229a78acf15115152160a59484a3a703bc31e80e4a1bf0f7c061803304a6021486f91d2aff70f7c12980bd010a5f2cb0c8f1b2ff64a748c7961b1c3950166989404ade75bcc831513d9142228c80c8bd9178a3074a84913d217a3d24b244ef59c324994b365069a04e0804295952f20c943be87788a2a0c75c5483950679152419c831952f0a8a4b6c8e04d7b8bfe1814906552b8fd254aaa4dc8a925b6526ab8ed71d11514aeeb5a92baae3b4b6cb8e56d7913e5b5c332889aadaf094c293868f0996602404296d71af641a4a2a88a707be4b6c77a91cf1f46434421f865d02fe46a277ad809010a360c26581551de935ee26f84ef1af541a696d9069239e4a92b6bc2ad3012055426594ab08fe473c042868f25b65b5c1298d82a5b74b6c4534d37add2052c69b91d525114b6e96d887d1c22228ca7289530a8a5c3c44f930b2da6226c337866d26a64b14452530bae1e3844451887d07fa0ab44a985452616226c2658ef320e25f7c96c94c31b424f8424896a6a617199444f570fae1e448c44d570fae1e2f149858899113e1bbc59e854510fa384445182ad07fa4dd41c08e4d29864bdc63e8a3d300a2f6ca728c1d3012519cbff8afd1c8205545888f092292393c7528e9b226e559c6a88d530cba42d455795091d2635b47b453e19de641c49f050b584a6409ca5b90b5114a302c9cd8c3f2d71559e451946702b6055426583fd055a559c93297aeae1f151443e8e1111460ab41fe93752986448c44d946702aa5c3a9bac5451c224dd4891889aa6eb228c9ba8e0f28cd4bde70888a310fa0ff496d82ad0a8a12fc168841f20e24bdc97c848726ae5ebc19c8351069a3a3c452852b10ce01f444f865d23b235bc9c6530b8a8a21f4708930b2e9e5854332889eac2b228c156961524ca226c265804f2afe056c23f95ef1f3234f484b55ef91460ff4af78d4f008a395aba7ce112e9e226c332889ea6171514708887d11460ab4b0a930b1146226c265815528da52ac23f8d3d1b01559e45182ad26ea559a985c665113d4b6e43e8e110a8a473c40288a725b6448c44d561586a2585296dc8a3113e0ab47b18f9925b6056c98593011c46398a877d0ef114d5b1e8a496b52f625b1cbe156a7ad4e5d84b51557d98fa542460e957cafbf0ce4bef55f5914a0a3c8c656c3ad8657d4a7c4e11987e229c59e91231136602457e8ac31ca6384491696b51ed2545c948825329ca21f460e8c8b0a8a511c63e8f212662052c4508bc520321cb4a208d2b2dee05f425392f3268e107c0cc959f1eca463cac9807d2ebe57f4af19559227a50447f384a7113e53944a994d522e619bc33688172c324ce43d792969fcf302cc2e923f283e54847f392871e7630849b696012a3e4a64b05955f17b15bde891889b30122bf459e8ac31ca6384491695172d6a3da4a239331178a5104450901918fa30fc453929129ca21f460e85452dee3d249628bd92a1244f4a0893bb283e48fcaca93cd181a4a64afe95e2adef448c44d980915fa) (ReplayFast.packedGroup 6 0x564c70e96c7243e5b5c7b494e911462f6495d95092532406488f5481913a520cc0486651135463e44d918f04a6052c293808530120804a41900b25b6227c7ce9535102a207c32e937b2902398c94690732a7238b4b6b90d71146174476b511d914a0214129911d11364a54c049482a52b2c444528e97114e463414a8085263e149c0a58253113660241008d69231e4a54aec9295114a021474b8ddb114e4c7c129814b0a4e226cc0482011ad24aa457e8b3d2dfe2f14bf98e9b15862c4444f949b187e463414a93711eda19bc98c83df2fce02f4be59268a633226451e86ef26326014bb9817f23225b1c90f902f1e915766aec931902fe0662aecc899017a576288ec665113d4a564528e971bb6229c129814b11362cf4b7f8bc52fe63a6c5618b11113e30fc8c6829507be3e7482695d9209a229429380853012080457e8b110dde17c45149295223a50a4ac995392d8e487c7038f48a4d32094a9a92691ae9576644d8ddb114a3a5c453918d052a021498f82530296149cc0482011ad22bf47298ac3187e0f7cb7f8bc518fa2cf49b88c0d113228fcbe598052ee6564c70e95d92d8e487cb6b8f6929d2228c5ec92bb2ab2406494c8c8b223d376e45388a5010a3a5c98f88a507be376c12980851d2e43bc44e934b113660248eb50ef913e4dc433790ef0e663c5445293711d2e5f9c39688a32dae226444f86ef0e660f7c12980851db64f9482696fb2ce6448c2ec979311365e8c82b50ef914a0f7c9b88d711136227c32e953504a622940428e972a954f969f2872d21dd376e12988a5010a3a5c01988a707be030c8c6931f01de0a546b3803304a6376cbbc977d2c8a226a6edc89f04a64dec70e4e97914e0ce4452577d82f65df29b8c8a526e20ce44535371adfe2282829d05326e23a5aa6cd1172b5a28a2c18d83127753d264528f49181a2f1463e8c1d29b251046ed8b3d29d13ba6923860b01c5375e1f188a6acbb094c0e2965c9b9303046e455b58aba56d2a75c66511354b9697288a49d2b3a54452511fa23e53ac6eb537b8cba4deaac7d8092b1d4116822889eadaf5b5c45454b98a6a53aca5c54a7a94e3ba2bf9cac311366024bf94e539586226cc048afd1ca54b6e96d88a8a6a74d4c4544e47a9d6391a817d02f11513c4678888a89c0f381c454585ba9d6616ac0cd4eb30313e767ce88a8af9b53acbe652efa9d64bbab9fd4eb2e7d49aea75926a9ae335c44545409a9d65022b48d4eb2d2142fe85f88a8ab1b53acac65139a27222a299cd33911514c6698c88a8a4e749cc45450f5a1ea22a2805c805115149fe3ce88a8aae71fec4545689900e22a29a4c527269152063399480af1f53ac8c08c7d2f1e2f14c2e95592d125684a08941f277553ae44f8b3d29d62f14ab98bd924fe2134402900b1ea6075ca96889f1aae227c32e900b02be075c29c826524c649fc3fd851b30123dbc4539677239e227c1298f6326f63e026abc665113554b644c8a3d2a5a3dc494c889b1586094ca7498092ee62bf490f8b131cc6355cbfc552daa5a402c0eb94eb1142524c80c9601181602147b8889b04a66024a5b552daa5a302c80581d72a4a49fc3fd851b0a723c8463e8807100a473c645957317b253ac450949320322f1444f8b3d187e226451e8f7128de226c561825330125434bb98afd1ede545cb5a9405226e3da4a8494692c7a5a74a8c92772522021cae7900b24fe201c4278f711136057c402889f28de14e4426865b2632478471f96111c9a5a6aae7caaf1ec6374c7c095cf2b0154b680581d7010a3dc444d8253301252dab1ec8a518165a24ad094572c79402e28d900b1a6234a493f87fb100a212442788a7113e54b4129814b00fa4f7caff9091040213f412295391b8a199444f4dc59136398c93c8899017a229c6e28e3921c25da46ca5279913a1bbc2ec90d69b2b229c6e290e1116554b644f98090cca226a805c89f20166024332889aa017227c32e900b03ba13bc93f87fb239e227ca968253113e59ac7b1937b1f0154b6332889a9ec73d8ca968d8d1b2a4afc946566b84a61244b3581c11ec63634ac792bf24f1402e57e8b11113a549493f87fb1e4231f4422884d239e322cab98bd929d62284a499019178a227c59e8c3f2016512cb35912522e63a6c332913715863f5c7298d6d243e3da4a74950925324f34989865d113d4c4e557938d25524c4c4528c0b0fd25a24b008a2928225684c0a941f2a3e5484b4e94571fb9402e44f900b0cca4b5444d4fd795863f5c91652d58a6e4b52805c2531c3a227c9bd865d113d4dee332937aa4ff108493f54059a52501293fd4eb1142227ca49866511361cb493f900b113e199444d927f03ae1974b06500ba0165714975560db0125c04987848f2c1949fe453834f113e199444d851b24fe123c44e868f25b64fbc6cb8d95307e4eba9f7c5371ec560fec1f952ca4ff53ac450889f2926199444d98090a361cb432e9519113a1a3c96d825324fe229c44f86651136602432e814b0a36227434792db04a61244b06807d27be080427e84ef1ad24fbcc1f931ea7df4fbc934848d092253ac45088a7113e524c332889b30121cb432e814b0a36227434791cb04a619b4337953510265a5c9468e2b00fa4da49ef95ff040213f4a9c8da31ab6091498f92310892362444e92db113e389c73191ab1b26))) (q (q (ReplayFast.packedGroup 6 0x76c0eb934b21ee4994a0e889d11361bbc89384cb202a1f347c997d1062a1df41728e4928b63f847bb4d5f869e5f32808d0111aca357c7ba8253204e241c0a59368a0234044332889aa023404451e9805105a19bc59e834f0a6e504c9478d311a525204c0492912396474c57e86ef265a01f412991491a9a586411a95391ab635a458897b11ed23fbc4518bd9225a1cb480c86650cba4bac5618aaf245a374c61f95e32b263d7ca539603227e5eaca00825300fa322c6978d2906fe0aacacf91ff1d9e391c019976f2c6150061c295a528023eb4a958e4123ee11f2b0cd80904a601f4813890702960802bd5cd5b1ad23fbc451872d069e14dca0994812f560e34ad282ab280247fca954fef869e14dc15683fd071954aea408715105a54ac7f79619208a03bc1f1955ca0230d3c29b941329021c544168111080202f480880bd0222024c1a7853729021c5441697491ac6549c78d8d1f24723b3c1298d272a56492a78dc665113540464518f750e5a199444d825300fa4044a958fef2c3203bc1f18f1b2aba5ed482295a52a5e5eac81354139132024c0888401017a504c332889aae3b5204ab994252e393dde129807d1a6234bc7bb93d31a6234bc3968f771c961d6c923955520e54f4e92393d2ac5358a4a404ecf9d9e372470c523fa9025694450923f04a601f46eb803d1a6234bc37785df305241347bb924727a65204ad68e62a47f00f412988a707c652b2acfcc1d2b3e48fabdad4810be255742c297b4a3a722740eb853d23815a2e8ff968b23a6413a70ec665113d59aea41889aa61f322c7235483a9064c3cb358e1d113e094c9bd4e1da5aa3872b35d80929065464210851b0a6e59aa987d80904a6052ca41851b00fa08046ad8d69261e229ca0491cb08424aa444f8537069e616c9ef91ff077a0aac1c653df869e6024129814b0a3601f41008d69048a34a4698953927be54bc8489369113a546499888a12a56574c3778fad1c823e6490b88a31c261cb41ec83f51c6603bc863877d007e4b2469b530fb012520c28d88a704a6052c29b834f30b64c3c03e9369040235a46ad97ab070a0ef41d882ab01de00ccac7530fb012520c29b95190842146cb3592d504a605fc9465483913e6024129814b290654bc778889d261e3a4c260817d094e107cb5895691a913a4e44f94831de22cf4557980915fa40447498c7d113e520c61f8f9d181660249988bc515fa2abc9b1914922562cf474d8ef130023da4a2092a92a5e2274b80930f1d2a4084c2e8e752822393cbff93bb17b25612749ca3d1d264f6aac2d585283d3a56c048afd26c645248958e9b30023da4a20889d202228f474993db1d29520e7ce8c0b113e4aa4c049331178a2bf45579363229244ac59e8e9b114231f4a41889d30025c047b494410cca48b49ed9689113e19b4954866f26726024129937b2a6a520c44e814b0982129c20f88212aea4a5c96592f52af244e487a97531b1a3e42b44d6891d2955d62538253029605f40cc81c72aea4bd445395c326a2531481d97371cda5ac4155932a9d2b5ffc61f8e94ad1361748108c3f1cea5044bff93bb11462f64a0f90192b0b4a64b0095a0a9073e7444f92a918fa520cac292db1f4630fcb44900b30124cc45e28253029619943378821103e20547318ac3245a4ce483290690a564e3448296b524f25fe4a5787ad0f6237b2b5ad80915fa2abc9b1914922562cf474d96b51ed2510460592912c8a578cc2e92e5204256b4c185585913e4aa496d8fa3187e5a248058f9d181660249988bc515fa2abc9b1914922562cf474d825318fa4a4404386652a6a19bc4108e63158648b499c97f92d6a59147b495e328824b94ad696952b0a4db4bc788a8ac8b28fc6e996451585520e44f825326f560c673a969528224db4c184f9d913e094c9bd92a9114e227c7ce9809010a094ca41889d25b64c7c0a5933111422f142938fa310425ba444e92db24de3e8c805980904a6021410083df26d209349d995b501dd5ba69378c3f2d12402c8e78b1104020f7c57e8aaf26c645248958b3d1d365ba47b693491c5a34ccb6b944b0492228c5ec97b1276640643968665226e3da4b79922d1dae227c369918e9daf3b5c90f907729d24c5cb8a8f112af95ba6453889f1f3a4aa4c04808504a6520c44e92db1f46402c8e7814b0a4e080499888a12dd252f4771846126d209348b993b32b694c7e3d287af20c949be3d387b320c94ece05e889924f2398aadad2db1f460214129952b103e2054b0c52a9914e6024129814b114a520404292a92906149cada93b324de0804a97889d1ad24b6c98f9455259558c660e88a32d3a58c461096c29eeb227cc04866511354f6e44e8b1327b5564e57e95931eea4df2a40c8a7113e5204c04866511355206a4092ef0ab2229428c8e3906860f7c9b09519010a094c0a595f5263e08048ff8e191b8600cc07795f91b5a362c44d946b11664afcb0452efa9024bbc4525481914a0214129889f2902227c332911d20164b6c4528e97114e463414a889f1f3a149c0a58253010a226cc0494830402376c05e889926f6398ca9c92789bb722940428e971bb6229c98f82530296149c44d9809040235a4a418b1115fa394c561889f223a30fc7908c8b231a0a548b983df2dfe2f1463e8b3d26e230348c786ef113228fcbe598052ee6) (ReplayFast.packedGroup 5 0x460c73a825317b2227cb9f8f71290222845e2901925325804ad0969d2a3e4b54a25928ca45b197444f53dba7b6227c332922ca8af227cb35c6650cba59aab4ec8a32d22302cb9f8c3f29025a74a2b53db8cba227abe1d3632f862cf444f93db29b2578ab48c421113e5a44129937aad235a44a75926b010a147cb9f948107be14dcc0c961f0556363c44f973f30320f7c8d08f7524d6587ca97958d0aaa147ca5c85372d222274a758253261e228404294811c3a389c2fb8e629c3b3874922889b1fc24abc6c95245913e1bbc713872d1ee23874731889b0bb2520c9228f512a56360c09892289b1f22647f08d8f1cba52ac81e51a1a4d65634c0c83c52342587a6c9c0850a3e0f7c29b8fe13032587c6c992451b1e35dc81e54eb8cba227a935d26b113e53ac32e889ea9d7520ca75555da9025574822526bae7e520498788a10e2a20b4935889d01861cb404283df113e199444d96f3261e2284b9f889f0cca226ca408715105a49ac44e80c31a42347439683df00663dcc95f87e92ff656e4bae56f391321bbc12996f300663dcc86f98292aba17c42ec904521e654bc99087530eae414a935c34303ae49aa987d825113d515ea2b930e9ee33dc444d91810cba520a8c0d1811ae2228403e88a7007a094c1f194ad113241348945181a9024604ab99481284a5e84b8e952f23825b328c0d1811ba249fc731504da09a17c484a51299ae2228401e912904a6229c1f1807d1aca35c445088a7007a094c1f194ad1132588c451834f0cca226c8e98d290a6e47dc8e5958d23fe0ef47434d6581de35946ac8d67282604fc332889b1ae2228401e8253114e0f8ca56889923a61bbc1a78dc92652588c451807d0a6e48fc1c282ab1d9e57b4b454d299ae2228401e8253114e0f8ca56923f1131588eb118d71114244a445392391a52474c1fe834f04a600f469893612d4934c68e986ef11420b141fe834f07c652b403e8d311a5e50ec82696a5099639ac2ef90051f2648343e387c3248e3ba47be8d7b01c5588e332889aa6c335c491f4d299a5e34a49b0851f2c460a2cb158ecea8270804483820a9ae3229ca408d71282640448e787ff0ffa51bc6af88a31eea1cb403e82532b1a199444d91cb23a61bbc93b952f09c219bc73185d91c4634c46978f3508020ef482d92472a55388e71197ab0296080293bcf7504a601f493b4d71aae6509433797a11ae21cb439988a31e2a0ab41fe97df2cca530a6b8d5730cde5204a128d710cda226c99c90669c4704440938f509abf40443fe8e631abe388c9a591569c4752041a783fd2d4a504c2ed87991c46404415687ff0ffa51bc38a882d2a5e)) (q (ReplayFast.packedGroup 4 0x461e337889ea6a74d4c23f548382be520a80bc66d113d48e632e889e9ee352947b8889ea6a7150ca414f15913e3dd4b358f1526a55296a52923911355296a4194a52906229c80b918723b2197444f566bacd6227a7bacf75290a229291cc665113d5216a429483a906227c91c971d1f46227c44e8ef125b6386ca2a922d114e22941ef96cf010a094caa552398cca226a7d1d22d113a4b6c44f8ef110423e8aa41d71d113e520c332889aa45b227c44e922d2cd55c7632e889ea45b48b4b8e52dba45a4b6a9a9d22d26a5386e9168e1aa17f48b485f5273a45a49ca7d1d22d1f453c569168f149de33bc4916c8a7245a59ac44f522d913e199444d922d2472347c26598092a3240349328453283948b6916889f2e7e228c7ba94572b4a0d3cb0588a10cca226c9488ac31916520438a882d0e5a406459e93db28122bf45579363229235b47b492bb227a5a446059469178a3074588889d17b230fcbe6952f25664a648ed96011c8e3084b4e8f3b1ba6445caae8a28ac1748b444f93310cca226a6e9ca3f15fa374cb05951f2d2a3dfcb95907eab4b502444e88a3113e5cfca4094572b4a40847ba8afd245a2abc588866511362b0c94895351cc658a4be18a2922326094451969118164f6c7ba8afd167a48b4557936322924aeca048d6d1ed2) (q (ReplayFast.packedGroup 1 0x461c0a58f152472597278acf151ee249cc1579352a663226c99888a09f03199444f4f719ee23e02a52d4a5113e42fcb355331a4724cc2939d2731ee9) (ReplayFast.packedGroup 0 0x7c0889b29064cc4a529535202e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000840040000000000080000000000000000a0008000000420200020000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000840040000000000080000000000000000a0008000000420200020000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1.H4 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000840040000000000080000000000000000a0008000000420200020000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 45, 53, 58, 87, 101, 103, 171, 218, 230, 235, 250] 0x4000840040000000000080000000000000000a0008000000420200020000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 85 ≠ false
    have hv : Q7.OrbitH7.ext p d 85 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j5.mp hpred)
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
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
