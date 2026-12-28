import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x19e334658c3)) (.fork (leaf 0x1ba1742a81d) (leaf 0x11d80a))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1a626c49883) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1c23646b899)) (.fork (leaf 0xea1cc31853) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x640a813024043084)) (.fork (leaf 0x1762dc598a3) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1e234467891)) (.fork (leaf 0x1d21a433865) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x15629c51883) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ea3b4728c5)) (.fork (leaf 0xf61ac2d83b) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x2023f44087d)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xe61ac31843) (leaf 0xcd593242))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x17627c4d893) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xfa1d42a835) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xea1941a825)) (.fork (leaf 0x1822e45b839) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xfa1b43284d) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f63cc758db)) (.fork (leaf 0x1d22e454889) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1962ac45883) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x1f63cc6d8d3)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1d633c6584b)) (.fork (leaf 0x1021842e821) (leaf 0x11f88e))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1da3ac6686d)) (.fork (leaf 0x16e27c4b893) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1f636c6585b)) (.fork (leaf 0xf21d439865) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xde13c1780f)) (.fork (leaf 0x17e2dc59837) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1b635469893)) (.fork (leaf 0x1d61ac3184b) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1161a5) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1d239c638a7)) (.fork (leaf 0x18624c41803) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xb215422815) (leaf 0x17e2ec5b8b3)) (leaf 0x37c3f8600bf1742d85703e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1ca1d432845) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1d6394718c3)) (.fork (leaf 0x1021e43a859) (leaf 0x1328b4))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xba15426845)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1be35c698c7)) (.fork (leaf 0x1de1bc3584f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x85)) (.fork (leaf 0x1622b454831) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1da3ac7186b)) (.fork (leaf 0x12223c46889) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xb5563234)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(low h 95 [96, 93, 91, 87, 127, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 1 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1b63346588b)) (.fork (leaf 0xfe17c2781f) (leaf 0x11e88c))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1e23b4758cd)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1e61cc29833) (leaf 0x12e82c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1322240c809)) (.fork (leaf 0x17a2d459835) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e234466851)) (.fork (leaf 0x1d61bc3686b) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1021fc3b83f) (leaf 0x110619430))) (.fork (.fork (leaf 0xe615429843) (leaf 0x17e2ec4f89b)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1be33c6384f)) (.fork (leaf 0x1ca19431825) (leaf 0xd159b244))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ee3d479873)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x2023846e8d9)) (.fork (leaf 0xee1cc33837) (leaf 0x1318b2))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xea1cc1a833)) (.fork (leaf 0x1722d454839) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x10316d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x2023f47d8bd)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1e23a473869)) (.fork (leaf 0x10f18d) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xb155b2b4)) (leaf 0x1ca33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 90 [89, 94, 26] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(bitC h 53 0 1 (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(prev h 0 3 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x19a32c4684d)) (.fork (leaf 0xd619431843) (leaf 0x120890))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1da3945686d)) (.fork (leaf 0x1b22644b889) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1ea1d439865) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xba16c0e81b)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1e635c69853)) (.fork (leaf 0xda1ac3284d) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x15229c52889) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1de39c638a7)) (.fork (leaf 0x11e23445883) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1ee39c6b8c7)) (leaf 0x19631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1e2344678cd)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1c22844f899) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1e639c718c3)) (.fork (leaf 0xfe1ec3985b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xba16c2a853)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1021c437869) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xa212422809) (leaf 0x6704e)) (.fork (leaf 0x16e2d459893) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1a228448889) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xb956b236)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 2 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x19e3346584b)) (.fork (leaf 0xfe17c2d84f) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1b235c4c859)) (.fork (leaf 0x1e61ec39853) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x12620c09803)) (.fork (leaf 0x16e2cc51833) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1a233464851)) (.fork (leaf 0xf21a432829) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1021f43d875) (leaf 0x10e615428))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1ea3545a895)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1ca1b432863) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x2023c4748d1)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1be35c6789f)) (.fork (leaf 0xf21dc39867) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1722dc4c839) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1b235462895)) (.fork (leaf 0xfa1b42682d) (leaf 0x129822))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1f23a4738e5)) (.fork (leaf 0x19a2b44688b) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x1de3ac738e3)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 89 [91, 81, 25] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1a2334658c5)) (.fork (leaf 0xe619c32863) (leaf 0xc758730c))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1ae27c4b817) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1c23746d8d5)) (.fork (leaf 0xfa1d439855) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xe21b435865) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ce38c638a7)) (.fork (leaf 0x19224444809) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1da394668c5)) (leaf 0x2023045e8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e63ac738e3)) (.fork (leaf 0xfa1ec3585b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xc214427849) (leaf 0xba16c2684b)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x109147) (leaf 0x5602c)) (.fork (leaf 0x1622b448831) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1de3ac7186b)) (.fork (leaf 0x14224446889) (leaf 0x126e46274))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x11b806)) (leaf 0x1ce35c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(filled h 21 (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1d633c658c3)) (.fork (leaf 0x10c15f) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1ae2644b893) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1be36c4d85b)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xba1340e80d)) (.fork (leaf 0x1722d452835) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1d61ec3786b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1de3a4738c7)) (.fork (leaf 0x12622c41803) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1da3ac568ab)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1de37c6788f)) (.fork (leaf 0x1ca1d436865) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1e638c59873)) (.fork (leaf 0x1be27c4d897) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1e639c728e3)) (.fork (leaf 0x104177) (leaf 0x106605262))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1722d41c835)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xde1ac3384f) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x105145) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1d239c54869)) (.fork (leaf 0x13e23c4580f) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xb355f2bc)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(bitC h 46 0 5 (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 0 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1da3446684d)) (.fork (leaf 0xe61ac33863) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1722844c889) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xf21d432835) (leaf 0x130830))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x14227c1081f)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ba35469895)) (.fork (leaf 0xda1ac2682d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1622a452889) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x15623c45883) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1f63ac6d8cb)) (leaf 0x1c631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e2344678c9)) (.fork (leaf 0xe21a433865) (leaf 0x12581a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x14227c48821) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1da39471865)) (.fork (leaf 0xf61cc3585b) (leaf 0x10c611266))) (.fork (.fork (leaf 0xc214426849) (leaf 0xea1cc32863)) (leaf 0x1f62ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1021c436851) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xd214424809) (leaf 0x79072)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1d638c5586b)) (.fork (leaf 0x1a625449883) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xbc5712e0)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 3 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1d633c668cb)) (.fork (leaf 0xc217c2d84f) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x16a2644a893) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1b235c64859)) (.fork (leaf 0x1e61d439853) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1c2344668c9)) (.fork (leaf 0x1d21c434865) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1662ac51883) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ea39452865)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1da3345688d)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xda19431845) (leaf 0xce595242))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1de39c6786f)) (.fork (leaf 0x17627c4d88b) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1be36c6789f)) (.fork (leaf 0x1ea1d432855) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x620bc1682b)) (.fork (leaf 0x1722dc54839) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ba3646a895)) (.fork (leaf 0xda1942682d) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1d62b4558a3) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x15a2444688b) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x1da3ac728e3)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1d636c6588b)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1f636c4d85b)) (.fork (leaf 0xf21d439835) (leaf 0x12f82e))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xba1540e815)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1e635469893)) (.fork (leaf 0x1d61ac2582b) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1d239c53867)) (.fork (leaf 0x13224444809) (leaf 0x114621440))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1f63cc5d8b3)) (leaf 0x2023045f8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1ca19422825) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1e6394718c3)) (.fork (leaf 0xfa1ec3985b) (leaf 0x10960b264))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xea1942a845)) (.fork (leaf 0x1f62fc5d8b3) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ae34c63897)) (.fork (leaf 0xfe1bc2782f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x87)) (.fork (leaf 0x1822c456831) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1f63b47586b)) (.fork (leaf 0x16224447889) (leaf 0x125e44274))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xb6565234)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 93 [95, 89, 125] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 1 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1d63346584b)) (.fork (leaf 0x10915f) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x13e2644b893) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1be36c6585b)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x19222424809)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1d61b43582b) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1f23dc798b7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1d239c718c7)) (.fork (leaf 0x1021fc3783f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1ea3945a8a5)) (leaf 0x1822fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1de33c6384f)) (.fork (leaf 0x1ca1b434865) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1be2844f88f) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xee1cc1b833)) (.fork (leaf 0x1722d44c839) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xe21bc3584f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f23a473869)) (.fork (leaf 0x19e27c4888f) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xb255d2b8)) (leaf 0x388350660c818a30842044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(bitC h 46 0 4 (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(prev h 0 5 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1da374688cd)) (.fork (leaf 0xe619431843) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x10e1ed)) (.fork (leaf 0x1722644a889) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1ea1d439835) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1e636c69893)) (.fork (leaf 0xfa1b43584d) (leaf 0x1288a0))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1722a453889) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1de39c53867)) (.fork (leaf 0x19623445883) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1da3ac668cb)) (leaf 0x19631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1a233c66851)) (.fork (leaf 0x1ce19c23827) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1822844f891) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1e63ac718c3)) (.fork (leaf 0xfe1ec3583b) (leaf 0x133836))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xf61cc2d853)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1021c437831) (leaf 0x12c828))) (.fork (.fork (leaf 0xd212422809) (leaf 0x6b056)) (.fork (leaf 0x1762d4598a3) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1f63ac7186b)) (.fork (leaf 0x340580a012223846010) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xba56d236)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 2 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1d6334658c3)) (.fork (leaf 0x1be17c2d84f) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1aa25449815) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1b23544c859)) (.fork (leaf 0x1e61cc31853) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x18620c21803)) (.fork (leaf 0x1e62ec598a3) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1c234466851)) (.fork (leaf 0x1d21a432849) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1348b8))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1be35c4f897)) (leaf 0x1822f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1de3446784f)) (.fork (leaf 0xca18c22825) (leaf 0x122894))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1b627c4d81b) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1be35c4f85f)) (.fork (leaf 0xfe1dc39867) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x720dc1a833)) (.fork (leaf 0x1822e45a899) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ea3646a855)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x10ea1b)) (.fork (leaf 0x1d62ec558a3) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1d239c728a9)) (.fork (leaf 0x19a2b44680d) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x1f63cc758e3)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1a23346588d)) (.fork (leaf 0xce19431823) (leaf 0xc8589310))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1da394668ad)) (.fork (leaf 0x1422644b889) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xea1cc32855) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x4207c0e81b)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1e635c698c3)) (.fork (leaf 0xe21b43582d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x2023e47a8e9)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x19226444809) (leaf 0x115623444))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1be35c678c7)) (leaf 0x2023045c8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1a233c668c9)) (.fork (leaf 0x390360680ca18822024) (leaf 0x124898))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1d639c718a3)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xf61ac2d84b)) (leaf 0x1f62fc5d83b)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x10a16f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xa212423809) (leaf 0x5b036)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1a224446889) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xb8569236)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 2 3 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1b633c6588b)) (.fork (leaf 0x1021842f851) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1ae27c4c897) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1b634c6585b)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ae35469853)) (.fork (leaf 0x1d61bc3582b) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ca2b452825) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1de3a473867)) (.fork (leaf 0x18622c41803) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xb215429815) (leaf 0x1722dc5a8b3)) (leaf 0x1fe2fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1de33c4784f)) (.fork (leaf 0x1ca1b432845) (leaf 0x123896))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x13e26c4781f) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ce394718a3)) (.fork (leaf 0x1021e43b869) (leaf 0x107607262))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x17a2ec5983b) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1be3646b8d3)) (.fork (leaf 0xfe1bc3584f) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x2023c460881)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1f63b4758e3)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xb4561234)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 1 2 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xe619c31843) (leaf 0x121812))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1b22e44c889) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xfa1d432855) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xda19416825)) (.fork (leaf 0x1822e45b8a9) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1aa34c62895)) (.fork (leaf 0xe21b43284d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1722c454889) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x15626c45883) (leaf 0x1378be))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1ea3cc6a8d3)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1c234467891)) (.fork (leaf 0xd219c32849) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x14e29451883) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ca38c52865)) (.fork (leaf 0xf61cc2d83b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2023c440871)) (leaf 0x1f62ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1b235c6a859)) (.fork (leaf 0x1e61dc3a873) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x610a212422843084)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1f63ac6586b)) (.fork (leaf 0x16625c49883) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xbd5732e4)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 3 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1b633c668cb)) (.fork (leaf 0xfa1742681d) (leaf 0x11d88a))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1c23646b859)) (.fork (leaf 0x1e61d439863) (leaf 0x12d82a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1762dc59893) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1a233c48851)) (.fork (leaf 0xe21a432829) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1c629c51883) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ea394628a5)) (.fork (leaf 0x1f61ec3585b) (leaf 0x10de14266))) (.fork (.fork (leaf 0xe214426811) (leaf 0x2023fc4087f)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xe61ac31823) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1b627c4d893) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1be36c6b89f)) (.fork (leaf 0xea1942a835) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x7e0dc17827)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xfa1b43282d) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1762b4558a3) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x1d239c728e3)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1d636c658c3)) (.fork (leaf 0x1021842c851) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1b632c4d85b)) (.fork (leaf 0xf21d439855) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x7a0d40e815)) (.fork (leaf 0x16e29c4b837) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1e6354698c3)) (.fork (leaf 0x1d61ac3182b) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1d239c63867)) (.fork (leaf 0x18628c41803) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1ee3cc5b8b3)) (leaf 0x1101bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1ca1d432825) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1d6394718a3)) (.fork (leaf 0x1021e42c839) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xda19426845)) (.fork (leaf 0x1f62f45d83b) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0xde19c2782f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x7)) (.fork (leaf 0x1822c456891) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1f63b4758cb)) (.fork (leaf 0x14224447889) (leaf 0x125643274))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xb5d64234)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 1 5 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1d63346588b)) (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e23b4758ad)) (.fork (leaf 0x115195) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1f63746d85b)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x15222414809)) (.fork (leaf 0x17a2e45a895) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1a233448851)) (.fork (leaf 0x1d61b435863) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1021fc3785f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1da394568a5)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1de33c6388f)) (.fork (leaf 0xda1a432845) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ea3cc71873)) (.fork (leaf 0x14227c4d897) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x202384688a1)) (.fork (leaf 0x1ee1dc39837) (leaf 0x105603262))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1f22e45a899) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x10616d) (leaf 0xeadce252))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f23a4738a9)) (.fork (leaf 0x13e2444788b) (leaf 0x139842))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xb1d5c2b6)) (leaf 0x1ca35462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(prev h 0 4 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ba344668c5)) (.fork (leaf 0xd619431823) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x1422644a889) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xea1cc2a835) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1822e45b8b5) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1e636c698c3)) (.fork (leaf 0xda1ac3282d) (leaf 0x128820))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1622a453889) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1de39c63867)) (.fork (leaf 0x13623445883) (leaf 0x11762726c))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1a233c668cb)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1a233c66891)) (.fork (leaf 0x1ce1dc33847) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x14227c4c821) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1e639c718a3)) (.fork (leaf 0xfe1ec3585b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xe214427811) (leaf 0xea1cc2a853)) (leaf 0x1f62ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1021c437851) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xb212422809) (leaf 0x6a054)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1a22c448889) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xb9d6c236)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 2 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b6334658c3)) (.fork (leaf 0xbe16c2781f) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x16a25449815) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1b235464859)) (.fork (leaf 0xe618c29833) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x14620c11803)) (.fork (leaf 0x1e62dc59893) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1c234466891)) (.fork (leaf 0x1d21e434865) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1021f43d86d) (leaf 0x134838))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x17e2dc4f897)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1de3446788f)) (.fork (leaf 0x1ca1d432863) (leaf 0x122814))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x2023c4748b1)) (.fork (leaf 0x17627c4d81b) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xf21dc39837) (leaf 0x103e00260))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1622b41882d)) (.fork (leaf 0x1f22e45b839) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1ea3646a895)) (.fork (leaf 0x1da1b42682d) (leaf 0x1298a2))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x1d62b45588b) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1d239c728c9)) (.fork (leaf 0x19a2b44888d) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x1ee3cc738e3)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ba344668cb)) (.fork (leaf 0xce19431843) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x13225c4a889) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1c23746d8cd)) (.fork (leaf 0xfa1d439835) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x13e25c0f817)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1b635c69893)) (.fork (leaf 0xe21b43584d) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ce2dc53827) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ce38c53867)) (.fork (leaf 0x15226444809) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1ea3946a8c5)) (leaf 0x2023045c8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x124818))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1d639c718c3)) (.fork (leaf 0xfa1ec3583b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xe214427849) (leaf 0xbe16c2784b)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x5702e)) (.fork (leaf 0x1e22c456831) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x1f63bc758ab)) (.fork (leaf 0x16224446889) (leaf 0x13b846))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xb7d68236)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 2 2 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1d636c678cb)) (.fork (leaf 0x1021842f859) (leaf 0xc4581300))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x16e27c4c897) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1b634c6589b)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xda1341680d)) (.fork (leaf 0x16a2944a835) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ae35469893)) (.fork (leaf 0x1d61bc3584b) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1de3a4738a7)) (.fork (leaf 0x14622c41803) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xb215429845) (leaf 0x1f63ac5d8ab)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1de37c6784f)) (.fork (leaf 0xda19422825) (leaf 0x123816))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1e634c59873)) (.fork (leaf 0x1be27c4d88f) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ce394718c3)) (.fork (leaf 0x106a0b) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1722dc1c837)) (.fork (leaf 0x1f62f45d8b3) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xde1ac3382f) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x10c145) (leaf 0x2023fc60881)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1f23a4728c9)) (.fork (leaf 0x19e27c4780f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x11a804)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 93 [94, 89, 125] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1a23344684d)) (.fork (leaf 0xd619c31823) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1b22844c889) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ba3546685d)) (.fork (leaf 0xf21d42a835) (leaf 0x1308b0))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x7a0d416825)) (.fork (leaf 0x1722dc5a839) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1ba35469855)) (.fork (leaf 0x1da1b43584d) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1d22a452889) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x19623c45883) (leaf 0x13783e))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1b235c6a8d3)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1a233c64851)) (.fork (leaf 0xf21a433865) (leaf 0x12589a))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1822844f821) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ca38c628a5)) (.fork (leaf 0xf61cc3583b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xe214426849) (leaf 0xee1cc33863)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021c428831) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2102202402803004)) (.fork (leaf 0x1762d459833) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1f63ac658ab)) (.fork (leaf 0x13625c49883) (leaf 0x12c651278))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xbcd722e2)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 3 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x19e3346588b)) (.fork (leaf 0xc217c2d81f) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1aa2644a893) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1f23646b859)) (.fork (leaf 0x1e61dc39853) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xb613425843) (leaf 0x11620c05803)) (.fork (leaf 0x1e62dc598a3) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e2344668c9)) (.fork (leaf 0xf21a432849) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x104a07) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1be33c4f88f)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xda19431825) (leaf 0xced96242))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x2023c4768e9)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1ea1d432835) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1f22e45b899) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1da1b43284d) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1762b45588b) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1e23a4738e5)) (.fork (leaf 0x19a2444688b) (leaf 0x138840))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x1ea3cc728e3)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1d636c6584b)) (.fork (leaf 0xd619c32863) (leaf 0xc758723e))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfa1d439865) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xea1541a815)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1b635c698c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1de39c718a7)) (.fork (leaf 0x15224444809) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1ba354668c5)) (leaf 0x2023045f8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1e6394718a3)) (.fork (leaf 0xfa1ec3983b) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xa213c2684b)) (.fork (leaf 0x17e2ec5983b) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1de1bc2782f) (leaf 0x12b826))) (.fork (.fork (leaf 0x104147) (leaf 0x4e01c)) (.fork (leaf 0x1e22c456891) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1a224447889) (leaf 0x126645274))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xb6d66234)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(filled h 13 (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 1 7 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1b633c658c3)) (.fork (leaf 0x10aa13) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1da3ac728cd)) (.fork (leaf 0x16e2644b893) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1f637c6d85b)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ae354698c3)) (.fork (leaf 0x1d61bc35863) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1d239c718a7)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11161b268))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1ee39c5b8a7)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x19e31c4784f)) (.fork (leaf 0x1ca1a432845) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f63dc798d3)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1d639c728e3)) (.fork (leaf 0x2ec3d83c0770e41982b036) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xf61cc1d833)) (.fork (leaf 0x17e2f45d8b3) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xe21bc2782f) (leaf 0x12a824))) (.fork (.fork (leaf 0x103145) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1d239c64869)) (.fork (leaf 0x19e27c4788b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xb2d5e2ba)) (leaf 0x10f1c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(low h 59 [60, 57, 51, 43, 27, 123] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 93 [94, 95, 89] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 0 6 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1da3446688d)) (.fork (leaf 0xe619431823) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1b22644a889) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1c23746a8cd)) (.fork (leaf 0xf21d432855) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xf616c1d81b)) (.fork (leaf 0x1722dc5a899) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1ea3746a8d3)) (.fork (leaf 0xfa1b43582d) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1d22a453889) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ce31c53867)) (.fork (leaf 0x13623c45883) (leaf 0x11862926c))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1de3ac678cb)) (leaf 0x1a631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1c2344678c9)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1c22844f891) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1e63ac718a3)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x20238440861)) (leaf 0x1f62ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1021c436869) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xb214424809) (leaf 0x72064)) (.fork (leaf 0x1762d459893) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1d638c6586b)) (.fork (leaf 0x16625449883) (leaf 0x13c848))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xbbd702de)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 3 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1d636c668cb)) (.fork (leaf 0xfe17c2d81f) (leaf 0x11e80c))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1be3746d85b)) (.fork (leaf 0x1e61cc31833) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x12222408809)) (.fork (leaf 0x1e62ec59893) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e234466891)) (.fork (leaf 0x1d21a432829) (leaf 0x12689c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1021fc3d83f) (leaf 0x110619268))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1ee35c5b897)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x19e32c4784f)) (.fork (leaf 0x1ca19431845) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x116a2b)) (.fork (leaf 0xfe1dc39837) (leaf 0x131832))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x2d83b03e0700da1a82602c) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x110a1f)) (.fork (leaf 0x1d62ec5588b) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1d239c72869)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xb0d5a2b2)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 54 [53, 56, 62, 38, 22, 118] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(prev h 0 2 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x19a32c6284d)) (.fork (leaf 0xe61ac32863) (leaf 0x120810))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1da3946686d)) (.fork (leaf 0x1722644b889) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xea1cc32835) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1e635c69893)) (.fork (leaf 0xfa1b435865) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x2023e47a8d9)) (.fork (leaf 0x10d1a7) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1922a444809) (leaf 0x13683c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1de39c678c7)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1c2344678cd)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1822844f899) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1d639c71863)) (.fork (leaf 0xfe1ec3986b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1a233c2884f)) (leaf 0x1762cc5589b)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x10c16f) (leaf 0xf15db256))) (.fork (.fork (leaf 0xb212423809) (leaf 0x6604c)) (.fork (leaf 0x16e2d4598a3) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1de3ac658ab)) (.fork (leaf 0x16228448889) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xb8d6a236)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 2 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d633c6588b)) (.fork (leaf 0x1021842f821) (leaf 0x11f80e))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xda14426845) (leaf 0xbe13c0f80f)) (.fork (leaf 0x17e2e45b8b3) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1d61ec35863) (leaf 0x12781e))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x14624c41803) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1ea3cc5a8b3)) (leaf 0x17e2dc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1ca1b432825) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1021e43b839) (leaf 0x10760740c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x20230440841)) (.fork (leaf 0x1f62f45d89b) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1b235c69897)) (.fork (leaf 0xde1ac2782f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x5)) (.fork (leaf 0x1822c4568a9) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1da3ac718ab)) (.fork (leaf 0x11018f) (leaf 0x13a844))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xb4d62234)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 91 [92, 89, 95] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 1 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xe619c31823) (leaf 0x121892))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1de3ac7386f)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1c237c6b89f)) (.fork (leaf 0xfa1d432835) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x15a29416825)) (.fork (leaf 0x1822e45b899) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ea35469855)) (.fork (leaf 0xe21b43282d) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1d22c454889) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x19626c45883) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1ee3cc6b8d3)) (leaf 0x1aa324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1c234467851)) (.fork (leaf 0xd219c32829) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x16629451883) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1d239452865)) (.fork (leaf 0x1f61ec3985b) (leaf 0x10d613266))) (.fork (.fork (leaf 0xc214426811) (leaf 0x2023e440879)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x109121) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1e61ec3a873) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x2402803004003004)) (.fork (leaf 0x1e62d459893) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1f63ac5586b)) (.fork (leaf 0x16626c49883) (leaf 0x12d653278))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xbdd742e6)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 4 (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 3 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2a7c39244f385e61bf4347868689e32bb4094821889db1b7c371846089d30bcc34786c50d0d13660de825489ab2bd43f288e689a723bc5d888ec899b2bd454d889911cd13260cd8aea896f218c5d78866896b29f454083a6895b2be45328bc114c112ae573806f04c2034a251c97112e60ba223bc87310da0bb2239caf1104228f442f446395362be2230c8f711f60bb222ec0e701d20baa22dca9b15e9116644b889b05d1115e4328af088ab0e341c482e688a70194067445186120e8a227c35f06ca0baa225cf5b1ed50e4e1c98ddc888b0e4c6ed444387263762220c3931bad0c861908d00887f0c8467f443d864233f221dc32119f510e61908cf8867f0cfc6794437867e33c221ac33f19dd10ce19f8cec885f0cfc6754345868a3352214c34519a510961a28cd088470d146674421868a333220fc35d18e910761ae8c7288370d74638441986ba31ba20bc34118a50d2e1a58c42882b0d2c620434d869a30d21bcc34d18650cee61283790676305a209c37918250b2e16587d315ed100e54d83f78fce26e21d1c3e907b10e7e33a867716090e6657b87c9139626321cbcdeb1bda0e563f48af48727374c0008dd48723222c4478b048717065c5754383947a2bac0238af086ff25d44bb82e886f72b04500434f95de0cac0278332868f18a457a434599920bcc665433f99ce33a4099caeb02661aac576433799ae2cfc66c43279a063414191c16715d50c8667a82f719ed036e06d8c9e8017002c6578c9f0646002c1a9835d195e0c846328c75190e002c6588c8f19310c8e63c8b3518f50c8664f8c5b16563172005c37b064e0d7463b835318d20d3c62c834b18920d1c1918337067e0d14190800b1ed23d9c5ec400b80162f9a190c32117e90d161a28bfe867f0cfc6064337866e3072191c32318590d1e1a38c3a864f0d741a9834106960d346458c8d18f631d46328c6718ba31546218c3506fe0cec1938c15182e304460281db18050dfe612865718410dee6478c9c86f30de460082ef18050de61938c0486bb31ac17a8c6c86a70d041a78c5686830d4c1ae834106760c9c6138c291842305460b8c11180a0764601435d869a30da1a9c34b18890d3e1a7834d068e30e21a7c34b188d0d36617800318610d2e61e82f1187d0d1e191834118550c8e19b832318350cde19f833718150cfe1a2833f17f90d161a283471ece3d945eb434780162f921a2c32117e50d06191833b18310c8e19b832318110cde19f833717f50cfe19f83411eca3d8c5ea434180162f8a19fc32117e10cee1918327180d0c8e19b832317f10cde19b833b1ec63d845e9433b80162f8219bc32117dd0c9e1918bf7064e0cdc7af8f5d179d0cde0058bdc864f0c845f5432386460c9c7b08f5f17a10c9e0058bde86472fb4190cae317d1002e56f8bda801300245c1800a863f00245c0800a863300245bf800a85f700245be800a85f300245bb800a800f00245af800a800b001458a800685ef0014589800685eb0014588800680070014587800680030004586800285e70004585800285e30004584800285df0004583800285db2b945708b0085d72b8c56f8afe85d32b845728afc85cf2b7c5718afa85cb002c56e800885b7002c56d800885b32abc00542d7948e002a16ac7fb000d0b4e3fc800685a31fdc00342cf8fe2001a15bc7ef000d0ace3dd800285631ecc00142af8f62000a156c6c1000d0aae35d800685531ae400342a78d6e001a152c6b5000d0a863428002853f1a04001429d8c7a001a14dc63b000d0a4631c8006850b18c4003427f8c5a001a13bc601000509b62ff800284d717f400142258be2001a10bc5ef000d08362f68006841717a400342078bce001a102c5e5000d080e2f1800683fb178400341ed8b7e000a0f5c5bd000507a62dd800283bf16e400141dd8b6a000a0edc5b3000507662d8800283ab001c2d78004839f001c2d68004839b001c2d580048393001c2d480048387001c2d38004835f001c2d280048327000c2d180008323000c2cf8000831f000c2ce80008313000c2cd800082f3000c2cc800082eb165400441738b1e00220a3c589001105162b180088287158400441418aba002209fc4fb001104f627b8008827713d4004413989e2002209bc423001104d621080088247107400441218836002208fc2fb0009041617c800482070bdc002410185ea001207fc2f3000903f6178800481f70bbc00240f985da0012078c2eb000903b6159800081d70ac400040e3855e0002065c2ad000103261558000818b0aa400040c3854e0002060c2a5000102fe1508008817b0a7c00440bb8536002205cc147000902ae0a1800481230504002408f827e0012046c13d0009022e09c8004811304dc0024087826a0012042c1050001020e081800081030404000407f8122001203ec08f000901ee046800480eb022c002407381120012030c08700090176042800480b7020c002405980fe001202bc05d0001015602b800480a70154002405180a60012027c05100090136027800480970134002404380960012012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x180e52e8af88b9b299c57c459794c62be2269ca5f15f110962698af488370bc4301434d8012165a01ccaf7145a17042d14037807200dc57785cd15d10276212809d197a32fc65a8cb3191e2b9c0778c9f1946324c1a680a998f202a463d409d8836327c3188ae7191e324c1a68c79013a31ea31ece770b0639e20bec17d15d1133657c8a9d0e0a174a171c2e3099918ee37484608c732bd43f384cc8c6f04b41c5463594122ed450045fb8bf6308a20dc41b194d148e2918f2e8c67148c7964631883632a22f6c5ed189d179e2f38c5e8c5f28dc504462d90822bba0cdc0b1038e066a315c1f5168207e2314cf09147e3c2a310c117017207da30cce3306ce38d20cdc2f1071a066a30bcd8b0e76363230ace7711fa39e2309cd8b0e823632308caef065603f4196460f88aa0fac1ef460d9b7a0a1c6dd460b9b2e36646c58d8d1afe2d6c6bb46099c6621d471a46078e4a2bb2302c3d716620f82197c32f15dd13862708a4515e11806577833316320cba2ffc2c7074d17f61638af28b8728642ee419f833e2baa20ecaf714fa2a0457982c708d1105e47c88f51609103657380d71632034a1bbca6311322bca1aecaed0c4e13d21abc6c50d960ba2143c2870f3e2bb21a9c26504990d16205840d0c4e19821a0c3b911fa2bca19fc35715e10cde36686cf05d1047617785c28237046c08e8ae881d7021407582e686432bb435387350e51036e71983771c69002e19b85fd06420cfc1a58ce5068a107420b800b06820d4c1ae8cc51966331c63c8c8f01b631e46598c4b016a2b9a06dcc5318ce036c63d8cb50ca6317206dcc7518c631cc6448c9901b632aa20bc4171906323c64b441d991e107464c8cad0016331a2fec3271a1d0cde6918d210bfa344419b8d128bfb0d2c6708437087e10a61938d0c869710a42fe841b195a0d2c20e8c9a8bfb330c20d8ca7193e330465a8b391965106e1a58c8f192d0d3619d8c7e86970cec20b8c848677106c2fe85ff06960d342fd833a8bff17b462845fd8bce31822fdc5fb183e176c61045fb95e22bac6108049183d17e66e380071b9117de6fb80051bf117d670185f51c060c3470245f595de17d470183171c0917d657888091c0917ce751852f1d4917c62f985f115ee3c045178efe8be72bbc2f985f115ee3bfc5188f008be72ba477f84cb1e0117c677f84c71e01148e2918f2b0b823ca2291caf70a462be22f7cf4b063e3d3220fcf5300123d5220ec4171912107c2f3835318c9105e20e85ef0bda105a2f7c5e718c517b66258ae700e23132107c20f15d908d66c582351b1917ae57c85150bd3141452e45e798b60d1c62e45e59c5a38f471f8e331c6a389c5b78e208337019c02f419795f2299453388b30a29022657581970112066a2f1c2ed0bc30bd417545df95f229e43798a648bbb28245db8a02890b3b942428ee6870b0e1443a8aee85232bb430d866305221caa2ecc38706fa0baa2e9caf914ba2ef4532421984322bb22e8c05900b607ca2e7c5c115ed171e57c8a9b12d229722e2c6d515d1170653d8af88b7f02bc20583da8b7b06fc0e082e68b6f2bbc199834f15ee11c423481050b6d16ee22e803101a116e653b895914cd16de04882ea8b6b2c9c0fb45b395d2044c0d281828b63087408981f88b5f14ec11081f48b5b206440f82e888632bdc259843108d111fe57b842b08d611f623e847f05d516ae04f80a305cd16a6578852f06b5169e444889305d909fe332827f0cc11696227832c8b47262457b45a1843e0baa2cfca1f1432288c57b82c70655167603780ce8b373b944e78ee68b33242c48682ec8b2b285c4068a028b2707cc59181f6898f131c5108aee8b231b9c3718b048b1f1b943758b048a0b22d4282458b90160ba2291cf291e56148c53f8af28b131d0c39e8b048b07242448282ec8aff20344ba8a028afb150c1d3457b968606722bcc7471609148651e85208ae7143c52e402980522b9a2b8c8eb15e915be4b6896b05d10d561aa8af08acf34fc6aa45659b16088c6c6456392922bd2283caed0d4e141a2b0caf5153622b43f2855f91e22e34475455d91e22e3c477455b89162c0a2aacf1305f63c522a9cb53049915467728ee713ae2764176452795ea1f9c54d85268a9f2bd44a184d28a9b29845d28a668a970f6c5b883d68a93393c73042f99d5e0be475845319e6a14c229ac72f15d914ce57884df06a90c6618c8f3e8a630c6479e45298a522bca297c94d15e914b61278b4f04950b3616687d115ed0aa657486d505521b4a295caf109be0d5a293c50f11cd144657584c90a4e139c50f880f15821442294c3ab16ca0eb2293caeb09be1322292ca07179a2812240cee509023b9a291cf290a8a3caa18ccf3906323cea290ca1f100a144a28fc70f0e1a0ba228ec4a314b9143e457850e8a372aec56c451995da2bd445484f5153e13dc39582a505d9145e14e82ec8a2b1c2c38382e88a272b14288c969141509de13b82e8880725a4201450f915a0ba20d0c1a115d51436576872f17461c9a285c86f10e22c1214dc29b05d9142657a88ef177e23a2283ca9d0e49141645982e88a07161457c896914110d661ac8af08a031c1457c411d823a1a7457b44ff8512095227ec30505fe0b9a27dcaf105da11dc3ed886689f32bdc2348471012211f417544f791ce0adc47644f595da) (ReplayFast.packedGroup 6 0xf72155c5a30556195a32ac66b171a1992106c655041a1a4a3b2c6230835173e15e82e68a8f151c2e745358a6a2bb23b1c0a1014a0b9a164c2cb05922bca270c4e109be163210acaef097200d4195421384262d0c10a47618d4e1ab23a1cae902fe2cf40c2450b88ee1d0c285415782ae0b9a3afc28104ad1b0e36386c305d117262e4811c885710b421582e68eb700ac2ce4759865a2d8c198475785da11dc3ee868485a319b416885a28eab1e1c36487808a6b186c39b8535172e1a8a2e0c0a70b811d4e13080a7037a095a2bdc9cb139a0bb2264caeb0af613223a8c54509a51d3e3648a1914191676573826f0b391d3615d8694829f00ac052814f004d1d063cb8aec8e7b04b433e473995d2131408c873382f62d140be4731834a06a4175472f80de0e9a396caef058e1314195472b8d921ca650f85dc8bff2bcc2a28a7915ee2bcc22a83e90bfd17061408265029a095a2a2c5c10a8a2bda2e1c6c90b851c9e57c8a7712be134a392c02d02d2009a200c40112762bca391c31b063a0b9a285c50b0e7a11da1fec72312620ff45794723926a2bba165c2cb0f9e2bba38ecae701ae2c94068471b80d6034a38ccecb1db5110675f8e9b08811c4e73d8e8a8e13395c73647039cae39a22f6ce371c91179e7098e24886b384c7144419883210d22f1cd8f1b4116ee6c78da48b0f35946bd45599aca3602193c3271aa910e668b8d30885f345c6954327864e10e46a04327864e10bc696432788420c9c68c4387803a006c573809b0b750df61c3887b11060df42f14555959e1e8a14ccacd14690a5e14c82968827161c2ac433b8676328c20985ed1975108619d84210bce3292291c5550a4517c62f885228bef15542fb47018be217da37dcee31de11bde7708ef08de33b8c77746eb9dc23bba373cec51da91b967628ed28dc73a4c22246df9cea3a1a36ece731d0d1b6e73a8e848db339cc74246d79c9e398a36ace511cc11b4e7178e408da338c472046c19c5e390a35fce311c851af61cb8e1c872736ac1c946bb9b5a0e4a35ccd891b351ade6c38d9a8c6736246ce460d9aba35c22fecd5f1ae5002e0058d4c8bf7002c6a5433b8bf60cec64045fb98fa325220fcf43083d10fe7a0841e886f3d0c7a344299e823d1a04ec09d1a69105604e8d32801702740058d368697105468d409d8bf610a421f8437013a0d2c67145fb882a347a2fcc4151a39107e7a2841e86333cdc18c45239e4e148a2fbcf250a4517d679186328be73c8431945559dfa15522f8cefb0aa916e677c85b88bdf3bdc2dc45b59dea16d2222cea10889110e74f844285f33a7417c85f31d510be617c8eb4872f37a41cb443d9bce10f221dcde5087510d66f18434872736e41c944339b6e10ca211cdb5084510666d98418887334a4217c3271a29108665c8412864f17b41938439085e336c65b8420864f0c9c68345ed9942179e63e8c9086f330441bc444b981e0de220fc44b083e17bc7a8441f883e3d62225c44b0bce17bc7a745e7883e3d5a2aac5551e2217c478345558aaa3c6a2dcc5b91e1e17c478245b98aaa3c622dac5b51e1a17c478145b58aaa3c5a222c4450be63ab2222c2f91d71110e22185f31d55110e17c8eb6888311042f98ea688830be475943978882110c1cb8df4888717dc70044418bea383221ec43d08820e5c6f944418bee37fa21ec5f51c1510ee21d843d072e37c221ec5f71bf910ee2fa8e08886b10d421d83971bdd10ee2fb8dfa886b17d47034393872610d43068dc4886b17e46e84433888a10cc3068dc2886717e46e744238886108c3068dc0884717e46e64419888210643068dbe883317e46e54415882a10f404e8cdf086910561938d0a8827104c21d843308463372209c3271a110de620c85e70bda10541bc84130bf516c601b8ae687e33a641f88e9686ef151c2a1837688e3097c08c81f6812b29e457b8a8114fa17f4238405f85e2025403c805e883b29e420e451b843a044c2da85b0856b16e457c412f80020af421582b4820f0bcc0af812f020d0026004851a8a0716042814295850e0a5235ac2870f411ace13084d88d6309345a3825089ef13dc57a409385ea024a356c72d15d91aae3948aec8d471cac57643a7874e2bca350c0010f790bee17d8a4c8d3f262c57b458d90be2bc218fc31f0b19034e0698ae68d3b23a457a469991e22bd234bc13315ca1ab234ac00105691a4e4238aee8d0f211457744b7896e2bc2342c86915e11a0e4338af08d032184578467f90c62bc2234c46915ed19f61798106874b0e9457943a987522bca1d5c3ab15e50ebe1d78af2875b0eb4579467b85e2017a066c0cd15cd035e06b8ae6819f033c57340d181a22b9a06ac0d515cd0cae1958aee804f0bbc013419d833a2baa194c32915dd0bf600282fc8cef11c457b446788ce2bda236c46d15ed11ae2358af688df11bc57b414985ee05220ccc19915d506160c28ae882ff05fc574417b82f62ba20c0c18115d1060e0c18ae88ceb0bcc343421384262bb210ac21515d908461088aec8547001c151433386662bba198c33115dd0cb61968aee8cdb263c57b465f8dae2ba232ec6d115d1196e41e8aee8cb31b4c574465793222bda32ac83f15dd194e4218aee86b70d6c578435186a22bc2327c8ed15e919364738af48c97298457c463f94ca2be2318c00915b1))) (q (ReplayFast.packedGroup 6 0x1e642fc44198f16106221dc78b087510f63c5843c8d7b1e2c35e44158f321052210c799069502763cc809c86f31e641bc842086771e641bc833a8c1b002c30645fd801617f2380c6290e01148e31485228bef18a42fb45b98c5216e22f7c6290bdd1b9e3d486e68dcb1ea4372444387e2110a222c3f11d2a1112478c7a91d810b363d48ec285970b2c1668af285070a0c35948ef892a131c29248ed82be058c17348eb95ce029c57383ef009923a61298b3704a9239e0b5816d05cd239637c86f315da0a040eb8b3704a5238e2b28d9688f71f8c23d48a39146229417448e1953a202e53b880a91b703fc175473995d200d4137873891b338cc1be8e3491af2b9c1f788d5805a033a469caef005a1d62468cd8b04663632467caef06ca00c419848cb8b0a2b0c35848c9860e0c2c17348c595e601bc2a183a491832be43828a9f0c0522fe30f8570917b098435848bb82aa0d4a294caf307d614a2054c0a915cd22e62c08450916f046c34d81f89143059414082529137166c775488f85060264128432786f21e6469383269117257c56085cc91130d841b18b02910f250449340d5889e0b7c1ad40d195ce034459180d48fa31f4457a488580d2087c0fc487f823221fa440cae7006a0fec2ce47c58a861f1243fc035098a061a0ebc6f30df22bb40eb887d8502095243cce2315e238f471f88778c32389c7078e1490eb1ea41f88ec915ee388c5788e171c4e38fc7268e5d1cde3a0474784431d863b3c4348ecd1d820be47468e7d1cd63964725886d9c7238ec30c8e0f0bcd21a63148edf0ff21bec2fb85ef10cf0c642f98531108d219619b8a0090c7287c3c248618b0a174a42fc52d0b0a174a42cc1930312145457c4853900a281a425c4df15d5212626f84e7101e211650b8a0a8bf714bc4a0854a80171e642fd88491a4a1eac422800a9093105400547ab8fda34423d4cebb12de3af23ccccd7023633621bcc37915cd1e2e3c58af30f321eac57743f195ce0fc43d48aee908f3d2420f484586960272421c09905121eb2420cae9005612cc41fc11902f920f60538788807b05644194029807a00a4013483b82ca059c5014837953a25a453440ef996a03bc659464787d60f8a321c6430c8e0ba2274c2e90ade1aa427448338056009a0edc205042e198a0ecc1db03b21982101c66704061982418caf9153e1e9201dc0290076009a26dc4db094d0ab65768969153a28f435382ad13811f3650b87cc905b27fc4fc860290570594410c2890a59205e5178671898e2bda337c6710cde2c1240ac26502b6093a3d1c7a315d9202e4ac864a8f472a743d147ff86da0baa169c4a91605082e140820a855b0ab4356400995320022142c64d05a61a6414282ec841f0d1c10747fd95ea2a7c3fdc6270c99100613084008ff33bac77684811dae3b62200c0a708021ac457547c580de1f120dccd39037234ea3fbcd8b0e8a36323facd27085d0cee647833a81eb06cc07a82a288970c2c18387b286f3112c01b83788fe738e43f8ce151c4d1fbe69c86e11a75034e574814d0fd50136069804d019d1fb669c81ad1a751fae57482eb0e6200bc3a1477b8ef62bc22a2caf50a8a2bb23f4caf508c2157c21287df0c3a0bb23ecc62305d11f4e17782e68abf157c57a47d191f6187432747cf9d9a3b623e6caf7143e131c3dd8ae88f9735fc3e3cd611ad11f1608c81f08f7f0a2412747bd92ea11ea3a4cd8b0e9236322ccce770b3239e23ddc11908dd0a9635182a50c0d002652080088f73287c501447b8f821a82200caf908f61ee40de8af515da2a7c053876d07de2bbc20083eb15e607140e387a50f6e1814297840b0c4e089432781fd118e1a1a3dcc47b15f206f4053876d07d62bcc57a8aed153e07140e387b70c0a14bc31387a70f251ede18a831105cd11ee053847b07de0f6418583070f6511ee0de847b15d51ed60e881d305cd1ece0e281c705cd1da603b809288f72be457a8aed153e11ec05387a504c2151c0e281c70ed22bcc1f5806f07b20e9c06182e7004a033a33fc5d50cfd1da65788aef10e61da45398a6d15d21eb414485d50c4e252433f8663147229041cf47ad84ca053412747ab9bbe0b346f047a99d2e100474c478b9bbe0b2c6f045458c3e193c14e86a288f72bc457c80a708f61ecc0de8af915ea2a7c3d2852f15e21eac2a28af5153e1ea43c5454595e615143d687a715e91eb603783ab0b061eb23d9c1bd15d911ee1ee81bd15ea2bb44a487aa88f311ec23c47b18d320a1432647af84ce097458147ad8d32193c3ed861f05d91eae57a8a9f07d62bcc3c587a98f4e2bd2344c6890ce91e9e54f862706ba0a9435147a58b2e2f3432547a395da1cd43b047a18bae12da07bccb5196603ce07980f705d51e7e7378e808f33377c1648de084170594125414f808a053a0fec20b03fa198a169caf115ea1f6c34c82d30d091e2e3c5879388c2193a3c8caf108ee0bb43ed86848f172bd45c7861f0d251e261f583d88f0b0d5c50147839d9e3b74775477f82ca2baa3bdc7e7147a1a123bcc34105d51dce38085ef063217cc2148531087d11e623c8b02844b081c11286628e6f1cdc176476f85162c0a3b6c3dd16d60f623b5cd691afd1da657785cb143e18b63168ba70ca50a6e57a86270c9e13dc14d86668d272bd423082ed0fb61a62335c0a707d6) (q (ReplayFast.packedGroup 6 0xbaa52dc6a90ce920de379883694b3139c2488a0894ab2be445886028997131c2658af714322ba2529cdb104ea36ba04ec09d1a4e34ba48acee5122a3b9a273c4e7147a2bc210bc21705d919e62a38a77075519ce339867905d90a862c080a70a9509b613682a105d12946037826f03e22d340f74a4d95d200dc13781848537189c14d47518ea2150c4af8af68e8325a44fb469f850e095c29681bd0e81080e313820288a72b9c173876308a5191657b869f175219b2320c6410c8a0ba2525caf1008e102c1a841ab8356069c5814a4995ea19345dd869c9243248418683d881270bac2d0806d00b3018403d80590125291e5058b99140129162c0816504ad290e57783e9058e0d3a520c04300a2066251fc0a704ca154e2a9824e9473102c3db854a946b097c3d9824c8ebf06f43af4a2f850e0a0435145ab84c216ac1264a2b928628a629783da944f0e0c1c548b191622bd21f6c3ed1605289613080a70499288e0fb8b2703f1288603682ea943b02bc4154a1b9b1608bc6c643ad95e60eb459383ae942b150418f4a119046209428a478594ee21f235cca190f0918ce35c86331b1636346c18d7716b635d2507caf714f2168a4ffc92d113e249a448c825140521f657c84d317461732413c16510f91e2e320864506fd041e08881068dcf327c054833a8dcb38cc71a861911222bba222c80f104d0b3622282cc887711143724423884610ea20ac4151a8d027604e8d48859b0b34373443d859a3b421cbc43d0f160e5c70f49f9887a386a4d1c43d1c31110e7488442816302c44d144e789ce2baa13ac27515cd1d5e3ab8af093ef2be40e5890293eb09843d982509277160413080a702ca1d7a2ffca7d0bfd1cbe57985430e5d24c62a389309117151c49d487f91162be2400c26f10fd11ee400847a9017202c57c48e191c22be23d3c7a715d91ef640687bc93e712c426284c715d21b242ee472595f229dc4ac8a5e861f0c3c392494795ce0fac25544e9832613a2371c87b0bb2220c3714915891e245201ec0a3007900264a380088c5b18b457747598eb22bba3eac2c915c21f5221cc5f908711c6e38d8ae68f4b1e9457c49e78dfe1bf44f0c82510460ba24efca9b0b99277626084bd1605276e54f859693af1be426949d394ee2be22aec55d15e926f657c88991536202a4ddce8f0885098e022802684b3098c12c8b0293632be45dc8825135f0dfc30149a993522be24d5c95f14ee17324d4c89914fa269e3798830934b2bd444c8a9f0c9d268e05982e6933f226457c499b814e03624cbc861132b25a457c499386c60cca4c8c8890665263e3d28af8931b09840fa46ef89d20ba218bc31715ed19ee058867a89d306440c486ef09d10fc61f886e493170dc41ba8b02929b12e4444894c908f211c57a861515e501260248aea80b3016402d81f4881b2b9c034840c91e339f417cc8f11d1a0be24c4cd390b1e34ea0ddcd39037634ea109c21315d901ee03a807f03e90186030807b03e9226e3cb8780904f2bbc413881b06662224578463b9a7234ec3f7863a8ed3008400f80190b421da2423ce77077e39e2408caf71d8e3b3476f86fb0e020c6442385310be6226c2f743759c660dd471a43819c46216c71043719c6a38cc1b883810e272bc43048aee870b38cc5b78e3486eb0e141ba8af088831c4c220458b9022162a4c3c59b1db23b2476649858d9a25b4500447395e21f9c239497f95d2061458d818287ef28f41fb480982aa056417343178d3628642d1430d862e0c34578880915dd25f608182ea80e707c403981f692f32bb46ba861712eb35fc6c9497181621c8a43cc54300de07ea077cae7191e03ba3c1c2cd0f051dce76e87728bcb179443c4967805e06a40c34965953e2bb23b4c45d0ed1168610e85a08eb72b9c01a826f0199029657383eb15ce02943ad4963814e22f214dcaed04060a9414d49559b163634309874b16091fde01687f692a700b419542d3895e0b4a305cd990c1635d46bf425384a62cbc125495195360ad24a7c2bb06691fde17385ab004d156e3fb874905d912167728ee7090a156a0bfcae904ca05fa4a6caef065e2d841964945854a1a8c28b85708b4b2bbc25885a4927b013c02980cc922b123417589d7122924ee53e893092733a047758e8f1dba110c49bc2cd1d9d24d60888af69267250432642cb8e0a2a7c53442c985920b2c57749298df21c14494493195e60fec03783aa8c0f1e5c3034533808e14ca495c92b15ed24a64948aec80e301c4573492f8df229f4534492b8d3e2e4c32b45a595de0c0c2d24929821208742c940d18062034248cc11103e1245600182ec8d431f94350410d821a244613781f091ef2bbc01883fb11ed243e50f8a0c921b00c4196490b80da0eaa13bc1ed056609da483ce2115e238e471d86091c22179a482c3eb071e1db2481ca9d0c0520562c080a7102912d653c84b5058e2bda47bcaef058e12c419546698cca2e2c334408f83e2023c0fa47a995de0b0419945db95d21a6c50c8658809301242ed8af08a3b05640be437995f22a7428e40ef86760de40778c9e8f3311543c446c78c8a1b1c2eb85c88ee73bac2f785f28dc70bdc176434b8f32349c5758ae91a261fb41a58d2f1a8518a631487728be318a42f843f187e21b8a220c7a907e211022dac6290b690be61f882f88bf3) (ReplayFast.packedGroup 6 0x18742a7413595de0fbc1954061892e124457c896900c22ba40f28ac3026a2be403081e50e1a1c3c5618ae715d2125c248849b042a2ae423d8af702322c8c57a4135826a2be20f2cae915ce125c248849d09320ab40e581e5147e2bb2156cae915ce127424c80a706a5079657c8a9d11c2035c4c7413589a61c9406bcb2f15ed01860308af4817f2be453e89d680c32be424b84911536018456186c9056a171c5918af70e1e1c3408b8a9b12d22b9c248849b09ce0ab457887e708060d3c2d689c315de1804153837d08ad01860308af9153625a457384970922127424c84e7017e06f4573849d0932035c0538ae681af098412640bf95da098451281cb0e8226f44c7882d13ca2bdc2368875023204e408d81e5014e217c32c81750b62212c06b80cf15e202fc09a83f30fce092c58142ad89be2baa125c48b1385018657c8a9b12d22b9c24e849909ce01840e585d3158627f40de80a710be2bb4143884b15e21f9c1568aeb1056189c22b894916ae23ca030caf912d22b9c24e849916aa09d4573849d093201843c380a70aa5018613a8af9153625a457384970922126c273824b15861b2449a82b50b8e2c8c57b870f0e1a2d042708b5300c12d565768b5514492d5e112846096ab2b0c4604b53943e2ae4506406195ce2bbc1f780610b6d1386386870f0ec6000428f84e115d52a462d6899089c3137c57887e70b5a1382125cae7093a126451240bb849602ec12649358b9a0ad449a887480ef01dc17549f7952217324dcc1bd13ee2bb2487ca9d13710fb6536898e869f201448742218442086c57783ed069d11b62368af68d272bd44a4869296a31f7443d8680969b1f7c2af48bf95ea23ec45f49bf93b226fa5a1c6d907e1101e0e5870504be09321f2c40707ca0f6a14ec29d08ed1fce7118af115de384430c87f2967f02cc3d9486d9c462bc470b8e2710d92ce64a58630859f0b3c22b4b359b1608cc6c64b339286249a598c2f505d92cbe08c8874965b1bcc54e898e8f7b22643f287bc93ab27444ea8b04937326e4174445795e2115c5c38684913b227457a4afd90f60bb212dc25b15c309ec127489d8fce227213ec27d1605227657a89490c4e2a9452445f38be614c243ac54714ee11a22f2c89d15fa1792408cafd102121a657e8868864f2bf444e887481532b8405483268bdb22742f646d7913a1b5a2a4c89d0a910cee054833a8acf2b842b3460d95c21832005cae1001635746b9431995fa0c62298cafd0a612cae44e8e4a96532b846ad4b2795c23562592c89d1c9911ee56184e712be285c506833715d6137c23d8af0869f0ccc1a781050b41069e13481a703052c8e4b48a9b0b9a0ad42a38468963f0cdc50649b98ade1aa44dc499195e225242eb858c8e6f1f9c4e143e187b22ccc1f044e18bae252427043d7881602bc1eb473587da264233ec7350e6d049e093867c842b2bbc1f7821490cf2bf42fb88668b831ed42e04b1d9b2a35842c34b199626228258aca190d92280a589ca7700de2bca115c22b160516ee2dd8422821f2ba401a810e962325a4266410f95d2043c0bec4c502f92c3e0888a88961b285c4af8a028eab1e5c3768754961701f4029897c9613113c3ac4b0792be2112194caef098a0ca2580c11915112bfe71083851c452bf657a8f31154e3cca44ece4515fa391457a889d1c8d2bf6579838f1c8d17f65708d5b0bf9182e6c2860a8a6714cc5784afb95f22b0c4b4863e846708cc11782ea95cb054c5754ae3821e1cf2570cd4f03963542471caed1aee360c4714adf814e0fbc1ec446d8cee2d042364add8b4218aa077c0a901dd2b6e1f78aca939716142e64953926e3b7232bc3fb12a5057657b89cb0cad055e0ae815695b3146c5694ad78bc610622d2caef05d600c42d24ad5858e0cca569c5a105d601b40fc4ad187be2db41ee4acf8b02082a566c40b01360f6a565c40b01360f7a10cc5a104312b1605480ee957f268c71547bb95ee12cc3dd4ab9901a204c1744229889e08a44444ab78a5e14243138af4956b189c4794ab195f209342a981cb15da2a7c32549c194122ee450346cd87c22cdc1ef46758d9a19d24dfc9bf176227021f3c40507ce0f6a1f6c3e507d91476574802b0a39176671985d91c692abe2118d931b451b8e71986e31c692ab605582ea89b3097c26c4aa39546180a529c1bd11d101d61d38075075d108e52984228833294c20c443394a610ca35dca530d750e4e5298392955723a44fb4aa3973e173254cc5470b99132e40b84cb15dd2a5e1fd8af28f0725a451e8a0a8413029c57340ad8502092a013c0ad0082009a100c209040218aa36ac25f0ebd18a657c8a7d1132192a2f2ce151c5a179435f8e4d0daa397436c8e6f07e23a0437589bb0f0618a22f2ce2d0bc92a3e08c825f0f66019c0f84a8d95f22b1c45486029517185473347c79b2e182c30b87c69513150c0f848a18a8e29e40f8420b91422cbc10546e99a721ba469d4a879c66220c71a44bb8976205c57749159dca3b9c4ec89148fff38cc71a80db0ffd1a4e3e88692881b0014176406180c21032542c06901b12a0e373842e950308740fb4a7f812219da53dc6230cc11da6034876894cf088410d8b0294cb2bc41ad8b1f067d298e37e86ff05d1298671985a71c69297e57884e3008e0d4252ecae701ce1032310c0730c42)))) (q (q (ReplayFast.packedGroup 6 0x2a94110469793461a5a43ac6a7137d07663cb81d890d3189c351486180f60baa41fc7b314891fae57c8705153a2bea3e0c01b003200743f545e39c7a17b214fc8050bc5018628a829f06b900ce03080328f7b182470847ad814e1eb20bfc17f15d10f861f783e08f471ffc17a8a608f03189c327475795e2388c30c8b2281af29dc06b473784de20fa2d5c7b30b55107e2ad800316690df629f837c86330c6420f45358c9e2eb42b844b78f4614d423bcaf108ee1d5c2ea84b68e6b39f422146f58502294a373c15b147d1b5e4fc8e2a8aa3154453046359c462bc470b86351c4e383c30c8b1a887f2a6c39b4429885210fa36ac979065d1b1e65a867319650766313894903b219d235ecbad117d1aee19d842e8d2f38ac34ace3d0ba11a1e73287028caf00d41f780ce8c6b10d458d81470c12388c2f342298452089c444422b9b16363411a822a8c0f00540068a8e89c325b437a84e0820f10b40e28106872f1aec1cb439387260e5a2fec6bb0d7910de1c986bc86330c6421b4429863210a22f6cb250dad17965928e5e8ba32c9472e4415882a2ca204ec09d165110ce6d484328b7f351459345bb90d22be2167c2cf15e1130e5718af8892f28f42f64487965a2be2211c65715dd0b5e0e58928856b072c47242a7884e054425984da853306f449d426d8996296209cc8070d8d02f60f5826c80672bd427380bd006604e2138c56f0bc904e657c8969027109a6496888680f301e417342218d52069a02fc06300bd03de65a8cb30f8203da09ccaf915861ef409c85c68427275477341a795da189c30341419d02399473741398e1e0cdc31a40bf85ba1a52019c03312d22be2019caef017a2bd457484e715f22a6c5618ae3056a174c4608af70e1e1c34262829915d22bbc57a8af9153602f456182b515ee131405f81190b9a151c233813915d6230457685d30e1e072c27384e5034e046457784c515da0c34019822103ee09a413887350282121c24482d70425069e50083010442069c13881f685332bc43f384030b5a270c1538299140d0b5e2e882ea85331a5c16b82988497053436a41a795d2046457784c515ca0cdc0d387e504961cd21a5c9e51dc9096e4e88ee6832b1bb43c041759b2616ea09dce651cd502f657a8ae915d605345738265017a0a0457c8a9b12d2218205ecae915ce09945958aeb029a367c57a86151a26108404e8b290bfa139c5768d75154a2be44d489691ac235b43198d830726029c470887509d6383c421825b15622c44203828702ea065435e86e714ee2b043d3834b120e189c57b8ec9164e04ec05e81190f8e36a46d18a4d030610cc21184cb0986268c24b8e89144a07140e380a71e3a3b5c77987b707ce39943cc85be892f2bc440287e71292125c316465b8d0e2ed432d48f38d520d7224bc49711e52cae5748aeb029a2bd45778af9153625a4573826511c22bb41408861947e23a40e5886091c3029c57c8ae9029a1ce443a8af7080e2382529c25f14a52a4657887e715212c5e1f584550ed911ee4a1847a8b7f394c2df45e59572085417445598ace15622dfc4850bc9079618085be839b07340f24ae3956629cc2e6486994c618a2422c95715ed20de18689e10d9906060c18b1703011fce1a58b26828f38ec595410f95d209940aa810e8287051c0a18b028fbb0fa41ef47438fe620da33bc80f1582178e4af8844849f2bdc33b8b3d08d5052e0a58ae2817b2ba4132815900561d0c05e824e817f2be456180be8bc316142698a7d15f1154617b87fe8833178c20c448f9dca3b9c2a8848f091a17823e0c0050ce50b3e3ee82cf13851bee76e88690df63b34764859b0f812d0621e8edc8bc724d42f14b3b9c222bbc5788e230c320ab257ece331c6a2a1c57e4a3386022bc205ec1950179241e6898ae915d6349c3f68a32870b2cac1c28906965f029c1a94b239c4e2c6a16acaf70232130c29f846882fb2ba401a817c859f0b541674149845e052226cc28109b1273e6d3843292fb3b944e78ee680ab01544be4b1d9a862c9a3d4c35f0f511e1657c895f0f092c6e71c8b2a82ff00d40bf4b1195f225a431a89b915ca2892555caf9153a14542e9457b873e15ea519c42f0acd1dce38085319cde0c6474084371376107c49b87730a610a0e04c828285fb0d7c17e4a07940e2e6c50549e58e4a3b9a4ebc1f3167607d2357c5671ad50a6651982990d5d26f60de8470926b159c2c3492f96222be22fac28111d116d62da85f50a6121d6574814d04be139c2c28af912d22a745558861056a0654383870b15ee046414b818315de132c55c8a0a90db385c713485f9cd6212e71c8837965639621b6ce3306da38d2277c86d165513ae47481cb10bd02f60ba84e701790a5e574825f029a25fa14acb35000a156a09dcd6b106d02f609d80bd09d60a5414b84ee906f35d44bc8d7f1639208673588f0865f368c211403395de00cc1b2832e8f833bac2f7886686630cc4577474f92ae211239acaef06021cd23a0c7f316550cc61998b1b06611c96246848f05d51a2e0578820812f2b0c4af874e8083010404b830e8ceb190417485d7023917b64b48ac30d920d3a270c68b0d4a19d224bc87308c1122e53e883688f724b4407892688af1864707437d87e60c7a195c96915862a6c49742ad8bce17b210ac7c10d4107960d78af508c2) (q (ReplayFast.packedGroup 6 0x9a644a82688a9b2d445784215912e0852195c8990655134e57c863f177e134a17fc54d15f104be17f812e838314bc428414f862a053a02fc1c100bd159e2b38e768ae7277c57c4193831e064c57c8a9b0ae52df600e801903712dee011801f037120e670888391c1d2de62658a0496bb00dc0674b538a8e29e4589810c917f28f445f46218232097c4dc8620964f2be454e85ea8e671ccc574468d8d1a1912568caf90a2a0de2221c4431cfa39fc30a8e550e050d1e1a38af2955b25644ef49f196a62be23fdcaf5154a1fea4f4c2f70c791de62738a088dcf2f1c301449b889e0d6222dcb2715f1012e0cf804b15590d66578835916420d6a201c45b0d310fde579806f074e0eac04780ff00b10f6657b854315ee0afc218438b8b021b9a108caf300de1cbc1d381d995ee257c33841b19de606c4454831311322bcc458899115cd06c67798aeb036205942c081d915da22bc456821106360c7405682f315220ba2108cef31152226457988b113222b9a0d8cbbf03b22bc40d88aef115222644588211092e2ba2108caed15de2bac779815115e20fdc4028af3147a1f9c57383eb15d63bcc140838a80bb01fc02e82108717029c568852f0b1a01241c5849b09320f621fbcef3026604c420189e907ed159e73c88470ef106c644c88b111522bcc779830913222b9a07bcc8f15ce327c2b380a91a7234ec3f781b101ed26462c0883c8b6316c4196490b95e60b1c397468395ee01ac23e846c83b307640538ae6868f0aec1d341d995ce3bcc0ec88a911322bcc45883eb068e3bcc18987e715e10d1e2c083d8852322e457741d995d6076428782f3115a3bcc44c868306360c7439189710a2a2b9c579819b068e3bcc14886a916b920fe57983eb00ca0e9a341c89915e622c44548ef30b0220f457344fb95e614ec1dd890a83b322a4779858111322bcc45884fb03b22b9a27dc83d15cd076677981d9063602bc1778aeb05120a46130883e83b30bbc0c48ef30b0222bc5df88ad0c4e13ec186831306360c24578899115de175c4a489f115d61a0c0ec887315ce029c420829113e913ee4548ef30b02226457988b1107a2b9a148caf112920a1c1408291054a13ea548caf1147a2a425aec287050213d2518c2bf08d51cde4b48a308097067c025838a82f72ba413781190e6e2d140bd4a0596ba28125bbc3eb1595276e4ed8af891af286450b8ae9006a2bba3b1c76311ae0b9a5bac54300712c564af8b14875f01d402a83ae843308645764b7395f22b1c45489db93b62f1c4604ad595de12c456a412f85c204ba3dcc6c90f712dbe73886df07e21bac38083190be617bc7758edd126e26ec5b6c13b1d0528c65608a3d1036291a338c5470c7d146e0de825f0a3516a6578852f0b522c841ac4571946219c21b6c64f06da15c25b4c7c30d412d964ac8af696c3185472a451789ee145a516c7e715e1283e16482c1058a28b450744d592861352516ca2d15ed0da61b48a6696bf01d42db443195ee04642184b5d9792280a131c8ed04c506ae575814d0355270e2fc8aeb1a4e34bc4e14b5b9ad2238c6c287c6836306c457545c985d2190c2e44b5982ca05344318ae8898f0b1c1d84183898e287c0c14539861a0c045868aee82d314e40b448678bde219a5abca191405084e1098ee4830306045744b5580c624424f2c73f0a15219e433887a87eb0fd4573478195ea250c3c041b99a7234ec57581b913c9240e57c870512052d4e3828602969b2be456088a90b8d2a3657c8a9b15192a1e0e388bc9083072c45e47378e6e2ba2058cae904de2102056c0b10f6a02b231cc63915f128fe262888f15dd27fe2b685771605223e40284c709661e0a401c261037a223a3c9caf5054a1e4a134c80304d115a65738a8713fe0a64576437d8d4a0162139c4af0ad209cc1be49118232244222ccaf9094628fa088c1110b2509c622c8270966722545994a7f94fe11a259ec11708d211ac24482d294b7128c52d4351845e07ba07cc35501f20d42596c4f70cf92cae54d8af490a30e544288350945b28b457741958f2e0652594caf915361732593c51f09a5195e573826f0cad2c96202835a963f152436c47478e8e0bb2588caf70d2225742d1422986be0d941144ae38236197a0d5c1ab033d0dbe2d0836f14cd2ac63b183d88edf1fbc37482ec8c6b09ec3b74229845a08a21b6c3950b51036e58d863506da036c59a8ad6951f2bd43f786e9131224fc3f44a8795862be252cc3950fce292a529caf508c22d341764a458c4e2bb22bdc66504fe15ea02cc5a100b20baa51fca9b0ba527fe57c89690999276e57c870513b5129e0b28581094d27960d882ea93ab00fc1aa49d195ee272650c895f0b45271e32489430b1627fa42fc2f910be39f207ac0f505d5254657c889912a126ae4d58af8846302440f74169845a07ba0b0c16902c108b6118822d05d5270e3fa89bf8f562c72204c40907b525e60fe81db0cbd25d607880fd067d0166034805892db188c326493b81fe16822bdc9c7139215ea494c3950fce0cfa470cd6912ea0cba3fac4390fea16fa352c21d11c11a26352868891cb03c407e8a6484b7096c772416182c20b9a470c1170b250b2e4af82ca917f201450b8957163d21ee5618af88d83388457886d30d8238cc71a8a871c5621ec4d1855b110f364c219422195da) (ReplayFast.packedGroup 6 0x17c173484595f22b044b4884515e92ece20a8d61001635b43194bb195e2256c2d68a3d0ade28025a2caf50fce100a513c75705d51d3e2a382fe8e4b2784506441191322bd21a6ca3d0e9d0cb623e8725065906661c184e715d606645a28a26850b081c1424293852610441a64baf8f722bba509c30d100a2ddc578465b8cb62bba18bcaf307f612d41d382c9058e0c5a317ca130c5d0436037810c8b2702e42c946ad83de08bc3564a3194622bda5d5c10108d12a262b48af290f3008400c82610b4201a40de862a90570cec68887f48cb300dc01a86588eaf045c2d088788b1b02644154207840e16321c2c757070a2c6a418c1cb037a20c4576436b80de2a221adcaf106d60d6a2f3c8b115f10e8e009800d08aa0e8a0a3cb1b028e2bfc2f34ba980de023a5d3cb7d0dd20a52485caf307f6242a54bca97068d2ad65528ab48afb189c34e406795e6019c2be492b95ee1a4449587c305d127362c18af48d1b2734346448b9582122a46acae700de0fec13088d4974b160451245af80de16ba5d1ca9f17431454301496592ca174a3a2c30d123a0f7a111c74504462bb25cfce2315e21afc369845713452e762778e5896ff09b45bf4b9b86d60da25ccc14d0d1521a654f8868972f0fbc1808acc952b053427f4a8593522bd21f6ca9507d906360c68d2715092e564af85dc943b160450e42e195e2102c1704b8792d226e2542cd39172518460738a8489732bbc01a84b907de0c243084ab196b6273a4f4caeb029a2e1a499c80d10a1225e53b817d15ed17a654e86f312d213a42f447eb8a8e1faa438c9e90acd21be57a87e71265069626286c915d105260d2811302911b461f58ab08d7f1afc3688aff1c5515e6562842e8a1721c443788970af2142a5c9cd2f16392a6603781f515312e464ac8a8c971f150c3524b8d837a09841284b8b95f22b0c4f84b899b06365a591caf11c42182459143259c220c947074b15866e2ae4586489b8dd2226a50acac31629243656187710e1e1c345c048a1921a16823e4c7050c7d0fe62a38b13074d0e661fc8a1482bb2bdc4ac87c90732057408d88a0970f04a40d2819e88ef2bc4402847694bf029c57341a3807e06a40d14835906a2be2170caf105c2297a342cac315f1081e103868485972b0c165496d8c4e250c27b46e1915625b20d6c1ad0dc22ba25c2caf112921dea06acaf1089e138c4ea80d4852f008c00f8ae902261cc414b45b3899628642d940738a8e01ca1a6c4e506992c8659081f9011602ac0cf4b3995f21c34546433195f21c3c5a642c185820cc23cdcaa10f3628ec59c4b83903a2be2513c4e7144d024e1af836501252e062d683669503045c540449b95e20c0424d417d95d204640be40b7943e02da5bfc38306a92de657782c706662b545bc4977899612c4504476592ee0dfc28787649663151c269472d95de0fec01a872c87772bcc29b83bb07492c860468087033d069e5768705034d02fe15c80be94a7073c0e481d515ea2a94529476195da1d143b0412795f225a42b9410b8216049a572c80f161911d623a8ed6948b226457a49c18f6628924cec899120a2bca4b5c96b042902de4078946816b02dc05a83a684c7028c0168262833f2bac0cf8b210341251e3648ac91409135657a8627154a1352489c94706ae244c4128a04928f25ac4118a0a92270d5c2b789c08ccf189c4a187970c92199a44dc7ef166206e2447c70511351026180840890e72b0445988b50a0a0d5c4484845915220d218fc3230d922bac140825484cf099c18f481d92be20720bfcae9029a05fa29ac53515e904ae31e80030acd012e025812b05d5207653c84d28e3701ac38d807d0a51061e1bf8af8822b069408a81868efb151c31f467f933a3b5a2d8caf110e619fa25dc2c506820e92239c77d0ee2134a104c209128d035606a82ea887f132c5028a0d09622112196ca3d087d04764548941103a223c08e8ac1124d0476560811c82730a1c1408a450cc104764b4888f02722bbc40e832d06ce0c241fe87e7128228f450684bb0bae04721b3c969147a2802196c7e7128222a436785b112821f9c09c8aef03be11cc1fe881d147a1b2c2c6886b15d20d9c25c832d006a2b9a2d8c73715d22bac5728ae90dea1fec5764473860211ca08ecaef0b1a21ac08e83670b61063e0c7817910cb25a451e8864917f072c301488f831e06243214835953615cc5cf86028d0f09843d982548ceb2c6c72c8b6e86f70be43438e7e82732b044548941027220740c781890c86249a09cc81d0fce2504489837b15ce244c09c8aeb014e160454d88a9108225a4301437b8f0625a451e883506f6077c4354139917e2bdc40e8ac70d9e2b9c0c78179031204e433a8ae9006e223c0bd8aea917f2b1c0c78179117d2da658c85cc96a3072c37c87c49697200c5a482828d7b2bd430f88fb153e226435e89a4967b28f45784aa995de0c2452147c584de1f120c0cae9022a06940c04aa780760b9a548caf90a1e171a26dc15109b5296e0de8261110927965538af48e9315943a48aec86ef0ddc57c4415882a34e404e84211a2634445a58d3a8aaf2bb45548556899f2bbc40b84ce8b932cf457b458b8b1617223b1c76315cd098e008826293bf062452d40db81b62bc223dc89508f5256e0bc8a90912f0b6c4f24539862614e2428c95b16d1))) (q (q (ReplayFast.packedGroup 6 0xcbc1e1c56515450d4657a8845079a0f0c3978ae685f339bc36f83f116da39ac5b789bb1dca3b9c1a889d905f204ac73e455195ea006c5bd8a1b0696156455785611c2a242471385510ba219d22ddc261175114c61f5872e89e702a436286cb0b0a25a457a84ef8a1e15ca1efcb1d0f560cea1a8c43d0df62042193c0a90d8a1b2c4b4858515ea0576287883481b71ed418f40a9943e1614575852115e225a44558a030afe204c06d8af515360c9c1e283c10152298c3be8a91170613cc34784e915ee04cc5768ae715d60a0457981bd041201bc108826114820eac507807d144d02a62908af1064e102c64f83c1078a2cdc57a80db1caa25a450f85851412280c409824b1d1215fc5758d270016388c7798d61082a18cc1a881cb0a2a147c5768d77179e367c5588565139e34441cb8b9f067615246b48d7f155e1b5c2b28d61067635a46bf8aaf1e3a39545798ae7191e01bc130804d07ee151c2a1857315ee3b1c0ae850f115e166c588868d0c8a20a4363867f1c6a02a434a8ad707bd0d4619383c1078a2cdc57a8a9b01b62bcc2c28a1f12d2280c409877d15ce01bc10883ab01fe0d445798ae700de09840de804d07ed0d46576862715da2b9c0378585153625a43be820904c2171c548807d009a22bc3a086a905d6046c1a886aa87bf2e745b74327943e161406d8af312d2280c186824b166e2bd454d88130afe2bac57383eb07be22c41c4838d14aa24ac0e5851f15da098414088ed11d1036e2c28a1f12d2280c409857f01b6147c2e98a9b15e9036e4b488a315ea22644e58a6d098616144a88a1f1406204c575857f15562bb450485e1156234446cf8f1d14760c341258e890a422bc44558d271de6036c52c8ec90c2a10846978d771ac2105457685651712002c07b89cf072e2e7c7118e650abe2a3c4668b1d1ca635a42a48d7f0db22abc1f886d7064e2b5c2bc893481b7327c6cf8a1f0b0a2bac2bf89691406204c5558aed1aee3c745048a3b04963a242908af11a4e002c7118ef31536226430a89510b76272c2618ec91ac229b407b8565082a2e244e78397173e2ac468886bb01b6327c68886bb1aee358420a8aed0aca2e2400580f7139e0e5c5cf8ec90c2a1e1c6978f1d1c4618ec4668b1d1ca635a42a48d7f155e1b5c49a8ad71c2e13bc71385e50db60fc4732832681b70cec6b48d7f155e1b5c06d86190bc6388c732855f151e1b644cc89b3126a0fc47738ed715ae1bac70b84ef0e02389c2f2853081b735844a88ec90c2a35dc78e8a3b1d12388c7078e151c4e17b4732855f151e1b644cc89b3126a0fc47738ed701b61bac2f2877291472a6c57a45e192d2161453185e10ba6228c4d684f29563053437a4aad901a2bcc1f48af5115a214457b88c515cd0ee61dc85609157139c26f8a0886e7150c528436986d20dcc2d0436f939e2e7a1b4c36906dd21be57a88ab10dd2a8e6ba893485fb0b0c17e4a8588de2d8c2354a1395da35dc2b289f99afe221a19dc33b0b7e349c35d49df9a221aea376c60d0dd9174671f85d08bcb38fc2f245ed9c7e17b235fc9f90d7d271e4fc8e2c9347268c35f49c3934638b2219cd9508650cbe6ca832e882b10546b6400b882a002a04ec09d1ad9267604e8d6e8b0f027400540a98152161a21ccac5087117e656285f886770cec21c45e9958217a2025c04b15d525b656389c692572e8c57c457d8a5e15f2322c92b0c8912ee25d8af286db14d41b6495d901e284a346c95d0d19122e44f848a87db0fb457c496b955a2be24adcb9115f1241e4b68af487f329dc1fc47a98f522bba182c8a9133904e6144813884c70c1413147418e0e277a06dc0db0e8122fe5db8af8911f2a8c57c46e195ea250c370479b957a1e6a43dc96f117d2116406896a903b06244ad47f58c3e193a376c6330dd91f1e14486868ddb2ac41c9424b943e05f6560880f140503be0778d130842027437680ef1a26108404e87f50bfa207407787f5086e17f40be8d130842027457480a715d61fcc1258d750f8d20766b08d6d0fe62d6a376cbbd0bfa238c6898421013a1fcc6b7417d9b3e2ba4132824902fa2bdc43d86ed15f2207457a47f581de344c210809d0fe62ee207bcaed1aee159435b40ef81de349c20a40ef80161fd442280f70bfa223c077829915d5223e6ba87c7158a270a422cbbd0bfa2f3c6b78ac513851fd66b686330bfa1fd45ad4027805a058c18580268feb2b144e14787867617e23aacaf308aa242a217c3890c1503be07b84371b3e03bc57c8d610d921bb43c38ac30b86223c3c58af7085e2bd2305c8ed0ebd170e561895f0b8510be6b08a9f1352295448540f797722b144e140ef950a108404e800b17a22bc44228bc3150a108404e8d2701ee03bc3fa40f7977235bc2fe860b11c635ac562842f120e2be456186f906021d5407b878b17752f466b08d6d0c6617f45ad8ac50fe92f3e5768d770aca2e225ddcbbb15b52f2e0af875e908b2a14210809d001621146b08d6d0c6617f45ad8ac50fe92f265768d750c2e2e225e2c2c30c012f0e5428421013a367c21b8bb901de1fd25decd7715da002c2b286b69773002c6b78632822b131408a4a8594be03bc2fc809d001634445dc8d6f0c6617f44718b5b1ac222045428af297772b0c52a8a9f15e92ee607789c2976f2b0c4b489028f8f35bc6c187c6976b) (ReplayFast.packedGroup 6 0x2bcc0368a5f120903de02e8af915ea2b0c37c85c715d2297c182806d0c822bdc57c8af506562b0c4b486f9153629544858aee812b0cf4136860080bb17e457a8af915861be42e388af12d2064c19b81b106562bcc3208af71536065478e8af11c4220744a48a3d0fce0574270805d1dae243c69380f71a5e20444ce88e3012a2ba468987ed0e5a15e43578a1310ca1dec0a98a0d040e16ec41c82f5095d025657c896915862bd457886f915360cac3208af714aa125c4858aee80bb2bd45788af90df22b0c2e388af12d2064c1958af30c822bdc0a5813115f22bd41958af307d62b0c37c89690c822bdc24b809505020174577414b95d21cb40a5886480bb2be437c805d153e08820a5c14b084e124a257ce551d12159c25744938b0214f400a84da812b109c57986c912de124c3958aef058e0c2c27c405d95e62bdc1638af90df22cc4110809513e6279423e868300ba0e9204acaf90df2134c4f980948443295411044f995e625bc2158b31071a20fa110caf315ee0b1c59889f300ea13e20cacaf915861be457a8aed153e1e5c31386a315f625a42e3819304421c54457833703290b3e51e8852840f081c16782ec887f28f44f9843f103e15ba26dc4b30e46136a3b9c2c503710cd626283348c832bd43b941958c8206523c8caef1c1e1fba2d8c5b10f211f76227888900d60eea216c94314f507460e1887082970744216814a895f399425745e186021f72160caef07d20b022e0c045038114f62c082a7063a1702257cec90bfa268c55f8549168617821ffc4af0a7a0ffc13345e19d922bdc1ce834b0bc103de00580f68d2f383c5778af11c42182434b486784ca1f021a8c35115ad1fbe70a8b22881b1fbc374840c8b2b25842ca4135860e04d236bce2115e21b5c4274135806a131415e81348e5b0c34402872c90bb1edc55343859c2e389c1c2411584ca00d408a445395ce0fbc15d8452844736341118d8a8753008c010839c838706bc0e183a883ab073c0ea83a890a3006400d839c909f1a543de833e8ee72be437c8772902326fc0d9440d881a06e2194caef006a0fec163872d16ce0ca23ffc84f10ba282a3f1caa50c4a21ba314caf9153618a23e5c049026606723dfc1471cb10f7e69783de8eef1ddc3b88a048ee72b0c5c140a995de0c041b280a88e9b395434a471396361792346caef15521a3452146fb86121a3236fc3070e991b1e36b8644867f385419f4215947a08522acc6af0ab11aae6b489f881fb03f41ac41f3862607ca0a9c15302a20d9a0dbc1b715f10cfe4e3833e8d4f186434b468f947a26122f0c6eb0d2a1782346c30d06022cf4500449392de124c26585dc82af2ba41738157016106962588571034a280a33fc543098d10462088a688ceb2bb46ba86f30f9510665768d770aca1062322c69510ee1742318c56511c11786737893910cd17662b28aae866b0b1c19a45bf92de2a322ddcae9096606022cecbc91ac22d6a2b0ce15138515460a889668a6328ec550863089e714c4579448995ea25243fe43f587ea0f6a23ac7e315ea22b421ccaf512921fea21ac6a713b227121dfce17086908c64a186490f2e080a05cc0b904610ee604c87be843309545a4825080ef2bb403b82188753298457e8aef0c322bc21cec7ff0bb21c4a1b1caef05d6113c054c3ef01510c2e163830b08450d4644d8934867f1a542e88aff1c4d0c9e13182e6864b2bbc1af8bc485f3273c55f42e195ce0fac2ce425995e2005c00a87b705c108de4748b3f0a5908562d68a4683e70c341808bae836f2b0c49741b3887216fc6938578826f1b2439c8aea815300c43ac406d8b02012e2c2896901521b2c59b8137143e161405486c9166e1b14365832315d625a40d980a90d8a1b2c025850f15e9012e05486c90b0a25a4365804b00da2bb45758b3706460a043598ae68367282c40681b30a1e2bd20d9c06d15da0a043598ae6826f2bcc09b86c906462bac14086b315cd04de5768aab101a085457a406d953a2e82025c0a913de0c9c3648b370d8a1b2c19185851a4e2bac4b48af50a1e21444dc8af700962b9c13087c509fe07ca025c52115e2161457580a9064e13cc2a38af5108a25a44f786cb0d8a143c35082c900da139c4288af706a226e43f2856d0aee0c8c02582370366383c57b844f045204dc1928363022e06dc51141b3877206cc2dd8ae6836706cc175803f06aa132429787fd15d908de4b480a913de1b2c3628af50a1e1a842798547108a0b24036804b155a383a0f9cd11150506de233848904b101b603681b7077e15820dbc3a916e20e92025c04b07d62b9a025c0a912d21b2c3628af50a1e21144f786a10592214457b81f3046e0f3c74480a90d92367c1938d610b0a349c20a8aeb12d21b2c3628af50a1e26e42fc8d2f0b7e2d6c4e785211c462afc4228e550dda2e7c2a48d6909ce13cc2a389ef0d420b244288af71d920d447328f1d06462bc4779839d0c8a178470a8e270ba2012c3ff81b31636082472c8b0b036d08de4628ae683e702a44b486cb0d8a2bd4287884513de1a84164885115ee1cbc573404b9ac2006c01181170aa2023c0f98ed7046e012a0dbcaeb15e20ee4175803f06aa0cfc0ce83c908ea3a2417c41b395ea1f94578805507720bac01f81b3036e0d54297840508060ef44ff4645877206e22f0c559155e)) (q (ReplayFast.packedGroup 6 0x168c1808409064e07942a580850ae2167c313852f11960ccc13380c70c9e0ef444441e580ba0fac053876d071a01ac07688ed120a2e5c18083270a960214297865d04a5075e57c8ac1014e2bc4579858515d22bb4274843883a70a241408aed15ea252432e414386162bba035caf9055e01ac13082b480d701ac57b8af914f2050c4af84d315e906561ab85dc8287065457a8af9148a050a0cacaf90b0a2b040538af307d6074c45883dd0a5e2bd40358af915ee29e4574869b13a20ac452b805d0b0a0abc05388411432257c16888af06ae1a2c296828115da189c0ca41d382862bd20cac2870cfa28ba0a1caf90b0a0abc0358af714f21cfc57682810ea504864af8b56821716042c28a46817f2be456082db09d228f40bc86cb0e4902b63628872812b396473588f11d9a10f43fc85ef07fe148a044c6f905cd02061c2879080d72be44b4806a80eb216c42a87fc80d701740538af5055e2ba457c806b001a004c00a82f100ea020403a806b002a004c0068af5055e2ba457c805d052201b4056408195de0fbc0408aed0502074c0568255159e15dc12e86ff106a226445888ad15e60d5c03285a30df617fc18b85290c1e134c29b81210dfa050c4ee89931761020657c86f313522a7c2698a5515e6019425a407580d601740538585150d01ae02e80a715ea0abc5748af90dfe2a6c035805d014e0abc04082810d6501ae4478899116222bc4568af306ae0fac148828100d62bcc51e81e5069e0bcc37e8aef0b46232445c875680d72bc43b6858100da15dc2b68aef0b461bec0ae85e1012a042c20280a915de15dc57c8a9b111e226457983eb1162029c0ca80bf06720d2430084bd01120bac035807507762cc43d781d682171c443da810b04aa1cf413a825d02361a0c3ac86010ae21962148caf91536223c44c8af307d622b4457835711621bfc0538aed0de613a42a186ef09a629bc53a81e515e21db42c0806d0c5e2bbc2d1830111162b6c2f086410a5e280c281862704ee07a451d83210cd20e7c33789cd05da1f7c55b41e5947a2e041a7829081771a24176408195ea017405382af15f21614420862915e60fac37f8ae915da02045748aed09d22bd402e80a715f21614420862915e61bfc21c408195e21db44828389090e151c53c808115ea1bfc579805d0b0a029c57883eb0eda0e2415784750e36003c4e0408195de168c2048301064e07942b8841d0666099c53f808101761a0a38dc05d014e161457a8aed15d2287c37f8af315e224141f587b707b614bc32e852c88eb017434541e595da2bd437f805d014e24141f582af03ca0c041ed852f0cba14b221ccaf50fce11d421c85f3120a207238bcab910c51c5612e8ae08e230b9c193802d15e2167c2ee46b78022005c18387988cbb2bd43138af90de62a7c51782870e7e1adc38b87150cb9168e16482c715ee1a6c53c89c8855f2be44b4805d055e2bd457c8899153629f44e580a7168e26a45c68aec855f2bd40b3816515d22be41578ac10b462bdc4af8b8313ce2d5a37fcaf911522b044b488348b471c6c0b1815f0eaa2bba157caf315ea2be40b2816302be059c57480a70ef62c5c2c282af0e362bbc0af81630ea90abe57b869b14f2257c50c8b830b462d5c37f86fd055e0ba40ee87110bb51dee578805d02be058c5798455014e1c6c5778b4702ce05945748af90ef6057c0b1871b0eaa2bba3bdcaf712be28642ee858515be0c1c4fa47578bba2cc4320471b95d2287c0b3871b101e059457c8ac114091d06321847a8e7f269c57c472b87fe0c6238dc71b101a2be44098a6315ea1cac53e88991536263a395caf9061a029c574816302be2bcc03687988e372ba457c806d0e362bd402e80a7168e26a45c68aec8e372ba457c80a702c6057c579845507d61c6c5748a1f02ce059457c8a3d0a491c6e578806d0ed9119669c8d3b037606e40da868c841f2794107445f88ca117a101c94304051c0604c84fe8df323243fb46f1873e0bb2306c60d03651b7e77985ee8dbb2e4c47044d595ea229c26a46d782ca059c50246c78f2a1e74582467d92f219f232ec1db03fa197235bcb2d145d117e22f8600877b0ef41d246a393c21ae2346c3b3076e2c0a341caf3058e0fec3ee46419432287c2b88b5e80bb2bd457c86f900ba2d32319c7e70871148e29183188c1b1eac5c945f79cd6070c42545f392921f6429345e987fe10a2291c5230b771bdc2b584811dad14f6766853c8b0f388457886d30f7a268a2b7c7e10ff910f621e8ede8ad724dc378453d926e3b7a27cce711d0513be73786dc89c339bc74144db8b0e1ada257c60d0d6d124e2c386328017002c319443f8c1a18ca213cf1d0e01106e78e85f687ff3c742f9436980e2106a1a1cac715f102561a180948657006c3ab42e589de2be216dc5e915f104560a6811484c72e6c1b4422185ca0b6c446873f0b12169a103c56b07fd06561c486de83272a1457b415d801a098a0a9c1910e81052e2c2892081ef1b1c36b405d8c822bdc57a8af90df22b0c19589690b8e064c57988af066e017400c801b003a052c4b48ac301ee125c4028ae902a6219a0a5caf10152052c574826501a503de577843f0d19017657c8af506562bcc1f58ac30df225a43208af7153629540ca805d01ee099452f828113d21c6c5798af705d60b14279414b8656) (ReplayFast.packedGroup 6 0x17b427744398a9213ba219c5e30db110762f686da828f051c2f244179636396a195cb5d15cd083e2ae820e856b0ad457c410b82162be2011c0230655075e0eb85a484172b0c1054185830a2ba2184c30915f107960f28af88303060457c4135826a2bba208c5850ef910261cb858687232cec19a42958c260e4414a43e995f229ac54985cc87c72624480876e832b28640ca4095812a2be21eec7b7015d0ef657c83bd0c05021657c88a9153e1614373808487872be4560895f0c05031e0638af8844338cc71a86e5044216243a38b0485ff2be454d895914ee226417f43bd978e165a1ddc8990f090ce61d4885113160ce429d8a2313ae044c51043af87520ce2030caed115a018428743a3915a24ca1d0c8f116c20cd21cfc1c30c790d36402834c870b20143c1437b8d9e204c50143358e120dea09dc13b09f10a764eb83ab12760e9a0d3c22315ad01ae5788af512922bb431387e70d3a1e5c38281a70a0e0bcc14e806a855f0abc57a42cf8d220cd2142ca1f059d084e297840b0509001e24280070425083e284820f0abd0bd617a876e86f313b420b434f839606f44b2434988aa0fa41f1433990a208b44c543358d8a054a190caf50fc62b4218bc13911d102ee2c080ba86272bd44a488ad0add0c2e457892a83632bcc16381b086131c3c457860285e721a457640bb829a041c05d831b063a25c451a42db8c662bd2080caf7097e11a4237810109060baa15ac51f08b10ac622a85e0830b097c0a68184855f22a454f8780854f1edc07c41d190a20742056ca1f015a092a148cd8b1b1a184c2ad874b072109d612f8a9484cb072c2e3425d88aa19fa105c5850d1507ee20585e083cb22642b941d795de12c418182c306be0cca0e9c9731671073e0c8870706f106c61f48066835f0c4c057c0af0816152a0c0ca6d13ed05fe34a86450752214459a8aae8297388457889cf157e213c34a8aaf0446236208ac887078610ca040c0811cb102ce2c0816d016614b2087cac1170d042e1bf892a818f256448140bf839e06bc5768af5153e143c30f8545175a2512033caf3071a019a04acac30b8d021657c88a9153e1e92035caf50c4e2bc44a486a90a4e201c3d0406595de00d44a6405d80ba0194035814d0de901960328af915da1bcc57a80a7017e01ac57c806515da2bd44d48a9d12d202543798a55010902fe57b8a791706121c2c28304810b2bb4579814f014e189c03784f3057e021204ac06500d62bd437f814f014e2bb44d48af315f209942c288cb038a2c5a042caf9153e1bcc02e8265029a1a1c042873b145d021608c83770f6607ea032caed00ca26a457a406595e22bb4032808515de201451e8af912d201ac57980c7012a1bfc57a409595e22be45768a9d0bbe2bdc51f8ec90de629545798265029a3a244c88ef3148e1f040c08af51cca159c04a408595f225a405f8a7d09160214243858511622b7a05fc06b006a28f457c8a9d12d21bcc57983fb018e18fc2ef8a550a8e24c425a8af7074228fc08a872d066a0ebc0bf8a470b3e02fc4c840c795f21614560883d15ea22c431940bb8b020a9a032caf100d62be405d8aed12d22a742ef8af7147e1bcc31f8ec9010a2bcc52a888f147a09940a68065018e017457c80bb12d22bc451e8aed0de62a7431f8a55010a2bcc2ef8af700ca2bbc186806b143e291c08580bf102a19ac143852f096d031e3e0818115ea399437f81b10ace3a2404ace5515e22bbc3048e211c1e01746cf8aed0c2e35d4689842109b610dc36985490db20fc43f9899d1792273c34b879f1376031c36a87910129031e3f98d271a26029c5798265029a1fb435786bb023213cc64f851d057e1f1a032c3eb061a0c2425a8a4700ca043c46440bb95f22bb4379805d00d616143d6828715da2bd44798af115ea18cc40e850e81132bc44a485b0810b29f43798a9d082101ae57c808514fa01ac4b7805d15ea2a6c31488990396272c05388bc810b075c1868af300d625bc5748af900ba2bd437f8a9b014e0fac0428089106a22c41598905115e1d14565899100da0d5c29780bb010a2bcc57a86ff15f22ba4053806b12de022441a890500da2bbc2d188b109e502ee57b869b14f228645c185df0cda0b444e88a090dfa298c3ea8a3b04ee07740f487d70bb615543c6878f0d6a15ea044c08500ba029c2c280c705022e32042caf315ea0fac57c8a9b03ae01ac4b78ae915e2201440c881f15de298c2d181e503ae2bc440c8af9103e298c4028aef15ea1f9c51e8af30dfe0fac02e80a715360c34035896f15d216140a589e313f60e8c35b85fb071e074c476864b0f62094c53c808515ee02243cc804911a61a042a68883017617ca0f2ca550421075e0f281d715e601ac4b78ae915f22bd437f8835115e22b445880a707d61db424f806d0d722bbc4858af683cb075c579806b12de2ba402e8af1147a291c24f84a103ca2bb410581cb15ea2be437f8a9b14aa26420f2c4a1093e25bc57c86f3153a295441e86ff15e9075e02e8585014e075c06382811719075e02e81d70502029c2c28b8c818f2bcc02e8af91582029c2c2890507d61db457a8a9b00d625bc1c680ed11da210432585470e2a2ba457680c700ba2be4560858500d62bcc1f580a70eda03b4576838d11da07940538af5120a18ca0f2c4750e36021445e40c795de))))) (q (q (q (ReplayFast.packedGroup 6 0x3994313850f113214340f58e550cc2237473c85fa8147002c045805d04c2095414380b912be01bc2fb808f0a8e2bac35885850b9a067c383870b00c2028c744808b1b3e01746b08d27082a2dec0058aeb0bf22e4c5ad89cf0dda286c2fb826100de02e44af808f033e09541408675155e1afc29d854104f60a2c4c582870b66151c35885850b9a1c1c3858ab914062bd473286270a1e22640f586cb03be395457482970272044c70788dd03f239e411785fb0a19028e577829705622bd428788ad0d7207a4043408d87221522043c27706890186045805d00de0984005808f0a8e02e44af8aeb0bee0bbc051815d02c6067c3588aef0b66095428a8585050e0a042bf85cd00c22bd2005c0b912be17dc0e580eb0146067c045805d1ac2349c20a8a1b037a35d45c4800b1b3e273c1cb8aeb01d6057470789a315de058c02280a3038e071405c897d04c201bc5bd808d010e06840ce8287051208ec27384e3193e19dc76b83df1d1224143b583eb0f6e053c16d8aaf07b6344457a8e651c46158419e86bb048a1fc471989351d8e0e820cfc547082212b4482898e81d701740e281cb0172257c575826100de17dc0be808d010e03ac0cf823b04722c5c5a68af482fb07140e58547082212b40538b1681d707144af8243029a09045748b17059e2864439810e81732bac02e826100de17dc57b85b9022e150c1b581ef011a02e404381cb038e08bc4b480eb00ba09841b581cb15d617dc0228163034228bc3138af481d71ecc15f8a3108ce03ac2658311033e090c0b382410f3205f4560823d15dd0c460e585f7145e189c57a424580ba098403781170a860dac0f781cb037a17620a4c6270956198a045c14915d5021e045808703dd08f6037808f0f6629542e98a9683b3017457341538a8607620a4cae70e0a017403783110f2e2b1c13085f70bfe25a40a98ae9022607bc045814915e9054e3828797158e09842de808d011e17dc12289b9047a071c0e28a55099a22cc45a86c30a22054c35486088a232c9c17782e7152e2bbc2c580490a21182608d86ac8bff150c5b286708b7b08740de81f486232b0c02e806f0f2e1c1413089690fd6023c2ff8315062207cc2de8ae9022607bc11782f315e917fe38285f712d2295402e87eb00de09840478247107917ee4b483851416388c4da8ed709f1052602e806f022625a433880b914a2052417945d9845e0bca046c08d0bb117de54f8af48be72a7c57a45f18f660daa2f7caef1c22186407786d28bdb1ecc48c82e6896f10541ef8b5b139e367c50a8ae91a261fb425b45e992c62baa2f2c1bd063d122e19d86aa884f2d0437b842709160c622f1c3c912c506a673c8428830b00bc0d481848bbf017457984f30f8a0afc3d945db95e60afc279410d80ba071408645d9815607ba2ddc1bd104d16e60e28b0e896f1aec25b45b595d209bc26588d70e65164e56187268a4f06cc3b5805d1ac1136e26d84930c2e358404e40918122164a057c581015d051e436814688af03dc57f8694828f1c4c22b814688532c7c29343198852161418c45b190da10f621e8457109516963c587648b47226457a459f8996287c28e405d80ba2baa2ccc05d15d5161e57783ef006a0c04584454581ee140a015c3eb0eda0e3458b87b7147200ac41983db009214bc313866309ee19cc38e45379dce140e58f8502894322a42c3448b87fe122c29b84a0891f1fc424743a195ae0e8228cc5450a31162657c864b095a161e4588788873f1e7c1cf84168afb19bc37844ab8ce612aa247c71309d2105c24744e19ca60cfc3f88e5315e61e7c27085f70b31060e5778183149a18b22bdc6bb0aa90f8e54f8906875f160c2be422184420f8a113c227075d0c86688842115d21e7c20b8e771cf2211c3f88909081a1b7208ecaf9115204741904351875207542a683508adf153456b45378a6e1f3a2aecaaf174e155229bc59b1d91002e20a800a89db053427644f981ee1fc421c884b1cd613e439a85368aab1564197c5d915460cba2a6c3a910a22cd223ac2cf12ae2b0426a86a28887286457c8ac112ae251c1988b3910461a8a20bc79f0276185423a4309882e04ec7358442831f2be4561895715360c2451e868f140e063c432850f05ca2604350454b9aee2bb42b284da8a4f1e7c24744839c422bc443684828a070fc428143a1855a0e82247c3f11376148a240c5270a7a3b5c2dd8481091d152657b8ec70b3615ac29e848e8a6f23c4166852796821bdc213831907fe122c4c384a0887b0efc3df441d883a2a2c21e450995ee3b1c2cd85088a47254c2b5848e81033884040448f884e122c39541c38f3e26ec7298af30386254c42585bb1cd6109c47884290f9e12841ff41c390a2070c24744ef8a7a16ec213842909de0ffa247c599091e140e3cf86eb1376109c4a985028a1315ac29e84270a07122c2f444ef891612842408ed70f9d120e38987bd028d11d672a884a87431c4c20b813b1376254c245843d1cd60fc437584750852120c77483a10f9d13b60b38b5715d1127e774849e89d3399421e44b78ab20452110c8ff1311073e0e181d50441062657c8189039d12d62fc860d15d50f7e575878707bd128677686de893f3bb42dc441b9dd6106a245ceeb0dbd121e766871889073bcc2da44279de6109a23acef30be111662f184ee887b) (q (ReplayFast.packedGroup 6 0x118418083ef014e06d40dd8b7d024e151c0f8844d088e18041928361113608b456e87df13fe2bb40c98ab48317098457982bf0ea903f602a896f15f209dc57380a704c21fb45748aef01fa1b2c36285e50a1e2bb402582b281fb09dc02a808315de25bc3f68ae9143e280c4098af90afe03f41d0892b15da062c69d8d39035a1ba454d81e70fd1062e57c8ae7014e076413087ed15d22bcc03d80ed071a012c30540fd810601544b78af903b22b9c13083b5072103e6041805512de2be413b8ae70fda2ba407c8899116222bc456890b06ae1ca457740f995f22b9c0ec87ed15d203e457681bd05a2103457c8a9b0fce25243d840f980aa2be42f9887b04cd020e02a896f15f209dc3f68ae915ee28640418aed0be603e42ee86cb0d8a143c43d826681f32be40418aed0be62bdc02a8af1061621ec07e40838fda2ba413b8af7143201544b78af915ce029c0ec82611a7206f414085e505a204842ee877903720c34578830b01062bbc2bf881301f22be457380a704c2062c025825681f303e44ba82f515f20f141e083f916510bd64b182571796147c0b187990b262bca041c96f04ee1fb45748a1903b22b9c13080a70bca1774578830b037a2df40ae83ef15f225440938af30a8e2c641fb808308a9015657c827715ce029c13087ed15d20e3c57685e500aa2bc41e6805515e21fb457481d904ee2b9c57c82f5071e2bb416881b904c2029c2f28b7d12d20eea1e6caf714322e521ddc5dd065a15c450f8a1908da0b0c577405583b209dc573826115f20bd41c78aed01e22bdc1c887ed15d20b444b480a70bca1fb45748ae70372042402a8547024d01563f68ae9081a187457c8ae7140622ac1868a9b00aa079c3e84391913222c403d41098ae2287c0848aee80ab06e45bd8d3915e601bc1f582c5118a12ec02a836c81e307643f68ae904ee2b9c57c82d10372098405385e516fa28644af85390bba0c2c4b58547162629dc4c68af307d60fdc1c683890c1615dc2b683c508ca098c1d280f106b10c2e57c889906150b461308b7b16fa008443c8a5b1136016457b811b0a8e28644af82d0871f0bd41338af115f217cc57380a703b209843f68ae90c4e03f457b838f0c4e2be42f987ed15d21ba469d8d39035a11844d2896903cd0e3e579807b00de0fac2a188b1071a0e242dc87b7064e0e3c5778af90fda2ba40368a2a871f13dc32784bb1135079e57c889909861734536839081fb2be41dd8af912be189c57885f315ce09843f68ae906160fa42e680fd14e20e4207ecaf307d607640378af90fda2ba43748d3b1a7206b44ed8b69153213dc327864d12c6079c44d8583072a0eac1d283c5079a03f2185c27715ce2bcc1f5806f15f2257c05387ed15d234ec69c81b503760e3c45788ad060a1ae42bb856d0e8a10144ff853b09f611941d5426795f217cc13b8ae704c21fb457486e91a7634e40d689490c4e0c4c27f830b03b22bcc03d85431162099a185caf71432257c2ee81950d960c2a27fc8990d2501ee579806f0a8614a4279807b0ee5133603d8464895b1b241918310842b2be44b485c703121c2c10a42f595f225a41da42678fda2ba413384f705e912ae3138af90dd211841f68a73134a0e4669d83911a71122e162868d07610ed657c81bd15da17cc0e58ae7014e1fb457486e91a7634e40d681b503760d3c2698a550c062bcc2a3806f07d608441d580ff0372226c27d83b513fe19ac18283af0fb62bc2212c8a915f1104626a864287af072c0de808515d90e860de892b15d90e7e454896a872324fc4a5858e86a32bd431384f6867b1c142f9859686230984380427784ee16045bd8ae715f22bd444c8af3177e22a4458816503b20984053829900de0fac4c88aed063a0c6c3d989c10e0a08440a9823c859f2be44b485d3036e210215fc06f0b710ace57c85f3052d09de2c08ae7053209dc57642978c06028c420427795f225a44dc88bf12c5099e57a87ed15d206e420686bd0c3e2bcc29a806f07d612ea089cd610225091600680150b5509065768af51152189c28c423d8756013403d88da8473098405380ce83f32b0c2bf41a195ea23d449f8424833f0fbc0c9c949146628aa092caf50c4e1e04514864e8227212c1a885b082130c0419240eb8f6e0f5a05cc3f304cd02ae57b8091022e064a051caf90bee27c2045c2610b3d01860308af8810f2bb42b28d771ac21e1c04e8bcf091501862fb87c88017029c030808b00ba01bc130800b011e150c76385470172257c6b08d27082a2bac50d8d9f16f60bdc2fb819f0bf21ac43858707172616145ad86ed0b9a273c458808702be05340b38ae91a22048450c8873061a16b413b8ab905663a245bb860f1c462e7c5778e110a2a327c57a8e65157e18642d181e90d7639541a2855501ee1c843f884e9073e35d442583f1137624d456b808c810f022c02e800b15d602e44af826100de17dc04785470d6216142e6808711522bd2043c08b1b3e01746b08d27082a2dec0058aeb0bf22e4c5ad89cf0dda286c2fb826100de02e44af808f033e09541408675155e1afc29d854104f60a2c4c584ff050e16cc2a386b10b0a1734383870b1d12028c092810903f208bc05580eb116216144af82970bc22bd42028627115a27fc28686b909ae1f2c04340eb95de383c55c8a0b1406139c0ce804915ea) (ReplayFast.packedGroup 6 0x17e404e818503b235842fc809d1b3e216476383eb00de09847448e2315e201541868813106e07b40f48b7715de38442f7852f02720d147328c9f0c3223a4693871f047205345c98d8d006234445ad876b0ace1aec4e78aaf163e24d407b87f107e22b5c3cf884b167626ec19a8548830b1ae42768a0315d2344c3f9818511d20c440f581df1a4e2d6c3b586ed0ace0a1c13d8c9f139e0d144c586bb173e17841978e65163e383c07b87f1035507760c28ae883570fc43cf884b137639ac478854883530fac037826103b206f4140836b03e22bdc2a3815312be0acc0dd88590e0a1c84474883b106e07b40f4834483472bd44548bbf115e22b457881d9046e2bcc57681bd15ce098403780a705320dac0f8890515ee054c16c823715e60764573826115da06f41b58af715ea22a414c82b312be2efc03781f102a6151c1f580a705a222b457888b103f6178429781a31b3e11cc3ba851f0eba1d9c50181dd03d209fc3328239006200d456985c50552001410b41a383b2358457888b115ea22a457380a7046e2bcc0fd8c9f0f0e02745e7890515da06f413085af0bc210142978e6506020dac57b829905662efc03781f102a615041688a5b073a3b1c2b28d77095e3a247118e55139e0e5c5cf81a902622bc457681d9037a288c10d89ff09ae15dc13182811ac2068c2bb806d03562ba20d1c08d029a068c1608ad88353327c2b288a91d1207646b08ed70b360bc42cd8ed711523a2445788ad0e1a1ddc3ba851f162a1d9c0f48e110cc22afc46f869503510bc65588ae91a22012c19d8e110ed62afc557848e85b32bbc16c8ab10e1a2c5216cc04b15d102367638787013a2f3c57685651aee12bc4e78397173e388c7088abf0d2a10e41f88af100aa344419d8d270ed61aec1908aaf083226ec2d8808c85a3076411b8af305a208dc5798af115ea22a415f8ae685a32bb40de821d1446098457342bf814e002c2c08904856728642da404f809e014c06c427784c22bcc2ed85f0846f226457a42218fe61daa0ddc5f30a2a18fa0d6c05507be2e4c64f8421173234420b7c89915e901565758ae700aa2be4561858512c606f43f68ae915da17cc0e58bcd1a7634e40d68af504ee2bd457c8ae700aa16145618963037a2bb42f981cb179a1fb45748d3b1a7206b40b788990956192a0b7caf502de2b9c02a8af9158616144b181bd0fda2ba457683eb0be607140e580a7150e2aec5598bcd04c2189c1598011037608dc51782670f6e0c14092858905b20882159caf515ce015457c8ac30b0a2b044b181bd0fda2ba43748aed07d617cc0e280a71a7634e40d687b3162e1e6422a80c315e219ac1d687e7075d09de57988990956192a133caf515de2bc4402850b1709097e57a862708c226920f3c61b145d05be0b78af4837316145618a2482df2b9c02a858515f22b0c0b78013001e005c4e088ed15d505be02a8af915862b9c2c2816f00aa06e457380a70b0a079c22588d50f31079e02a8af915862b9c2c2896315d505be0b7844b12c62baa0b7caf303ce06e457c805515862b9c1f780a70b0a2b7c1ed852f04ce06ec44c80551a7206f441887b315da293c07680c502de2ba431d87f504bd099e4b18aea82df05bc06b425f86a21dba0f3caf9113201545618abb15662b9c1f780a704c2161412685530396112c4188aed07da225c5278221024906ee0b18aea837301545608af8836b137c516419795822be20c9c05d01f217342a3891080e703e403985cc82af18ac0f785470396165a02ac05515d5051633c80ff07f1020e0418af8828701bc02e8ae904be2bdc1ec85430b72181c0ab4083839606f404183bc81e32bcc29d81f5028a0eaa03dcb8715f1015603d80f115ee2be402a8ae70fda2ba40a18af515f2227c3f68ae903b2008443c889b07c62bb20a1c40d113e073203dc19301e22bdc57c805503b209dc57382610fda2ba4579806f0b72050c57980a703b20984178807b15f22bd43858b4c80f72bb40de807b079e10ba0a1c14306fe0bbc22a85db0f6601ea0a1caf315f22b9c0ec824b032e2bbc2b881430315065e57c8ae703b2092c2ee8aef15e205740c5419395f225a457c81d915ce09843f68ae9014e179457685f300aa1b1436585051a7603c457b86e91a7206b41598603079e072c03d8af508c20aba078caf915ce029c02a81d904c21fb4574895f03262bcc03783eb01e21b2c36285e50a0a2bb42f9819705660f0c2a385770ada0f3c0e584cd075503c657a80550fda2ba413b8a1915f2257c501891d104617745788891074224ac0788aec83272be402a8a77113e2cac43f405580aa2bd207ec32b0ca503e657c81cb037a174c041c5f715d9015657c827715ce3a240ec8d3b1a7206d40dd805512de020c07c8af101fa05740c5834f03260c041f780a704c201bc2a1862b0b720ac43cc8455080a131c0a289fe8327394c44c819303b201544b78af904ee2b9c04180fd01f22bc40ae818b069e1fb4574804b143e25bc57c8ae712c61b240fc837b0a3e171a0c9c19315ce388c57885ef1c220c0430c896f16fa2dec2b38d2703b2358420a87ed15d201a403181b9081a0d2c21583250e923b5c73284491d9210a425a869516b62afc4e788871b3e1dac4608d76832707644b78af915ce05740c5834f04c218ac44c87ed15d21ba469d8d39035a))) (q (q (ReplayFast.packedGroup 6 0x2ba4688833b16b61bb44e78b9f163e0fc40898b8d05022baa089cd750ed6349c35d8555126a044c07b8e0f0f3e0fbc4dd812509de23f40b785b11c222b5c50f841f0ab60a444aa82fd091a164451b82fa81572bdc02e8aef01560d7c114836300d22632089c05d1b3e2bd430a8e65157e05fc3cf89bb0fe2044c277415b8bce2b9c259846507122bcc062858105a6056c1f481cb0c96202c2a3843085a70ffc57a862709662b9c2c08261096a179c1c480ed01c603142328c9f05b62bc47118d111cca394c57986150f0e01746b0809d1b3e0cec3768b5b139e2e7c58f8aeb1b3e01746b08787013a0cec5ad89cf0b02098402a8af515e618547298e65117a16ec26f8165094e072c418810f1aea0d1c29687151016151c74483e71a4e0a2c2e48af71d921aec16984b104e612141f88555126a08d45778e0f15ae1e8c27085b1055a26ec0b787030ad614f4220841b090e127c18c44b58efe1a7a1bcc46506f112ce2f388be87ff029c5734113822605ba18cc3ff063112ae297891707b5128e4738ba489430114187415b82b62cba1bcc3791715125e69381d91765105669381d91ac2105202ec05d15cd123e02e8ae6800b001457c40f981f22be212fc25f15f100a60148af8846f08dc57c408b81162be20fcc1f915f10cf619e8af8891313fc57c4473896e2be20f4c1e915f106e60dc8af882a7054c57c41bb83762be2232c5f715f111362d28af88893128457c43a387462be2035c06b15f10e161c28af8815b02b457c420b84162be2157c2af15f10c4e1898af8841f083c57c42f385e62be205fc0bf15f1043e0878af880eb01d457c4447942a2be2217cb2b15f110462448af880db01b457c404b80962be2206c86515f1101e5a88af88807170c57c424b84962be21fccb4515f10fa64b48af887c72b9457c42cb85962be21ecc3f915f10c161828af8812f025c57c43cd8d7a2be21b3c36715f10f065a98af88423084457c43bb8e6e2be21dac40315f10ebe51f8af8875b14e457c43ab93a22be21d0cb0715f1035e06b8af8873f125c57c439196262be21c7cb0d15f10e2e33c8af886ff284457c43798f162be21bbc9a515f10b5e16b8af886db23bc57c436991962be2004c00915f10d863d38af886bb149457c43518ffa2be21a7c35d15f10d1e2838af8868b15fc57c432b89ea2be2190c50d15f10c5e2878af88617144c57c42f58a2a2be2178c8ad15f10bb65e68af885b32efc57c42d1914a2be2160ca7315f10afe3838af8857b1c2c57c42b98e1e2be2159c89f15f10aa64af8af884ef2acc57c426595762be2131c97315f109063868af8840b212c0b7c24115e903e60db8aed158625a45738a9b113209943a786a4806f2bbc578832506be2dfc4bb400582de2b0c4b48005121a174c54d8af4800b001444c8af4800b05bc4b48ac3000a1ee440688130a3e025457a400595d62b9c57783ef15e20acc57b80a900ba05bc0db8aed10f225a456181f3030203e4364862f04c22bd454d879b0b8e09dc3a784c30eba1d9c352837d089e161c002832502121d64136803704c6171415482ed06f215f4102855f14b21952159c2ff15e90a7e57681b682df05bc14f809515e90a7e573870515da0a64575429b95ce017457b81c716a909fe57b82b908fd09de57c89690eea174a131caf50c3a23ec1b6424395ce13b418842419cca1854410423d811e21820bdcae9005e05ea11cc8bd15d508c6576829b15e9003e0078011063a1b4210fc08f0479085e15e860083db299c31541eb80ba2b9a0ebcaef07de075a0f4caf512860902088c11103d22bb457c8707082107a608881cb0c922b3c57541d3918a0d0434c41bf95f2128c2b941858a3e2be2088c18515f22a6c57a40e9837e0442068c0e901a106a622a85da83471fc40894195935e2be20c2caf9123e24944b4860282af0484573815b15f20e2c5768581014e101c5a68af482a3087c034815682432bac57a8af9030a2bb40908af716e504860c28aed0e0a1e5c179862702a217dc5638ae706ee2dcc0ec826f096604642a885bf0c9222a4090823303de01bc1b48af312da074a0a8c18515da1c142fb81510462250c3cb824082a32bbc57383ef006a12e40c28aed04de054404d86110e62200457b8b72830b0a64573405995f22b1c010c39f15f1007e00c801f00420162090caf7096604645d587ba81ff2be44af80a281e31a445ba408b82ca059c0a6812115d100a611b8af300de09840ec88b1014e03c407f802901e216042c2823715e6029c037808b1162257c15985dd15ea22b44578bbf032a0cdc574814f0cae05f2014caf709e614a41b5854304ee0b140de824303de0c540148aed00fe0afc175417d92be17740b387ff15e60fac053806f04c22bbc402829f10b6213407e82c9074e08440be80bd062d03fe4548af481e3029c1828af4811708dc5798af1011616145e08ae7014e2412045cae703b208dc45880f105662bdc485827701162bba078c8b1046e2bcc5788af5177e22a405389050b020fac037826105a2076407881cb038a071c1218153042207bc1d580ff00fe0bac42e834715de012c0ee40f1916208dc5798af115ea22b44578bbf1152068c05389050b0206a46ba856d0aee0fac037826105a23a2471181d91ac2395402a836b03e203c457b8ec702a6257c38285151b3e) (ReplayFast.packedGroup 6 0x53c1898af08057179c01580b515da028402b81cb15e6028c57382a910fa0f0422a40b595e6028401580570396028c02882a9142e02d41bd81850ee20d1205acaf3014202d426c8aea816b05540ac845481472b9c2c28685037222ec0ac845480af2bcc57a8389071a015c2f38aed15ce06f440481b90b8d015e57385e708ca263c2a3810d014a1152015caf70142179c5738af300ba09843e2806f0232150c0e58057037a07140f78aed08ca0e2457a88090146161434281970a5a0a1c3b0802b05b62bc2051cae715e6017457b87c50bce01ea050c0a715cd025e5778ae715e601bc1fd82bb07122a5c10881cf05b22bd2028caf315de2b9c05388808087038c01fc00b15d900c60ba80551269007657a801b95ce26540188af1159210940f58b4d024e028c0e5854715da006c1378aeb029e00744ca801b03d62b9c5a681cb159210940518aed024e151c137801f00622bc435284070b0e11ec579401d95ee25441c883c115e611541f5829d003a087c49e803f15de0f2c1ea884906a9006e5648995084a028c5768ae715d2010c5738995159210940518aed003602dc14c8aea80372b9c0028af307d62b240188af1132a07cc364842501462bb409385470662052c4f081eb15de006c5bc890b058e06941af83cf078e0f4421185a101d20d22021caf708860a64575403195ea00c4021839f15d100c60288ac915ce2bbc247803115ee006c5a6850115da072c212826106fa151c093405190362b245738aef00622bdc0218ae91282109449383fd058600143f3846303a5010e0188af7169a206c5648ae702ae101c579826915de04dc1b34031903600c45748157031d00c65738b4d0a02100c576829915d5007601a8af3110202943ad845307a202d200dc0a915e2006c00e8ae700620a441f7829302422bac02180050241010e579806f01e6199c5768af300de00c440d80a1019a24f4067805100860f441ea890b15ee025c20184e7099212544a7816081e703cc06640a180c60284067412195ce2bc440d8ae902422bac39c818f15ed0a4e1f7838685230984573428b8c2a2bd2131ca3d08ed00ae482802a830725fc0c18ae6843f087c1d34073846e017403942458026091212ec59915cd096649683f4846b119414b422b89122bd2111c05d0bd9034e13080d283ff11942f541458722051457c418b80ba062a0f1c4ef0a1107861308ae6839f1d4457c41c384c2266a0a1c14315cd03fe34280fe80172b9c0058af8817315b405c41b380ba16e20c6c41715e9056e2328b8a8297098c59c414784c2147209ec1c70cf504d602e8470810310f40404105828e120a076c05d10f1038e02e851a8157136c2a5407587de01bc12e403380ba35842fc809c800f01d42c08af500ea16140198af10bce001c1ff8aeb117e02aa06bc8bf042a2874575403380662baa068cb5b0dda0dba062c6270a6900ce2f388bf000e01d42c2838915e611942f389ab15ea0f1406280cb01c603b41ff8a1d006602ae03d821504ea2ba2019c56d0aee2874573858504b20d64525803300f6049c0258547015501d60038af507122bcc30a8e531cca032c07183ff0bce035c57b8ec915ce2bac0ec8d6101a201d45758ae707fe179c08288bf00f622f203ac0750bce22fa03acd9f143a210c34588bd10062ba46888d75084212bc04e8b89139e0e5c09a816715ce01d40898aef021e2e5a09ace2304b2292c5cf8ed709ce063458f8995021e1dac7448b97155e0fc4707833f0fe2140c0e188751dc9041607680d101c62bac06b8ae704c2001c2b282351b1611941c48af3018a032c1ff85e70d0a065c1b48a1d10862e5c56683e703c2078c1f9846908d604f4267822b09a20a4c27284131496155c6c5822311a20784349800308fd03460688a3d15e1034606885e7117d03465788aeb01ae2b9c57b8007018a03b41ff8a1d10861a2c45e8ae902ce072c0898aef07de04d406b8ae715e22bac00381d9143a210c574868b02ce044c57783ef1ac234444018d7507fe22f40e582611b3e041457a838915e6394c06280e301da179c40d83db081e171c578881b02262bbc1f28e890a8e0bb45738aef1c2203bc210809d15e20f347108ec915ee2bd430a8e6514ba03440d985270b6e052c1968af882971b8c5ad86c1097a13042358b1f0456045c1f88aaf02961fc43cf884b137605bc277413586da11b4003846515ea038c1ff85e7132a2d343f383db086a084a089c805143e0d72082caeb15ce2bd41ff85e7020a179c2328501131d041641888bc81af2b9c1c48af313a62bd41ff85e715d61194165898f039622f2003cae704c20174232838915e62bd406280cb01c603b400085e705b62bc44ca80070b0a0f142bb89970ada272c4a8818900f60af42a38af715d60d64055806d15722ba45ac824f0f820414310400795ce12cc1ff8007039622f4575400782b626542f3838915e6119426182db1c462bc457a86270342294c5738c9f0f0e12cc02e8d61013a124c02a8d9f0c2a394c73280c50196038c07683ff10162d342e3898f07da2bdc7648e8907ce099408985471d922bdc02e8d9f0c2a04d416a80d7049e131425f8e0f086e001c5c681ff1379001e5a68e8900ba35846cf862708ca35d45758d270f5a0a2c13d81ad145e001c115847916b61dac0e78aaf1dae273c36985448227)) (q (ReplayFast.packedGroup 6 0x13c2a18ec71c462bc424b82a91caa01fc55f85d10046388c55f84e9173e0e5c1c98bcf00c2367a011c3f10046212c3df808100fa134c57a408188420ea40ea889b172607642a68e350a86151c6b082a91432367c0468aaf0aaa1e8c3b586bb055635d464f8829037a090a03fcaf300562bac02b8021009e07642a18ec71c46358420a8d271a22108472a807f005600842a382a915d201f42698af480ff367c03f805507e22e4c5ad80d1139e2afc19f84e880ff2bcc0158aeb00ae00842a38af103b2358420a8d27055234442108ae915ce39546cf805517262d6c4e7833f0046020457a8085011100e66b0842100720aa450c8ae70d92111c0fc837b00c2116c04385e712ba327a01ccd9f00aa273c5c98b5a80472bcc0158aeb0042013c2a1809715e62bac0ec853b0a8e008402b8e2315e2349c154802b15d228646888ae71caa2bd419a84d3039601f413080a70d6202146cf8aed00fe0a042f282ad140638d41b883750752214441489ff0b4200e401180f4812f04ec4dd8548809f151c1548ae91d120f8c056804f064607840e7887d039617d4576408d80162b9c6cf8089814e01fa042c4d310fa0af415f82f10e2d01fe573826100aa07646b082a915da35dc2b28ad7050224d42f286b30d76092c0b1815f075a327c205860e80fb111c12082b91571013e5748447003a246c3ba83c308c62bd2010cae7014e2bbc575805715e22b9c0ae8af300fa057c0108585032e2c5a010caeb00fa022c186802b15d20c8c1548a190ef2057c577805715e22b9c0ae826115e60fec037845500fe2bb40de80851246007435883c9009e008457a40859caa015c5788aef0c3200ac57581d91ac201fc573815d03162bcc03e815f08aa3a2458b81fb15ea39941248c9f1b3e0232027caf1009e2752010cae703b20fdc2a3802080ff2bac03e808b02be2bbc02b8af115ce05741548af300fe2c5c04282491b3d021672a805715e22bbc30c8e111c46105457581d91ac2349c0158d11084201545c98b5b139e2afc34a8af300162b9c0ae818b1d8e01f40af845515d209842f7806f1d1207ec57a8e65193e10e435d83f10ab215743f8884b031a39ac4dd854911e223ac2b3407f88ca208c1bf891d014226c203ec41515d607646b08d2700563444210805517262d6c577805715e22b9c0ae82610c32388c2f78e1115d23954579807d0b0a2bd403f8e8903163994763808500160224579846500fa1614573826107f62bac0ec806f055206f4140825502b614042f38153043d02266ba876b01122bbc575805715e22b9c0ae81cb012e1eca044c089047e0a246cf8c9f139e1aec55f855d126a1a543f88439109606341f88e6b1376152419a88f11676069c095408995e62b9c1fd846515ce2bcc0ec806f055209540ad85010bce054c10f408595de2b9c575805715e2057403f818b1d8e2bcc73283011d122bd403e8585082a07646b08d2700563444210805517262d6c13086191c4617bc708806f05522ba450c8e5515da35dc2b281bd050217943b5888716421de455f869508720fc40428aeb0816011c31b860e810b327c35d893502ea1fc4425818d1cd626ec2a488f111d6159a03fcaf515de01f4573826115d600ac57483d700fe2bbc57a807d00562ba404282bd08ea2be203fcaed0502110c12a407d95d6015c5788ae702ba2bcc03e830515e901f657382610ebe2bb415480ff046a1ac40cb81c5162d015e57582a900562ba450c8ae715e6100c02b85dd0b0a065c02181c5014e01f40158ae900ae0aa4142407d95de112c46a879880af00ac574840315d62864154805115ce2bcc0b386c50d96015c1f580a700fa16140dc89fb13d6082c420852d050e158c03f80a7038a112c46a879880ff2bbc576846515ea02fc18b862706c2022420884f710ae052203ec02b15d21b2c362807d062e2bd203ecaeb00562ba42018a190552014457686cb08ca0ef418982f480af00ac57486cb0d8a2bac2018a19055201445768197062607fa028cae704c206f414080430bba059c474404395ce16144b14039837a03b4442801f023600e2011c06f043a023c01188b7007100be3d1812b10bd00ae017858500562b9c57981970d0a20f413080a704ca09dc3358b6b15d60da42258ab115da053434f884115ea099c179402f95ea2b9c02b802b016a2bcc028802f00860d34578402f8056028c5738af300de0fac1c5854700a2029c137805d014a00bc0a2823d0106109402b83d90f66030c7328449048e08ec2b685771d120b6400081bd1aea2cd42ef8a17006a159c175807f09f601f40f7817702e20a8c4c58ec71caa01746b084af1c1e367c21b8d13084202745c489cf13462c7c1f88ae715d61fcc3b58aaf067e1e7c4dd854911e239ac42587f11c4638840be8af8816b177c57b40a380a20aa426980a31b3e2b9c05280351c1e01746b080a7039600cc21f8437016a0d4c137825502e62bcc3e28ec700aa39542b680b700a20aa426980a315622baa05bcaed10fa0af415f842505e22ae41748e8915d6349c1d0838f0d722a5413d80bd03be344c3f98c9f067204e435d8473070223742aa89a31cca39e407b87f1163e06aa05ac14d15d5029657380a705c22bca051c2a9142e0dec3b88595030902860c8817903fd015e0528af280572b9c02b80b515da2bac01582ef05ea) (ReplayFast.packedGroup 6 0x1ce457b82ff15e900c60058031108a2bd2039c6150281018657a8e650045015e389841c806300c400582d10572025457a403195d607646b08497082a349c0058ae7066e1a140308a05142e287c57b8ec900522ba468987f30e72015c76b826f02322d6c70785fd132a06dc2068a0115da35dc711856506e61dac7298887173e2afc0398e8900622b9c57581d902320dcc72984e715e209bc005809b051e0e0c2058199025a04a403e820101ca039c1a5839d05161a5473284288063327c35d803108ae07640058ae715ea399430a899f08c610a40a8834a80fb2bc40348063054e0baa039c00b003a194415a8af480c3204c342800b056a2bd202bcae70996287c0bd405382de1202027c4fd042e0c9a016c107064d00ae729820480532bd40ec802b15d22bdc08c823700521a1457381dd020e1ce4577826f132a049c04a846301f221142a3818500e6034c14d827f0fa500a65738af70e722ba41378107029a00ac01485850772091401681cb037a08dc0cb8aed08ca263c017c26f029a029c34f81bd15da072c57a862706c200bc12f8377044a07f401dc8c30073231c32d402f837a2bb4297894915e2053c3db87b3000e1812016c58512c500a60ec802b15d22bdc08c823715ce07740a681070e722bbc13780a701762ac45768465005a2bc4271814f005e265403d81890072265c2e6819300e613ac15e854700c611f4143827b157207dc0148101049e0b9c3db830b018209fc4da80d30e6208b4119832105ee060c4ff861b0b4e2c9201cc465059d00be57b823715ce25bc2158063032500b65748ab115da119457b8ae700560464137802d132a01ca016cae715ee2ba4016896315622bb423280bb005608dc0178547132a272a017cae715ee2ba408c829b005e10ac1d78146805f2bdc573873915de00a41c2402d805608dc03d402b95e6050c005402995ce2bdc40b87cd02f611f2012c7130319008e21984590c2a1d32010caed1aee18c2005c02115ee002c0d8802915ce2bcc037826100721d8a005c00b15e22bbc011802b15d2287c1c2400b891e008457b8ae715e600940058aed037a2e3a012caf315ce009457783fb00422bdc16388c500de0c04016402595ce00ac5748023004a0984575802115ee2bcc247854300de0fac0538995015a092c2f28aed08ca08d430183cf0396087a012c02b15d22b9c0108af7005e242c5778af307d60094036876c805f00a40108af715e6150c573806f004600ac57485e7071a00bc130803904461edc01d803f95ce265402589b90bd100ee573826100ba008457b8af30a8601bc1f58aef0152234c163835f118a08f401681bd007d00be5798ae707d6008457b802f15de0b1c462830100de00ec005802c80772bb40de8aed005e123c5778ae70602008457b8af30a860fac5c782610316024c469402d95de2bcc57383eb00422bdc0c588d3005a2c2c0e1402f95e6008457b8ae700de00bc01cc261036500be5798af50bce00ac5748a1f0d9207e4014838d05ce0bbc0c280948053008457b8ae715e60e242ed4025814e2b9a011c02115ee2b9c579825d04c20fac053806f0a8606cc0148aeb15ce1a140cb80a70b0a097454380230a5a010c0de8aed03962bcc0108af700de0fac130802508ca150c573806f04c20bdc005811715e207bc2b18263045e079a012c02f0bce20f42ed89c1004a033a017c685008606f457681cb15ce065c053858504ba2a1c0158af304c2008457b806f03660fac6b08d9f1a22082c2968c9f050e0cec0178aed05b600ac6888421013a2d6c4e78d750ed62bb42328ae704c2008457b8af300de06cc2a180a707d63a247648e5515e2388c06887b7162e04940ae803b15ea399415b84bb1c1e159c1a7841f157e26dc4d08aaf08ae3b5c29b402f85b62bc43db84ab0ff500a657782c71216062c0d888c9005a0e942f388d301b2014c0818b0b047a06f4576800b05b62bc2011cae704c2008457b8af300de06cc0b181a911d900860158d1115ce39545798aeb1a4e10540ec8d6100ae2bc471180210046161434281970086367c74481cb169e071c0de81c500aa0f741f580a7035a2bb46ba87b7162e327c255890516b60344005876b02ba058c01d8af51cca189c35d8351139e383c34f856706560cbc3f8833f06c22c7c3cf802f13760b3421389b71dad008e0158ae9004628641548a0303c22b9c01c802b004600845748a190552280c36286cb00522bd201ccaed014e1792014ca9107460bd2011c02915da2bcc573802107d6008c57581d900de00ac5748261014e06f402683f7071a0e24036860a80532bcc5738021101e2034409830d055200ac574846505ea2954036883c8047008402b82a900562ba457985470052204c406802308ca0bd431f402380562ba42a381d91a22015c01080391c1e388c01187f11a4e35842108aed1aee1594154805517261dac57a8aaf09a601f46cf40298a8e0aa450c8ae71406078436580290f8606ec57680a70bc900e62a3802100ae2bac154802b15d228645738af3007209840278af300562ba401085470552204c41780f105ca2bd2027ca0301161b2c01487c303762bb40de828111d100a61308aeb0a8e2bc45ba811b005221f457680a70bc900e62a382a915d201f42698af480472bcc0158ae91a22349c20a8aeb03b200842a3803900ae)))) (q (q (ReplayFast.packedGroup 6 0xe4250889d15e100e65738aef15da0034008806b02da000457a8627014e09842c084b5001e119405885cb007214bc1bb82250076263a01ccae715de05b405885cb15da0034008806b063a000457a8627014e09842c084b5001e119412c804115ce029c2c0831d15de09640b680b10b962bb4006801100d62bd4007846512922bc426f804503820d544c7855f112600e2020c377044a00e44c74037801e2bb423289d3131d005e5738af50002029c57682610b0212d42328111040607a2003cae700022bb457a80a704c2160425a800f08ca001c00d8111128608c40e588bd15d5001e5758ae715da003c45f8995014e09842c084b502ca08d44e0884113fa001c200400195ce017400b8af300de002c00082f7001e09845768465006e151c04781c500f6043c03389fd13da02bc1508af115ea1f9c109403795ce2bb400788bf132a005c005809908ca263c43e8585032e020c020401795d6003c57688bf15ce003c01b805b002e00dc0a6804715d1016e03d8310805b2b9c576802d000e04ba023caed001e035c57a403795ce005c04c85850d0a065c176820b0b1a02ec543816711da009c1428aee802f2b9c04c8af1006e1614342819704162a1c00b88ec806f00dc5788aed001e1e140238ae700ba000457b81170132003c1308aed00f6265445e8275062221f4574815f02ce151c036826d011e0244577846f00c6119c0648326808f2b9c01b8aed001e1e1457b8af10002026457a8627008e072c45e827506222ba402d815f00c61edc4768a4b019602b44a1806d15b62bba02dcae715ea017408b800f04c207c42a38126808f2bd400785c6806f2bb400788be80032b9c0008aef15d602d42c280770132003c002807b04ea012c574400195ce011c575807715da017c00780b50b0a1e1457b873900022bc42058301009601ec4ca8363095a00da023cae701ce0174034800115e22bac023828915da017c00780b50b0a1e1457b809904c2102c072805b00f618aa05bc9bb0a4502d603b800515ce000457880b9016a2bbc4078099016e005c05e828915d502f629689f502c62baa05cc077016a2bbc05c8a1f15d602ee5738ae9000a210a05ccae715d602dc0008af104c202e41dc88ed0176065c00b40bb8dae2baa05cc0770009005e5768017000e03aa05bc077000a2b9c04c8a8715d502d6573800115e2026405a8b968143028457340b595ce006c007810f0471028629f84c10171009e5738aed000e0c1c56f400195d62b9c03b8099001e009c2c2800115d2001403d82748003000457780770142009e03b800515ce0004577807704c20ee4421816715d228f4089400195ce026414480b700ee009c05d8ae715da0004183800707c2065c05a40bb800a27d205bcaf515ce01dc576805f001e16143c28af7042a1ce203bcaeb00be15a450e404195ce002c57980990b0201041308aed039614040358219001a01da041cae704c207140b5824c80f3003c576846512f6260c325406b95ce072c28084a280bf2b9c02f845d04122bca033cae70b0a1a1425282450e45017e0358ae715ea2bcc037800b001e2bb423283eb0b02019c0e581c5038e020c43d859715ee151c10382c50976231427983b3076e047c003845508da239c17784a900be006c0d78af10a6a18940ca406795ce002c2c08af515e60264130806700f22b9c57a800b0b022bcc1f5806f001e2bb400d89db067a06bc57b854715e212ec4a483f880f3004c126816d08aa082406f80dd0c8e066c391405f8166017c13e407795ce002c2c08af30132010403b406795ce002c2c08af307d6003c1308aed0432095c00d89db02da05ac0208af705ce0b14033407795ce01bc22a82e70cd6038409e406b8d0a2b9c2c2800b0b1a2baa009cae70026005c0e284a280bf2b9c04c8575051a14b202cc9df0119003e007823715e5003e00782370015003e573858100b2029c2f3805f08a2003c0208aeb15ce1ecc5778581014e0984576846500d61ac202fc42515e9016602c842515e9016657380a7120a160411b800a80832b9c008801706361e6200ec8f715cd006e573801d0222001200ccaeb00362bd45738af100be2d2c05f8af70606137c4728041016e1094063895112d6256c5798547057606f403c80bb15ce0a3c00c876900ee0e6c0968bb48037016405e8ae716962bd4324801a80f32b9c147821d09e20b5c03c40bf858e2a2202fcae7016e2bc40058005050605740af8af512a202f457b805f0b9d02f65738005079e200a05dcaf10606113c205853280b302ec002856915ce002c3978b4b15ee0f6402c8af481772b9c02f81d9016e2bc45a5828304c206f4005814d02ce057c476899505662ba427e824b119e2bd4573899515e225440938af70a8e0df4192835f05ba09b453240b795ce16141a18802816b047457a40ad85c62be2050c52115f100963f88abf1cca009405040a595e6394c19f8072805700ac57940a19cca0282051caf11c46026a050c18d03a21e7a04dcaef1c221a9a04bc2f902fd00966b085550fe204142b78024812b089c1ce408d9ac21dac2ae81a28113349c1ef8ae91a260222039c07315e902265758d270fda15ea043caf5112a153a042caef09620c92040c1bd008501fe6b08555034501f60058af51cca1854214403192862bd2002c03115de2bac0058ae7000a) (q (ReplayFast.packedGroup 6 0x1c1b2835f0b42002457b846300050026573800106be0d9402e81bd04c20df42a38572800f00045738af5003601740de826108c6049c2a3801f000e1a9457586e112c60e541e4849a800f0004573830d15ea118c00d81bd04c22bdc4a8800b16961b844948049085a0a1c05382188007000457381bd04c2017454c89ab15e5000657684650006002c003800d15e200044cb80088003000c0058aed08ca003c003898f0002394c46682ae801b000c0058aed08ca003c003898f0002394c466800f15da11940628af480132b9c001800b15da11940078007131e274c57b82610002394c03781b3119a0fac0538b17062a0492000caeb001e001c57a8001001200345788af50006002c5768465000e265c5738003000e00140538010801300242e3400195ce00345788af50006001c0538001000a0044001800b15da11940038996802322f454381c5169a009a000c00300162bb42328007132e2b9c001801115de203c74488131c1e003457a800b15da11940078007131e274c2a38001002e00a414d81c5005d00a6573800300162bb4232800f000e263c4e98af70a8e01744b1891102b601c422640178006002c03989bb002e00146cf40178002327c688833b15d2388c578800300162bd430a8e6515da11940078007131e274c764805d1ac21e1c04e8d7501a22c7c1f881e302de349c00b401195ce00345788aed08ca000c0078007131e002c053805d1ac2000464f8787013a09840088585032e1a141b48a871b3e07140148027005e0024688802d06760342016cae70002327c0038af50006002c5768465001e263c4e98011032e3a247648e650c2a2c7c1f8858500e626ec69383df03c605bc13080a706d207143428d9f00ba2a1c132800d1c462bc457b8d75005a2b9c6ba805d1ac2000464f800715ea349c1ef876b15da000c005800f14a6189c0d08465131e0b041f680a71dce096c4aa86c7155e0d3c3a189a1143e0d442af8945033e231c461820c805b140c76b802d1c1e00bc02c402995ce000c13080a706d207143428585150e065c0058aed08ca003c003898f13a62bdc0008ae90e7200ba013cae7004e0c9a004cae7000609840538369038a1a146cf8585150e065c0068aed08ca003c003898f0016000464f8e0f005e20ac004401195ea003c00385c6801b000c005889d15d9001e001800b15da2274573800300162bd457685011b3e072c053805d1ac2000464f8787013a09846ba8af11c46001c5778e110bde0fbc1808619001a2bdc76480a915d60da439c815d1a4e0f7c3b5859d139e2afc03080290a5e250c3668e8907e2004472980a3006a01cc4ca81e5005a26ec2a38b550902344400b816e806b2b9c76b8af115de186471185ef1c22002c57a86151cca028c27c807d155e23441a5402995ce2bb42808d9f00ba35840008c9f0f0e027469383df0b3a273c6ba876b000e2bbc0068af715d61ce400182610396029c1b48af10c32388c2f78e1100162bd430a86271cca0af415f800f08ca292432788f911ea00a4573800300162bd40008aed0c4e1194007864f11fa29241ca8af1000e2bbc30c8e230bde38442808d9f00ba358464f8787013a349c1ef859d139e2afc03081cb15d6258c2bb815d001a2bdc39c8261014e0da40508ec906020fbc02a8d75020e00b403a80631ca618ac051822900e61d641ac843b006a0f246888e890d7626ec03f805280533b5c4ca81e50fca130c46188cd06ae394c31786c70a62255455784f91d120dfc3218b32802f1aec046401195ce098403781b308a9003657685010396000c005800f08ca26ac0218aea800f2bb428081cb0006002c0078465001a2bb428081cb000e010c575400795da001c2808ae70006003c575803f0e71003657b89ab00862baa004ce2315e201746b08001193e1e1c04e8d750ed6167404b400795da0afc0018af50016001c0cb84d50e81001e5738aed0a02072c0538e8900122bd42c28006801322f4575400795ce000c576800b001e1e147648af71aea000464f8787015614046cf8e0f086e0af415f8aef1572072c02e8d61013a098402a8465132a079401f8271108a2bac69384c303022d642a38ae91a261fcc044822112c600a447487c1122204d43e286bb0b3a15b42bb8ed7050e01a404a8e53126a04541a589a30ac2001c3f883bf1c462b5c4a48a3d0fce175c004829510d5001e005871300ae212c1f8813b016d000e5738001014e2bb41308581096a003c2328af5000e0034008831d00d6000c00b803b006e2baa00bcaf307d628ac1bc823080072b9c0538aed04c2160425a846515ea189c003800d002201ac15282f3063a003c01c8aeb15ce000c0e4800701662bb4006801100d6005c57a8001014e09842c084b5069e04cc2328627054a0c740b6800f006e2bcc03783eb0542049451581490c9a076c0fe8225009217541ca81b5061e00f4295819d15de2ba4091813f143e01045738af307d60174037800f04c22bb423282730a8618d425d882d15c605a2020caf715ce003c5768465077a098441689fd0cbe01e407e403980720fac5798aeb04561e4c2308af10abe137c2e0403b95ce029c57682610b0212d42328af50c4e0034008806b054a0bcc18e803907d60a7c579403995da2bd4313800f08ca04945158516806f2b9c576800d002201ac053803715ee) (ReplayFast.packedGroup 5 0x22f45ad89510b9a057c2b68577139e2bdc7648547134603b4054834b06fa0c9408484bd00a2388c55f806107e2148c4dd80730136394c03782b1080a0022006c00115620014000829915cd00260f68000800f3a24001c19715ce000400d80a70006001c575828101161aca003cae70002006c0de800915d62ac44b18ae900960004575828115ee2b9c000801b00ba2ac457480a70d66059c0de826104a20f4c004800715e60acc0018a05077626542658af1064a02a41be842f0a8e272a004c00115ce0a64575400795ce000400d81bd15d62b3c0008ae7003601740048261037a01bc0078add001a2bac00388bd07d62b9c00082c515e201740de806f04c218ac10d85430aee0f3c1e4856d07a60ec424580fb09ae0d6a007cae704c201bc00383eb009900360008ae704c2017403781bd00122c041dd8ae880130004573801b15d60a0400181bd04c22bdc04588e8800f029c57340038006109457a400380022b9c186805d037a0984001881b101e2bc4577800701da2654575815d0e72002400a809f00c6036c315826d043a0c941b1400980022b9c578801b15de1ce414081bd04c2029c474831f15ea057c1368009009d001e0038af315ee254457a4007800e2b9c000805d00de000c273830d037a0984005881b101e2bc4577800d0a862c045c782c701262ba430084cb15ea244c4ca8573169a09ac4668086801b002c57b842f1355001e0008ae70036098402e81bd0b5e01bc001830d0932206c407849d09222bc4577800704a613741fd839915ee09e4222888900ca0b240088ae903ea22dc2a383aa800f2b9c037801d000d000e40d8003101e2bba003cae7000206f4130805d010a2b72001c00115ce2bd4578830d00ba06f41308825101e001c0c3800d15ee118c0df89510006151c579800b043a024c007801180022b9c1fd87a91141003e0008ae7003606f424a8ba4801b20940038af51046042c407830d001a2bcc729800115ce2bd402e81bd037e151c352800f07de0062007c00115ce2bd44a88ec915e2388c7328615003603b402e8d61037a367c64f81cd0f0e245404e8bcf139e026c039800f15ce000407681d6801f003c5758ed70bc60352007cae715e2388c2f78b1f087601746b08d9f0a46349c39a83df1cd600843a1400d95ce000400d8af115ea061c085800901da35dc71185ef1c221864732805d1ac206f413080551b3e0fec1948ad5058e0dac5748d110016233c199845f06ae10841a589771d9202745e781bf0032349c4e788cd193e00c41ef86bb157e0ed401089350832009401189b30fe2041459d843b1dae0c2429140079246000457a899515e2))) (q (q (ReplayFast.packedGroup 3 0x457381bd12c62baa008c05d1ac1003e0048e20801b2bc4004caeb15ce000414c800500022b9c0068ae900122bbc57a800b133e09840de80a706d200fa004cae700022bd4005899f001a2ba4004800504c206f40538369007d002657380a715ce0004004800d15d209840de83690bca2b9c0008281037a0984098830115ea002c4cf800d15d20764002899512a2079457b854701da02a4540844f08fa0df419282df021225dc17e805113660d042d4820e801300040038ae70006384407783010c322bd4005899f03b235840068d11084202745748ed708c600144ca8d9f1a4e015413081bd050205745c9808104aa) (ReplayFast.packedGroup 2 0x2e940b684a50f31001e000801700022b9c0de80190022003c006800915ce0174000800715ea005470887f115e618544cf8e651ca606f4019843f1b3e16142c08951042a2bdc7648127179e03b42a389cf08121a940528b1f073a26ec1f8802b090100664b18aea802f2ba45588aea802b00542c0804a802b)) (q (ReplayFast.packedGroup 1 0x17e45c98d110af21552001c009001a000457a89490006002c4cf80070c7220741fc8aeb0c46233404081be8007000c0008ae7000e06f405380130b02) (ReplayFast.packedGroup 0 0x1800515ce000414c8aea80070004008800300aa367c5758d271562))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x88000000000000040009000000000040000084000000820000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x88000000000000040009000000000040000084000000820000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x88000000000000040009000000000040000084000000820000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 59, 86, 91, 114, 156, 159, 174, 231, 235] 0x88000000000000040009000000000040000084000000820000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 57 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
