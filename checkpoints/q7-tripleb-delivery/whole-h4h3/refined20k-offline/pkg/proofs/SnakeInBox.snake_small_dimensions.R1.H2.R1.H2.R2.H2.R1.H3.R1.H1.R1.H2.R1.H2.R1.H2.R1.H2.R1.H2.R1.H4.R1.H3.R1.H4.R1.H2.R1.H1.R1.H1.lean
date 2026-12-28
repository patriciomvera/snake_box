import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0xc658523e)) (leaf 0x1b627c4d81b)) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x13365f4bc)) (leaf 0x1c237c6d8d7))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xfbdf03de)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0x1e61dc3a873) (leaf 0x1776e75cc)) (leaf 0x7f0fc1f03c0700c0)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x12781e)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x14fe9828c)) (leaf 0x1fa3b4758e5))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x114e2226a)) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1922a444809) (leaf 0x1ea3945a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0xd55a3246)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x13f677282)) (leaf 0x3d0760e81ca38862064))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x132834)) (leaf 0x1ca334628c3)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x2bd)) (leaf 0x1622b41882d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0xed5d3254)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x14c8e8)) (leaf 0x1f23d46a8b5))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x13a844)) (leaf 0x1be3646b857)) (.fork (leaf 0x1aa2744c895) (leaf 0xb5d64234))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 6 3 (by decide))⟩,(up h 77 [79, 109, 13] (by decide))⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 37 4 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(prev h 21 5 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 57 [58, 59, 121] (by decide)),(prev h 56 7 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 45 5 (by decide))⟩,(up h 118 [117, 114, 126] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(inc h 28 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 10 5 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 40 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(start h 6 (by decide))⟩,(cycle h [22, 24, 86, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(inc h 17 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 1 5 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0xcdd94242)) (leaf 0x1be27c4b88f)) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1386694d0)) (leaf 0x1d639471863))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1025fd260)) (leaf 0x17a2d44e83d)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x1857032aa)) (leaf 0x13e25c0f817)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0xe6dc6250)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xd619431823) (leaf 0x15aeae292)) (leaf 0x1ee3d4798d3))) (.fork (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x11be3026e)) (leaf 0x1e635469893)) (.fork (leaf 0x16224447889) (leaf 0x1be36c6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0xdc5b124a)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x144858)) (leaf 0x1d239c64869))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x10de14426)) (leaf 0x1b6334658c3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x2023e440879)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xf4de2258)) (leaf 0x16a2cc52895)) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x16ced229c)) (leaf 0x87))) (.fork (.fork (.fork (leaf 0x18e15c27847) (leaf 0x13c8c8)) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x17627c4e89b) (leaf 0x11d88a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 8 4 (by decide))⟩,(up h 79 [75, 71, 111] (by decide))⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 38 7 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(inc h 23 4 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [11, 15, 75, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(inc h 15 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 48 6 (by decide))⟩,(up h 121 [122, 123, 105] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 61, 93] (by decide)),(inc h 30 6 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(inc h 12 5 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(prev h 26 6 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(inc h 19 5 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(inc h 53 7 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 99] (by decide)),(pinD h 35 1 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 4 1 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0xc9d8c240)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x13666527e)) (leaf 0x2023846f8a1))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xff5f725e)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x17e6f52a6)) (leaf 0x19222424809)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0xe3dc037e)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x148860)) (leaf 0x1da394668ad))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x117e2826c)) (leaf 0x1ae354698c3)) (.fork (leaf 0x15a2744888d) (leaf 0x1ba354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0xd8daa248)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0xf21642b855) (leaf 0x1438d6)) (leaf 0x3d8770e81ce38863066))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x10ae0e41a)) (leaf 0x1ce324638c3)) (.fork (leaf 0xfe1ec3986b) (leaf 0xbe15c27847)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0xf0dda256)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x168eca29a)) (leaf 0x1ee3cc738d7))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0x13b846)) (leaf 0x1c23646a899)) (.fork (leaf 0x1b22644b889) (leaf 0xb9d6c236))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 7 3 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 38 3 (by decide))⟩,(up h 112 [111, 128, 80] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(inc h 22 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(prev h 14 6 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(inc h 29 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 11 5 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 42 1 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(prev h 25 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(inc h 18 4 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 52 6 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 2 6 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0xd1d9c244)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x13b66f4dc)) (leaf 0x1e639c718a3))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x131832)) (leaf 0x2023045f8b9)) (.fork (.fork (leaf 0xf21dc39857) (leaf 0x18bf102ae)) (leaf 0x1422741081d)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0xe95cb252)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x15eeb656a)) (leaf 0x3e87b0f41e638869072))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x11fe38270)) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1a625449883) (leaf 0xb1d5c2b6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0xdf5b724c)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x14c69128a)) (leaf 0x3e8760eb1c43285506a))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x110e1a432)) (leaf 0x1a2334658c5)) (.fork (leaf 0x18622c41803) (leaf 0x1ba3544e895)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xf8dea25a)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x172ede2a0)) (leaf 0x6a054))) (.fork (.fork (.fork (leaf 0xd613c2580b) (leaf 0x12f65727a)) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1762744d81b) (leaf 0xc2d7e23c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 9 5 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(prev h 39 6 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩,⟨⟨(up h 59 [60, 57, 43] (by decide)),(inc h 62 6 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(inc h 16 3 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(prev h 49 7 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 31 7 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(inc h 13 4 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 44 5 (by decide))⟩,(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(prev h 27 5 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(inc h 20 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(inc h 55 5 (by decide))⟩,(filled h 41 (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 36 3 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 5 3 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0xc7d8830e)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0xae15429843) (leaf 0x1346614c0)) (leaf 0x1be36c6b89f))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x12f82e)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x1e61ec3b873) (leaf 0x17aeee2a4)) (leaf 0x18620c21803)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0xe2dbe37a)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1478de)) (leaf 0x1da3ac668ad))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1368bc)) (leaf 0x1e2344668c9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x17e2ec578ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x124818)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x141e7c284)) (leaf 0x3d8770e81ce31853066))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x109e0c264)) (leaf 0x1ca354648c5)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xf61cc1d833)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0xeedd63aa)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xe21a432829) (leaf 0x165ec4298)) (leaf 0x1ea3945a875))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x125643484)) (leaf 0x1c23646b8d5)) (.fork (leaf 0x13e2644b893) (leaf 0xb7d68236))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(prev h 6 6 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 37 6 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 57 [59, 61, 121] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(prev h 14 4 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 41 5 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(inc h 25 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(prev h 17 7 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 51 7 (by decide))⟩,(up h 122 [114, 90, 58] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 33 4 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 2 2 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x122814)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0xba1642a815) (leaf 0x13a66d4d8)) (leaf 0x1d639c718c3))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1035ff260)) (leaf 0x17e2ec5789f)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x1887092ac)) (leaf 0x13a26c0e81b)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0xe7dc8250)) (leaf 0x17e2bc5588f)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x15deb4294)) (leaf 0x3e87b0f31c434859072))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x11de34270)) (leaf 0x1e635c698c3)) (.fork (leaf 0x1a228448889) (leaf 0x1de3ac738e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0xdd5b324a)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x14968b288)) (leaf 0x1de3ac5586b))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x10fe18268)) (leaf 0x1d63346588b)) (.fork (leaf 0x2022043c841) (leaf 0x1ba3344e88d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x12d8aa)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x16fed829e)) (leaf 0x5b036))) (.fork (.fork (.fork (leaf 0xb613c25843) (leaf 0x12d653278)) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1b62744d893) (leaf 0xc0d7a2f2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(prev h 39 4 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(inc h 23 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(inc h 15 7 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 49 5 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 31 3 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 12 7 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 43 6 (by decide))⟩,(up h 117 [119, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(inc h 27 3 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 54 6 (by decide))⟩,(filled h 26 (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 35 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 4 6 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0xcbd9031e)) (leaf 0x1be2844f897)) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1376674cc)) (leaf 0x1ce394718a3))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1005f93f0)) (leaf 0x1822f45a89d)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x181efc2a8)) (leaf 0xba1540e815)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1288a0)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x157ea8290)) (leaf 0x1e23bc738af))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1378be)) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x19a2744680d) (leaf 0x1ba36c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x12589a)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x145e84286)) (leaf 0x1d239c728a9))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x10ce12422)) (leaf 0x1a232462889)) (.fork (leaf 0xf61cc3585b) (leaf 0x20238440861)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x12c828)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x14e86c)) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0x12964b276)) (leaf 0x1f23646a859)) (.fork (leaf 0x1b22844c889) (leaf 0xbcd722e2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(prev h 7 7 (by decide))⟩,(up h 79 [80, 75, 111] (by decide))⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 38 5 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(prev h 22 7 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [10, 14, 42, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 47 7 (by decide))⟩,(up h 119 [120, 115, 87] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 42 6 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(prev h 26 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 53 0 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 34 5 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 3 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x123816)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1418d2)) (leaf 0x3d0760e51c431052064))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x105e04406)) (leaf 0x388690ca18c31061842)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x2b5)) (leaf 0x7e0dc17827)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0xeb5cf252)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x161ebc576)) (leaf 0x1ea3cc728d5))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x121e3c272)) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x16a2744a893) (leaf 0x11a804))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0xe05b924c)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x14d69328a)) (leaf 0x3e8770ec1d63886506a))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x11361f26a)) (leaf 0x1da374668c5)) (.fork (leaf 0x15224444809) (leaf 0x1ba36c4e89b)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0xfadee25c)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x1518f2)) (leaf 0x610a212422843084))) (.fork (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x13165b27a)) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x17627c4d88b) (leaf 0xc4581300))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 40 1 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(prev h 24 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(start h 2 (by decide))⟩,(cycle h [19, 23, 27, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(inc h 16 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 50 6 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 32 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(inc h 13 6 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 44 7 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 28 3 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(inc h 21 3 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 56 1 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 36 7 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 5 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0xc758723e)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0x1a214427811) (leaf 0x133e604be)) (leaf 0x1c237c6b89f))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xfcdf225c)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x1528f4)) (leaf 0x12620c09803)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xe25bd24e)) (leaf 0x1d62bc558a3)) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x150e9a28c)) (leaf 0x1da3ac728ad))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x11562326a)) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x13623445883) (leaf 0x1622bc568ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0xd5da4346)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1428d4)) (leaf 0x1ee3a4738c7))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x10960b264)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0x1ee1dc2b837) (leaf 0x63e)) (leaf 0x7e0ec1b833)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xee5d5254)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x1656c3298)) (leaf 0x1fa3d46a8b5))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x124e42274)) (leaf 0x1b235c4b857)) (.fork (leaf 0x1aa2d44e895) (leaf 0xb6d66234))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 6 5 (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 37 5 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(inc h 21 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(inc h 14 3 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 45 7 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 28 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(prev h 10 6 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 115 [116, 123, 99] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(inc h 25 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(up h 59 [43, 27, 123] (by decide)),(finish h)⟩,(cycle h [25, 27, 29, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 17 6 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 51 6 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 33 3 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 1 7 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0xced96242)) (leaf 0x1be2fc4f88f)) (.fork (.fork (leaf 0xba1642a845) (leaf 0x1408d0)) (leaf 0x1e6394718a3))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x102dfe260)) (leaf 0x1822fc5d8af)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x15687c)) (leaf 0x4207c0e81b)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0xe75c7250)) (leaf 0x17e2c45788f)) (.fork (.fork (leaf 0xe619431823) (leaf 0x14a864)) (leaf 0x1e638c69873))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x138840)) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1a224446889) (leaf 0x1d239c728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0xdcdb224a)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x148689288)) (leaf 0x1da3ac6586b))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x134838)) (leaf 0x1d636c668cb)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x2023fc4087f)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0xf5de4258)) (leaf 0x1ea2d452895)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x14f8ee)) (leaf 0x5602c))) (.fork (.fork (.fork (leaf 0xb212422809) (leaf 0x12c651278)) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x13e2744d81b) (leaf 0xbfd782ee))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 8 6 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(inc h 23 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [13, 14, 15, 16] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(inc h 15 6 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 121 [113, 105, 57] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(inc h 12 6 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 43 4 (by decide))⟩,(up h 117 [118, 101, 53] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(inc h 19 7 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 54 1 (by decide))⟩,(filled h 21 (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 35 4 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 4 4 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0xcad8e240)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0xe615429813) (leaf 0x136e664ca)) (leaf 0x1e639c728e3))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xffdf825e)) (leaf 0x1fa2f45d8b5)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1548f8)) (leaf 0x13a2340e80d)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0xe45c1380)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x156ea6290)) (leaf 0x1e23bc758e7))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x118e2a26c)) (leaf 0x1ae35469893)) (.fork (leaf 0x19a2b44888d) (leaf 0x1ea3946a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0xd9dac248)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x145683286)) (leaf 0x1f23a4738e5))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x10c611266)) (leaf 0x1ce35c638c3)) (.fork (leaf 0xfe1ec3583b) (leaf 0xea1cc2a853)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0xf1ddc256)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x1696cb29a)) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0x128649276)) (leaf 0x1b235464859)) (.fork (leaf 0x1b22644a889) (leaf 0xbbd702de))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 7 5 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 38 4 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(inc h 22 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [6, 14, 70, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(prev h 14 7 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 47 5 (by decide))⟩,(up h 119 [120, 117, 115] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(inc h 29 7 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 11 7 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 42 5 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 26 3 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(inc h 18 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 52 7 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 34 3 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 3 3 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0xd259d338)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x13be704de)) (leaf 0x1e63ac718a3))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x105603262)) (leaf 0x1a631461883)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x18ff1862e)) (leaf 0xda19416825)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0xea5cd252)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0xd219422825) (leaf 0x1616bb296)) (leaf 0x1f23d4798b5))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1398c2)) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x16a2644a893) (leaf 0xb2d5e2ba))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0xdfdb824c)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x14ce9228a)) (leaf 0x3b8760eb1c43285506a))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x111e1c436)) (leaf 0x1da3346588d)) (.fork (leaf 0x18624c41803) (leaf 0x1be35c4f897)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x12e82c)) (leaf 0x1822e45a839)) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x173ee02a0)) (leaf 0x79072))) (.fork (.fork (.fork (leaf 0xde13c2380f) (leaf 0x13065927a)) (leaf 0x1ba36c6689d)) (.fork (leaf 0x17627c4d893) (leaf 0xc357f2fc))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(prev h 9 6 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 39 7 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(inc h 24 3 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(prev h 63 7 (by decide))⟩,(cycle h [18, 22, 50, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(inc h 16 5 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 50 5 (by decide))⟩,(up h 122 [121, 124, 90] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(pinD h 32 1 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 0 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(inc h 13 5 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 44 6 (by decide))⟩,(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(prev h 27 7 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(inc h 55 7 (by decide))⟩,(filled h 56 (by decide))⟩⟩,⟨⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 36 5 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 5 4 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x120810)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xae15429813) (leaf 0x134e624c2)) (leaf 0x1be36c4f85f))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xfedf625e)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x1e61ec39863) (leaf 0x1538f6)) (leaf 0x1322240c809)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0xe35bf37c)) (leaf 0x1d62bc5588b)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x153ea028e)) (leaf 0x1e23b4728cd))) (.fork (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x11762726c)) (leaf 0x1a233448851)) (.fork (leaf 0x19a2744688b) (leaf 0x17a2ec5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0xd7da8248)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xc21642b855) (leaf 0x142e7e284)) (leaf 0x3b8740e71c431853066))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x10a60d264)) (leaf 0x1aa33462845)) (.fork (leaf 0xfa1ec3583b) (leaf 0x20230440841)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x12b8a6)) (leaf 0x1822c457831)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x14d86a)) (leaf 0x1f23dc798e7))) (.fork (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0x126645274)) (leaf 0x1f23646b8d5)) (.fork (leaf 0x13225c4a889) (leaf 0xb8d6a236))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 37 7 (by decide))⟩,(up h 111 [109, 79, 47] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(inc h 22 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(prev h 14 5 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 46 6 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 61] (by decide)),(inc h 29 4 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 11 3 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 41 7 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 25 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 123 [124, 121, 115] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 95] (by decide)),(inc h 33 6 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 2 4 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0xd0d9a244)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x13ae6e4da)) (leaf 0x1d639c71863))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x103e00260)) (leaf 0x17e2ec5783f)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x15787e)) (leaf 0x13e26c0f81b)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x129822)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0xda19431845) (leaf 0x15e6b5568)) (leaf 0x3e87b0f41e634859072))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x11ee36270)) (leaf 0x1e636c698c3)) (.fork (leaf 0x340580a012223846010) (leaf 0xb0d5a2b2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x12681c)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x149e8c516)) (leaf 0x1d632c5586b))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x110619430)) (leaf 0x1d636c6588b)) (.fork (leaf 0x12622c41803) (leaf 0x17e2bc4f88f)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0xf7de825a)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x150870)) (leaf 0x6604c))) (.fork (.fork (.fork (leaf 0xd616c2784b) (leaf 0x13d84a)) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1b62744d88b) (leaf 0x11e80c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(inc h 9 3 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 39 5 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(inc h 23 7 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [13, 15, 77, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(prev h 49 6 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 31 5 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 43 7 (by decide))⟩,(up h 117 [101, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(prev h 27 4 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(inc h 20 4 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 55 0 (by decide))⟩,(filled h 37 (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 5 0 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x121892)) (leaf 0x1be2fc5089f)) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x137e684ce)) (leaf 0x1d6394718c3))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1308b0)) (leaf 0x1fa2f45a8ad)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1558fa)) (leaf 0x7e0dc0f817)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xe65c5250)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1498e2)) (leaf 0x1de3ac7386f))) (.fork (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x11ae2e26e)) (leaf 0x1b635469853)) (.fork (leaf 0x15e27c4788b) (leaf 0x1ba36c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0xdbdb024a)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x146685286)) (leaf 0x1e23a4738a9))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x10d613424)) (leaf 0x1b234464889)) (.fork (leaf 0xf61cc2d83b) (leaf 0xf61cc35863)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0xf3de0258)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x16bed029c)) (leaf 0x85))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0x12a64d276)) (leaf 0x1b634c4d85b)) (.fork (leaf 0x13e2744d893) (leaf 0xbdd742e6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 79 [80, 95, 111] (by decide))⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 38 6 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [11, 15, 27, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 15 4 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 119 [117, 115, 55] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 61] (by decide)),(inc h 30 4 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(inc h 12 4 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 42 7 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(prev h 26 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(inc h 19 3 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 53 5 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 34 7 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 3 7 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0xd45a1246)) (leaf 0x14227448821)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x13e675282)) (leaf 0x3b0740e51c431052064))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x106e06262)) (leaf 0x1ca324628c3)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x2b9)) (leaf 0x7a0ec1682b)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x12a8a4)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x1626bd578)) (leaf 0x1ea3cc6a8b5))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x122e3e272)) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1aa2d44a893) (leaf 0xb4d62234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0xe0dba24c)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x14685c)) (leaf 0x1e23b4758e5))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x113e2043e)) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x15226444809) (leaf 0x1be36c4f89b)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xfb5ef3dc)) (leaf 0x17e2ec4d83b)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x176ee65ca)) (leaf 0x640a813024043084))) (.fork (.fork (.fork (leaf 0xe214427849) (leaf 0x132e5e27c)) (leaf 0x1fa3746689d)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x11f80e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 10 3 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 40 5 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 24 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(start h 4 (by decide))⟩,(cycle h [21, 22, 29, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 50 7 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 32 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(inc h 13 7 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 118 [117, 120, 114] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 28 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(prev h 21 4 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 56 6 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 37 3 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 6 0 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0xc6d8623e)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x133e6027c)) (leaf 0x1c237c6d89f))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xfc5f13e0)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0xf61d439863) (leaf 0x152874)) (leaf 0x11620c05803)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x12789e)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x15069928c)) (leaf 0x1da3ac728cd))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x114e22442)) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x11e23445883) (leaf 0x1de39c578a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0xd5da4246)) (leaf 0x16629451883)) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x142854)) (leaf 0x3d0760e81ca388620a4))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x108e0a264)) (leaf 0x1ca354628c3)) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x2bf)) (leaf 0x1622bc1882f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0xeddd4254)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x164ec2298)) (leaf 0x1fa3d4728b5))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x13a8c4)) (leaf 0x1b235c63857)) (.fork (leaf 0x1aa2d44c895) (leaf 0xb6565234))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 6 4 (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 37 5 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(prev h 21 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 57 [58, 61, 49] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 45 6 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(prev h 28 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 10 6 (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 41 0 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 25 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(start h 7 (by decide))⟩,(cycle h [23, 24, 87, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(inc h 17 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 51 5 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 1 6 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0xce595242)) (leaf 0x1be2fc4f897)) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x140850)) (leaf 0x1e6394718c3))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1025fd3f8)) (leaf 0x17a2b44e83d)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x185703604)) (leaf 0xee15c1b817)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0xe6dc638a)) (leaf 0x1622bc558a7)) (.fork (.fork (leaf 0xe619431843) (leaf 0x15b6af292)) (leaf 0x1ee3cc69873))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x11c63126e)) (leaf 0x1b635c698c3)) (.fork (leaf 0x14224446889) (leaf 0x1ee3cc6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0xdc5b1360)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x1448d8)) (leaf 0x1d239c54869))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x10e615428)) (leaf 0x1d6334658c3)) (.fork (leaf 0x1021fc3783f) (leaf 0x2023f44087d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0xf55e3258)) (leaf 0x1722d452895)) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x14f86e)) (leaf 0x4f01e))) (.fork (.fork (.fork (leaf 0xb212423809) (leaf 0x12be50278)) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1b627c4e89b) (leaf 0xbf57723a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 8 5 (by decide))⟩,(up h 79 [75, 95, 111] (by decide))⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(prev h 23 4 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(prev h 60 7 (by decide))⟩,(cycle h [11, 27, 43, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(prev h 15 5 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 48 7 (by decide))⟩,(up h 121 [123, 105, 57] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(inc h 30 7 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(prev h 12 5 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(prev h 26 7 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(inc h 19 6 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 54 0 (by decide))⟩,(filled h 14 (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 35 3 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 4 3 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0xca58d240)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xe615429843) (leaf 0x136e6627e)) (leaf 0x1d639c728e3))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xff5f73ec)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x154878)) (leaf 0x7a0b40e80d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0xe45c124e)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x1488e0)) (leaf 0x1fa3b4668ad))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x11862926c)) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x19a2744888d) (leaf 0x1da394668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0xd95ab248)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x144e82286)) (leaf 0x1e23a4738e5))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1338b6)) (leaf 0x1ce35c648c7)) (.fork (leaf 0xfe1ec3983b) (leaf 0xb215c2a853)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xf15db256)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x168eca592)) (leaf 0x2023e46c8b9))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x13b8c6)) (leaf 0x1c23646a859)) (.fork (leaf 0x1422644a889) (leaf 0xba56d236))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 7 4 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 38 4 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(prev h 22 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [6, 14, 22, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(inc h 14 7 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(inc h 29 6 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(inc h 11 6 (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 42 4 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(inc h 18 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 52 6 (by decide))⟩,(up h 124 [128, 108, 92] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 2 7 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0xd1d9c336)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x13be70280)) (leaf 0x1e63ac718c3))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1318b2)) (leaf 0x3045f0bc1702c050040)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x18c7112ae)) (leaf 0x14227c1081f)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xe9dcc252)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0xda1a432845) (leaf 0x14b866)) (leaf 0x3e87b0f41e6388690b2))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x139842)) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xb255d2b8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xdf5b736c)) (leaf 0x1d62bc568ab)) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x14c691520)) (leaf 0x3e8770ec1d63285506a))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x11161b434)) (leaf 0x19a32c6288d)) (.fork (leaf 0x14624c41803) (leaf 0x1ea3545a895)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0xf95eb25a)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x1736df2a0)) (leaf 0x72064))) (.fork (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x12fe5827a)) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1b62744d81b) (leaf 0xc357f23c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(prev h 9 5 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 39 7 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [15, 16, 79, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(inc h 16 4 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 50 0 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(pinD h 32 0 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 0 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(prev h 13 4 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 44 5 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(prev h 27 6 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(inc h 20 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 55 6 (by decide))⟩,(filled h 49 (by decide))⟩⟩,⟨⟨⟨(up h 39 [37, 35, 7] (by decide)),(inc h 36 4 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 5 4 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0xc8589310)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x134e6227c)) (leaf 0x1fe37c6d89f))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xfe5f525e)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0xf61cc31853) (leaf 0x153876)) (leaf 0x12222408809)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0xe35bf24e)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x15369f28e)) (leaf 0x1da3ac6686d))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x116e2626c)) (leaf 0x1a233464851)) (.fork (leaf 0x15a2744688b) (leaf 0x1de3ac578ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x124898)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x14267d284)) (leaf 0x3d8740e71c431853066))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x109e0c416)) (leaf 0x1ca354668c5)) (.fork (leaf 0xfa1ec3983b) (leaf 0x17e2ec1f83b)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x12b826)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x165ec4586)) (leaf 0x1ea3545a875))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x125e44274)) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1ae27c4b893) (leaf 0xb8569236))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(prev h 6 7 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 37 7 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(inc h 22 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 57 [61, 49, 41] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(inc h 14 5 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 46 5 (by decide))⟩,(up h 118 [117, 102, 54] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(inc h 29 3 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 41 6 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(prev h 25 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(prev h 51 7 (by decide))⟩,(up h 122 [106, 90, 58] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 33 5 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 2 3 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x122894)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x13ae6e280)) (leaf 0x1d639c718a3))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1035ff3fc)) (leaf 0x1fe2fc5d8af)) (.fork (.fork (leaf 0xf21d432855) (leaf 0x188f0a2ac)) (leaf 0x7e0ec0f81b)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0xe7dc838e)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x15e6b5294)) (leaf 0x3e87a0f31c434859072))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x11e635270)) (leaf 0x1e635c69893)) (.fork (leaf 0x1a22c448889) (leaf 0x1ee3cc738e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0xdd5b3364)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x149e8c288)) (leaf 0x1d638c6586b))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x110619268)) (leaf 0x1d636c658c3)) (.fork (leaf 0x20220438861) (leaf 0x1da3345688d)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0xf75e725a)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x1706d929e)) (leaf 0x5d03a))) (.fork (.fork (.fork (leaf 0xd613c25843) (leaf 0x12de54278)) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1762744d88b) (leaf 0xc157b2f4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 39 5 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(prev h 23 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [13, 15, 29, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(prev h 15 7 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 49 6 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 31 4 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(prev h 12 7 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 43 7 (by decide))⟩,(up h 117 [113, 101, 53] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(inc h 27 4 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(inc h 20 3 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 54 7 (by decide))⟩,(filled h 28 (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 35 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 4 7 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x121812)) (leaf 0x1be2844f88f)) (.fork (.fork (leaf 0xb615c29813) (leaf 0x137e6827e)) (leaf 0x1e63ac728e3))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x130830)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x15587a)) (leaf 0x13a2540e815)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0xe5dc4250)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x149862)) (leaf 0x1de3ac738af))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x11a62d26e)) (leaf 0x1b635469893)) (.fork (leaf 0x19a2b44680d) (leaf 0x1da3ac668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0xdb5af24a)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0xf21642b849) (leaf 0x145e84506)) (leaf 0x1d239c72869))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x10d613266)) (leaf 0x1b232462889)) (.fork (leaf 0xf61cc3583b) (leaf 0xea1cc32863)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x12c8a8)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x14e8ec)) (leaf 0x5))) (.fork (.fork (.fork (leaf 0xae13c24847) (leaf 0x129e4c276)) (leaf 0x1b23544c859)) (.fork (leaf 0x1b22e44c889) (leaf 0xbd5732e4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 79 [80, 71, 111] (by decide))⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 38 6 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(inc h 15 3 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 119 [117, 115, 87] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(inc h 30 3 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 12 3 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 42 6 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(inc h 26 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 53 1 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 34 6 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 3 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x123896)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x13de74282)) (leaf 0x3d0740e51c431052064))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x106605262)) (leaf 0x19a324628c3)) (.fork (.fork (leaf 0xee1cc33857) (leaf 0x2b7)) (leaf 0x620bc1682b)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x12a824)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1626bd296)) (leaf 0x1ea3cc728b5))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x12263d272)) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1aa2744a893) (leaf 0xb4561234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0xe05b9370)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x14d693524)) (leaf 0x3e8770ec1d6388650aa))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x113e2026a)) (leaf 0x1da3346288d)) (.fork (leaf 0x19224444809) (leaf 0x17e2ec4f89b)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xfb5ef25c)) (leaf 0x1f22e45a839)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x176ee62a2)) (leaf 0x2402803004003004))) (.fork (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x13e84c)) (leaf 0x1ba3546689d)) (.fork (leaf 0x1b627c4d88b) (leaf 0xc4d82302))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 40 4 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 24 5 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩,⟨⟨(up h 59 [57, 51, 43] (by decide)),(start h 3 (by decide))⟩,(cycle h [21, 22, 23, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 50 7 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(inc h 32 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(prev h 13 6 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 44 7 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 28 4 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(inc h 21 4 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 56 6 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 5 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0xc758730c)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x13466127c)) (leaf 0x1fe37c6d8d7))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xfcdf23e2)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x17a6ed2a4)) (leaf 0x14620c11803)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0xe2dbe24e)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x14785e)) (leaf 0x1fa3b4758cd))) (.fork (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x13683c)) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x15623445883) (leaf 0x1da3ac568ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0xd65a5348)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x14167b284)) (leaf 0x3d8770e71c431853066))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x10960b414)) (leaf 0x1ca334648c5)) (.fork (leaf 0x1021e434839) (leaf 0xee1cc1b833)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0xee5d53a8)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0xe21a432849) (leaf 0x1656c3584)) (leaf 0x1ea3946a8b5))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x125643274)) (leaf 0x1ae34c63857)) (.fork (leaf 0x16a2744a815) (leaf 0x11b806))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(prev h 6 5 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 37 6 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(prev h 21 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(inc h 14 4 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 13] (by decide)),(pinD h 29 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(prev h 10 7 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 41 4 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(prev h 25 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(prev h 17 6 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(prev h 51 6 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 33 4 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 2 0 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0xcf597242)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0xea1742c855) (leaf 0x13a66d280)) (leaf 0x1e63ac738e3))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x102dfe3fa)) (leaf 0x1822fc5789f)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x1568fc)) (leaf 0x7a0ec0e81b)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0xe75c738c)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x14a8e4)) (leaf 0x1e634c59873))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1388c0)) (leaf 0x1b635c69893)) (.fork (leaf 0x16228448889) (leaf 0x1da3ac728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0xdcdb2362)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x148e8a288)) (leaf 0x1da3ac5586b))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1348b8)) (leaf 0x1b63346588b)) (.fork (leaf 0x2022043e861) (leaf 0x17a2b44e88d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x12d82a)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x16f6d729e)) (leaf 0x5a034))) (.fork (.fork (.fork (leaf 0xb214424809) (leaf 0x12ce52278)) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1762744d893) (leaf 0xc05792f0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 8 7 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(inc h 39 4 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(prev h 23 5 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [13, 14, 29, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(prev h 15 6 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 121 [105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(prev h 12 6 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 43 5 (by decide))⟩,(up h 117 [118, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 54 5 (by decide))⟩,(filled h 25 (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 35 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 4 5 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0xcb58f240)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0xb615c29843) (leaf 0x13766727e)) (leaf 0x1ce394718c3))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xffdf83ee)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1816fb2a8)) (leaf 0xbe13c0f80f)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x128820)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x1021842e859) (leaf 0x1576a7290)) (leaf 0x1e23bc758af))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x13783e)) (leaf 0x1b6354698c3)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1ee39c6b8c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x12581a)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0xc21642b849) (leaf 0x145683504)) (leaf 0x1d239c728c9))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x10ce12266)) (leaf 0x1d232463889)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xee1cc2b853)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0xf25dd256)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0x1696cb594)) (leaf 0x2023fc6f8bf))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x128e4a276)) (leaf 0x1f23646a899)) (.fork (leaf 0x1722844c889) (leaf 0xbc5712e0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 7 6 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 38 5 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(prev h 22 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [7, 15, 39, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 47 6 (by decide))⟩,(up h 119 [120, 117, 87] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 42 5 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(inc h 26 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(inc h 18 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(prev h 52 7 (by decide))⟩,(up h 127 [128, 111, 95] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 34 4 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 3 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0xd2d9e33a)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x141852)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x105e04262)) (leaf 0x1a632c61883)) (.fork (.fork (leaf 0xfe1dc39857) (leaf 0x2b3)) (leaf 0x15a29416825)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0xeadce252)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x161ebc296)) (leaf 0x1fa3d4798b5))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x12163b272)) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1aa2644a893) (leaf 0xb355f2bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0xdfdb836e)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x14ce92522)) (leaf 0x3e8770ec1d63885506a))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1358ba)) (leaf 0x1da344668c5)) (.fork (leaf 0x18628c41803) (leaf 0x14227c4e89b)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x12e8ac)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x151872)) (leaf 0x2102202402803004))) (.fork (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x130e5a27a)) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1b627c4d893) (leaf 0xc3d802fe))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(prev h 9 7 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 40 0 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(inc h 24 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨⟨(up h 59 [57, 63, 43] (by decide)),(start h 1 (by decide))⟩,(cycle h [18, 22, 82, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(inc h 16 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 50 6 (by decide))⟩,(up h 122 [121, 126, 90] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 32 3 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 0 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(prev h 13 5 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 44 6 (by decide))⟩,(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 56 0 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 36 6 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 5 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x120890)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x13f8ce)) (leaf 0x1fe37c6b89f))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xfedf63ea)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0x17def42a6)) (leaf 0x15222414809)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0xe3dc024e)) (leaf 0x1d62bc5582b)) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x1546a128e)) (leaf 0x1fa3b4728cd))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x11762744c)) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x19a2b44688b) (leaf 0x1ea3cc5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0xd85a9248)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x142e7e4fa)) (leaf 0x3d8770e81ce38853066))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x10a60d418)) (leaf 0x1ca33462845)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xea1942a845)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0xf05d9256)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x1686c929a)) (leaf 0x1fe3dc798e7))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0x126e46274)) (leaf 0x1b235c6a899)) (.fork (leaf 0x1422644b889) (leaf 0xb956b236))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(prev h 22 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(inc h 14 6 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 46 7 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(prev h 29 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(inc h 11 4 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 41 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(prev h 25 6 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(inc h 18 3 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 52 5 (by decide))⟩,(up h 123 [121, 127, 115] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 33 7 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 2 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0xd159b244)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x13b66f280)) (leaf 0x1e639c718c3))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x103e003fe)) (leaf 0x1fe2fc5789f)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x1578fe)) (leaf 0xf616c1d81b)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1298a2)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0xea19431825) (leaf 0x15eeb6294)) (leaf 0x3e87b0f41e638859072))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x11f637270)) (leaf 0x1e636c69893)) (.fork (leaf 0x16625449883) (leaf 0xb155b2b4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xdedb624c)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xc21742d855) (leaf 0x14585a)) (leaf 0x3e8770eb1c43285506a))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x110e1a268)) (leaf 0x1d636c6584b)) (.fork (leaf 0x14622c41803) (leaf 0x17a2d44e895)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xf85e925a)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x1508f0)) (leaf 0x6704e))) (.fork (.fork (.fork (leaf 0xb613c2580b) (leaf 0x13d8ca)) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x11e88c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 9 4 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 39 6 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(prev h 23 7 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [13, 29, 45, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(inc h 49 7 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 31 6 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 13 3 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 44 0 (by decide))⟩,(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(inc h 27 5 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(inc h 20 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 55 1 (by decide))⟩,(filled h 38 (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 5 1 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0xcd593242)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0xe615c29843) (leaf 0x13866927e)) (leaf 0x1d6394718a3))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x101dfc260)) (leaf 0x1fa2f45a89d)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x184f022aa)) (leaf 0xbe15c0f817)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0xe65c5388)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xd619431843) (leaf 0x15a6ad292)) (leaf 0x1de3ac5786f))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x11b62f26e)) (leaf 0x1e6354698c3)) (.fork (leaf 0x15e27c4780f) (leaf 0x1ea3cc6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0xdbdb035e)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x146685508)) (leaf 0x1f23a4738a9))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x10de14266)) (leaf 0x1d236464889)) (.fork (leaf 0xf61ac2d83b) (leaf 0x2023c440871)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xf45e1258)) (leaf 0x17a2d4598a5)) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x16c6d129c)) (leaf 0x7))) (.fork (.fork (.fork (leaf 0xce15c27847) (leaf 0x13c848)) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x13e2744d88b) (leaf 0x11d80a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 8 3 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 38 7 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(inc h 23 3 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [11, 15, 43, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(prev h 15 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 48 5 (by decide))⟩,(up h 119 [117, 87, 55] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(inc h 30 5 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(prev h 12 4 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 42 7 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 26 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(inc h 19 4 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 53 6 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 51] (by decide)),(pinD h 35 0 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 4 0 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0xd4da2246)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x13ee76282)) (leaf 0x3d0760e81ca38852064))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x107607262)) (leaf 0x1aa334628c3)) (.fork (.fork (leaf 0xee1cc2b837) (leaf 0x2bb)) (leaf 0xf61ac1d82b)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0xecdd2254)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x14c868)) (leaf 0x1ea3cc6a875))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x12363f272)) (leaf 0x1be3646b897)) (.fork (leaf 0x16a2744c895) (leaf 0xb5563234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xe0dba372)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x1468dc)) (leaf 0x1e23b4758cd))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x11462126a)) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x19226444809) (leaf 0x17a2d4568a5)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xfbdf025c)) (leaf 0x1762cc4d83b)) (.fork (.fork (leaf 0xf61dc3a873) (leaf 0x1776e72a2)) (leaf 0x3f07c0f01c030040))) (.fork (.fork (.fork (leaf 0x1a214427849) (leaf 0x13365f27c)) (leaf 0x1ba3344e85d)) (.fork (leaf 0x17627c4d81b) (leaf 0x11f88e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(inc h 10 4 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 40 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(inc h 24 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨⟨(up h 59 [57, 43, 27] (by decide)),(start h 5 (by decide))⟩,(cycle h [21, 29, 53, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(inc h 17 3 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 32 7 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(prev h 13 7 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 28 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 21 5 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨⟨(up h 57 [58, 59, 61] (by decide)),(inc h 56 7 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 37 4 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 6 1 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x33b62b2867299d7189c33b4ce983f61bba673cc3f069133960d786ea99c70c5437a4ce18a7e15fa66fc5f507de102a66ecc2d09b6111c2224cdb8dea136c66cc6bd0d55335e22b84ae99ab06bc3a481a899a7094c1278c2499a31adc34986d4999f1bd435a86cd199b1abc37a4ccb8c5e18c46114cc98dea136c3c78c230c5e1ac2663c6eb06b605a409981a4998b0a6c18e4cc38c02181c3804cbf8b9632fa660cc150b6e32fe2e78c26997b115c3188444997712e43c184b29973036c06e8c24996f1b2c35e8318996b0cfc1884cb38442087c6104c158de216cc60a85b699632cd45a24c7198e226fa657cc71137932b663889ba995731c44dc4ca998e226da624cc4911c9329e62488e2994b31244704ca39892237a650cc4911b9311e62388d6993f311c46a4c9d988e234a64dcc4711a1326662388ce988b311445c4c97988a22da64acc451169324e62288b2992331144584c8f98d222a2646cc5310a5322e62988509913314c4274c8798a62132642cc5f1061316662c88209907316440f4c5b98b6204a627cc5b1021318e4018c63189e1fd2640cc630fe131fe371807b051a033263ec21b184131ee25d844b093d31e661583bd0b360eca63bc0d10dc531d64e889d318e707843774c71936630bc4da4c6f9176114445e4b6b8dc603345b580d298db18cc31a8c2298d720a44158bd3878e1b9a625c07d0dd131164568c2d115d311e46584591199315645d87371179314647388e9189b049423a86e49893236461a88da98af0fc405586ea98cf226444b873110d92f4644080c9110531a663488931102220c62e8c6918c2314c4498bd11086214c4328c6918a6317c4498bd1112a21e443d886d10c22144633884098bb215c396885897a3220c44088390e4220ea634cc6917a2314c42a8c61108e317441b8c59104e315c6248c4d18a231546238c4516862d043db4c45988a1f12623cc470fa5315662a87dc98a331443f54c4d989a1fea624cc491015315e62b881897a3314c6308c5f18b2316c434886b10ae21644298843108a20e441d88331042204c5e88c4f18961fcc3fa87ef0fc62f4c3f04bd190061ff43ff80cb17a131a66298c6118be21f443f886d18ca2194429884518cf20c4414871b1055319643688570e522162631cc630fbe30a43f04c6398961f8a5e8c41f0dc5314e4248c331095318662f8c5d1069317e62f8c6118a6313c6258805100e1ffc3f987f50fde1f8c5e887e098c3316c40a4c5f98b2208a62ecc5d18b6315c40b4c5d98b2209262dc80d1862203a62cc81b1856207262bcc4918a62022624cc4d18921fe2626cc51189a1fa2628cc5518a21f6a62acc5518ae2d0459f87b498af31143e14c55988e1f42629cc49189e1fda624cc4d18921f9a626cc51189a1f62628cc5118a62cfc59e87b298a731143e04c51988e1f3a627cc4918961f92624cc4d18921f5a626cc4d189e2cf459d87b0989f31143df4c4d988e1f32625cc490faa312c6268b39166e1eb2626cc450f75312e62387c8989331246258b3b16721eba625cc450f7931263e58c478dbe1f1a622c6db0f71310e0048765001531060048763001530fe0048761001530f6004875f001530ee0048759001530e6004874d001530de0028711000d30d6002870f000d30ce002870d000d30c6002870b000d30be0008709000530b60008707000530ae0008705000530a600087030005309e37086dd0df9309636f86db0df5308e36e86e10df1308636d86df0ded307e36b800a983b1b4c0054c1b8c22002a60cc55f000d305e2ae8006982b156c0034c138ab2001a608c557000d303e29b8002981b14d40014c0b8a62002a604c46b000d301e2348006980b119c0034c0388ca001a600c463000d2ffe230800697fb117c0034bfb88ba001a5fcc45b000d2fde221800297eb0f6c0034bf387b2001a5f8c3d7000d2fbe1ea800697db0f4c0034beb87a2001a5f4c3cf000d2f9e1e6800697cb0ec40014be3875e000a5f0c3ab000d2f7e1d4800697bb0e9c0034bdb874a001a5ecc3a3000d2f5e1d0800697ab0e1c0014bd3870a000a5e8c38300052f3e003838100092f36003837f00092f2e003837d00092f26003837b00092f1e003837900092f16001837700012f0e001837500012f06001837300012efe001837100012ef6001836f00012eee001836d00012ee6004836b00152ede004836900152ed6004836700152ece1b1800897630d1c0044baf852e00225d6c29500112eae0f38004975307940024ba783c600125d2c1d100012e8e0e78008974304440024b9f821e00125cec10d00092e6e0858004973304240024b97820e00125cac10500092e4e0818004972303bc0004b8f81da00025c6c0eb00012e2e0458004971302240024b87810e00125c2c08500092e0e0418004970302040024b7f80fe00125bec05f00012dee02e800096f3016c0024b7780b200125bac05700092dce02a800496e3014c0024b6f80a200125b6c04f00092dae026800496d3012c0024b67805a00025b2c02b00012d8e014800096c3009c0004b5f804a00025aec02300012d6e0028021000d2d66002801f000d2d5e002801d000d2d56002801b000d2d4e0028019000d2d46000801700052d3e000801500052d36000801300052d2e000801100052d26000800f00052d1e000800d0005) (ReplayFast.packedGroup 6 0x1bac0e486e898a71bac0db8d6498c305ac0b48c2098bf12442498c2298d330a41c44c8b891a12146114ba58dce13c43c084ec97232e445d28c20991b166c2cb8c22988b1a0c3108d88988f094412686fe9893288c1028a2498ab178c3ce85de9b7f36fc62a8c49188e325c4648c45191a322c6348c5f18c2314c45488971156215c6328bd110b22264203882a97a320c44228bd110b2215c44c8897107220ec06384170dc52f46429884110a2219c43c8bd1111d322e6458861191e319c43a4c8d991e319c6468879112231a44554c5598a223ca6dfc907120a36fc47a8c5511ed36fe64b88c5193e329c62dcc5111e1325e64b8c5b18b222446df8c8d10f5316e4538c591116220444188a511321ccc44b4c599b7e21dc43a8c651b83322442e4dbf9912322c4314c89991236fc6e08c5918b636f46314dc198d620ba6dfcdab107d36f66de86e30ffe0e7c3fe4dbd8ffa2dcc3ff4dbb934a30e44d34db993be30dc4f04db793da15bc4f74db5950e34fc5444d8795b22d7c56d4d1b9a362c146bf8b029a371bcc68d8b051b0e2c0a68dcd1b0de932165928c41164d36ce5968c43165d32366458867191a36ac63088429917322c6d98c6b190936ce6d5884098a3239c62886eb092a23a26d8c1770dd136be37386bb1b5b113c2744dab9072312c41d4da9912e226421e843b184d369e37685670bea0e342bf4da5986630926d1c1dd03d6074a6d0cabf05962b026cfc3df07160e226cec5a107760eca6cdc3dd07be308a6ccc6e70d7a13aa6cbc6f30c7a1e5431f4d958b621bc26c9c4e70dcd2fee2578bfb096536460398c249b1f25944b384fb0dcd363637a86a90f3e1aba63ec21718f9362e0bf86e89b1319c43c586789b0f0ca46bf86f29b0b0c5c37a4d838dea1b4431386a8974f08fc5d382449b03187430f8c229803126c3724c4d989a11fc3754bf997f230042584d7f8d921b9a5f4c6e308522fa46bec433184d35ee35c86150d6135e604b8099184135de15582a9184135d617482ef0dfd35ce2c5858d184d2fa6371842917d2109a6b8c1a703621d2c2864d6f8b661bc26b6c327053a0c726b5c6390de5349655f865b1581303665f82410baa176c6134d298c5a19ba68ac5d50ba6176c61384cb0e01351634185630ce12d7e34586ec9aaf1bcc16180f7057d2d8608b8cd49a57082c6954b7380921bba5aec43f08821c02677c5af19dd2d8e5b18b5d16e600cc37686e516c2355c37a8b5f1a8a1a2468a84731a521bbc0fc869f19d92d7e6ab8b6100662dcc5b18b5d0dc62d7c37286f5181a11cc37686890dde33b434f828d03f12d7e3718b6f16ba2d7c63b8d2501ad35161ad8d450a2e1baa606c35b0dd60fbc28b846f0a5a1412675c5611845355e01986e50dda2dcc5b18b5d1aae33ac5ae8d5716c22dcc5b186ef05b607e2675c6ef03f21a24239869f19d533fe2d68cfe97ef2c2c1a28b0c99ff15842f04d2787c617aa684c3e90b5e178268dcb03160a346c35f86f09ac3145c2814d579aae1bb46b086ee9aaf1b8c14686ee96c300cc37286ed00622dbc01a8c3116ba2d7c6148b611aae35a43448d091a4e33fc3734be38c5618a46114d5f8c16357a5f2c921126d359e21a84371a7535a606a86e29aaf2d84019803116de00d45ae8b5f18521ba437686e50d12342467e85f50dde355c69f8d2705020f8c6b48d670aca308c5f285e69aaf1bb43718d5701ae073414982890dd611bc1f78cf90a162f8c5fb8c0d184535a660686ec9acf111c3734c0f8b761bc2606cc0d0ac2179a606c6ed181a303c2bf4d65834e1baa6b1c2cf0dfd35861f18d3f050217d468b4d5f8a5e1b626aec4570c8d356e5768c3d15dd35663a281a69aaf1b8c0e280d698332fac60c4d558dd6070c6874d5394c209545314d51957e2b043308663184d353e06b86e296c300cc37286ed0d122d8401986e5006a30c46148d0919fe1b9a681cc270a8a16ea6a4c20b062d3416371871d01a133fe37685f5077e33fa5b0cb5f00621bb469285f500661b945b7803516c22d746828d491a061ba26a6c4730ce9352e5208a4c9a071bac38e816f0dc6340c0d34c3b952230ec5494d43961e350a6a4c031006a1bb40198cf90dc9351e3aa83189a5f0a741894d259a4a1bb46978d189a8b0d6c37583e108de33c261fcc3f1631350e61f8b169a4334843784d418caa194c3804d3f851e1bba69ec3e308193376236845719b934ee36786cd0e0134e62b2857e9a6f34dc2154cff877233fa69bc76d085934d60ec854f0de534ce372849b18021262698c6490f561932697c2810ddd34b61ee83b29a570c9c18a4d2986ba3462693c5f51a123402692c71f0dc5348e26984449a4308e43a7823a9a3f2afc1628ac09a3b1b9425284a90935346e581832f160930fe5898c3f162934662fa83e30c1a345e2b285e29a1716ac6854d1588e61bac28b852907c21412689c3e90815344631386789a1f1bac0b08cf29a1b11cc33d4d058bea341428b8cde9a1716a46114d098a361b9a5f8cbf11806309a683c4af0f0a12c2682c6eb035231dc681c5231a03102c3bb840899ff1b943768cfd088e112c6118c270ac214ec2bf4cfd8dca12643c2849699f70af43a782be983330646134cf98a2e337a67bc54b0d7218e267ac1a90dd5330666086f099e706943754cf18a521412677c5ad1845)) (q (ReplayFast.packedGroup 6 0x36f66de8eab128d36f66488dbd1271324664c8c91124532666288c99121d31466508c5111f9371e09686eb023604c46e386e49b0f30ac04b806702be01826e7c4c902aa373a691c4830c3230b422b84491a4534b62d583b9185613741e58d2c9913147462085f90d261b1436a4c97992e32226d5cc97110e36ac6c3889e9943325c6508c851111356e6ad8d1a9d73356c75c4eb59d6a3ae276dcabb15953b6655e8ac89daf2aec5644ed595462ac2769caa3155d3b4653c8c829d9f29745364ecd94be29aa765ca5d14d53b265208a4e9d8f287c5194ec5944228d2761cc93141531c64c28c709d83258c4ba4dbf9b7e24ba75fcdbf125932264438ca0992f325c644885e992f216c4394cb1963a32c264acb1b1961327e58e8b20994f2c6c5904ebd9d7a245a62dcebd122936fe75e8dbf1231328e65188fe9d7b3af462d8ca7193e325464b88c69d7b328c4814ebb99462402658cb1f196130fe5888c3e9a372c0468d4eb995fe346a6efcafd1bbd3ade57d8dde9ab72b5c6ad4eb595aa356a640cad3190136d65688c80989f2b3c6274c83950a320a635ca8318d530ee5408c3b1b6a2a2a61dcc3b152937365088c759b6e27f2649c9cf1925326e4e68c9a993b272c64e4db9938e32926dbcca91b6e36e44e28c7513a936e66dc89e29b6f36dc4f84c71932a31c2657c993195d32b64c88cac9b7726346554ca99d6632a46dd898b1b9a266a6ddcdbb13513ace4bc8eb192d23abe4aa8ead92863aae49a8dbd923e32464858c9998a223e2650c89d1b5531466c38c511942326445f889b1921314662888ea9b0f2214642c85b10dd321e3f78c869b671fb46434cb1996236cc6428b2a9b6736cc5994cb19962361c6428b289b0f36cc5984d5b9ab62bac6c38ae09ab7356c57a4c8199022ba46c38ade9903356c5794c4f989e2b9c6c38adc989f356c5784c83990636d45474c8398762a62635cc6b1b6a2a32635cc3b152d324e6498c6b18ea2772635cdb913d5324e6db89f89937326c6498c7513b5324e6dc89e8993736dc4fb4c9d993a326c63a89d8993736e44f34c9d9b6e27d2652cca5193a31d44eb4c9d9b722792652cdb713e531c66388ca51b9a268a652cdbb136132be6578ca51b9a2682652cdbb135d32b66568ca51b9a267a652cdbb135932ae6558ca51b9a2672652cdbb1355328e6518ca5192a230c64e4ca398a223ba6d5cdab1946326c64988c09b5731444764c87990e36ac6358c83189e32046de4ea988a61b9a753c6250892136c71e4d158bb23452752c6eb0246314a751cc2b076e0eca750cc410da9368e6178da29d3f30ac046807500c1367661583dd1b3934ae37a820b064e34ac3a4831a9d3b34ac37a4d9f9852367a74dcc2b00f201826bdcd7b0de9357e6158067041a0182621cc431abd3a666158d2c98f731ec3724e978dea088c65a4e958dea1aec31186aa997b30b465e4e93913210e444b4e918806135463c4e8f8bc21df42f44e8d8dce13c43b984ee9d171bd418d8749062934166828d6899f733ec3794cdd8c623372744c3190de93a1e18886f49d0b0c6c37a4e8389da1b9a61ccc390a653a0625086e49cff08d43784e7d985e14e273dc63b0de539e662083609cef141c3754e758a061baa739c5b90de139c62da86f09cdf30bc0e94e6d8b6e1bc2735cc31075939a62c386ec9ccf16143764e6585721bca731cc2d01e1398611986f09cbf08dc3784e5d84721bc272dc23d0de1396611d86f09caf30ac0304e55985200ba729c2c10de5394615b86f29c9f0aec3794e4d857e1bca725cc350225392661e82fc9c8f050c3724e45827a1b92721c1390dc9390609f86e49c7f05043724e3d985a111271dc1790dd138e60bd86e89c6f05f43744e358c7a1bca719c63f0de538c624e86e49c5f127c3724e2d8afa1bb2715c4990dc938a632086f29c4f15fc3764e2598821b52711c5830dd9388635786f49c3f310c36c4e1d8d521bd270dc5090dd5386627486e69c2f18dc3794e158d621bd2709c6ad0de9384635586f49c1f033c3714e0d819a1b8a705c3130de938260d586ea9c0f06b43754cd599aa1baa702cc2b0765380e21786e29c03142c3754dff8a0a1baa62ec5010dd5370662183649bbb00ec376839b0dc9325664a8ddd1142319c44b8899114610e43718883110e21c46e0885718ae216262cc857080221626eecddd18b2220c4408c5d18b222046ee8dff1b8221cc42d8c871b5631ac6418c4f1b7a32043f687150fdd3176436887118ba37026ffc857012a21626fec1c5036137ee37585030f12141a6fcc6e7078a1af422884e89bef04ec3724df583d607c46104df3814e028c6104df18a260f142074def8bbe1e642f24ded9236130c48e4cf799ee1bca6f5c2a1184137a6621835506c9379e06986e29bcb17442eb870096ef1bbc0fb81f903b62ddc6124de38d36378633b879b0cdd36f66de880098b331644454d1b9a362c226efcd1b160d377662c888c98d731ac4164dab9b5620f26edc6e900f6072c6d84dd98b021bb26ebcae30d3a2b926eac5f519fe17842b38c229ba70e642c24dd18ade07b42f04dcf89a2056c6138c37184937364cc8c65132d372e4b9895312b5372629485009b8f14442814dc581520d740d84dc38d6e1ad43804c638b9a17243804c8f85f6046c1724bd188f212046114c658a5a) (ReplayFast.packedGroup 6 0x36cc75e4db7990e36cc7ad8db7147531d66438db318e936f66438db31b7a25ea648cdb3190e324264ccdb3190e3262650cdb3190e328264bcdb3190e325a75acdd71d69356e6eb8d5a9d73375c75c4c819bae32026dacdd71b693d767ae8ed49da73d747694c6b9f7a31aa641cfbd14f6320a802cf5d153d400e7ae8aa0a0030f9c1f58c229a6b17f47124c85990a34d43784fff8a263fa25b8cdf716e238fa7fec129025630826e4cdc90dd53fee05680af1bd53fe63758e070e5e33927fbc6f118463f9429f8d6e9feb0f7c2468f149fe704cc09a8c209fe3372c4a089489fdf13e427b8c269fdb1b8c1468de718ee01dc0218c209fd71b940db81231bed3fa629484890a193f9e73887911cd93f962cf85a118453f8e37180931bcd3f86378820719a634827cbc5f11f2d3f7e375811d18a53f7644c8439112d36ae3788a451aa636aa7edc6151dfe38ca7ecc6eb025a3f5e0e18e069fab146c7154fd38dd607140488e089fa3321c6d98c991bda2f927e7c5f107da17827e6c61b1c293f2e37581b7024633927e4c5671f8f17bc2f04fc589ae1ba40b181c319c93f0e50b8fc193f6280a6dfca2d13f63aca7ddcc3f1d6e350c7dd4f4b8d123d2a7dcc281040e08fa7dfc6830cf13afe6d98ebf1f7e24246378fb91b7d3efe62d8dbe98df3dcc47a4f5d953618b454e4db3917636cc45d88bd1eba31bc3734f5d81f21b926d9c6f31d5222f2643c6ed190e0e646d94f5b9eb61bc47ae86ec9f7b29fc7c68a7c9f772c8c6584fb999463af279ccf390de13ede09182f705c93ed61fd839d1e153ece6f688f69f631bc41e185db1b292d8e01e8b631ca92eb613c827b0dfd3bde0a38ef6975f2ebc5d682449e2f3dd478b8c249f5f34fc30482489f5b0fec1ce8c689f5714ec2a88e7c982330443274fa984ea09b27d3c09f013a17827d2c3f707f6308a7d1c043006e39527d0c43307263cec7cfc76f08193e7621a84370e013e6e37685890cfe39a27ccc6f1190a3e5e1e28d6e9f2b1dc46074d0d8d1234327c9c6e50d22113c67e4ea18d0e3a82609cdd91826389a7c8c399072e39547c7c1210dc9300e70c8c031d053d06373851b1e813e362ff86ec9f1712ec22a84b097fb2ff42584f5380da3d4a608cc110c8d3e261988f87863e0c727c2cba118493e0e0ff8c249f030cf418e4c7b8dca12ec2258c7b0ed63a027bfc2e70dfd3d4637581c31ea13df625d8c269ef72b145638d1f15662ad27bccab51585339e1958ce69b572924633ca5514cd325e64b8c671b553d5e0db8f570dcd3dde37281171edd3dd6378806904a634827b9c91b029e24727b8ca6104c2298a7b7c6e5184a3ba401c8e46981311543278c09096d3db65548ab49ed71b8c03d8e0c9ed3329c64a4f679236134448e4be798e609227b2c6331ec92fae5f58be71cd92fbe6078bef1add3d9629f8e7c9ec707bc0f48c209ec305740af8c209ebf246c264891c9ebb270469a89c29eb7270464289c29eb31bcc30d8683089a33da7abc44f0dc93d5652c8a689ea7018c72b4f51825a33ca77cc0451df13d3e0e28d0e9e9b11246114f4b97a219c27a4c77f18013d1e0e286e29e8b07bc0f48c609e871a24239869b0ce5388e6ec87911c453d062258e189e471bb41c98dd91e462f7c3b784109e7f0ee47024c059ad630147144f3d8dd633cc39e8e0897c30e546ec8be11801340e37686830a962f6e7138bdb1cd133063788cc1197e0f0c6814f3b872610cc2084f39997e309c2a28e729e6f1bcc34186131e0d3cd61768c8e9e671bc42a586c71add3cc617982e49e5f17ec1cb8f2a9e5b10cc5f84f2b878a146c2054f2988e6123c62986e49e4f1bac0da81bf19a93c9637180a9038a38326bfc6cb1afe1bc2791cbdf17b61032790c431077e103a783c6f31dfe3c1a78fce87067e1ba271dce3b0e7238e278ecc231e2631a2770c1611dc13c6e33f86789e331444237850c9dfb0c9c77e4e478dca391439a8e469e2f1bc40eb824f1cb53c561c68c689e27121c2418c229e23047c6104f0f850a024c1364f0d88f611dc6114f0b871e31a2784c6f1077a1b1c7844ee787fa144c21883bf0bea103a6f9cdf31dcd3c26378854b19a13c1e3798e291c66151c2268c269e0b185c30c8c229e07150473e4bf58de20f0c7418bf51cd93b8604e8ee09e030cfc1a28e1c9dff195c32c8c269ac304b408d86e5189a35826c5c6bb1c2139de63281c31ced38de3748e370e46362a77ecd7f1c213bee23e86850cf537ae14f8dea9ddb1bc47768ee900d2348277cc0370136046472a4ef781ee38fa77ace7502c21ba2779c6f5067e3a1c778c16702ca3082777c1d51cdd3bb60a3814b19a53bae0808e629c87390c39d8df69dd3051c0a58c249dcf0a141364ee5854a3b8e193831c9dc3070c0db8117036135fe6bf832f0de53b7e37a86b90c36384276ec6230c4a308a68dc5f70dd932162a686ec99a31bc42f78d6e988317cc620851d19a13aae5238a569d5b291c5294eaf944e28ea759c9ff142536e64ff8a189b7736ec6dc4cab92d625ea654c94512ad32964a2895c9923324449b4c5198a2244a758c8fb122531d6628890c9b9b23ec4864db79b6e37345144db79b6e31d450a4db79b6e3ac46528ca9139136de6db8a009d633ac46558eb3131d3ac66de8eb112f936f66de8eaf12d936f66de8ead12b1))) (q (q (ReplayFast.packedGroup 6 0x2892889c3ed18d944462b28fc6a21f3d1c79e510d8d360b5433b510b9afe0c9c710510980f60a1411f4ebd931243444c34f5d9eba3af488389109d7b3af44945107923624743a18908a20b28e451b820f0b3a1bc2881cabf20522b02880c6e70d76386287fc3eb1e2943f637384d70d7a0f1475485131c3143ee1f48c789c2f1bcc227854b1c2e1e946b54bdd97ba309a87ccd7f0602388287bc26d04ee09c437f50f58aca184c34d86830cf538ce0938fa29cf71bcc73d87931c6543ce26c86e6a1e30fd41fc8c22a1df05340a486fea1db0eec70250eb8cf21e1c33750e98dc60a145b550af8dce1af428d84db215d3186630909b1cc53dce47b8eb10dca24944938f7312123732873c6eb013a06dc6acc6eb1ab233d26b1cc8d1ac54396105907d1ac61bc27a7cf4f0dd5438e29f8c8d1cf943861748f30a1bf332470e4d078d36341a5b9c39f16e61b8a852c20f0b321bc25f6cbed214943760548ff50dc53b06760895312bd436e1ad8d771d0d436684d83271d15324e37986bb1ad52fb62068bed08153f4e0b08fd2993b02748678e74a0071b8c4408c59192d35c66b88e749907320c8014ed399063b4a656ccad1939316e62d89289ebb3af44955003a0063d727add003155930ee61d8a6514e5326e64d8f5b1926283286bcc9b1411401664d8a06987730ec8024c6b94ee31aa854c0ad2151435662b83e50dc5434e62b84010dc5434629086e6a19f315c1ff86e2a1472f1c85150878aa2421a842cbc3210943365df8bbb0ada41ba865c69b0c4e3432864cdf5184237ac7774fdb9fb61bca7ffc3e11ffd2fd65fa86e69c570a0469f828d21861b8a859c5fb2165380637585291c013ed62388fb49def3bdc3724fcd9f9a1bd27d1c08f1f453d5e0db81bb1eae38aa7c7c5130dd6148428d8f8f19e93d962b18f649e5312247944ee186ba3b8278fc4d70dea136478f4dd39ba61bb27fac5691fe9367e1ce8d9ea04b16b4812502985a640a2863c29f041207546d1505fa0be1baa7f3cfe70de143160af80ad04363a6a711ce230dd93ac66d98eb0a18717c41f185e4a18315b42b58c22a17f1b4470a4d698dc635a43958e0ea17b152c3418e26a177342463650b98d7a384a85bc4d71c2142d637a835b1c1542ce1e290b18a961b1c2de50af888e38626d7c6e7078a146c6d750ad94ea31aa66dc6f50c6a336a855c62d0c4e382a5fdc69b17f5428e85186f29cab011472a50a9815e3082853c3970dd942966098c26a1473bfc2268e7aa1431b941c58c509feb0e747fa509f9822309a84ec6f506ba361274cc3bb1d3138963628e249f0305847c0509b85460a9461050998142029461050979b0236227decfbd1da542262b286eca107420c84486fea12b32646488be51ee624226a7c6e31bce1c5c6a7509394ce37468028a71187541ae8358dd0a123039c21c86e29c7738ec374508f881e1d9c2084f7d897e3df2846c5f50dd9422e44c889701ce3f743715079a0fa17842f89078a113288c8408a24a10f3c1429e8e7ca10b36042a18e7ca107289451182010ddd420610186eea0fb167483e507f98aa41f610586f0a0f715ac62f507984161bc283bd02319d7159c6754e898dea382c3ab8e88a0eb10142018be2a0e71244315866e9aff35fc3735071823a0484610506f8d36322c3374bab97563092836c95b12dd3f5637283971fa940861f99020a0d717bc37650698bd21de42ef4f978d7a3e5a833c6f30d7638a2832c5a30b4e308a7bfc2eb1efd418e67f8c22a0c3082c19f8d6ca0bf381c3938cf2a0bb05840b18e1ca0b7169482cc6091bdd34de69b86e29ddf07741048eeea0af146c8285055814a39527e3c5991f8d414e6108d791ca931a6238838b18d141462fa83970819413e2cc8d638be217826cfc4711b3d33c667886ea9b432afc5608da11ac541364b28fef12cd412e37281b71c8941260ab81590dfd3aa675484510dc940a61688c250cc240a2823d0031555411603d903aa08714543478e24a08310142018c22a07f1bc40eb8e5ea07b38343928e0ea07709143a88242990b3214376503983b6309272fc6f11cb61c6472f4be78aaa2f9a81bc6510f06192a751c07b048934160208d0497d71bc45f58ea2a06b144c1e2840aa0670104612503189ae1af4359502f89ae1b9a816c6bd1c3140ae03d86e8a05330c461350278aaa39f2812c6231e05408e1f790218bea1782781c5611e05407e34d901d8aca343280ccc6520321ba280dc46f19e1406603d8db0a02f0ff43714cf9872e33e260bc6150da21aca5edc6e51c823aa607c8ea90de540468088b6b174e3092734ce6917b6305a80ac6ed0a961a0c7348d03182f305c613501382c61ba2808c6e301b601c46f3500f85ce3cc2806c6f502c232d27d4c207013a0a047d4500b923624740aa815b18494026146807b047d35f62188d7c973737dc5cd8e44a00f17d42f14ed581be038437f4c518dca113c3428e2a9e3314a478c4d5f80f2357a697c6f5064e34ba75dc3e5081d313e0908df69cc31bc473087531cfd33c61fe8cf09ce330d46134f998de21af47cc4f958de23e547384ed18dd60fbc6fd4e0187c238027decfbd1da1375e6eb8c4e98773ef461d4db39b663aea6ddcf5b1b7532767ad8c9c99373d6c64d4ec39eb63b0a62dcdb318b5328e6d98ca2990f321c6d98c509d7b) (ReplayFast.packedGroup 6 0x1bba711c1b3037a381a8dbd12b0dd61bd48db81610dd146de37a91b70b3a1bb471185650bf644ac16c82df05b61ba437383c51ed2388c8db859d0dda15948104f6998a635946aa8f4f21a21b8c5c983e31ed2179c8cb8e8904162f7c6bf8c149fd703d47f54bdf883635f420e8bfaa36f44ac8db86e897270fb41c6840aa36f1bac16c82db2019388e89586eb0dea388c0b086e89c470b6c8c686e89f37191c6398e6e9ed312146b14d4397ee350c7b44c1d9966368a75bceb71a8545f607a90a8a3630c7c19186fe981735fc3638e64a1fb163c30490c2a2570fbc89586e70d7a1bb42fd85131d420f1426b82d905aa16642b285eb174a386487e84891cea14340db8c1f1816465c8d88c1b0a8a45f460e8f9b0e0143f689585990dda17ec2b285eb21fa1b9c28984d7078a1af416a82df0912388c2868c651cea34fc2fd8399236e105420e86e3172601ec3744e239bee1a241cb8c131c4610545ef919096f739bc5bd8c20a31f463c62c90949fa3463c62c8fd0a20b44147574ec9a20a3b226a5d1051a95321e62c8c8698eb316463a4dbd98b2463c6de4c9198b2463c6484c9798b2325a5f2d18f17c93afe8c78ebf127e25425fbcbf7187d350e5fb8d4297e3441451e4e83a31e24f28e0d18f1275472e8828a3e9af7189c3688e151af635fc732512ba256472a8dbc5fb0732102a799c5fb1e6544ae16c82dd05be0b6c87086eea3971ba48e5859d05b20b6c3738f1f0a264034746c59b07de165c62f8e74a397472c3744ba5974a3a328e5c6ef23960b6c16c86f5067e1b9c1e2851322560b7424491b7237e17c41f7856d238245748c28cb71ffe39d470c8e83182a1b8c8b88bf0a36f0be437a833f0dce144c10c918d236e403478f8da3239205940fa8e011de60c8c18f86e3014e01ec6f98c7f175e070437f51cb8dde0b6c16c86f5067e1b9c1e2851305ba0b7c24491cb0dea1b9c1e28513043246348b4900d1e3e368c8e481651c023bcc6bf86e31f46300c70c8e831be646c43768f8d1e71472e2f883ef0bca47042e09185196e39b28e4c6f51d0a1d1c70551c79afa10528e2cc152321470e22a865922a5470680981611bf544ae16c82db091244ac8df91c118e615548db86e8a38344ac3148e7d0a7e1bb28dbc6f5231a0cfc37390130a2646da8dfc5f107de17828dec06f1c1d46ee07a8e62a2572f0c5e290c09d1b3a0c7468d7f225546e62f88c14a36f1bd410c900d2212380437151b581fa398a8d9c3ef0a1946c628985f107de2fc26dbd18f220a31645078db69f772fdc75c8fbaa35f334c37851ad8dea166476f51ab8892324a8d4c6271bc5469e37a86bb216d396689d85991cb1468e2b291a2a34b0a2c6e051a38bde3f1c747907d1d0d468637685651b1142e637a859921712fde5fb86e89b9725846e5519fa322465a8cec6f50c4e38828cdcf130a5214328ccc3270dea35fc77e87ab1c25465e2078769082546560c286e897e3138c6f8840b17b22fc28c9c35d1ce9464670c8bf11d053bae07a8eeaa31f24c480989329fe3254c4af8ff0a31b1bd410c833f22bd34be37a8359042234ba8afc6f522be3a1a8c5c0e91c1d46265ba8c24a30f411c55b51858dea0a748c1c6f5067e3a726a6c6891a9946062448de2a2ff1bcc32b8e289e23049c788517d8be216f2655ccab1b75361e03c820d1b0d45ee37581c521323cf28bccc211af232cc74d5177848e1c8c124517589ae1bac04e8117036e3f12836c1851282259c4a4906ca2e71bac0e280a91e7945c60e28123036e02441ad81b0a05f048c0e2901306be02a48178cf298af0a04377515987de456264ccc590dc622047ee8c989943328462cc85710b2316462b86e2a1e7252c4ad912ca027404c87986ea9a930cfc6a4516f867e082c86c516d8bde3234747512380f6448a8b5d005143545a6193829d1a5e1d1c74251678ac615a461151659842458e03c823ea2c31bcc3418e28a2bf1d6c6c2515d89a613546114ca19942325c7ee8882a2b71bc42f78c0ea2b3145c6ff4fb58ace3ed28abc69b0c2619d28aac56b1df5454e32687970c9d42ee7e790ba989f1b9401b8c4e9e2b0fb478a515183be0d0c804514f8dd6144c6fd514d8dd6135c6fd514b80f6451a8a4cebd12de25fa8a3c23f0ea609028a0d1411c3936ae6d58dd09f2f3e5c378514581ea39925c2ce7f170a396a656c6f1078a450a75ecebd195936ee75e8dba995f3af46574c719d7a31c26dbcebd1b6d414e7b19052a2871bc435e8d6ea2831e3c70a4b938dc602440718de6972b2e545c98e3ea15f1b9c1e290aea27f00e40ad904aa22717d468491130bc139e61928e78a25f1bac1ad912ea27b32cc671513b841e16743784b7b96f62df411f4b8384922e0c11f513999de30b486451378bf60e5c2055135888e2f6a66cc6f50b323362899c3e10a261432898c39d21fd3fbe7f786e6a25f1bac7ec87271ea144b64b8894119513e0e7d2905aa2072afc5608663220531265118a2518923e0a717c6b9182d3a06740876b1c5d44ae7328ea99d521b9a79ccbc9179a3ce2894c4bd0982330a78cc4d71e31449e37481c51c722e5c6d851259dfe154c3285123838a36c2890cb871c71447e0378d4ea23b15942f78e8e98f3137463c511b8cfe1a5c33d511989b61374611511795523de288ac50f0a4a14326b9ca231ae6)) (q (ReplayFast.packedGroup 6 0x457430e91549c0f1bcc703918d237d44ae80981611ce9381e2b286ec97672ecc70385990be244ac37982df05b61ba474690d507de41e47a38ede9d1b2ecc70391110dd9381e16c82db0dd21b9c703859d1d2e40347464e0785b60b7c37a8e070dd241e4377912b0de60b7c16d82d905ba0b543098c8f0dce1b1c1e286e91c0e1bd45d985f10d36343c89586f3091243d43764d0f8dd635647a78d0f201a43440db86e318ca082c79090e1182a10cc6be8eff17f2113420d8d970cca179a83cc3ef07c63d3c3714e0785b20b6c3748e070b3a403474b86e71d1b1bac80985131d192e8e4848ba29c0f1ba486a86f517660b6416d8e070dd6403483c85650dd9381e5d991bf0aca1bb25eccbd9081d2ece5d985991c0e0b6c7c482df0dd244ac379902f22021b8c7a78edea2030f8c8958f8917661ba4703902f05b60b7c6ac86e7078a4344379910105aa0b645d290e721c21bac37986b905be0b6c2cc8f2d0dc63d3c0e28bfd19e53cb637986b90c363cb42a4917f0d0219f46b386b2a05f381c37586e9176640bc37183e31c0e1bac3748bb3205e1b8c16d82df21ce1b9c1e2912b0de61ae479d86ec97671bd410c8bb305b20b6c37483ef201a1baa5d9c6e905be0b6c89586f31f121bd45d986e70d8e0f148738f4f1ab21b8c86890e1086210cc79b86ec976744ac379848921ea1bb2703d12b0de6122487a86ec974731d45d14d9399023eea799c3c51e653e2689586f31f12364c70390a504323b7a703cd9304321bd26c9cf8921aa1b9c6c986e30152453a6a1d1951849364e16c8d93015e1ba46a18f611b461bba6a1d12b0de61b9c3638d4317922f3479b86ec9a873e246a18e071b2602bc5d9912b1fb635f404e90bb21a202746a186e7078a44ac16a82df0de6186c7178ea919ee1bb2717d0d50be2423c37650bb8de6186c37386c7078a435416c82dd05be1a6c88090e11d5210cc2188d7d1dfe42ec340867d1c5e359c328864f1b1a315c6398459067e398c5bd4fdb8de61b9c36383c505be0b6c34d84551fb6113460186671b32144c5fd8c070eda12da5d9c2f70ddd381e17d86ee9b271b9c7c490d50dd6144c2448e749a873e246a186e905b20b6c8064d438dce43548a74cf78d0633da6efcd5b1bbe350a7b8cf71184a298412e8a629c5f164c7174ba397ca3ecc8c74dbf941e281450b8dbe9c3f183c70f51b78a9635ba7c4cf890dd602a404e91b721aa1b9c8958ba297f71b9c226845517f612d46328c071b26381a5d1c6e30de61ae41e28f3b0dd93f6e3798bc7179611347ed50bb8de615248bf4f89a36e135c3734d93a1a2364a8dbd01305b20b6c8db8d7f1d1143868cb86eca36f46dc2ce90e105b60b648db859d1e3e1b9a870d0e10dd546de8db83c50dcd380e3ba8e02a36f1bd48db821921c30b6416d900d0dd13cee2fd86f30c261a0c2a58f3b1ad63c1c26f8f20a33f25944b751b78dea44ac37982d905b61bac37685fb0a9635bc1088f1f0dcd44ae16d912b236e467c8708f890be2166485d91b71f121664870919f21aa413c5d1856b0ada446437350bb9e8e2e8c85d8e109e8f166437590131e7a1b9c66d84dd21821ba47478f469f1346dc8cf90e11f122ff62cc8bfc974719ac70850e18d7a1b9a5fec627202638427c4cf890ddd2fe65fc8d93180e2ff27c4d12b05b63e2479e86eb236e467c37386bd0b321ba40e286e30c4e384437391b70dd2189c35e919f21c20d1470a50e1850244ac3758f8905be0b6c6b286e7236e137426d82d905ba43841e286bd03723cf45d18bb30dda17ec7fa8ff72322081c7b44f89a36e166437391b70d7a3e24809919f0c4e38427c4c6ef0dd244ac3758f8901ea35ea7c4c0af05b242a463e8da29af744ac37591b7233e1b9c31383c50d7a02a43718e1119b613746bd82070dda17ec7c44d7ba2561bac16f82db1af6381c0dc91b70c4e1b9c35e919f1c2a0d1470882d905ba438417c8e2305020f1405486e30dda17ec7fa8c591ed246427c4cff51fed3da66238be71ec935ee8db86270dce1af48cf8e151c22137466d912b0dd60b6416f82db05ba0b546478d7b078a02a437180af0d3631947b48c7d040e398c22c8f89078a1af42468bdf0dd93e26257839d17be1bb27b4d12b0dd631948db834505020b6c16f82dd05b20b5464780a90dc602bc34d8da31ed242a46398e6308b23e246458f650dd93e26257839d18463d943764bdf8bf63fda7b4cb7b047e05cc7314d7b85b20b546bd508fa11e10441cc8df6a33f44ac375919f02c21ba28cfc2db2256467c37391b71ed20b7c62982df05b6359486883c50d7a16642f886e91aaa3d3c83086e3182a0f8c74790c3081e19b45ef519f9ed246dc86a91110dd93da689586eb1ed205843744f69843246dc89582df05b63da462986ed0dd217ec16d86e7078a1af416f8d6521a23d3c83086e31fea340462c83930b320f8c60a919e9ed31ba434d82db05be0b7416c912b0dd646dc7b486270dce0f1435e86ed0bf63e2419f8e2320c20c7419190dd18b23e6c359869b236e3da489586eb0bf61af41e290dd18b20b7416c86271f363f9c19f82df05b61b4437785fb01521b8c87082f91b461bfc8548259185a40ec7fb8c4b1b393e6e3518f9b1fc9316626d84dd1fed3e6e61684571f3642a28c8cff52231388e71186ea9f0f0ccc7c34f6985ee) (q (ReplayFast.packedGroup 6 0x30cc6b951d9997e133c63151d78cf219cc2468c6c996317ec6564bf797ee32c28eac5650ce5334629f8cd0a367144c8d951d387fa2fa28e8c38d1e09303e63985c304912fbe5f78e69181d412612e904898d7299c63551cf9d461b8a6aac6eb215235528e6c68d0ca638a279cc6eb0246439a8cfd0d7143530d661a8d729d3f059c74f4c1d9aee3072781cf051e06308a751c33f1d4532566118f051ad711246b54ca7994e3252768c6eb09ae144c7685163867e458a7b3cf67233d2ebe1c68c229d9313142638700a06b17ec1c69034993f325c6e6512d945e3a0a7ebc6eb022e3f5a824c26104b24122836c9fb1b713ace1058c4704892fc652d8a689b7336e45f88a0f1d65456e2f7915b1ce71dcc7394f6792a61ba47b3906d2259330e1f7856d0ad6429a85dd0bb1235363e4b289671b1e13d46614c9ba0e23352630cb51169a3182871c561178a438a817cbbb205d421e5df8bc3210d31c66388c9a9d8731c47614bf797ee327a653cbf7194d472e8e58ec89d07472c5254c5b98b63a0a7aecf5d1d0532be4c18caea383249c8e04dbb868a1ba28bccf6122f131663c78c58a1b3436437a50dba1b61bd277ad0131de936766ce86eaa36f46dc3784dc99b921baa83cd0d320f145c60b09170a2d345a437a4d499a921bd289fd13f0dc944c624391309e330ff478c4fd39fa61baa851cbcb214542165df90849e673ccc3784f158ace3c52886cb5f22193d962cf8f64a39347246dd4d058dc603746824e2d8bf640d41c6915ca37b2fe45624dbd9b7a36ea5fccbf9157d42463719091237943ce4a990f29ccf399c3cd8e2c9be70fa41f68c22994b0c9c7444be98c1242ba753c4571d4d380e3718d7d1c062fa270fc52f1c3d30fe2fd8687187d2f965f28ca49c031bac0e281611e7947264a08dbc987f147c7124ddf8bde15942f44d278aca18246934eaf8dd60d747574dd79b6a375c6ef4eaf82c245ca633cc6718d5425671f87131c813dce7b991c097e328b45f84d9d87c237225edcee917b542de37a8c6d216d2fd63738c1518b2300c5fa4d358d0e147c69a4f9b9afa366c208506d97ca30dc836900a9f7f159430d8fbe9ca7394c379502f978240ba729ce530e6a393a824d049184943763169180a32735fc1938d6e9dd7045477550018a2640048c94bdf86ba384435e86f49af71bd410c915e9ed319746134c35986a31228bfd17f0dc5369655f8ac11aa20b4c1688da4a2af1a0c8ab503da07a1b8a6a1c96512ce060c6a14b918dea08648c68ef302ce2e42826c6f502c20d748af4f6792a625bc8968f67209946461688e529ecf3d9c5f24c078cba3e725eccbd908152fee33190289b33133461c4b7b81ca1bfa731d0ef1c8d315e2f785650bc13e8e1038c470491400e8018ca11f4621b26c6cc6d19ef322c6f04bab930232ba5bccb79175538be49291c0a2cb19cc3d3866e98fb31f48b250bb9b9e24728b1c22122c53f6e5158bf09e771bd435e84dd1c2145fe0e58c7e97fb434c8884f2d9b9a2f925d2cb81171640ea880c5ef1d1d389e6ee8e26a05f0fa46b14f89949229526cbcbf30b792fe65f58ac0a1c32f944a551c798e6191a7a3cbe5195145561038c5199a636426dfcdbf17e146de35c91b69dfb34ec35951b98a9645827ddd04715f23eea6c8c249048a076c6c84ebd92fe3af2771c1dd047d3d0603d91269f772adc5628db51f75343637a911919b139be0ee8e6ea13f184c7df4c099812427a5f5c2d105a6309260ecc1d184140f603d903c997332e46a74d1d871e347478550af8bde15942f54e8d8d8a1b043804dc98a5237243c68dfea09f1bcc2a586830d8e35aa818c6270da240c26fcc44d0c85441675991049b5f14fc8134d0fa07a1b8a85bc6f50d7a42da895c5650cf536b637386c71b5946564b2919512cd2ece5d982db05be44ac37486f521aa41e2895cbb307de1b9c5d990d505be0b6c89586270dd61ba47a781c519b2404c679512b97660f8c3714bf597ea309a5d9c5f117661b94895851b0dcd44ae8958bb30dca0b6416a86e7078a1af46878daf1bf21bcc732904f17661b948958d0f1b5e0b6416a8df91cca1b9c16e82df05b63a34857912b0c4e2ecc372869b17d634343764e8d8dc616647468dfb015216641428daf0de61b9c35e83c51e8211cc183821906023b8c13691b917ea309c6b8839101863caa746c6271d19413e2cc904f0dca3d04239866b0cca3bf46288bf522a942be5d986e5225642bc2d08fe51e8e367a5f5cbb30dca44ac6878daf05b20b546fc8e650de61b9c35e83c51e8211cc3328f471dfa31445f591549a1f44ac37384dd17661b948578d0f2182413a687c6e722561ba426b86eb20260b7c16d8d0f2256189c37384dd078a2ecc37290af08e63d1c6cf8fe522321bb41cb8e191f56471a687c6e3191f07140548cf29e8f44ac5d986e5215e4302891d1230dd13a3635e8e10a2ab30546134e198dca0e5c3448d32996b086465a50a78dd645748a74d958a963652703c6eb08fa39d2872c21921c93bee3098efaa2571ba489586f50dd6058416d82d91d2e381c85386f30be246342f050a181523d3a703c5650dd9314637284bf07223002853cbb30dca11cc373851b214e3142895c6e90dea2ecc37282d905b611f428b912b1d2e381c5d986e50a2e11f434d86e7078a1b1c22790a11c32) (ReplayFast.packedGroup 6 0x1bba7c2ccd322ed456e8ad86f09c9b39347c28e3e9dfb370c77e4dc78dda09a4132826b0ade371c5c886eb16ca413477986f31e3e0cfc134826517221bac0b08dc716ca15bc8268cad0ade3114379909b03de1bba656c31d04d60c9c37386f10bde166431391a91b12123c7948d5921a20f8c65683c50af6102a78fcf1f0ade09941348b910dd6189c8264f1f9b121a2433f86870dca1bbc0f481ef1ec641c47b08c2d1fbe356479e90cd21a21b9c63285f507c633bc79085eb23c2180c78f8bc31f56437c6138d3b1ace131461c4f1f969e41ba61cc4f318712d3e88c8f3f077210648cb4ef38c364862826c6f5201a0cfc622904d0de52d965c886eb04c61b8c03d8f2516ca09a41358ef3091e396c0f486ee9de71bbc1348b910dc61bac131807b1e4a2d9413281e923523bca5c8c26904ca12245c88b4f201a1b9c78f91e8969f12248d44dc79b8e09945a78269168e3bcc24491a89b8f371c8b18b7f0ddd458e5a78b4704d209947794dc7969e2d1c131826904ca09ac2b78ef3169e2d1c6158b4d0c4e433480f906f0dca16b46e386e31a4e1b9c8b18c7d1b76437a5bfc6eb218a2f4c03c8c2b04c609a4135856f18e607cc7928627203e46a46c4906f0dca123c2d68e7d1ab215e42bd83e316fd2e4631691809de715bc7798b91188a1bca874c6e300f643a28e2c5650dd92f665ec91c49c87390c3724f2d8de6185435d8f06a3e31bac23e91f097472e8c7964e139c261bd26c9cac315ee364a79cc6eb06be3ce2892c4e109be465a7eac6e517a21a247ea4bc9979a2f2434d91249f0b2dc47c24ffd9ffa04dc72a4fd5888e3f527dbc29906be07b47db50ff8ad2317c87f4e5b838a3d8467951d38b1e474a62ecdff0f1a31728d2d1a50ce52de6289840d081e0e4c1df8efe9cbb094c72e4b85970a2de472d522380ce3a7a910c6e3051a383a7fecc211ffa01140a2521f8dea0864826521d96a22d2c659833f047d486e8938c24a4331a0c6c452178246122c3754f2d92121b9447a8ded1e593576315869b1ab9409e2a09026a42b3ed466e8c22a42717d47d05211a0260584666520f8dc6038413f8de6a41b31cc804501d8d36189c80e50f3a1e63af2905cb6f16d2383a816d02d0dcd3c362cc86f103ae3c32904d2090dcd3ebe12781db1f5d412612f90489c6737d47194bdd81fe2f7264ec11b19393e5e37885991f2d48261ad8ed0a40f1bcc1769145a28a1bca902c0671841305e35d85a5182d480e22b8cea9df714942958c62a1ef1bb42a58d398dda1a0c69c4ced99da46963d486709fd71b941768fea9b470aa46d14b7fa1a206dc2054b8997122dfc1224b618dd606dc5b04e559ffa3952803c565200d326e37581b7193536c622c8db09f0f2d645a9807119a6091270dc3c50be2103a785cc231f4a3c2a64ec2ed1ded3bd61e285fb0b79381e5af86891c7d46e68dc86f2a1e732846d989111c5e43ca828c6e508de31ea844cbd300ce3f9a6cbc3c11b2e103a6dec9531b79425684a86e49e131bc42cd8f089b5b1bd46778e10a017402c6f686e49bb71ba407f8dda9e5736ec374807b174d46267238b9b2311360e37a85a51b05349e2fa85a51a4d3c36852824f1cbd39ce6698e5ea22b122488d91150e01371e37581c51ec23cf27dbc2ed1f6d42168b39085184547de37686e723ee18b48fe829d1c2d47de37391f71b8e1b9c0f686ed1ce615bc2f78f0d1d1e47cc37451f78dea16648fd4e179c2e1bca786cdc703da1bb43738e730a2207ac0f8859d0b32165c2cd8f0d0dd247cc77983fd06b637fc8f88bbd23ed371e6e386f50dce16648fd4d61a28e290a89bc3bb226d371e6e38d610dce134c7958dc70dce1ba426b90131b5a0d648c64f2b8be20fbc795838b22ba15ac6b14d619ac247cc3744d619b8e35842ce82190dce134c26a86ed1ceb17bc6758e8e9ac3371c6d6829d0dce144426984d51e3e0d641ad86ed19d645b423d829d07fa37fc37384d309aa47dc1ac8f1e9b8f36b46e3851707de358423e85f1053a0bec73a835b1e6a0b945af908920a1371e6e391f30dd1371e1fe8dc706b61b9c2888e069b8f371c1fe8dad053a11f437385111dea1ba4376920118ad371e1fe8dad053a0bec1ac847d04321b9c2888dc7193a386c77a850d201e1ba46b88c651f0e06d48d2828121ed37a614383391bd1479e28b91e69ac30fbc6b04dad8dce36b426984d50de61a6c77d4dad8de61b9c28883c51b5939be10b8e6ea403166474b51ff9a7e0a2462a4bdd82363ba40a24e339c6630828fac58f23e92f865f086ec98030ce41488dc09a6707f47244e31897e38c2828c6ed226e0e5c82883c11a6630046098bdc9c2f1b1c70b51fd8dea135c66c4e178de61a4470b4efba1823bea8fdc6f509ae477e35e8e12a1231b8c84891de98c303cc07d8c60a3f32e9461251f799d631548b684251e1547d630483fd1bdd39ce1e28cf8997f330465f8e72a3e71b8c02381cb23d9469619b91a4992b1b1c64a51f18a22457473a513d867e44f28f7cccb204d447e37180db223d47b6371828d207947ae140826c9c27384c3d58e109c3739d43bd8e1aa3d3144c8f3c3ef1ce947964b78caea3c718b433751e1872610cc206503587d640d28efc0e9184935ce2fd8d72a3bb2d545a98b571edd476e1ad85990de939be0f48e6e9ae72e4c6464c339892))))) (q (q (q (ReplayFast.packedGroup 6 0x1b442c986b29a7b35f469e506b837a071c37f500d8c5a18548064fc78dea0d646bd51158dea0d647788cb4a14342843754c1b8dea0cec14d8d2a9c331bb42b286e50dda1a2470c4b8ba1aa40843d0900697db15948114be18aca486270cc6ed0bea0e5c70c8be117d92e065c08b8b048938de13e824d22ed3e161038f84972b0f1420a4b9d973a2e5471b518f80e646ba91bd07b1ffe348c91b4c1f8aca427a8aec1dd228d480637a900d0eae351a8b0c6f30c263bfc613854722c138866dd833f1c4138fe65a86f4973b2e745cf8e3ea17f42fc37a4b6789122d9c37990f50dd9329637a833d1a8d38d68b38ef29c5338a43c08e34a047178c3d085e096fb159434191a4a16f2d7c78386ec96cb2d9437a51c38d36470a5b3cb670346066485b8b7d2046135c37350238dea457c19f86e8a16f42dc5b3902305460a948548ca5213630a40d18199219e48042b5915d0dcd48063ad90e51b0a0cfc3744ca58d4e4084376502396ce1bd426b86e6a2ab0a048aa50f99b7643e25b3cb670dc6029485b80a11bd6408c2b286eca33b03dc72850238c5a41ea5b3cfff0dcd383e37386f10b321af45ec50b7a16e1bb283dc4890d3619ba85bd0b704d641ea670c5fb19c141ee83d86eea3171b8c01f918aa1234244707507b891241ec85b8b670ade068c0cc90cf204642dc2b781a30332433c8ce86f1194a17d46848cff0dce135c289919aa0471b8c04880a1204648042b790230dce32948d484d72366307c69a85130c4e17d48c79139199e0e342068c1b2229480637892010dd1467685b919d0ade068c0cc90cf1f8e41ac74b86e8a33b068c0cc90cf233a06640d191a9194946763788bfd18ae3a5c374507ba16e15bc86785f50bc5329665286f4a38b1444373522b8d1248aa662c327198942de86790b70dc602a404886ed200e4714378907b064e1bd437384d70bea33fc2b28d0918be40843d090a51a7e35fc0cf8199032a063c313919d22161ba46dd8f2b00f641348938f870dde3bbc02090991c1e2e345bb909116ea443482b8e3ea0f71bb483d86f51d1215948654e898dde41ec37a90b70dc602a404891c50de2067c0ca90cf031e1b947448c8503aa075c37690990bea408461680f519fe33bc1c690ff1b4e34e45b98b5f1c9a1b9c0388513211a4882744c6e520f61bd485b86e30152433c74490990dda17d42b28cff1a12317c8768b5f05da4692876c565228a1a0c30d869b0cf53a2637791c51dde1bc2810c565204141ee8e286f10346066483d86e8a16f471437881a3033242dc37a83271d1142de78f86e6a0f70c9c105833f063937160ea8e6ea38b471437451a3828e391a8e2c199033e47140ca818f23461b8c6e281a3219e480462b86eca347468c78f86e6a347068c37491a303324632861d08f0dd9468e37491a3034617c40cc90cf2402430c747856d0ad641ec0cc81a32402430c2f890cf083a37c4373507b8dce144c70d915d0a1a1064748907aa4730e3485e51c58dea471426b86e6a38b1bd486791a30be216648e285eb24721b8c37686e7206a42dc6f8841921d948e637a80a917fa1bb291bc4d52181468e04e80910dc6068c0cc90cf0dda444437a91a3067e1ba28dac0f323693aee1e28ebaa32b247448d896512ce465427c8dcea46b3c54677518f8dda16b42d78c8b0b321bc487a86f3231e1ba28c8c6f3064e2fac8c88cfb01ee30928c8c6f303ae4642919c6f1064e3c5a72ec6f100d239726ecc7931bb148c61058cd3049548be2948c6518fe1ba2662c33b198948b66dd86d122bd469e37a8615234d3e4e37283971f254236073908d081937a60e382f91bd136be3148daea45715949154e61817e02e4730522b88fa4692913d22917a2489c2b691a4a45318a42b58678a44f2f445f18676a44b169485f4c7d88e6189c34d867696ff11cc34d867696cb186c5b24fe18de209d47f0503d838a40f290dc58f1bbd2d9635d8b649caf01940358e569f0f36ec7958f872435458e6108deb2375442e8858dbb224532e637181c51971314e375907118a542fe36890bf0f1e38725a3d013036e2d1a6afcd5f219137466e88d5314cd2d1e86984ff19c939fe05980b51cfd2e26371833f00f6072c5d38e0f171230925ecc6f107de17c428983c517b237c2780c33f1e0233bc37a4dc18506370286fc33f1b2132b637280f7028e4252702c3b507923812879cc730c5e438a8c7d20920c21b9c0b08ed0974732845d14fd19fa2463c37251af96b22d4c8528599235e40ea651cc23073a3c726b6d2091ad9359686885131ac9316e62d891b1eba328c47b88f50e822472785cceb1e15424621c9090997f32fc3784e5b9cb61baa72acb4b1ca9324664890f297c32f84372513da27a1bd28f7cbc323dd2fa62c78be89e3f135c7ff4fd5978a3f5287fcbbb21fd353614e862d0d363532826c5a5214a16647c386f09e571b4479550278c2e409a8f3d1e70dd531865a48c60a3d347a437551cda39a1bca658ccb10de136be2c88daea063164c8184d478dea351c7434b658dea38843d18e1098bb31743755223842a488a7a9c22102d6025c7a94c9d993a1b926d1c21f1b453be60f78ef89a6b1adc69a50e3977e438a85fd0bf0de92e465ad8b5920153cfe2d78f3e9e371a5478d508f881e43448474e779dd2425280bc1cb202e39da6e3cdc703da) (ReplayFast.packedGroup 6 0x3c8437692130d3606e46798e2324c2189c7db8dc124ca11640b991c7045208941138c47218a403c6f58d2724be3ee46698c7301ee2e643268eff1ca1471e8e38244a05b0d7c93586e50246396c64786e31c463ce493086271f6e3704932828103da02bc05880ad1bd61a6c807902d218e081c92c90c91e2230b48da80f508b21b9c8f08459030e05cc0ba8b7118a2334c8e351e19ff243440dc8c4723c236ec19a86470dfe31cc9128e36a3c347846188b530dda17d47fa8f2117f61b44696864717ce308a5fdcfa318e619345fd8eff19f5478662886d10c8e171c8a0502d86be49ac372812324ca07b405680af1bd60b9493086f1176632147cb86e6a38f1b448e3824a99af322c66b4e5ba4c2189c0ae815f1cb602bc86491070de1396e72d86e30dce05840af815d202649ac3728f3906be498431381231b82499414081ed1ab243440d981b9205a081c864826d0dda30a492f8f8d04de47841dc921107c61b946dd86d118a203dc5cf86d1086a10dc93486b71d412e7e7cf91c11c822e845cf8153188e339c37f5211a422139460851e1a1a21b9c0f6828106be0f8c103826d1f1a3c840ae86ed23c209bc0af90c924be30a493586e5037206cc93086271f6e37048cb8435086e1a6c82e85a519de115c62192690d423a8282ec6e702c2498431390bf0dce49841408dc10c4e404c0b08e130d6e081c934905ca05b1b9c37281230de21af41e285990be240b46018c151d5235f41f190c2982345042d68cef191632f2621c6e72422310c608864f1ed2370a934cdbb1a76314461e8c470dfe06041668ce69cb71b9c0af815d24d61b9479c812324c20d7c14081ed015235648688e5b1e4a010c93490550dda10e48e085f507c6103272dcdeb1cb643247b98e6e9b830d7c1a081c705f23702935c6ed203a4982934c07b038a010c06c4f2585021b8c03d80431e49496e103828100f2057c8628bd31a02102c371925b0bba499e7c39140a4cb0bb437286ed203a4982931cc650a5233ca670c6ed19d6338461152618dea0cfc90f525f826a2d8a92ec3e30bea178a92dc6e3051a071484c8b6aa4b3058483050e1a1c23ecc75852579a7e0a042f4525586b60a741725107a026058466c86e6a3830e643764ca1994238bc8e091071b99494e37584891b9149464a08ebd12a63d1a8f7cd7f0d7636128a6c3ef2299328e37188811fba31d2762cd0b217d2d5e1408b5703b63e1263ec68918f9327e30185ed0bd53df60a5814722a93c5e37882071e2d3ba6774825704b643ba8ecc5cd1d9247626f2cde51ef93e4e28d8f929e67348c7994c97992e38bc8e09107193d445688a8911238237b447b8c9e98e33afc6548ec11fe231c27c3c6d11f0d321e88a8c869d0728c474151cb9462472a86bd0d7143940168028ec4995f25c46574ebd92e23af262dcc5b129d3d767ae894c99533d744a74ebf9eba3afa7e8cfd119513ac67e8894a994332847584db3994236ca64bcc971d6148de3099236a267134c899512b8c6a44aa5eccbd90dcd43c68788ca29b2b3654378523f83da48fa91dc1ed247544ee2d2913aa0c341848c24cb5996a1bd26eccdd90dd938161fb8e049faf3f5c3754ce199c21bb28c7c5a5231d33161058cc4a0871b0c821503da07a1b8a912d2250de946be2d291ae9987330c3754bbf977e47ba8a0d1410de9338e67186f49b5f158c6d750ff977e43fa7eacbc11fa931860948c609fdf2f1c7f7524f8c1241942f5524d8de23ed46468cd11845409e2b085a3204d36762448d9ca49717b468b52499fca2f7a923c5650bea33bc7474e89836e3a22638cbab18e1491623986890aca19c2921c28d2021445664b8db29aef189c866502d8dce0f148164bd78bea0fbc8114e819d021b9266bccd708ae12dc5eb8c089ccf399c37651638de61a0c649503f8de2093c81f4f119e22458a8bfc6e3008e45fa5d4c1db17520902808c6e90dc601ec0e28f41202140ae37481c5205638e274bc5991d2d2d3e5a78c2296931b8c04881c5223d36563638d94a3df2f1468591ee9ce71bc41058e7296db2db437a4f2d8de61aec30a8f2d184e1e4c8515061a41241825f7cc0517dd3a1637a821906b23a1283ed07d214a1bd284ec6f5043242725a8cb5116922d3437a8d7722293dce6428f96a267120c89950038dca400c7b9524196ce47aa85cc6f523fa1eac85c523f86be3ea27cfcf9f08213aee21a85191d7548f686885111c11391634a867f0cf53fbe5e78fee96db0a9c652523b8ade48643764d6f8de235bc5d94e559af230846fa80371ca942f685e86ec9adf32146b751318ace44c27d6c48d0ada3eb289dd13b0b3248ec8bb4e89824635626f6c9091bda3a22671cd850eba338a684c5f51a1138162d78e0496d32da45b68e4497472e8c654523b849e1bc2876c6e900e62e0471c522189121a6c33d512b890a44aa8d5d1ab0de5423690e8ef09c9b122487a4ec59d8a283c50d4ee3984232cc771521d851a01ec0ee921c9b9b32846e651098432442269cc2b3056a4252799c6f1191a3cca6e9c6f30a8e195c7144dd99bb2374a7b3cf671d79432e8a786e69d1324447174e299c521bca72fc6f1188e397a7a0cf410dd144368608be320f532d61ac8cb4a037406c3754b778d7618547104eef8b3a08647474fd782c23f5a826c1ed0dda3cae3139180a217)) (q (ReplayFast.packedGroup 6 0x10746b152539c360ff49294b8180e62e0471d4ddb9a7e0a0462a4e1b8dde1ba48f9851322fe2d9c86790f90dea1b8c03d81cb051a011c70d918b1712330c8724b898dc60cfc5c48ddb202637ea6a2c61d1a8939de15882ad1ced3b3e5288ecf1d9629646a98a4323b542e6269849123d1357e0398253207539766309232a1f31bbc37484d7091247a45b38f1f22fd3df613a82071efa052c0a390f91cba357a76fc219043a3b7a7c0c35d1f01357e5ab8c249ddb1b947768e46a497180c9254fef92ce3fbc4b24bd996a62d5462450438be6410a5e5c3330639351e316861b1a8d49461de85951fcd3e0614d8f8097cb2f949284bc7978e2f2c7834d6387de31fc6b14bdd97ba309263fc4d3092246ca7e1c0e318ed3e0610883271f013256379854b1929493e2fa8565249d32be2b28bd6a3cf254c4ad91e7195d467e8cf8fc2a3b7280c8ed4e69854637128edd0d723b52e562fd8b9497e72fcc73451e792823d1a6b5c6f30d8e166c6468d811ad53cb61529144979f2f1c5e58bcf1e59432e80990ca9d0718b424782e30cdd3a4e5af82ed1b11445688a8c75921222044368fdd18ea3a4a8a6d14d0dd53f0e7e18e829d033aa474051218dc61ba40379120a39704d462691cb024e479c37251cb8dea04d437584d70dcd372637583fd1b9138e66328e38a1c30cc41908e8a972b144c5ca5121a242353a6b6c20b053a35b474e521788760efc20450518dca14448284e878b3a166474350bb9fa23d1c84590ba9b17362c37a4e098dd6339439f8e08989b313490b86e49d271b8c4408e9321c1312662486eea46b48d48e54ded994237b447b514b83be0d0c146914aa22b242488a51db9d0648d65078a169cb7396c1ad92350de2476c8fd86e6a37f1b8c03d8b6aa46b396c1ad86f50336065c0c8873f16ce48d48df86e318fe47f4146807b0082353c5ec8d5f21721bb26afd0c91abe30ac1068e9b1cae3e1c3738bd30a2638745ad86ed19be33e48e086e505da462270ec6f5184a076c89d8e1d0c6241dc37650b9a46a2f6472d835b0e7e06440cd91bf0dc601ec0cb8b6718fe010437390b9054246d46698c2d1a9e2dcc37a8f1d246a396c1ad873f033646fc371828d00f6065c5b38c7f17b21b9c15091b5185a2dcc37a846f20c632e40ed91c5227646628e2ce5b0e7e066c15091b516ce46fc371807b246a0d6c37a819718fe2dcc6168bd90dce11bc8318cb903ae353c06f920f238a0d341aa8f0d234e481c7278ea9171a3a0489184c3066a3b547bf82f3058e34ca727ce4f066a2ddc81e4e4f9c9e38e278ec6e505da0fbc07a8df71e3a1b8c03d8cb91cc202fc05c81d71cb24662730c6e300f632e40eb8e609e3b144c2fa91c119fe102c1dc8ceb1e39393e7328e4f17623dfa81ecf7f1cc9418e78a906297b3396c1ad86f509ae1b9a8dfce5b06b61bd478f86e69cb72d9c3738e5b202605743a2815f02c21bd485c86f121923c7c8fec6e3008631fa72dce5b0de248d48fe862d1d2e19ac8df51fd8dce48d472d86f123fa2f6414e8e9718ae1bb25ecce5b0de20a7474b833f0dce32dc5b383fd09fa13fc371917f17b20a3403d81c522e240f46d886e516e6341a72dc3ef246a1b9c8c2925916ce396c371828d00f607147068b6b1a9e2dcc376807b09ae2d9c313901d1b0615942448ccf0dca488472281230d0e37f486881b70a1a40ac2958d090bea43fc6dd8e2116ba3044272840ea0570a348159127228e2e1c81c4e5b8dce3c7c8c24f999d52313a831c3ef19f217d41dc9062a46b1b9c91a8f991cb60d7c9308b6724d61b941f790c70246135c2898d711f3249640f6828124c2396c5b3820706be49ac3728627244a48fc28984d7246a49047c686ed07de048c9328c2924be3c949098f210a5244cc8cd8f01077231445a6840aa337144c26b85292266466c6778f0119d63eac7388c509ae33d842448d70969b47045cd52359f3207b472d835f040e49047c682810dda48fc9309259218e49ac37286271f6e434437384d7244a48d45a68079218a496c114838d22ee09146398dbb1aba3c0291ac6e71cb606240c5828116ce3e643769261040e4964313923524c2396c78f86e6a46b1b8c79290e918fe01ec7c390c916e64504616848924693e6637381ed1cb61bc42f892610b3249ac37286270246499426b86bd1f3238445d992549cb70d7c930926b0dca048c79c8e5b191e1b8c8168d5921a21b9c5fa926b0dca048c1af81ed1cb640b47a8869b1ab21b9c6798c6521a2323c3718f3924c2189c7db8281040e496413686ed07c63e347908e4b1b763fd48a085af0b5a335c6774e4ba4d61b94091835f1cb6323c37186ed24c2349c93586e502460d7c8168d5903720a040f6820704da09bc72d8cf31c9641ac8e38dc1218e091403c816d1e22339c92f82cd18a12fd637885990be20f1468086ed0dce1bc41e286bd07260e345fa4e4ba38e37040f6835f050240b43768207218e396c93586e5024633cc64786e324c2349c122807902da3c4492f8c5101ee054c1648e4a9b830a040f6902d06be081c1368f8d0dda431c93586e5024635640dc8e5b1c4637049328229044a089c62390c505e63c442b2925f19a603dc0a982c91c82392472891c1210237628e3d26b0dca048c1af902d1ab2434479c86e71cb6323c37181ed05020f8c103826d1f1a) (ReplayFast.packedGroup 6 0x45c7eb86f519ca05740af8e5523e616bc2d6906ea3e745d437786ed0aca1ba48f985f51d1d39568638e549df32ad48235175a3463f5c37a91750c4e336478c86eb0dd2070c8d181b7022e3fe43778ef91ec207741408fd70dea189c79c91750de21bb480e8565217e47747be8f8501ee364a5accc8b23512d4e5a98b590de201a47f085f51d1d364e7038d88a08f411c6c94f17855e3c5a8d1cfd70dea189c372901f0dd93c2e2d685af22722ef478550bf8dea169431390be9faf3f5c2b286ec9faf3f5c8d18f190dd643ac37281b7022e338c37686e9038605848978ee119aa026404b85ef1d1e426c37986830a9642f45ea8b7c9faf3f5c2b286ec9faf3c643758fd706ba447c67191a306b61bcc30985f11ddd2f565ea8d6a9ddf3a3c2cb859b20dd447e78c86eb1fae0d2c1a98749234643ac37281b7022e338c37786ed223e17bc7778b610132025c8698ddb1dd60cfc3744eeb8dd23bac6bc8ee303ba01cc1248ee9016e391a5b0cf190dd643ac3728b6103861ba2695c6831ad53f5e78c90eb0dca1bac0db8fd70dd1468e37691a30c5a3c643758d2b06b63c9c04c809721362f843794f279e321bac695835b23460c0c1a583530dde18b487586e5022e3c9c5d686f104161b940db8117195a397c73b82ad1ea52eb65f086f29a573c6487586e50dd606dc7eb86e89ea70ac47a98c4f2135468e78c86eb23460d6c6958627175a2f843794bada34634ac18483051e321bac1ae834b06a61bc410590eb0dca06dc08b8ce323ba1bbc5d68cad176e094472f81d521c2434c6bc905b18c203d47bb9233174a02d467382b31c85438678c86eb21d61b945b081c30dd134ae78c86eb23460d6c3788d2b1e321bac37890e123460d6c87582ff0dde2eb4379861317c134ae69586f30c262f825d6c6eb0de2082c37281b7022e47746568bad1e4e052473f8e4703aa02d472e8d78975b1bc4105903f0dca045c0db91dd06960d4c72f8bad188e075477692331a4200dc6309204995b4774378820b0dca0bd4178814d195a34e472392331ce639246ee8d1b190a42047334e7fa3ba1bc41058e7f0dc9468e78c86eb21d61b940db8fd70dd139fe73f91a31ce534e68ee8d391ce543ae87585650dd943ae78c86eb0dd2058489781c321d6338c3768689194e417c1ae8b7e98f30fdc63c4b7f96fe11e46764b7f99da12048b650eba1d618b480f86eca1d743ac37986850c263c6437586e902c244bc5bf50eb9e321bac37886e902c244bc19f8d2b0c4e1a6c87585650dd936161a583251b09447e1ae86092435305e88c8c16994f04b409791a49d730f8c8034f0b895a3c2a640cc811d713e967d28dee9d733ae46534ce38dde47cc3744ced8d121594676510b8d7a189c88c910a9d832a9c76086f29e333c64671911f23a61bb288fc6ef23e61ba273bce770dc93c666718f190c120ff437690071e320ff4671911f0dca1bb46c186e91dc243fc85c924e9e331ba48f986ee9b071bd426b8d82a0ff084483f511fa23e3c6488f86ef0dd2135c28890170dc6011c146807b1a1d3ad675a8eb6a23f447c9158f7b0dd21bd4288916906b6406a8b4c6f50de21bcc10591689ef71bbc8f986e89d833b047bd8db516ae356c5fb4ca796ae329a915d22b0dd931be64b8c6f190d44b6765912d1f7a3d5476b90ad1f75356e6ad8edb208e347c5594eb797ee2b146da8eb69877299c61d4f5b9eb63b62661cf5b1571411e8238ed89d83411c55c4ebf9d7e3b0275acaf71d693ade57b8eb69c5f2be475a4eb995f23ae25abcaf91d6d47662e491d89d8b3b1437a5251a4a21bc2870c20b21c13cfe1f48f3e96b72d6c5ab51338a5244ca6e4cdc90dd5445688a86e298eb31d4371525f83e2497a702c4dd1c093ac66508eb09c4b14543438e249cef075c73b4c87990e38ba6ffc69b091219da88fce4d0dd9379e05e8de6a19f0ff4867911e9e5b3cb437950ff87de144c24990ff095637fa5d7c449175d338e6718e4d0dd9338e67186f319861ba472d86ee9b031bb43798f090de2152c36385ef0d0636046b58bee99c7372467186e923e61bba8fbcef120c1338e37786ed1da21bd46618ce323ee1bc410583ef0a26415c76886f520362e22671c6ed1da21bd41f7914f0dd20cfc26a84d32026144c6618ceb21ca338c6bf8e2d07de453c8098ed119861bd4374833f09a6135467590e519c635fc2fa86e50236144c6b68d5f0de62de45c48cf12262484c7738f131e0a3bfc2a08e7b216e428c2708d7d19be30dc8e08bda96f31bcc26a912516f23e7c8e88e7a9c5b1bc41e28e2d1ae633425c4c6e90dc62e2414681cb00f6462a5c4c6e90dc6011c1468b8899871bbc6618b671b3a1ba48bf85291ffe31fc26a90c11b3e4432661cd9d08fa330c8f490b922b20fbc26a84ab18d24432929c4d522cd367637486ef1b3a2d9c8bf92530de243e437a833f0d3614a42449237236631fc37984d51a5643046944f778dca06dc378820b064e40fc7bb4dc9891237226cecd9d24a61bc487c86f50dd20cfc377917f219e122434d90cb198645946948e9d0de5494e92986f3246e386a929c6ed1c36494c87c86f50dd20cfc90f86e5022e058437783fd0aca17bc62b8ddb18aa3bbc2cd85971702457c62f8353069606448d28b5f1dee37c48ee8d911dd2412c6ee869b20e643c26f8d0351be2))) (q (q (ReplayFast.packedGroup 6 0x17d42b28be10dd20cfc6af8ced1a123f5c8d0869b1aee46a45ac848f090a33fc2d6924721aa41e492b86e3061a45440e2900900f646fc6398db1232234c2676d0970dd20cfc3788be10de60c9c55386ed222e1594537820b1bfe25dc3758acd13f621b46d98d49230636141a98ced054a0a8c34d88f71d0632846548ebf1d8636844bb89fb10da36cc47b8ca119523afc76186f30de21bac60d8ab304160cfc6af8aa70dda29bc6a98a51148a3f7468c8eb91f5e283c8058ea3110232647588dcb175640146a58ecb1f7a3b044a08be49b431b8c1468a0f1d471bc43758c1b1566082c5288977148a0714751909919aa093412881b31b42420c7638ff11a962eac8964fd78aca3f5a5f0c6ed0c262f8288bc6f1212e354c1058a511bfe25dc3758acd148a1b9c4fd86ed10da36cc1ae91170de62a9c1938e69198a2acc34d90ab1bc2123c23988f7194232a475f8ec30dd245cc19f8d5f16b61b8c4408ee520163f747588d552152372c48485f51aca2eac6488941200a280c8ed8dbd1a963d54766906d1da6292452a8c6b230e3b6c83c8a0f1e42440c61a8ac5220a375a88bc6ed0aca184c90c4dd79d5a375c61d9116a12f1bb484b85f50aca408c1f683e91f0231b492290970dda17d42b2902307d20fb47c08c6d22921b8c1468b8b0de2470c37983271bfe1bac37386e9038a380418683091b12468472986ed1f02425c2b286e90bea408c1f483ed18da470c37991a1171645243718dff1c021bac184830d038a0a3437883271aae48c2729c6d123521a6c5ac9121091e2efc2aa8ce5190a15ec328864721a2394c8c884552052010490b8c76a48b491437252318dc6077c03d91bf24613e0684b86ed0bea159481183e907da45244418a6f23862a9c6ff8977159a291437886e713f621b46d98f81121237b46548ebf1d862f8c34d8f1b20de407c914855512a6316c2d188f712821a1c73e8dcd175641a47d58d8f0aee32ac8028a0f192e28946df91051a96476c5248eab222a2fc45e64f81a12e1bb48a48b8b22fe1ba284bc6f123861bcc1938dff0dd61b9c376835d212e34d43748f810da2189c8d4869b091e11cc242848d21421b9468586e31a5a387c645916723ae30bc5df85551f563a4c642857b0aee15e481b86471e5a2ffc60384a7094642a47358d65184e0efc68050979bfe1bac8e186f324c21ba28e1c6ed2386186c5f051c3a3861bb43098de2a3871bb43418dff0de21b9c24686e9238617d42b290972045470e23986e5090a1e2c24786830dd608441ae8eaf0dc6470c375835d194a159462251c38c26427c8e1856322ce366c1dc83cb232e374c9168bc8a32f1b8c6be91971a6e434428c851f0c1e18147fc8d4118ca454c2538e029bff1bc43768dff0de63cac8c0862d23061ba26ffc6831bfd3f6e4368fdb20da422c8e44bc5978a165c83b4dff8c2637fa84bc3e9212d3aae7558dd097e3354c5f851159aa63b3291cc6ed0bf6187430f8c2322ce48e2637c6e31fba2204436894918de44527bccaa9156634947bc4c079afa197c6038d7c97d72fac16782cb16f52dbe5b78e46a44f1a24913519fa33e3e22896d16b22593db61f18c571fea2eea823d047220a3db27f7c3e322212fa61f18be8a293182475c4bcd9f7a2f32896c6f1148a354c8964c97992e2524436895b22923af47f78e14a277076c89d4e2f814a47f2849cf5d1d7d330e1f78c569f13280c7aa8a17215a3f6c7c48cc2a22716648894bbb8d361594817859717753b0655386f3233e280c7aa8a17215a3b048c38aa91db6424c7178a5517ee29245ab8fdb1b6a2f648de4dd597c6378a5ddcbe319ed33b62398cec977b2ef45dd83ed1ba9332e1f68cca9edb3ab47b64ccb87d2332a89bc3e9226d3d1e84c91fc974721b45d14dcd921221b437288f71b9a3d1a85dd099237d36de43686e3110236da661cecd21263ef466151a196be4682651c86d1945422e44c8897211610ec61a51d5891219fc34b91d49f833f0491a4fb39fea3d946114f479e8e3ecc85d4ba38dc622047ee8ba2979b2aa48568ec09df32a9c3798ab31b4a3be2661caa9198543a637181c5015243a285dc86d21763d1a823cac5208d36de7ee8db6a1773d7c7e890bb179a36a2661ccc31eb63ad27b6cc3b1ed938566d48fd0a0cf10c48cb4fd78d4a444a6f6cdb31bd93a5637a85ad1d2945d68ba8fd70dda3c0e34d86f50de6186c35d868321ea44ac2468cef1b5a137488c8f030a821bd437990670d76191470a4c5b98b63fc28bacfd70dea189c8ba8fd70dea47cc78c86eb234606dc08b8cd91f8a2ff437651f39fae1bd431386ef0dd23c6437591f31692468c37886ed038606dc08b8fd70dea361c0398e5519ca02645a990a5235e3d2c7ba8341066a09e413d80b51cc52d4e37486ef0dda47cc78c86eb169215945a94e558dd247cc37886ef23461bb478c86eb1692361c2b28fd70dea05745a98e550b5e16b483751f39fae1bd431391750dde468c37886ed0aca3c6437586e9036e045c7eb86f523e6024404c809721a61b8c82d90210b5e16b47a591dd193a41ba8eed1dd214a434c3768f6f19a6076c0eb8f0d227638dc195832d1a7e0a2c68b90ef1a36391c0598e58a04345d48f990210dd93d2e2d685af0aca1a247a58bd11e1619ea8f9c6ef23461bc437685651e321bac37481c3036e) (ReplayFast.packedGroup 6 0x283c6af8a1720163f6c8e48a4914aa319c641908f1aa22a9c35d86831b163bfc26e91191e4615046fc4d51a30e27ec3768d51186a411a847c35f05da048c1df843120ce423c8be8d649e370f8c90985f50dea35dc8d485651a6a189c2428f1b19de17ac8a08c9f0c161b3469d8d670a32149c8338b4f1f56309c7648c389ea31bac1af8f509f2f1bc47cb853f1a1932864a9886d1942220464c8eb11bd1492637883c50bf631649244ec58dea46a4242848d1d893bd65f382551de93d460f686eb1ea23fec79a4ea7890a3a9a628c28d1e8231425bbc6e3051a01ec0e286f50d7644646118b77199a30b48048f8703ba42ea783d2130de61aec7838bcf192649725e7c6030c16484c5e785f50de61aec6e98f071afa419c7028f9f0a32147c1c68d411cf63d347144e8d8dda41c4781510f8dd643541f1910e9e9b15047a64c638de2318c7464f238dda3c8c6138eff0a8e304c8438baf0c85419e1df9066a17b1bb437986830bea42f42a5838d1ad538fe6559195239141c683886eea1ef1bb42fa86f30de236041c690f698cf29446a98c66a0e341c43738e3f0dd21bb48a686e70dda425c71f85990de641c435e85fb078a42c42a5851307de365c7ac514d8a2612248a68bc59cb646a271fc6ed212e1b9c83890351c7e2f1437686e70dd241c484b903518be0cfc6bd8fc7091237545e08bc309aa40025e2c3ef229e429c26a8bc498bf1bb43798e4d20e138fe37690970dce41c481a86e91c7e317c71f86e906ba463262fccc30b2e166c62f8e5b1ba938fe37690970dce41c481a8d2b0dda425c37986e720e240d471f86e89a571bcc2a58d2b198538fe1ae833f043238fc84e862d247649041188f32a0e31bb484b85fb0dce0f1483886e50a3644dc5c98fd4a0e3425c37386ed20e216648888eaf177a36bc8854eafa22241c437486ed1d5e349c3714f598de61bb47ac85652029444684b90710b321ba4376833f1c56444437686e7212e1ba483891b70de60cfc35e85990dd617ec1e28c3f05da048c6b681ed1add30fe375907106ba1b9c84b86ed0dd2166471591b70de63abc371862704320cfc1f18dc70aca42bc64f8f1b0c1630fc7348ee5215247ac625822b17ce3d9261fc6eb06ba17ec2cc8eaf0dc6189c61f8cb10a7e312c75d8efd09ba2d62888d1111fde2ff41f486e31c0201ec1879209047e43cc5ac4d6f9ade4952625cff52352123c2428d65169d46de2cc833f0bf60f148db8615189635b434185651b11312e2cc8e2b0bf60f148db820b2162095419f903b189641143718c0f179e18542a585fb078a1a0c7b291632356374c6cd8f9b1afa0e348928e99192941c637586e9212e1bb48388be90b1e43f41ad8565205e3f3c73650fda1fa1b8c5c58e0097d341c437486ed212e3abc5f486e2a0e31bac37486e7212e0f14376833f20e20d6c1ae8565205e340c91c8be31e5e43946ed920b0dda425c375907106b60d747b6520b8dc6071403d8f4121da2e9c61291bf0082482c0ce818d1ad22dd47234be386ba0d6c2b2902f067e17ec86a83e307da1b8c5f181c500f60a347a08e93241a41bc5dd8b6b23fa448429f9193184a44f45d49144a4731bb42b2868324723622681c6ed0aca1bcc34192391b1141c637586e9067e1bb484b85fb0dce0f142b290710de61b1c2a586831a06369c6c08d6b1a8e082c6a4822f1c5642c482791b9180a41146078bf318321124371908507c6449487d520da05e0cfc316830b1eda41bc371920d21c545fe86a83e322fd41c619f915f0442087c872907120f139b66d78c8b1ba93f567ea86ec9d1b3a347364fd58dca3f541cb868919c1425e37890970dd22db484b918524121ba43768f310bea1b9c7688f93024641e467f8d2e96db41843794c938bea38142188ceb1f3e11242ba8573192534be2b290f51a12322a8c2c6e9212e1bc48c286ed0aca1bb437390971e6229bc2fa86e91a5e1bc45b68d251e3e3e4c375812320f2388c528820b067e47bc90082ab055245ec371921313f6283c4bb886d1b6625047ae8c6f1b962eac52290931d8640146a58ecb0de241847ec90d11e423cda765c909156641845528d531d963ef476b88811abe40342f18faf2016254c4ad8ba31d7a280c8ed8a171eaa42b480f918711ee2b147ed8c80a30b46143794c81990236ac7bc4e239a5e1ba479886ed0dce3e4c84b8f1f0dd6048c83c85f50aca408a6f4c95b1ecd3c7e72686ec9a5f1ba437690970de20d6c37590611c9a1bca798d0970de21b9c37683590dd23cc43718d2f212e1bc43748f1f1c9a1bb278fd0610de534be8b98f9320c21bca798c6e9212e1bc479886e9212e1b9c6978f1f0dd637a43768ff50de208441ac861b1f261a0c0918e231aea17d4140906120f22f2c19f8bb9176a38dc7598c731896409488c90f51e7e322a5e5cbcb05560aa47d090a922653cc683086f29aeb349c3764bcb824637a40f6821106b22f2c6ba8f310dfe09cc0dc8e789a5f1ba43788211212e0d6437386ed1a5e1bcc3098f930d063ffc37581230bea32d45a8833f055247bc854907924262f1c8b091339aca3c827ffcfff2266494c9104bcb86422f2a7d0c6f30bea0cfc7d091ef1e0d38662398e189f273e4c3724dff991643d284bc6ed212e1b9434484730aca4692689c3b91a25425e3789097041637fc37586ed222e)) (q (ReplayFast.packedGroup 6 0x1a6c84f86e91b0e0cfc105835b22e231ec7fa86e29d4f1bd47818ea70d7633bc17690250a823f3432286431d5237dc2fa8e269fd737747f590c898f71bd40b08e890132436a828d17120a138c61ca8e30989b17bc1de85bca0a3414404881c502c23d3c91e8c4d18f5381635e83c31c0a493260bc6e3182e02440e28fd3243a331c7f680bb22f144062cc9100a2571bd48ef84dd1ce9477e37a859923bd38ce0488fcb02ba38ca7facff50d0644ac9234ea78dea189c35d8ea70dea44646d64c17838a38ba813d027182d3146374816104160cfc62850718c5a189c37a816123053cee79d86f498a331443744d859b0a1bd25f6c5f517d9379625e84c11bc93cee2d08f3aa1671bbc37390b320e2404c8b9848923d145ce8b9907102c21ba28b9d173206a1bd43739031216540d681a86e72166144c838901307de37ea81ad0b3206a0fbc83881930dce144c8b990130dda3fa43748e2f02c2441c7b086f519b2383c3168dc4a06b1b9c8b986ed216641c481a90130dda1bcc2a583ef0a263fa485e8d2b0d0635ac8d68edf1c56473c3744e2f9c5e1b8a859d0710dd61ba48b981610dea189c88350bd8dda159437990f7217a09548594cd98dea33642b291129d8b1bd43138ec496eb2dd45b75173a2e61224373907120262d94374816123d12d968b98b650dda3cac37a5173a0e21bac8b981610dd145ce37586e90dce45cc85f8b650dea1bc4313869b051a01ec838815d0e8a404c37685651e3619bc86684851e02451c0ee8f471ec145ce5b291729e371b9c78d86eca2e745cc3734b658dce2d9483886eb202612248f44b6596ca41c40b086e896cb2d9437a86f10dce3a543748ed1051a431c37685f520e21d140ae815f1ec242646fa8f9123f93a563768e950bea1bd437386e307c633fc74a8b650de2431c37186e920e21bd43738ed102be3fcc1768d3499ff1b9467f92149a6b1b9c69a86ec96cb1b9c83890130de62d9478386e70de61bd476886f10dd20a3437a86e70d761bb42fa907120261d140ae815f00f637d430a8ccd1b76451c0ee8f612132010c7b58f9187c63e42783c6ed0dce1bcc37a8e950dc60f8c30a86831e0d47f68fe90c89d2b3a5485f86e69d2b3a5437986f50dce36cc7688e5b0dd136ce0f686ed0bea0a0437586e90de23a5437990c720e23d84057874523fa0f8c7c8897713f621b46d9894121263b0c7ae8fdd1f6e0d7c8e58cf50dce3e3c92f8b5b040e354c5288aa70dea291480e8e1911ee400c6378f6124be1d1417d804517ba3ff40b88d5e98df31bc64c8ca11fe2254c8f28a0323b6401486b9235222a3d5476989090de61b9c37683e3242636947ee86f116b6350c5598d5314a22a9c52289fb10da22045d18e3f1b7229246338a55230e2b1477c8aa918763ab45078fd09f2341c43a291fd0dce1bb403d804301b23e4421c8f9e9f6f1bac37685f50dce3edc37283970d12146c6898cfd0896111c6758c131a7a1b8c8a586e89d2b1b9c83890130dea1aec30a86ed1d2a38442d78dfe9ffb057c0ae87451ffa3d82838c6ed20e23a348ca8f2b0de9465637486ef232a1b9c83886f51d1a0fbc26b914f1cb61bca8cace8d1c9a1bb28f2c95312b647948ca91e69fa3220443686e31fba3f4465589fb0dda44146db4e8d9d1a1b9a882d10517223d7c6194e199c321b92746d071217e1bbc37690711d1a1bd480e86e49d1b1ba43768e8d20e23d449259007199e435437586f518b2431c2fa8cff024601ec14681c50aca34242f08c8b22763cf405080a5213237ac89c91b5071a3c547cf8b7321213cf637a86270dd60bb414681c51e7a38247b581b316e63c546a750d59d1a333c17686eb20e21bd4374924b200e071437690d507da0fa48878ccb1c1206cc7cb8d4fa2960d541a6807b038a353c14691bf0dea1a6c1708f411b76450485285ad19de322c5bb911908ae32f43278ea917d633ea7a0c28d1e82448481c91469f2f3e5c37a4ccfa0e21bd47a886ed0bea15946848ccf1ea21bb483886f51d1a1ba492585651a12189c5669007110601ec14686eb038a29bc528897713f621b46d990d522fe1a6c8df89091bda3efc9138b5918b631c455388f70b5a3eac4a98a0f175625048a0900522d6325c6dd8fc11e8244847b88bf9189230948cf81db1ac1333e67f8b58a00f41c47a886ed1d1a1bac78d812305da34d2925d0711ea21bb43718e8d0dd645cc09182ed1a6948562fa851b072e344c90a4d358bea1bd41f18cff0aca34d43138ff52496401c68492472232182c6458ccf197a446c7ce87011d523e7c28c8527218647042718d99226931662fa86f50de20f142cc86bd1f92316470951738dda3c6c3714f518dd21bac83886f50dda0a047a8917300f60d7c1338d7723523c6c313848521d233bc93392489ea325dc4368e8d0dd21bb483886e31e363d446f6890918b62eac651895318ea256c7b389fb1b6631c48028a0321ae3f0476786eb1f6e2acc37a835f02460bb4313869b07c6484c7ee8881050229442fa8565203a3fd447b900b1fea17d437a83c50b321af466d8f3b1a1a3fdc8a082071f6614fc6dd8ef4a0171bc45228d5316b6081c86391db1eaa402c7fa8d350aca0f8c90985f50b5a16bc6779119191630b422b8cbd223642a46b2926320ce12dc6048dbb1ace463c7cf8dcf238244d2805d1411b76) (q (ReplayFast.packedGroup 6 0x189c34d86f104ea15947498d1116aa378401c8b7116d207a40ee81d51c8e0abc5c28ce89a233fcc6e3835f069e0d7437a869b0c4e1bb463e8ec52352123c78186ef0de209d42b28d110dca0d5c0db8e931eea2d6c84f8b9b184a03dc703815102a6311c0608d2097371bc413a8b9b1e2e37da781cff31b8e0d74781509f9fe6371c1338ff31b8e0d7437a86270d360d5c1a7835f013a1bb463e8ec51e5646a4372848f091a12140db86ef0502427c35e8ef31e7633dc7f28d8d22ce404c6648c2f1eca14fc7498ff91b7631cc5f3823f00f205cc8dd8f63184200dc5b18b9b209645548248f94a13f0d7437a835f18fa1b940db91a9091e189c34d86f104ea2d6c2b2909f1a221bcc5af8dc51eea33ec6f08c2499f71bcc07b8cfb1742381a67bc35d0dea0d7c79d8cf70b3e2f7a779c6f50de61a0c779861b0a9615a42b18f3b1db93786372803904ea06dc04e8e931bc2123c5ba8b7116d2031407a806720a5371e7f98dc70432385c24486ef1fe6360437686e9178a49826c0cd811c2e12246e386ef1fe61bb42b290f50d361bcc1938fa903da3d1482691e31c15385e6e38e1702c21ba270bc6e91fe6027470b8fdf1d4a3ca48ab915f23521bb28abcdc722ae058437451579fe61bb437985651c2e02747948ea522ad371e37486f51b8e1bc42cc90e71b8e47ec37850e79fe6385c873848f013a3a2437a91a90dd9371e3778dc71fe5379e74f80751bcd385e37786e51fe61ba46e386f10dda385c80e92609b8f371c7d44edd9dba46ac611520f80f6483a6bcd01f20ea315a8afc6f5067e05848af821f1af21bd40b0833f18a608848af51f9974e47e27f9cff321ee4334378859919861bb287bc6ed219a159487b86ef0dea1ba40b091751fe6410c24486ed0aca433437885ef1e8641ec83a91a50c5218ac372862d18ae408c62a8b5f191a06dc83e859b1d2e34fc0d08197067e490c8768b9d1d1614a4878839d1afe37742bd8cbb1c8e44fc6e78fb121bd410e37685650dea1ba40b0835b1fe61bb486686f10bde45d48218e5b0ddd410e37990431e121b1c2a586ef16ce45c486686f11c2e1bb28b8c6e5036e048c8b881b10dc631948fa83fd1d1e315483e85971d2e0cfc3058f130c5a0aa415590a3239a348c6468c29073a436c8bc8cbb00f22f4c81d8d151b29396e3748e5b1fe743343788ff30dea166437486ed223a43343788ff30dea166437486ed0bde477c80984db09ba44ac67586e31f4e07147e5901d0dc9447662b911d0dc607142b286f52352477c7a1848f168e1b927f9d0cd0dda3fcc2b290f69fe71bb47f986e9217e0cfc0b090cd0de2377c83e86ef1eda490e371809124861b8a6efc6ed1fe6159437490bf067e058486686f10bde377c7d38e8f1a7e1b8c0e286ef243a3d0c3728c9b044240427f9c6e9219a1bc4376835b1fe62ff48ba86ed219a1bc485f86e91fe60cfc0b0829d06b632dc74385ef18821bbc60b8cdd220239d470283f718f20ef46f78423083210848a18fe7182a182c2b985711bca32ec73586691f16309a5fec6e517fa3a227f9c29d02c20cfc1ad8e870bde457c10f82211fe6417c0e286e30aca3a3a6c0c6ed0aca1bcc6c0848d21e942fe85f86ed219a1bc42c785ef1912159434d8daf1e863e9c74786e50dc606dc37481c519aa123c337862b1be532261ad90cd0de2163c37686e9191245c482c8e8899131ba486686f10dda1b9470b829d191205841ad858f0bde1594832921b08e61a247d38e8f1e921b8c0e290511e9e48f46608cbf05ae35fc3608c851cca44a47404f498dca0e5425f8f491c61433686686ed183e15945eb4c1fa19a42fc8668c1f0b4a1bb486991a90aca407431384850dca362437492230dc63e0c7478579177d434e60f90cd0dda0d6c37490d30dd205841ad90cd183e1bb43728fb520c21bca869ce8922e2434c82d86e29f6b3ed48134e319c621b9260fc6ed183e32bc8664c1f8dd2307c37a90cd0dda15946a686e5216a488c37186091d71488e0db8091038a488c66a8c9b091e30bc6f1862b1be542d637a8161064e0d6c14e9171216a3a2437190d30c1241fa6a6c5650dea05841938f431a9a407c1ad90b50c5218ac83e8213042a3e947f986e3038a417a7d2c6091f49307e37690cd0de61bd460f835b0dd20584832d0f5090a123479490650122416686990590dc5307e34d8c1e9be737cc5f650cda19a1bb43748ea70de649647958e5b0ddd496637a816124b243748c150cd8dde433437486e3038a024475386f30dda38bc1468d0518a2361c8b7828d00f607140489071203a1b940db8e33235235dc247848519de33948a08f611b764572719c1c51b0e431c719516fa2de1bd2866d0cd0dda3eb437786e91d4e1bcc83886ed0aca433437a901d0dca3a4c6c38feb0dca06dc616848509b6115c71e8f9921913fae37690cd0dea40743748d871d4e1bcc7f592469f5b1bd48d48d77090a491a7f5cc291fd63eb2866c6ef04163a9c37986e924b21bb48388de3090a1594866916d1e8636245af848f067e357c923820b064e40fc37281b7067e05846c390d91d3a457c6c28b4b013200dc62783531936391c5cd82b1037a30940ac8e5e9f6b1a447da8471071e1b8c7ab8fd29d4f1bb42b2869b0d0643d4309909f08e6123c242848d0dca06dc75386ed21ea11cc3728e4d0aca) (ReplayFast.packedGroup 5 0x6e71e323fcc76886f49fe73fcc8594f19a1661ba43768ff30dd63c642448dc90dc632bc90c833f00f61bbc1468c570dde486419f8ff30dd63c646e486e309121bb4884821903b6460483a903298af460483a8c5718ba41f49178ba721d948667f986eb1e3248643768caf0b1e17bc712848923aa42bc7f983ef0dd542be8578c5d0c0e180429283c518c548667f986eb0dda3c6490c86f323ee32bc2c78dc90dc612243778f2b230241d462b8e6918b948666578ff30dd61bb478c8dc90dc6159424492191a8a187c3779041204647fc62e809318ca429a657cff30dd63c646e486e309121bb43788caf16fa1bcc8fb86ef1e56460483a918318ba48bc8464b7d89122df2657cff30dd61bb4657921d0de23fcc3758f191b921b8c37684891c9a47dc37791ed18ba39a68c18e69245e3bc28f6cff307de1baa726cff30dd63c64376848916fa1bca90ecff31da147de31691809e333fcc78c8dc90dc53c667f986eb09123fcc3758f1907de317278cc6ed1fe61bac78c8c650a521e2437791f70de2487437691f70de217bc3778ff30dd63c642948c651c9a1bcc8f68b73180240c4712901f1df60bb4642521da43a0cfc03d828d245e47b47788b730082406471c8db1172e47e483e8219196630b45c78b8d21ea1a6c6bc8c57203e1bcc25a90cf20820bb4612853f212a076c8ad84c909a23032642cc010dde48bc19f8e4d0de60a748fb86f10b1e1bb47f986eb22b6321429f8da31de2406489e8b8d185a302c82092511f92308a89ecda31de232cc89e8e9f18393bee2c785ef0a5614943c48efb0b8a17048ec86991d2217a490184b498031bbc917828d00f60cfc72686f3053a47dc378858f0dda17bc6328c011fe61bac29481ed06b2024c10c8f0f1fc6483c6f380df206238945a88e85183a46c461e8c851df6456a74fce9f1afe4222853c6ed1fe61bac1f790a71e2a0e345b98fc3172939363768ff31c9a1baa8fbc6ef23ee1bcc91790c6a03f1bac37285110f121594344901f20ea18a468e91f0a3ef3fcc3758e4d0dd9431e86391f6a04717bc2c7854b0d8e408c6f78ceb1d2216fc6264c0186a20be4600503398ba48bc876d08d0dc60a3403d8c651c7240648f690ed172e40ca917cff30dd6010c047922e9fe71ba47f98dc704ce3fcc6e3835d0dea0d7c37691a918fa1b9478181b7090a12342478f2b1d8a189c34d8357069e1bbc140909f1e7633dc7f28b591c6a459c8098cc9185e3d9429f8ff91b7631cc5f381bd170632c43728e9305022d6c6f08fa3045e08b461282c92339427e7f98dc706be0d7437686ef05023c0c37a8c7d0dca06dc8d4848f213e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400088008004000004080002000000000000000008010000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400088008004000004080002000000000000000008010000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400088008004000004080002000000000000000008010000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 76, 87, 157, 175, 182, 206, 219, 231, 235, 250] 0x400088008004000004080002000000000000000008010000010000000000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 38 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j8.mp hpred)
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
