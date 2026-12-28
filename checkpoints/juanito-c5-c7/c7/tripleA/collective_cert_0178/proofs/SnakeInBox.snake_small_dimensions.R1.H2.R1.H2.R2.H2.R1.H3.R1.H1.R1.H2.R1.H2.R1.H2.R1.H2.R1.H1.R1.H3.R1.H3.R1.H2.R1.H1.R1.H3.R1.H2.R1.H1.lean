import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1b634c2d853)) (.fork (leaf 0x1fa1f43d86d) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x101dfc260)) (leaf 0x1aa32462885))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0xd75a7248)) (leaf 0x1c23045089d)) (.fork (.fork (leaf 0xc21742c821) (leaf 0x12be5049e)) (leaf 0x1fa3b46686d)))) (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0xbed7623a)) (leaf 0x1aa2744c895)) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x11662526c)) (leaf 0x1b23244c859))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x12a8a4)) (leaf 0x17e2dc53897)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x14c69128a)) (leaf 0x2023fc788c1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a408809) (leaf 0xb4561234)) (leaf 0x18e23c43883)) (.fork (.fork (leaf 0x28c1982b04e09011c21006) (leaf 0x10be10266)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0xe05b924c)) (leaf 0x1622b4558a5)) (.fork (.fork (leaf 0xf21c434865) (leaf 0x13f8ce)) (leaf 0x1fa3ec5d87b)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x121892)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x122e3e272)) (leaf 0x20238468861))) (.fork (.fork (.fork (leaf 0x1760f41d82b) (leaf 0xf75e725a)) (leaf 0x1fe3045f83f)) (.fork (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0x14c8e8)) (leaf 0x1322240c809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 62 [61, 54, 126] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 23 3 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(inc h 11 2 (by decide))⟩,(up h 80 [78, 96, 112] (by decide))⟩,⟨⟨(up h 48 [46, 44, 16] (by decide)),(prev h 35 3 (by decide))⟩,(up h 118 [126, 102, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(inc h 4 2 (by decide))⟩,(up h 74 [76, 78, 106] (by decide))⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 29 2 (by decide))⟩,(up h 108 [100, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(inc h 44 5 (by decide))⟩,(up h 128 [127, 120, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 20, 36] (by decide)),(inc h 1 2 (by decide))⟩,(up h 67 [65, 71, 99] (by decide))⟩,⟨⟨(low h 35 [36, 33, 39, 43, 51, 3] (by decide)),(inc h 26 2 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(inc h 13 6 (by decide))⟩,(up h 86 [85, 88, 82] (by decide))⟩,⟨⟨(up h 52 [50, 56, 60] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 125 [126, 93, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 32 6 (by decide))⟩,(up h 112 [104, 128, 48] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 93] (by decide)),(inc h 20 3 (by decide))⟩,(up h 95 [96, 127, 31] (by decide))⟩,⟨⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(pinD h 51 1 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a05404805) (leaf 0x1a2334648c5)) (.fork (leaf 0x1fe1fc3783f) (leaf 0x2b5))) (.fork (.fork (leaf 0x1821041f821) (leaf 0x107607262)) (leaf 0x3a06c0d019231844048))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0xdbdb024a)) (leaf 0x1ca2b452885)) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x1306594b0)) (leaf 0x1e23a458871)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0xc4d82302)) (leaf 0x1422644b895)) (.fork (.fork (leaf 0xee15c29817) (leaf 0x11d633270)) (leaf 0x1fa3746a8cd))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xf15db3b4)) (leaf 0x1f62ec5989b)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x156ea6290)) (leaf 0xf3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0780b) (leaf 0xba56d2d8)) (leaf 0x15a2744680d)) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x11161b268)) (leaf 0x1be3646b8d3))) (.fork (.fork (.fork (leaf 0xe21041882f) (leaf 0xe5dc4386)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x1428d4)) (leaf 0x4007e8fa1e83705e07c)))) (.fork (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0xd2d9e244)) (leaf 0x1ba2744a81d)) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x13b8c6)) (leaf 0x1de39c718a7))) (.fork (.fork (.fork (leaf 0xfa1041e835) (leaf 0xfbdf025c)) (leaf 0x2023045c841)) (.fork (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x1508f0)) (leaf 0x1422741081d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 10, 66] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,⟨(up h 63 [55, 31, 127] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(inc h 24 7 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(inc h 12 4 (by decide))⟩,(up h 82 [86, 66, 114] (by decide))⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(prev h 36 5 (by decide))⟩,(up h 120 [116, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(prev h 5 7 (by decide))⟩,(up h 76 [75, 74, 80] (by decide))⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 31 2 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(prev h 18 5 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 47 5 (by decide))⟩,(forced h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 71] (by decide)),(prev h 2 7 (by decide))⟩,(up h 70 [78, 86, 6] (by decide))⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 27 6 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 56] (by decide)),(prev h 15 3 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(pinD h 41 1 (by decide))⟩,(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(inc h 9 7 (by decide))⟩,(up h 78 [74, 110, 14] (by decide))⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 62] (by decide)),(inc h 21 5 (by decide))⟩,(up h 96 [92, 128, 32] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(pinD h 55 1 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4602c02803) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1fe1fc3d877) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x10113f) (leaf 0x105603262)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0xd95ab354)) (leaf 0x1c62cc538a3)) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0x12de544a6)) (leaf 0x1fe3bc6786f)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xc1d7c23c)) (leaf 0x16e27c4c897)) (.fork (.fork (leaf 0xba15429815) (leaf 0x119e2c26e)) (leaf 0x1fa3846e8db))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x12b826)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0xe21bc36851) (leaf 0x14785e)) (leaf 0x5b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x11b886)) (leaf 0x19626c4788b)) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x10de14426)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0xe2dbe24e)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xde1b435863) (leaf 0x13ae6e280)) (leaf 0x2023f47a8dd)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x122894)) (leaf 0x13a26c4a88d)) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x125643484)) (leaf 0x1ea3a4728e3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xf95eb3d4)) (leaf 0x1822fc588a1)) (.fork (.fork (leaf 0xf21dc34859) (leaf 0x14e8ec)) (leaf 0x1322540c815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 17] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 0 (by decide)),(inc h 24 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(prev h 11 6 (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(prev h 35 7 (by decide))⟩,(up h 119 [127, 103, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(inc h 5 1 (by decide))⟩,(up h 75 [76, 79, 91] (by decide))⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(inc h 30 2 (by decide))⟩,(up h 110 [109, 112, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(up h 56 [55, 54, 40] (by decide)),(pinD h 46 0 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 69 [71, 77, 101] (by decide))⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 26 6 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(inc h 14 4 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(inc h 39 5 (by decide))⟩,(up h 126 [128, 122, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(prev h 33 4 (by decide))⟩,(up h 114 [113, 116, 122] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 20 7 (by decide))⟩,(up h 96 [95, 88, 80] (by decide))⟩,⟨⟨(up h 60 [59, 52, 44] (by decide)),(pinD h 53 1 (by decide))⟩,(cycle h [10, 12, 74, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0xb155b2b4)) (leaf 0x3105209411822042804)) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x109e0c264)) (leaf 0x1da3344684d))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0x12681c)) (leaf 0x15a2ac5182b)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x13365f4bc)) (leaf 0x1fe3dc5b877)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x120890)) (leaf 0x2e05009912c25044018)) (.fork (.fork (leaf 0xf21842c819) (leaf 0x11f63746c)) (leaf 0x1fe37c6d85f))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xf45e13c0)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x14a8e4)) (leaf 0x790ea1cc390610a2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0xbc571238)) (leaf 0x1a626c4b893)) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x113e2043e)) (leaf 0x1ee35c69897))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1298a2)) (leaf 0x1ea2e45a835)) (.fork (.fork (leaf 0x1da1c43684d) (leaf 0x146685286)) (leaf 0x4007f8f61dc3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0xd4da2342)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x129e4c276)) (leaf 0x1fa3b4758cd))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0xfe5f525e)) (leaf 0x400608be1782e058040)) (.fork (.fork (leaf 0x1f61fc3d83b) (leaf 0x1528f4)) (leaf 0xfe1ec1f83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(prev h 0 3 (by decide))⟩,(low h 66 [68, 70, 74, 82, 98, 2] (by decide))⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(inc h 25 5 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 85 [86, 81, 21] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(prev h 37 4 (by decide))⟩,(up h 123 [127, 91, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 76 [75, 74, 80, 68, 92, 12] (by decide))⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(prev h 31 6 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 19 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(pinD h 49 1 (by decide))⟩,(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(inc h 3 4 (by decide))⟩,(up h 73 [75, 77, 105] (by decide))⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(prev h 28 4 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨⟨(up h 54 [56, 38, 118] (by decide)),(inc h 42 7 (by decide))⟩,(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(prev h 10 4 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(inc h 34 6 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(inc h 22 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨⟨(up h 61 [63, 29, 125] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [29, 31, 61, 63] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x19231444885)) (.fork (leaf 0x1fa1f43a83d) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x103e00260)) (leaf 0x19a31442845))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0xd85a9350)) (leaf 0x1c62ac528a3)) (.fork (.fork (leaf 0x1c21842c821) (leaf 0x12ce524a2)) (leaf 0x1fe3c4778af)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0xc0d7a2f2)) (leaf 0x1aa2d44c895)) (.fork (.fork (leaf 0x1a21c430851) (leaf 0x11862926c)) (leaf 0x1be36c6989b))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0xed5d3254)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xfe1c43782f) (leaf 0x1468dc)) (leaf 0x2023c4708c1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x107109) (leaf 0xb5d642c6)) (leaf 0x19226448889)) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x10ce12422)) (leaf 0x1e2384688c9))) (.fork (.fork (.fork (leaf 0x2542a83503a0580ac1100a) (leaf 0x12781e)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0xf21c434829) (leaf 0x13866927e)) (leaf 0x2023f47d8f5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0xce595242)) (leaf 0x11519b)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x124641274)) (leaf 0x1d639471863))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xf85e925a)) (leaf 0x1fe2fc5d83f)) (.fork (.fork (leaf 0x108177) (leaf 0x14d8ea)) (leaf 0x13e23c0f80f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(up h 62 [58, 30, 126] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(inc h 23 7 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(prev h 11 4 (by decide))⟩,(up h 81 [82, 85, 113] (by decide))⟩,⟨⟨(up h 48 [44, 16, 112] (by decide)),(prev h 35 5 (by decide))⟩,(up h 119 [120, 127, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(prev h 4 6 (by decide))⟩,(up h 74 [76, 90, 106] (by decide))⟩,⟨⟨(up h 40 [48, 56, 104] (by decide)),(inc h 29 6 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(inc h 17 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 55 [56, 63, 23] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 128 [120, 112, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 3 0 3 (by decide)),(prev h 1 5 (by decide))⟩,(up h 68 [72, 76, 100] (by decide))⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(prev h 26 4 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 17, 29, 5, 53, 85] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(up h 52 [56, 60, 20] (by decide)),(inc h 38 7 (by decide))⟩,(up h 126 [125, 128, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(inc h 8 5 (by decide))⟩,(bitC h 12 1 4 (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 33 2 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 20 5 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨⟨(bitC h 58 0 3 (by decide)),(pinD h 52 1 (by decide))⟩,(cycle h [7, 15, 71, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x119802)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x2bd))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x108e0a264)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0x620a413825) (leaf 0xdcdb224a)) (leaf 0x16e29c43827)) (.fork (.fork (leaf 0xea19431825) (leaf 0x13165b4b4)) (leaf 0x1fa3d4728d5)))) (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0xc758730c)) (leaf 0x3605c0a013225844018)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x11e635468)) (leaf 0x1fa3744e85d))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xf35df258)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x157ea854e)) (leaf 0x670ae13c24045086))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x620840880f) (leaf 0xbb56f238)) (leaf 0x1a625c4a893)) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x112e1e26a)) (leaf 0x1be35c698c7))) (.fork (.fork (.fork (leaf 0x1621c420831) (leaf 0xe75c738c)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x143856)) (leaf 0x1fe3ec778bf)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0xd3da0246)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0x1be1842f84f) (leaf 0x128e4a276)) (leaf 0x1de3ac718cb))) (.fork (.fork (.fork (leaf 0x10813d) (leaf 0xfcdf225c)) (leaf 0x20230450841)) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0x151872)) (leaf 0x16a2cc1a833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(pinD h 0 0 (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(inc h 25 3 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 24] (by decide)),(inc h 12 6 (by decide))⟩,(up h 83 [91, 67, 19] (by decide))⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(prev h 36 7 (by decide))⟩,(up h 122 [126, 114, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(prev h 6 5 (by decide))⟩,(low h 76 [75, 80, 68, 92, 108, 12] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 31 4 (by decide))⟩,(up h 110 [126, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(inc h 19 2 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(prev h 47 7 (by decide))⟩,(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 16, 24] (by decide)),(inc h 3 2 (by decide))⟩,(up h 73 [74, 75, 105] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 28 2 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩,⟨⟨⟨(up h 24 [32, 56, 88] (by decide)),(prev h 15 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 127 [125, 119, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(inc h 10 2 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 47 [48, 39, 111] (by decide)),(inc h 34 4 (by decide))⟩,(up h 117 [119, 113, 101] (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 3 (by decide)),(inc h 21 7 (by decide))⟩,(up h 96 [80, 128, 32] (by decide))⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 56 0 (by decide))⟩,(cycle h [25, 26, 89, 90] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x1c236450899)) (.fork (leaf 0x1fe1fc3b86f) (leaf 0x18c711620))) (.fork (.fork (leaf 0x820fc1e821) (leaf 0x106605262)) (leaf 0x1ce32463847))) (.fork (.fork (.fork (leaf 0x14e0bc14827) (leaf 0x12589a)) (leaf 0x15a29451885)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x12f6574ac)) (leaf 0x1e23bc748b1)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0xc3d8023c)) (leaf 0x16e2644b817)) (.fork (.fork (leaf 0xee1642b853) (leaf 0x11be3026e)) (leaf 0x1fa3846e8d5))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xf05d93b0)) (leaf 0x1f62fc5d8ab)) (.fork (.fork (leaf 0x1e21c434851) (leaf 0x153ea053e)) (leaf 0xc3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0xb85692d0)) (leaf 0x15a27446885)) (.fork (.fork (leaf 0x1961342580b) (leaf 0x10f617268)) (leaf 0x1ba354698c5))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x128820)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x13e6754e8)) (leaf 0x1fa3d46e87d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0xd1d9c244)) (leaf 0x1ba2744d81d)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x126645488)) (leaf 0x1ea394718a5))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xfadee25c)) (leaf 0x1822e4588a1)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x14f8ee)) (leaf 0xc216410819))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(cycle h [76, 80, 108, 112] (by decide))⟩,⟨(up h 63 [59, 55, 127] (by decide)),(prev h 62 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 16] (by decide)),(inc h 24 5 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 83] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 82 [81, 86, 66] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 36 3 (by decide))⟩,(up h 120 [119, 116, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(inc h 5 5 (by decide))⟩,(up h 75 [76, 91, 11] (by decide))⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 30 6 (by decide))⟩,(up h 110 [112, 106, 126] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(prev h 18 3 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨⟨(up h 56 [52, 40, 120] (by decide)),(prev h 46 6 (by decide))⟩,(forced h 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(prev h 2 3 (by decide))⟩,(up h 70 [66, 78, 86] (by decide))⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(inc h 27 2 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(prev h 40 5 (by decide))⟩,(up h 126 [122, 110, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(inc h 9 5 (by decide))⟩,(up h 78 [77, 110, 14] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 33 6 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 21 3 (by decide))⟩,(up h 96 [92, 88, 80] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 54 1 (by decide))⟩,(cycle h [12, 16, 44, 48] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5204404805) (leaf 0xb355f2bc)) (leaf 0x2904a08c11021441004)) (.fork (.fork (leaf 0xaa13422805) (leaf 0x10ae0e264)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xdf5b724c)) (leaf 0x1d62b45582b)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x1346614c0)) (leaf 0x1fe3f47d8bb)))) (.fork (.fork (.fork (.fork (leaf 0x7606c0980b) (leaf 0xcad8e240)) (leaf 0x13a26c4981b)) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x120e3a272)) (leaf 0x1c237c6e861))) (.fork (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0xf5de4258)) (leaf 0x1fe3045f8b7)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x14b8e6)) (leaf 0x11221404805))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0xbdd742e6)) (leaf 0x13225449885)) (.fork (.fork (leaf 0xc214426849) (leaf 0x114e22442)) (leaf 0x1c23646a899))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0xea5cd252)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x14968b288)) (leaf 0x4007f8fa1ec3b86f07e)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0xd5da4346)) (leaf 0x1422744c891)) (.fork (.fork (leaf 0xc217c2c821) (leaf 0x13c848)) (leaf 0x1fa3c4768cd))) (.fork (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x1005f925e)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0x10317b) (leaf 0x1538f6)) (leaf 0x19a32c2684b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 20] (by decide)),(prev h 0 7 (by decide))⟩,(low h 66 [65, 68, 70, 74, 82, 2] (by decide))⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(inc h 25 7 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(inc h 13 4 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(prev h 37 6 (by decide))⟩,(up h 125 [126, 127, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 5, 29] (by decide)),(inc h 7 5 (by decide))⟩,(up h 77 [78, 73, 13] (by decide))⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(inc h 32 2 (by decide))⟩,(up h 112 [111, 110, 48] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 21] (by decide)),(inc h 19 7 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 50 1 (by decide))⟩,(cycle h [2, 4, 66, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(prev h 3 7 (by decide))⟩,(up h 74 [73, 76, 66] (by decide))⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 28 6 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(inc h 16 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 43 6 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(prev h 10 6 (by decide))⟩,(up h 80 [78, 76, 72] (by decide))⟩,⟨⟨(up h 48 [47, 44, 16] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 118 [120, 126, 102] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 63] (by decide)),(inc h 22 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(bitC h 60 0 1 (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [37, 38, 101, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x1ce38c33863)) (.fork (leaf 0x1fa1f43a86d) (leaf 0x15587a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x102dfe260)) (leaf 0x1ca32462845))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0xd7da834e)) (leaf 0x1822844c821)) (.fork (.fork (leaf 0xc216428821) (leaf 0x12c6514a0)) (leaf 0x1fe3c4778eb)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0xbfd7823a)) (leaf 0x16a2644a885)) (.fork (.fork (leaf 0xe218428849) (leaf 0x11762726c)) (leaf 0x1151d9))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xecdd2254)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x1de1c437867) (leaf 0x14d69328a)) (leaf 0x2023f4788c1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0xb4d622c2)) (leaf 0x19226444885)) (.fork (.fork (leaf 0xb214424809) (leaf 0x10c611420)) (leaf 0x1a233464891))) (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0xe0dba24c)) (leaf 0x1da2c4568ab)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x13766727e)) (leaf 0x1141fb)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0xcd593242)) (leaf 0x17626c4581b)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x13a844)) (leaf 0x400708de1b8360680a0))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0xf7de825a)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0x105177) (leaf 0x165ec4298)) (leaf 0x11e22c0780b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 23 5 (by decide))⟩,(up h 98 [100, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(prev h 11 3 (by decide))⟩,(up h 80 [76, 96, 16] (by decide))⟩,⟨⟨(up h 48 [44, 40, 16] (by decide)),(prev h 35 4 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(inc h 4 4 (by decide))⟩,(up h 74 [76, 66, 90] (by decide))⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(inc h 29 4 (by decide))⟩,(bitC h 43 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(inc h 17 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 55 [56, 51, 119] (by decide)),(inc h 44 7 (by decide))⟩,(up h 128 [126, 120, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(prev h 1 3 (by decide))⟩,(up h 68 [66, 76, 100] (by decide))⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 26 3 (by decide))⟩,(up h 104 [102, 100, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(inc h 13 7 (by decide))⟩,(up h 86 [85, 88, 118] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 38 5 (by decide))⟩,(bitC h 60 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(inc h 8 3 (by decide))⟩,(up h 77 [69, 93, 13] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 33 0 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(inc h 20 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(bitC h 58 0 2 (by decide)),(inc h 51 7 (by decide))⟩,(cycle h [5, 7, 69, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x2023f4708dd)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x2b9))) (.fork (.fork (leaf 0x1821041e821) (leaf 0x1328b4)) (leaf 0x3a0680c918c31044048))) (.fork (.fork (.fork (leaf 0x24c2983303605c09c11006) (leaf 0xdc5b124a)) (leaf 0x16e29c51827)) (.fork (.fork (leaf 0xea1b432863) (leaf 0x130e5a4b2)) (leaf 0x2023c458871)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c809) (leaf 0xc6585308)) (leaf 0x1b22644b895)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x11de34466)) (leaf 0x1fa3746a89d))) (.fork (.fork (.fork (leaf 0xee0fc1b833) (leaf 0xf25dd3b8)) (leaf 0x1f62ec5589b)) (.fork (.fork (leaf 0x3c0400710dc1b034050) (leaf 0x1576a754c)) (leaf 0x7f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x11c888)) (leaf 0x19e2bc4780f)) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x13583a)) (leaf 0x1ee3646b8d3))) (.fork (.fork (.fork (leaf 0xe20c414811) (leaf 0xe6dc6250)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x14267d284)) (leaf 0x4007e8fa1e83b06e07c)))) (.fork (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x123816)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0x1be1842f857) (leaf 0x128649276)) (leaf 0x1e23a4728c9))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0xfc5f125c)) (leaf 0x1822c450841)) (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0x173ee02a0)) (leaf 0xe21a418829))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(cycle h [110, 112, 126, 128] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 96] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(low h 19 [17, 23, 27, 3, 51, 83] (by decide)),(inc h 12 5 (by decide))⟩,(up h 83 [81, 91, 19] (by decide))⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(prev h 36 6 (by decide))⟩,(up h 120 [128, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 76] (by decide)),(prev h 6 3 (by decide))⟩,(up h 76 [75, 74, 108] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 31 3 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 59] (by decide)),(prev h 18 7 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(prev h 47 6 (by decide))⟩,(filled h 62 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 71 [87, 103, 7] (by decide))⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 8, 56] (by decide)),(inc h 15 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 41 6 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(inc h 34 3 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩,⟨⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(inc h 21 6 (by decide))⟩,(up h 96 [88, 80, 32] (by decide))⟩,⟨⟨(up h 61 [62, 63, 29] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [20, 24, 52, 56] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x1722dc4c897)) (.fork (leaf 0xfe1dc3785f) (leaf 0x1578fe))) (.fork (.fork (leaf 0x10b13f) (leaf 0x105e04262)) (leaf 0x1ae32463847))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xd9dac356)) (leaf 0x1c62cc558a3)) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0x13d8ca)) (leaf 0x114a27)))) (.fork (.fork (.fork (.fork (leaf 0x6e05c09807) (leaf 0xc2d7e23c)) (leaf 0x1ae2644b887)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x11ae2e26e)) (leaf 0x1ba36c6689d))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0xefdd8256)) (leaf 0x17e2ec5989b)) (.fork (.fork (leaf 0xe21bc28831) (leaf 0x15369f28e)) (leaf 0x60040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005802) (leaf 0xb7d68236)) (leaf 0x15a2744688b)) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x10e615428)) (leaf 0x1b634c49853))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0xe3dc024e)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x13be70280)) (leaf 0x2023f4768dd)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081f) (leaf 0xd0d9a244)) (leaf 0x13a26c4a81d)) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x125e44486)) (leaf 0x1d2394718a5))) (.fork (.fork (.fork (leaf 0x820f41d835) (leaf 0x12e8ac)) (leaf 0x1822fc58841)) (.fork (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x16ced229c)) (leaf 0x13a2540e815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩,⟨(up h 63 [59, 55, 47] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(inc h 24 4 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(prev h 11 7 (by decide))⟩,(up h 81 [85, 89, 113] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(pinD h 36 1 (by decide))⟩,(conC h 9 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 3, 27] (by decide)),(inc h 5 3 (by decide))⟩,(up h 75 [76, 67, 107] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 30 4 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(inc h 18 2 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨⟨(up h 56 [55, 40, 24] (by decide)),(inc h 46 5 (by decide))⟩,(filled h 31 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 5 [6, 1, 13, 21, 37, 69] (by decide)),(inc h 2 2 (by decide))⟩,(up h 70 [69, 78, 86] (by decide))⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(prev h 26 7 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(inc h 14 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 39 7 (by decide))⟩,(up h 126 [128, 118, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 48] (by decide)),(inc h 9 3 (by decide))⟩,(up h 78 [77, 74, 14] (by decide))⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(prev h 33 5 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 26] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 96 [95, 88, 32] (by decide))⟩,⟨⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(inc h 53 7 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0xb255d2b8)) (leaf 0x3105208c11021441004)) (.fork (.fork (leaf 0x18a13424845) (leaf 0x10a60d264)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0xdedb624c)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x133e604be)) (leaf 0x1fe3f47d8eb)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0xc9d8c240)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x11fe3846e)) (leaf 0x116a2b))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xf4de23c2)) (leaf 0x1fe3045f8bb)) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x15eeb6294)) (leaf 0x5209404805))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0xbcd722e2)) (leaf 0x1a626c49883)) (.fork (.fork (leaf 0xe21442784d) (leaf 0x114621440)) (leaf 0x1c23646b899))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xe95cb252)) (leaf 0x1ea2d452835)) (.fork (.fork (leaf 0x10716d) (leaf 0x1448d8)) (leaf 0x4007f8fa1ec3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xd55a3344)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0x10aa13) (leaf 0x12a64d276)) (leaf 0x1da3ac668ad))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0xff5f725e)) (leaf 0x400608be1782e0580a0)) (.fork (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0x17aeee2a4)) (leaf 0xc216428849))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(prev h 0 5 (by decide))⟩,(low h 66 [65, 68, 70, 82, 98, 2] (by decide))⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(inc h 25 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(inc h 13 3 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(prev h 37 5 (by decide))⟩,(up h 125 [126, 127, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(inc h 7 3 (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(prev h 31 7 (by decide))⟩,(conC h 10 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 19 5 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(inc h 49 7 (by decide))⟩,(cycle h [2, 4, 18, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(prev h 3 5 (by decide))⟩,(up h 73 [77, 65, 105] (by decide))⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 28 5 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 16 3 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨⟨(bitC h 53 0 3 (by decide)),(pinD h 43 1 (by decide))⟩,(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(prev h 10 5 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(inc h 34 7 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(inc h 22 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [36, 40, 44, 48] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x15a29446885)) (.fork (leaf 0xfe1ec3b86f) (leaf 0x15687c))) (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0x1318b2)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xd8daa352)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0x12d6534a4)) (leaf 0x1fe3bc7586f)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x11e80c)) (leaf 0x16e2644b893)) (.fork (.fork (leaf 0xea1642a853) (leaf 0x13783e)) (leaf 0x1b634c6589b))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0xee5d5254)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x108a0f) (leaf 0x15069928c)) (leaf 0x54028))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0xb6d662ca)) (leaf 0x19623c45883)) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x10d613424)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0b015822) (leaf 0xe1dbc24e)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xe21a424829) (leaf 0x1408d0)) (leaf 0x1fa3ec7a8dd)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0xcf597242)) (leaf 0x1422744d88d)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x124e42482)) (leaf 0x1d639c71863))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xf8dea25a)) (leaf 0x2023045f8b9)) (.fork (.fork (leaf 0xf21dc3a869) (leaf 0x1696cb29a)) (leaf 0x19e23c2780f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(cycle h [66, 70, 82, 86] (by decide))⟩,⟨(up h 63 [61, 59, 55] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(prev h 11 5 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(prev h 35 6 (by decide))⟩,(up h 119 [117, 127, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 75 [76, 73, 91] (by decide))⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(inc h 17 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 45 6 (by decide))⟩,(filled h 19 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(prev h 1 7 (by decide))⟩,(up h 69 [71, 65, 101] (by decide))⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 26 5 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 53, 85] (by decide)),(inc h 14 2 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [56, 36, 20] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 126 [125, 122, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(inc h 8 7 (by decide))⟩,(up h 78 [77, 80, 70] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 33 3 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 20 6 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩,⟨⟨(up h 60 [59, 58, 52] (by decide)),(inc h 52 7 (by decide))⟩,(cycle h [7, 39, 71, 103] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0xb0559232)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x63e))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x10960b264)) (leaf 0x1d63346584b))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xdd5b324a)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x13e8cc)) (leaf 0x1fa3d46a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0xc8589310)) (leaf 0x3605c0a01322584a018)) (.fork (.fork (leaf 0xc216424819) (leaf 0x11ee3646a)) (leaf 0x1fe3846f8d7))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0xf3de03be)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x15b6af55c)) (leaf 0x790da1ac35061092))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0xbbd70238)) (leaf 0x1a625449883)) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x11361f43c)) (leaf 0x1ee35c698c7))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xe7dc838e)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x145683286)) (leaf 0x1fe3ec5f87f)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0xd45a1340)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x12964b276)) (leaf 0x1f63ac718cb))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x12f8ae)) (leaf 0x400608be1782c050040)) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0x1776e72a2)) (leaf 0xfe1dc1f837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(inc h 0 1 (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(finish h)⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(inc h 25 4 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(inc h 12 7 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(prev h 6 7 (by decide))⟩,(low h 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(prev h 31 5 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(prev h 19 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(prev h 48 7 (by decide))⟩,(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(inc h 3 3 (by decide))⟩,(up h 73 [74, 65, 105] (by decide))⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(prev h 28 3 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(prev h 15 7 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(inc h 42 5 (by decide))⟩,(up h 127 [125, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(prev h 10 3 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(inc h 34 5 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [27, 31, 59, 63] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x1822fc5c8b7)) (.fork (leaf 0x1fe1fc3b83f) (leaf 0x18ff182b0))) (.fork (.fork (leaf 0x820fc18821) (leaf 0x106e06262)) (leaf 0x1d2324638c5))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xdb5af24a)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x12fe584ae)) (leaf 0x1e23b458871)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0xc458123c)) (leaf 0x16e25c49817)) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x138840)) (leaf 0x1c23746689d))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xf0dda3b2)) (leaf 0x1762cc5589b)) (.fork (.fork (leaf 0x3c0400710dc1a028030) (leaf 0x1546a1540)) (leaf 0x6604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0880f) (leaf 0xb956b2d4)) (leaf 0x19a2b446885)) (.fork (.fork (leaf 0xda1742684b) (leaf 0x110619268)) (leaf 0x1ea354698c5))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0xe55c3250)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x13f6774ec)) (leaf 0x3f47d0f41d83705e07c)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0xd259d244)) (leaf 0x1ba2844e88d)) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x126e4648a)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xfb5ef25c)) (leaf 0x1822e458841)) (.fork (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x1706d929e)) (leaf 0x13a26c0e81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(cycle h [91, 92, 95, 96] (by decide))⟩,⟨(up h 63 [59, 31, 127] (by decide)),(inc h 63 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 16] (by decide)),(inc h 24 6 (by decide))⟩,(up h 100 [99, 98, 116] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 12 3 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 36 4 (by decide))⟩,(up h 120 [118, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(inc h 5 6 (by decide))⟩,(up h 75 [73, 91, 11] (by decide))⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(prev h 18 4 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(prev h 46 7 (by decide))⟩,(filled h 37 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 71] (by decide)),(prev h 2 5 (by decide))⟩,(up h 70 [66, 86, 102] (by decide))⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(inc h 27 4 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(inc h 15 2 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(prev h 40 7 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(inc h 9 6 (by decide))⟩,(up h 78 [80, 70, 110] (by decide))⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(prev h 33 7 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 21 4 (by decide))⟩,(up h 96 [92, 88, 32] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(inc h 54 7 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x11a884)) (leaf 0x12e23c44887)) (.fork (.fork (leaf 0x18a13422805) (leaf 0x133836)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xdfdb824c)) (leaf 0x1131ab)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x134e624c2)) (leaf 0x1fa3ec758bb)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0xcbd90240)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x121e3c272)) (leaf 0x2023846f861))) (.fork (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x12d8aa)) (leaf 0x1fe3045f8af)) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0x1626bd296)) (leaf 0x6a0940a805))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x11d88a)) (leaf 0x13a2644a885)) (.fork (.fork (leaf 0xe21842884d) (leaf 0x115623444)) (leaf 0x1c236464899))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0xeb5cf252)) (leaf 0x17e2e45b8a7)) (.fork (.fork (leaf 0x1de1c43786b) (leaf 0x14585a)) (leaf 0x2023fc7e8e1)))) (.fork (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0xd65a5348)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0xc217c28821) (leaf 0x12b64f278)) (leaf 0x1fa3b4728ad))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x1308b0)) (leaf 0x19a32462845)) (.fork (.fork (leaf 0x10a17b) (leaf 0x17e6f52a6)) (leaf 0x1aa34c2a853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(pinD h 1 1 (by decide))⟩,(up h 67 [68, 71, 75] (by decide))⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(inc h 13 5 (by decide))⟩,(bitC h 20 1 3 (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(prev h 37 7 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(inc h 7 7 (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 32 4 (by decide))⟩,(up h 112 [111, 128, 48] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 13] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(inc h 50 7 (by decide))⟩,(cycle h [2, 10, 18, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 74 [76, 78, 66] (by decide))⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(prev h 28 7 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(inc h 16 7 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨⟨(up h 55 [56, 53, 119] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 128 [127, 126, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(prev h 10 7 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 48 [47, 40, 16] (by decide)),(inc h 35 2 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨⟨(bitC h 60 0 4 (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [41, 42, 105, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1ca38c32863)) (.fork (leaf 0x1fa1f43d83d) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1025fd260)) (leaf 0x1ca32462885))) (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0xd7da8248)) (leaf 0x1c230450899)) (.fork (.fork (leaf 0x1c21842e859) (leaf 0x12c651278)) (leaf 0x1fa3b45686d)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0xbf57723a)) (leaf 0x13a2644a815)) (.fork (.fork (leaf 0xe214426811) (leaf 0x116e2626c)) (leaf 0x3b03e0700d91ac35064058))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0xec5d1254)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x14ce9228a)) (leaf 0x2023f4788e1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0xb45612c0)) (leaf 0x14e25c47887)) (.fork (.fork (leaf 0x107147) (leaf 0x10c611266)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xe05b9370)) (leaf 0x1622b45588d)) (.fork (.fork (leaf 0xe21a432829) (leaf 0x136e6627e)) (leaf 0x3f43f87d8f21d43685d07a)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0xccd92242)) (leaf 0x17627c4d81b)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x12363f272)) (leaf 0x20238450861))) (.fork (.fork (.fork (leaf 0xf60f41d81b) (leaf 0xf75e73cc)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0x104177) (leaf 0x1656c3298)) (leaf 0xd212414809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 62 [61, 30, 126] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 23 4 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(inc h 11 3 (by decide))⟩,(up h 80 [76, 96, 112] (by decide))⟩,⟨⟨(up h 48 [46, 44, 112] (by decide)),(inc h 35 4 (by decide))⟩,(up h 118 [126, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(inc h 4 3 (by decide))⟩,(up h 74 [76, 78, 10] (by decide))⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 29 3 (by decide))⟩,(low h 108 [107, 106, 112, 100, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(inc h 17 2 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(inc h 44 6 (by decide))⟩,(up h 128 [126, 120, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(prev h 1 2 (by decide))⟩,(up h 67 [71, 75, 83] (by decide))⟩,⟨⟨(bitC h 34 0 3 (by decide)),(inc h 26 3 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(prev h 13 6 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 38 4 (by decide))⟩,(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(inc h 8 2 (by decide))⟩,(up h 77 [79, 93, 13] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 32 7 (by decide))⟩,(up h 112 [128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 61] (by decide)),(prev h 20 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(bitC h 58 0 1 (by decide)),(inc h 51 6 (by decide))⟩,(cycle h [4, 20, 36, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x1fa3b46e8cd)) (.fork (leaf 0x1fe1fc2f83f) (leaf 0x2b7))) (.fork (.fork (leaf 0x1821041e831) (leaf 0x10760740c)) (leaf 0x3a06c0c918c31044048))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0xdbdb035e)) (leaf 0x15a29442825)) (.fork (.fork (leaf 0xea1a432863) (leaf 0x130e5a27a)) (leaf 0x2023c468871)))) (.fork (.fork (.fork (.fork (leaf 0x1320640a809) (leaf 0xc5d84306)) (leaf 0x13225c4a889)) (.fork (.fork (leaf 0xf21842c857) (leaf 0x11de34270)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xf1ddc3b6)) (leaf 0x1762cc4d83b)) (.fork (.fork (leaf 0x3c0400710dc1b034030) (leaf 0x1576a7290)) (leaf 0x7c078))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x11c808)) (leaf 0x15e27c4780f)) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x111e1c268)) (leaf 0x1b235c698c7))) (.fork (.fork (.fork (leaf 0xe210418829) (leaf 0xe65c5250)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x141e7c284)) (leaf 0x4007e8fa1e83b05e07c)))) (.fork (.fork (.fork (.fork (leaf 0xc210410811) (leaf 0xd2d9e33a)) (leaf 0x1ba2744681d)) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x127e48276)) (leaf 0x1e23a4738c9))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xfbdf03de)) (leaf 0x202304588a1)) (.fork (.fork (leaf 0xfe1f43d85b) (leaf 0x1736df2a0)) (leaf 0x1c628c31823))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩,⟨(up h 63 [47, 31, 127] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 96] (by decide)),(prev h 24 7 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(prev h 12 4 (by decide))⟩,(up h 82 [86, 66, 18] (by decide))⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(inc h 36 6 (by decide))⟩,(up h 120 [128, 104, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 76] (by decide)),(prev h 6 2 (by decide))⟩,(up h 76 [75, 74, 68] (by decide))⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(inc h 31 3 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(prev h 18 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(inc h 47 6 (by decide))⟩,(filled h 59 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 71 [79, 87, 7] (by decide))⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 27 7 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 56] (by decide)),(inc h 15 4 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 41 5 (by decide))⟩,(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [8, 32, 48] (by decide)),(prev h 9 7 (by decide))⟩,(up h 78 [70, 110, 14] (by decide))⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(inc h 34 2 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 21 5 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩,⟨⟨(up h 61 [62, 63, 45] (by decide)),(inc h 55 6 (by decide))⟩,(cycle h [17, 49, 81, 113] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x1422744c895)) (.fork (leaf 0xfe1ec3785f) (leaf 0x15787e))) (.fork (.fork (leaf 0x10613f) (leaf 0x105603404)) (leaf 0x1ae32463887))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0xd9dac248)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0x380400610bc1702c050) (leaf 0x13d84a)) (leaf 0x1fe3bc5786f)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0xc257d23c)) (leaf 0x1ae27c4c897)) (.fork (.fork (leaf 0xea15429845) (leaf 0x11a62d26e)) (leaf 0x1fa3746d8cd))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x12b8a6)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0xe21bc36831) (leaf 0x1478de)) (leaf 0x5d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac0780b) (leaf 0xb7567236)) (leaf 0x15a23445885)) (.fork (.fork (leaf 0xb61342580b) (leaf 0x10e615266)) (leaf 0x1ae34c49853))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0xe35bf24e)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xf61b435863) (leaf 0x13b66f280)) (leaf 0x2023f47a87d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0xd0599244)) (leaf 0x1ba2744d895)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x125e44274)) (leaf 0x1d2394718c5))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x12e82c)) (leaf 0x2023045f8b1)) (.fork (.fork (leaf 0xf21d434859) (leaf 0x16c6d129c)) (leaf 0x7a0d40e815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩,⟨(up h 63 [61, 55, 47] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(prev h 24 3 (by decide))⟩,(up h 99 [100, 107, 67] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(inc h 11 7 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 119 [127, 87, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(inc h 5 2 (by decide))⟩,(up h 75 [76, 79, 107] (by decide))⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 30 3 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 56 [55, 54, 24] (by decide)),(pinD h 46 1 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 21, 37] (by decide)),(inc h 2 1 (by decide))⟩,(up h 70 [69, 66, 86] (by decide))⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 26 7 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(inc h 14 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(inc h 39 6 (by decide))⟩,(up h 126 [128, 122, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(inc h 9 2 (by decide))⟩,(up h 78 [77, 74, 110] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 33 5 (by decide))⟩,(up h 114 [113, 116, 98] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩,⟨⟨(up h 60 [58, 52, 44] (by decide)),(inc h 53 6 (by decide))⟩,(cycle h [10, 14, 26, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0xb1d5c2b6)) (leaf 0x3105209411821441004)) (.fork (.fork (leaf 0x9a12422805) (leaf 0x109e0c416)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0xde5b524c)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xde19c31847) (leaf 0x133e6027c)) (leaf 0x1ee39c6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0xc958b240)) (leaf 0x3605c0a01322584a088)) (.fork (.fork (leaf 0xf216424819) (leaf 0x11fe38270)) (leaf 0x1fe37c6b85f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xf4de2258)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0x15e6b5294)) (leaf 0x10a20c02803))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0xbc5712e0)) (leaf 0x1a62cc4b893)) (.fork (.fork (leaf 0xc21442784d) (leaf 0x11462126a)) (leaf 0x3d86f0d81ae3184b056))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xe8dca252)) (leaf 0x16a2944a835)) (.fork (.fork (leaf 0x2d83b03e06d0d41902602c) (leaf 0x144858)) (leaf 0x4007f8fa1dc3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0xd55a3246)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x129e4c496)) (leaf 0x1fa3b4758ad))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0xfedf625e)) (leaf 0x3045f0bc1702c050040)) (.fork (.fork (leaf 0xf61ac2d83b) (leaf 0x17a6ed2a4)) (leaf 0x19231c24847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(prev h 0 4 (by decide))⟩,(low h 66 [65, 70, 74, 82, 98, 2] (by decide))⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(prev h 25 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(inc h 13 2 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 37 5 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(inc h 7 2 (by decide))⟩,(low h 76 [75, 74, 80, 68, 92, 108] (by decide))⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(inc h 31 7 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 19 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(inc h 49 6 (by decide))⟩,(cycle h [1, 2, 65, 66] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(prev h 3 4 (by decide))⟩,(up h 73 [75, 89, 105] (by decide))⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 28 5 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(inc h 16 2 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨⟨(low h 54 [53, 50, 62, 38, 22, 118] (by decide)),(pinD h 43 0 (by decide))⟩,(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(inc h 10 5 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(prev h 34 6 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(inc h 22 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨⟨(up h 61 [53, 45, 29] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [35, 36, 99, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x13a25446885)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x131832)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0xd8daa248)) (leaf 0x1c62cc528a3)) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0x12d653278)) (leaf 0x1fe3c47786f)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0xc157b2f4)) (leaf 0x13225c49887)) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x118e2a26c)) (leaf 0x1f636c698cb))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0xeddd4254)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x1de1fc3886f) (leaf 0x14fe9828c)) (leaf 0x42004))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0xb65652c8)) (leaf 0x19226444809)) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x10d613266)) (leaf 0x1e234464891))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0b01580a) (leaf 0x12789e)) (leaf 0x1da2c4568a5)) (.fork (.fork (leaf 0x1d21e438869) (leaf 0x140850)) (leaf 0x2023f47d8dd)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0xced96242)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x124e42274)) (leaf 0x1ca38c51863))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xf85e93d0)) (leaf 0x1fe2fc5b83f)) (.fork (.fork (leaf 0x10c177) (leaf 0x168eca29a)) (leaf 0x15e23c1780f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(inc h 11 5 (by decide))⟩,(up h 81 [82, 89, 113] (by decide))⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(inc h 35 6 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(prev h 4 7 (by decide))⟩,(up h 75 [76, 73, 67] (by decide))⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(inc h 29 7 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(inc h 17 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 55 [56, 63, 119] (by decide)),(inc h 45 5 (by decide))⟩,(filled h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(prev h 1 6 (by decide))⟩,(up h 68 [76, 100, 4] (by decide))⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 26 5 (by decide))⟩,(up h 104 [100, 120, 72] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 23, 29, 5, 53, 85] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩,⟨⟨(up h 52 [56, 60, 116] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 126 [125, 128, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(inc h 8 6 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 33 3 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 20 5 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨⟨(bitC h 58 0 5 (by decide)),(inc h 52 6 (by decide))⟩,(cycle h [7, 23, 71, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x119882)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x2bf))) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0x108e0a412)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xdcdb2362)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x13e84c)) (leaf 0x1fa3d4728b5)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xc7d8830e)) (leaf 0x3605c09912c25044018)) (.fork (.fork (leaf 0xf21842c849) (leaf 0x11ee36270)) (leaf 0x1fe3846f8db))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0xf3de0258)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x15aeae55a)) (leaf 0x3905a0ac15021012))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0xbb56f2dc)) (leaf 0x1a626c4a893)) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x11361f26a)) (leaf 0x1be35c69897))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xe7dc8250)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xfa1c436865) (leaf 0x1438d6)) (leaf 0x1fe3ec6f8bf)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0xd45a1246)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0x128e4a492)) (leaf 0x1de3ac718ab))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x12f82e)) (leaf 0x400608bc1702c050040)) (.fork (.fork (leaf 0xfe1ec3585b) (leaf 0x176ee62a2)) (leaf 0x7e0ec1b833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(pinD h 0 1 (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(prev h 25 3 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(prev h 12 6 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(prev h 6 6 (by decide))⟩,(low h 76 [75, 74, 68, 92, 108, 12] (by decide))⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(inc h 31 5 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(inc h 19 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(prev h 48 6 (by decide))⟩,(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(prev h 3 2 (by decide))⟩,(up h 73 [74, 77, 105] (by decide))⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 28 3 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 15 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 54 [56, 50, 62] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 127 [125, 111, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(inc h 10 3 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(prev h 34 4 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨⟨(up h 61 [63, 53, 45] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [25, 27, 29, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a02402803) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0xfe1dc2f83f) (leaf 0x158880))) (.fork (.fork (leaf 0x1821041f83d) (leaf 0x106605408)) (leaf 0x19231c43847))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0xdadae24a)) (leaf 0x16a2b452885)) (.fork (.fork (leaf 0x1c619431823) (leaf 0x12fe5827a)) (leaf 0x1e23bc58871)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0xc3d802fe)) (leaf 0x1ae2644b817)) (.fork (.fork (leaf 0xb215c29817) (leaf 0x11c63126e)) (leaf 0x1fa3846e8cd))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xf0dda256)) (leaf 0x1f62fc5d89b)) (.fork (.fork (leaf 0x3c0400710d81a028030) (leaf 0x1546a128e)) (leaf 0x64048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0xb8d6a2d2)) (leaf 0x19a27446885)) (.fork (.fork (leaf 0x1961ac2d84b) (leaf 0x10fe18268)) (leaf 0x1ba35469895))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1288a0)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x13ee764ea)) (leaf 0x4007e8f41d83705e07c)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0xd1d9c336)) (leaf 0x1ba2844e895)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x126e46274)) (leaf 0x1ca38c628a5))) (.fork (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xfadee3da)) (leaf 0x2023045c8b1)) (.fork (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x16fed829e)) (leaf 0x14226410819))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 10] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 63 [59, 47, 31] (by decide)),(pinD h 63 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 96] (by decide)),(prev h 24 5 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(inc h 12 2 (by decide))⟩,(up h 82 [86, 90, 66] (by decide))⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(inc h 36 4 (by decide))⟩,(up h 120 [119, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(prev h 5 5 (by decide))⟩,(up h 75 [76, 107, 11] (by decide))⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 30 7 (by decide))⟩,(up h 110 [112, 102, 126] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 18 4 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(inc h 46 7 (by decide))⟩,(filled h 35 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(prev h 2 4 (by decide))⟩,(up h 70 [66, 78, 102] (by decide))⟩,⟨⟨(up h 37 [45, 53, 101] (by decide)),(inc h 27 3 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(prev h 40 6 (by decide))⟩,(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(prev h 9 5 (by decide))⟩,(up h 78 [80, 74, 110] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 33 7 (by decide))⟩,(up h 114 [113, 98, 82] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 62] (by decide)),(prev h 21 3 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(inc h 54 6 (by decide))⟩,(cycle h [12, 16, 76, 80] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x11a804)) (leaf 0x3105209411822042882)) (.fork (.fork (leaf 0xca13422805) (leaf 0x10ae0e41a)) (leaf 0x19e32c6388f))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0xdf5b736c)) (leaf 0x3543a85d0ae1562884502a)) (.fork (.fork (leaf 0xf21c434867) (leaf 0x134e6227c)) (leaf 0x1fe3f47d87b)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0xcb58f240)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x12163b272)) (leaf 0x1c237c68861))) (.fork (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x12d82a)) (leaf 0x1822fc5b83f)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x161ebc296)) (leaf 0x9a11406805))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x11d80a)) (leaf 0x13a25449885)) (.fork (.fork (leaf 0xe214426849) (leaf 0x11562326a)) (leaf 0x1b235464899))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xeadce252)) (leaf 0x1ee2e45b8b3)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x149e8c288)) (leaf 0x2023fc7e8f1)))) (.fork (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0xd65a5246)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0x1c21842f859) (leaf 0x13c8c8)) (leaf 0x1fa3c4768ad))) (.fork (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x130830)) (leaf 0x19a32462885)) (.fork (.fork (leaf 0x104a07) (leaf 0x17def42a6)) (leaf 0xe21b42884d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 66 [65, 68, 70, 74, 82, 98] (by decide))⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(prev h 25 7 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(prev h 13 4 (by decide))⟩,(low h 85 [87, 81, 93, 69, 117, 21] (by decide))⟩,⟨⟨(up h 52 [51, 56, 60] (by decide)),(inc h 37 7 (by decide))⟩,(up h 125 [126, 127, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(inc h 7 6 (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 32 3 (by decide))⟩,(up h 112 [111, 104, 48] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 13] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(inc h 50 6 (by decide))⟩,(cycle h [2, 6, 34, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 74 [73, 78, 66] (by decide))⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 28 7 (by decide))⟩,(up h 108 [106, 100, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 16 6 (by decide))⟩,(up h 91 [92, 89, 123] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 43 7 (by decide))⟩,(up h 128 [127, 126, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(inc h 10 7 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 48 [47, 44, 112] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 118 [120, 126, 86] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 15, 63] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [38, 40, 54, 56] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1d638c35863)) (.fork (leaf 0x1fa1f43a85d) (leaf 0x1558fa))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1035ff260)) (leaf 0x19231442845))) (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0xd85a9248)) (leaf 0x1c629c528a3)) (.fork (.fork (leaf 0x1c21842c851) (leaf 0x12ce52278)) (leaf 0x1fe3c4778e7)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0xc057923a)) (leaf 0x1aa2644a885)) (.fork (.fork (leaf 0xe218428811) (leaf 0x117e2826c)) (leaf 0x1ba36c6989b))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0xecdd23a2)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xfe1c43784f) (leaf 0x14685c)) (leaf 0x2023f4708c1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002403004) (leaf 0xb55632c4)) (leaf 0x13222442809)) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x10ce12266)) (leaf 0x1e234466851))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0xe0dba372)) (leaf 0x1da2b45588d)) (.fork (.fork (leaf 0xf21c434849) (leaf 0x137e6827e)) (leaf 0x1161fb)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xcdd94242)) (leaf 0x3343685d09e1362484501a)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x13a8c4)) (leaf 0x1ce39471863))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xf7de83ce)) (leaf 0x17e2ec5b83f)) (.fork (.fork (leaf 0x106a0b) (leaf 0x14d86a)) (leaf 0x12223c0880f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 62 [58, 46, 126] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 23 6 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(inc h 11 4 (by decide))⟩,(up h 81 [82, 83, 113] (by decide))⟩,⟨⟨(up h 48 [44, 40, 112] (by decide)),(inc h 35 5 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(inc h 4 5 (by decide))⟩,(up h 74 [76, 66, 106] (by decide))⟩,⟨⟨(up h 40 [48, 56, 8] (by decide)),(inc h 29 5 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(prev h 17 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 55 [56, 63, 39] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 128 [126, 112, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 4 [3, 2, 8, 12, 36, 68] (by decide)),(prev h 1 4 (by decide))⟩,(up h 68 [66, 76, 4] (by decide))⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(inc h 26 4 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(prev h 13 7 (by decide))⟩,(up h 86 [85, 70, 118] (by decide))⟩,⟨⟨(up h 52 [56, 60, 36] (by decide)),(inc h 38 6 (by decide))⟩,(bitC h 60 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 8 4 (by decide))⟩,(low h 77 [79, 73, 69, 93, 109, 13] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(prev h 20 4 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(pinD h 52 0 (by decide))⟩,(cycle h [7, 8, 71, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x2023fc7e8fb)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x2bb))) (.fork (.fork (leaf 0x18210418821) (leaf 0x108609264)) (leaf 0x360680c918c31044048))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0xdc5b1360)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0xda19431825) (leaf 0x13165b27a)) (leaf 0x1e234458871)))) (.fork (.fork (.fork (.fork (leaf 0x13216410819) (leaf 0xc6d8630a)) (leaf 0x3605c0a013225044018)) (.fork (.fork (leaf 0xf21842c855) (leaf 0x11e635270)) (leaf 0x1fa3746689d))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x12c8a8)) (leaf 0x1f62ec5583b)) (.fork (.fork (leaf 0x2003886e0d81a028030) (leaf 0x157ea8290)) (leaf 0x2702e03c04005006))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0xbad6e238)) (leaf 0x340580a012223044010)) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1358ba)) (leaf 0x1b235c69897))) (.fork (.fork (.fork (leaf 0x1621c418829) (leaf 0xe75c7250)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xfa1c43686b) (leaf 0x142e7e284)) (leaf 0x4007e8fa1e83b06e0bc)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x123896)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0x128649490)) (leaf 0x1da3ac718ab))) (.fork (.fork (.fork (leaf 0x10213d) (leaf 0xfc5f13e0)) (leaf 0x20230458841)) (.fork (.fork (leaf 0xfa1ec3585b) (leaf 0x173ee05be)) (leaf 0x7a0ec1a833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(cycle h [125, 126, 127, 128] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(inc h 25 2 (by decide))⟩,(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(prev h 12 5 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(inc h 36 7 (by decide))⟩,(up h 120 [104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 44, 76] (by decide)),(prev h 6 4 (by decide))⟩,(low h 76 [74, 80, 68, 92, 108, 12] (by decide))⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(inc h 31 4 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(inc h 47 7 (by decide))⟩,(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 3 1 (by decide))⟩,(low h 72 [70, 68, 80, 88, 104, 8] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 56, 88] (by decide)),(inc h 15 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 54 [53, 56, 62] (by decide)),(inc h 41 7 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(prev h 34 3 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 0 (by decide)),(prev h 21 6 (by decide))⟩,(up h 96 [88, 128, 32] (by decide))⟩,⟨⟨(up h 61 [62, 53, 45] (by decide)),(prev h 55 7 (by decide))⟩,(cycle h [25, 26, 29, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x1822e450899)) (.fork (leaf 0xfe1dc3783f) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x10ca17) (leaf 0x105e04406)) (leaf 0x1ce32463887))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x12581a)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x12f65727a)) (leaf 0x1e23bc768d1)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0xc357f2fc)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x11b62f26e)) (leaf 0x1fa3746d89d))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xf05d9256)) (leaf 0x17e2ec5589b)) (.fork (.fork (leaf 0x1e21c436831) (leaf 0x153ea028e)) (leaf 0x43))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0xb8569236)) (leaf 0x15a2744888d)) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x134838)) (leaf 0x1ba3646a8d3))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0xe45c124e)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x13be704de)) (leaf 0x2023f46e87d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0xd159b244)) (leaf 0x1ba2744d88d)) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0x126645274)) (leaf 0x1ea394718c5))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xfa5ed25c)) (leaf 0x2023045f841)) (.fork (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x14f86e)) (leaf 0x13225c0c817))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(cycle h [76, 80, 92, 96] (by decide))⟩,⟨(up h 63 [59, 55, 31] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(prev h 24 4 (by decide))⟩,(up h 99 [100, 115, 67] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(inc h 36 3 (by decide))⟩,(up h 120 [119, 118, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(prev h 5 4 (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 30 5 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(inc h 18 3 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨⟨(up h 56 [54, 24, 120] (by decide)),(inc h 46 6 (by decide))⟩,(forced h 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(inc h 2 3 (by decide))⟩,(up h 70 [72, 78, 86] (by decide))⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(inc h 14 7 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(prev h 39 7 (by decide))⟩,(up h 126 [128, 110, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(inc h 9 4 (by decide))⟩,(up h 78 [77, 70, 110] (by decide))⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(inc h 33 6 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 21 2 (by decide))⟩,(up h 96 [95, 128, 32] (by decide))⟩,⟨⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(pinD h 54 0 (by decide))⟩,(cycle h [11, 12, 75, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404807) (leaf 0xb2d5e2ba)) (leaf 0x3104a08c11021441004)) (.fork (.fork (leaf 0x18a12422805) (leaf 0x10a60d418)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0xdedb636a)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xee19c31847) (leaf 0x13466127c)) (leaf 0x1fe3f47d8db)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0xca58d240)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x139842)) (leaf 0x1c237c6e8d9))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xf55e3258)) (leaf 0x1822fc5d83f)) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0x14b866)) (leaf 0x9211404805))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0xbd5732e4)) (leaf 0x13a2644a893)) (.fork (.fork (leaf 0xe21842884f) (leaf 0x114e2226a)) (leaf 0x1b235c64899))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xe9dcc252)) (leaf 0x1ea2d44a835)) (.fork (.fork (leaf 0xfe1c43786b) (leaf 0x148e8a288)) (leaf 0x4007f8fa1ec3b85f07e)))) (.fork (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0xd5da4246)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0xc217c2c851) (leaf 0x12a64d498)) (leaf 0x1e23b4728ad))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0xffdf825e)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0x102a03) (leaf 0x153876)) (leaf 0xf21a42c849))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 20, 36] (by decide)),(prev h 0 6 (by decide))⟩,(low h 66 [65, 68, 70, 74, 98, 2] (by decide))⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(prev h 25 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(prev h 13 3 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(inc h 37 6 (by decide))⟩,(up h 125 [126, 127, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(inc h 7 4 (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 112 [111, 110, 108] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 19 6 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(pinD h 50 0 (by decide))⟩,(cycle h [2, 4, 34, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(prev h 3 6 (by decide))⟩,(up h 74 [73, 76, 78] (by decide))⟩,⟨⟨(up h 40 [39, 48, 56] (by decide)),(inc h 28 6 (by decide))⟩,(up h 108 [107, 100, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 16 4 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨⟨(up h 55 [56, 53, 63] (by decide)),(inc h 43 5 (by decide))⟩,(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(inc h 10 6 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 48 [47, 44, 40] (by decide)),(prev h 34 7 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(inc h 22 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(conC h 0 (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [36, 44, 52, 60] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x1b23244c889)) (.fork (leaf 0xfe1ec3b85f) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x27c2f82003f0740d81701e) (leaf 0x104e02262)) (leaf 0x19e32463847))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xd95ab248)) (leaf 0x1c62ac538a3)) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0x12de54278)) (leaf 0x1fe3bc7386f)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x11e88c)) (leaf 0x13225c49817)) (.fork (.fork (leaf 0xb215429815) (leaf 0x1378be)) (leaf 0x1f636c6989b))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0xeedd63aa)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0xe21bc36869) (leaf 0x150e9a28c)) (leaf 0x5602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x11b806)) (leaf 0x15626c4788b)) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x10de14266)) (leaf 0x1aa34c49853))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0xe25bd24e)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xf21a424829) (leaf 0x13a66d280)) (leaf 0x1fa3ec768dd)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x122814)) (leaf 0x1ba2844e89b)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x125643274)) (leaf 0x1ce38c51863))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xf8dea3d2)) (leaf 0x1822fc5c841)) (.fork (.fork (leaf 0xf21dc3a859) (leaf 0x14e86c)) (leaf 0x1a624c29813))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(cycle h [68, 76, 100, 108] (by decide))⟩,⟨(up h 63 [61, 59, 47] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 15, 95] (by decide)),(inc h 24 2 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(inc h 11 6 (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(inc h 35 7 (by decide))⟩,(up h 119 [115, 127, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 75 [76, 73, 11] (by decide))⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(prev h 17 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 56 [55, 54, 52] (by decide)),(inc h 45 7 (by decide))⟩,(filled h 21 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 69 [71, 77, 85] (by decide))⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(inc h 26 6 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(inc h 14 3 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(inc h 39 4 (by decide))⟩,(up h 126 [125, 118, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 78 [77, 80, 110] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 33 4 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 20 6 (by decide))⟩,(up h 96 [95, 92, 32] (by decide))⟩,⟨⟨(up h 60 [59, 58, 44] (by decide)),(pinD h 53 0 (by decide))⟩,(cycle h [9, 41, 73, 105] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0xb0d5a2b2)) (leaf 0x2003f87a0ec1b82f03e)) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x10960b414)) (leaf 0x19a32c4584b))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xdd5b3364)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x13365f27c)) (leaf 0x1fe3dc6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x120810)) (leaf 0x3605009912c25044018)) (.fork (.fork (leaf 0x1b21842c849) (leaf 0x11f637270)) (leaf 0x1fe3846f85f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xf45e1258)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x1ea1e43a835) (leaf 0x14a864)) (leaf 0x3906a0cc19021022))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0xbbd702de)) (leaf 0x1a62cc4a893)) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x113e2026a)) (leaf 0x1ae34c63897))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x129822)) (leaf 0x1ea2d459835)) (.fork (.fork (leaf 0xfa1c43684d) (leaf 0x145e84286)) (leaf 0x3fc7d0f61dc3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0xd4da2246)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0x1be1842f81f) (leaf 0x12964b494)) (leaf 0x1f63ac718ab))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xfddf425e)) (leaf 0x400608be1782e050040)) (.fork (.fork (leaf 0xfe1ec2d83b) (leaf 0x152874)) (leaf 0x820fc1e83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(prev h 0 2 (by decide))⟩,(low h 63 [64, 61, 59, 55, 47, 31] (by decide))⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(prev h 25 4 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(prev h 12 7 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 37 4 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 76 [75, 74, 80, 68, 108, 12] (by decide))⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(inc h 31 6 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 19 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 58 [60, 26, 122] (by decide)),(pinD h 49 0 (by decide))⟩,(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(prev h 3 3 (by decide))⟩,(up h 73 [74, 89, 105] (by decide))⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 28 4 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨⟨(up h 54 [56, 62, 38] (by decide)),(inc h 42 6 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(inc h 10 4 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 47 [48, 15, 111] (by decide)),(prev h 34 5 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 22 2 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [29, 30, 31, 32] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a05404805) (leaf 0x2023fc608bf)) (.fork (leaf 0xfe1bc2f83f) (leaf 0x2b3))) (.fork (.fork (leaf 0x1821041f831) (leaf 0x106e0640a)) (leaf 0x3a06c0d019231044048))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0xdb5af35c)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0x1c619c31823) (leaf 0x13065927a)) (leaf 0x2023c474871)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0xc4581300)) (leaf 0x1ae2dc4b817)) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x1388c0)) (leaf 0x1fa3846e89d))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xf15db256)) (leaf 0x1f62ec598ab)) (.fork (.fork (leaf 0x3c0400710dc1b028030) (leaf 0x1488e0)) (leaf 0x73))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0xb9d6c2d6)) (leaf 0x19a2b44e88d)) (.fork (.fork (leaf 0xda17426845) (leaf 0x110e1a268)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xe5dc4250)) (leaf 0x1e2304588ad)) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x142854)) (leaf 0x4007e8fa1d83705e07c)))) (.fork (.fork (.fork (.fork (leaf 0xc20840c811) (leaf 0xd259d338)) (leaf 0x1ba2744a88d)) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x13b846)) (leaf 0x1d239c718c7))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0xfb5ef3dc)) (leaf 0x1822e450841)) (.fork (.fork (leaf 0x3e0400790ec1d034058) (leaf 0x1706d95b0)) (leaf 0xc21741081d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 10, 34] (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(prev h 24 6 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(prev h 12 3 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(inc h 36 5 (by decide))⟩,(up h 120 [116, 128, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(prev h 5 6 (by decide))⟩,(up h 75 [91, 107, 11] (by decide))⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 110 [112, 126, 78] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 18 5 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(pinD h 47 1 (by decide))⟩,(forced h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(prev h 2 6 (by decide))⟩,(up h 70 [78, 86, 102] (by decide))⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(inc h 27 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(inc h 15 3 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(pinD h 41 0 (by decide))⟩,(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 8, 48] (by decide)),(prev h 9 6 (by decide))⟩,(up h 78 [74, 70, 110] (by decide))⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(prev h 21 4 (by decide))⟩,(up h 96 [92, 80, 32] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(prev h 54 7 (by decide))⟩,(cycle h [14, 16, 46, 48] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0xb3d60234)) (leaf 0x12e23c43883)) (.fork (.fork (leaf 0x28c3183305609c11c21006) (leaf 0x1338b6)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0x760ac1180b) (leaf 0xdfdb836e)) (leaf 0x1161ab)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x13f84e)) (leaf 0x1fa3ec6d8bb)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x121812)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x12263d272)) (leaf 0x1c237468861))) (.fork (.fork (.fork (leaf 0xf60f41d82b) (leaf 0xf6de625a)) (leaf 0x1fe3045f89f)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x14c868)) (leaf 0x11e21c07807))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0xbe57523a)) (leaf 0x16a2744c895)) (.fork (.fork (leaf 0xc214426811) (leaf 0x1368bc)) (leaf 0x1c23644c859))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x12a824)) (leaf 0x1722dc53897)) (.fork (.fork (leaf 0xfe1c437867) (leaf 0x1458da)) (leaf 0x2023fc7e8c1)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x124818)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0xc21742c851) (leaf 0x12be50278)) (leaf 0x1fa3b4668ad))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1015fb260)) (leaf 0x1ca354648c5)) (.fork (.fork (leaf 0x1fa1f43d875) (leaf 0x1548f8)) (leaf 0x1ae34c2b853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(inc h 1 1 (by decide))⟩,(up h 67 [65, 71, 75] (by decide))⟩,⟨⟨(low h 35 [33, 39, 43, 51, 3, 99] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 5] (by decide)),(prev h 13 5 (by decide))⟩,(bitC h 20 1 4 (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 32 5 (by decide))⟩,(up h 112 [110, 104, 48] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 61] (by decide)),(inc h 20 2 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 51 0 (by decide))⟩,(cycle h [3, 7, 67, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 4 1 (by decide))⟩,(up h 74 [76, 78, 90] (by decide))⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 108 [112, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨⟨(up h 55 [56, 51, 63] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 128 [127, 126, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 48 [46, 44, 40] (by decide)),(inc h 35 3 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 23 2 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨⟨(up h 62 [61, 58, 126] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [41, 43, 105, 107] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x236a6e0c95b12b21f6c47f4dbf92b625643f089309b7b36a46d68c3b1b4e256c494892b1232242c47a8dbb112a229c45b88c711ae132c4684dbb9232256c266888e9b6f36cc6db89569b6725246bf894a9b6f36dc6d88db5128a251c4988db311b223e461b89291b73245c3ee8918986f30dc4874db39262233c3ea88d09b6b36c46da88de9b6336c46d388c89b6336c461d88b89b6336b46d888a89b6f36a46db4dad9b5236b444b4da99b5236ac4414da99b5235e46d2886d10de218c4328855108220ec3dc883c9b6f36dc6d68db11b6a369c61d892f186e243c4968919112e22a445c88c911be23e446c88db11a2231c45b88a7112a13444474c379b6a36a46d58dad1b6230ec6d38ce7186e36bc46e886d11ee220c488889711e622a446c88b9119136d66da8da7119536d66da8c3b117536d66d88db5115536c66d68db1113536b66d68dab110936b66d48dad10e536a66bc8da910ad35e64278d7910a136be6d788fe9b6f36dc6d38c3b1b6a36c46d58dad1226245447f8ce711ee30dc46e88cb117622ac44d888510e236be43187c110c930de47f88cf0fa22342673c8ff11ca1f5c4734db79b6e36c46da8da7187636ac6d488fb11fa23944738ce7110a226c45588bb1196237446f88d1119222e44548897110630dc42b886d0946219261bc84f186e2142673cdad1b5221c4439886510ae339c4284db79b6e369c61d8db51b6236ac6d68da91b4a238447188cf119622ec455889911362234442887110e6218c42c801d107621026d8cdab1b62221a6d5c87b1af621f26dbcda71b6e23326d3c8bf1b0a23026dbcc3b1b6e22f261dc8af1afa22c26dbcdb51b6e22b26dacdb51b62227444f888d110e21ec61d887c9b6f36dc6da88a09b6f36dc6d3888a9b6f36dc6d588789b6f36dc6d788609b6f36dc6d9884c9b6f30ac61488389b6b369c6d888889b4f36ac6d388769b5736bc6d5885e9b5f36cc6d7884a9b6730a461388369b63369c6d688749b4f36ac6d3885c9b5736bc6d588489b5f309c61288349b5b369c6d4885a9b4f36ac6d388469b57309461188329b53369c6d288449b4f308c61088309b4b308460f882e9b4336845f64da397d636863cf8be89b2b36545614d9f9b2a2b026cecd95157d366e6ca8abc9b33365455d4d97957236563cb8ab69b270024403800a9b230024402800a9b1f0024401800a9b1b001440080069b1700143ff80069b1300143fe80069b0f00243f1800a9b0b00143e780069b0700043e680029b0300043e580029aff00043e480029afb00043e380029af700043e280029af300043df80029aef1e843cc87b09aeb1e7c3cb87ae9ae71e643d087ac9ae31e5c3cf87aa9adf1bbc0054d6d8dda002a6b5c6eb001535a6374800a9acf1b9c0054d658dc2002a6b1c6df0015358636d800a9abf1b640054d5d8dae002a6adc6d500153566369800a9aaf1b440054d5580161b3c0044d5380161b340044d5180161b2c0044d4f80161b240044d4d80161b1c0044d4b8d1e001a6a4c68d000d351e34580069a8b1a240034d438d0e001a6a0c671000d34fe33780069a7b19b40034d3b8cd6001a69cc669000d34de33380069a6b19940034d338cc6001a698c661000d34be32e80069a5b196c0034d2b8cb2001a694c657000d349e00386550009349600386530009348e003865100093486003864f0009347e003864d0009347631d80029a37155c0014d198a2e002a68bc51500153456289800a9a2714440054d118a1e002a687c50d00153436285800a9a1714240054d098a0e002a683c4f10005341623a80069a0711cc0034d0188e2001a67fc46f000d33f6236800699f711ac0034cf988d2001a67bc00308ca000267ac00308c60002679c451000533c6227800299df11340014ced8886000a675c441000533a621f800299cf10f40014ce586c60022671c361001133861af800899bf0d740044cdd86b6002266dc359001133661ab800899af0d540044cd586a60022669c3510011334619c8008999f0cdc0044ccd866a0022665c333001133261988008998f0cbc0044cc5865a0022661c329001133061938008997f0c940044cbd8646002265dc0090642002a65cc009063e002a65bc009063a002a65ac0090636002a659c0090632002a658c009062e002a657c2c3000932b6160800499570afc0024ca9857a0012653c2bb0009329615c800499470adc0024ca18542001264fc29f0009327614e800499370a6c0024c998532001264bc29700093256149800499270a440024c91851e0012647c28d00093236002828b000d322e1388000991309bc0004c8784da0002642c26b0001320e0ae80009903056c0004c7f82b2000263ec157000131ee0aa800098f3054c0004c7781ea002263ac0f3001131ce078800898e303bc0044c6f81da0022636c0eb001131ae074800898d3039c0044c6781ca0022632c0cf0001318e066800098c3032c0004c5f8192000262ec0770009316e03a800498b301cc0024c5780e2001262ac06f0009314e036800498a301ac0024c4f80d20002626c0670001312e0328000989300040318002988f00040308002988b000402f80029887000402e80029883014c0004c3f80a2000261ec04f000130ee02680009873012c0004c378066000261ac031000130ce0178000986300b40004c2f8056) (q (ReplayFast.packedGroup 6 0x305460b4f77876a0f727bac6130c163b227b9c6a70ebd3c962b28f249ee31e8c15883d69edf07443c94f6d9e761e427b5c2290f293da6088810d0f4d3d8e7b187a29ecf3c8409c4f658226048c6ba4ef585023bd27b1c3a907a93d86472849911cd3d7e6c28d729ebb023414a4f5b86961e8a7acc79d0c6e208431a4f57858e0b3c6b84f5588621e2a7a9c7a519463d2a7a8c2490f6e38ba7a7cdab1b853d363d182b107b53d2e3bb87a49e930aac1854f47958a18245634f458bf61e2a7a1c16b03413d0664d8ef29e7f1e4c7938d7102ea072a79ec07f01163caa79dc48d092e35ca79cc3ef1ae13cde3bc87a49e6b18dc3ce4f118ee61e9278acf151e2133161cf839b19b633146ba4f33875e0ea43b04f318f3a09943dd82689e5f16d42dc879302d61e42796c08d01023cae16e82e31ae13ca63c88589102a160a793c0ab016235c2792c7910b6616342c44f238f26073462e81d09e43047478fc10f1ae93c761da83d69e371e5428285930bdd3c660b5819e9e2f18a431587a89e2b080c2db87929c6f129c71b844b0f353c4e0fe82090f2a3c462dd87909e1f1e540fa822a9daf182c3098ed69e1b19dc33d8d729e171a041eb4f098f2a036c0ef82289e0f1e1437d875a9e0b0b1416e83129e0702ec7458d709e0317042dc8791021e05ec74a4eff822a046c3d34efd8b6a17ba77dc78b087220242194ca399461cc43c84ef984c61e7277bc73b07e21e92651c3bd0f45324e6498ca318a635c277ac6470f393bce0d987909de30f5c3d14c558f22315462881b29ddf073c3c94eed8abe17d2775c7a503ea0ed471a4ee989d6202c2744ee788b21e3a6aacd551a9a0e2c76c87a49dcb1e442b285c70b113b8e3d287390b6a1dfc3bb4ee1848e1e6a76fc4eb102213b276ec7070e0a35da76dc1b10f213b66386870f1aed3b5e25a84bb0f513b560f8822e9da7115422b87a89da31e3c22f8ecf8dfe1532766c7950f12157c2f54e918a3e3a42765c78d069204ca764c5590aba1ea2763c78b08b63b162fd84309d8709ec1cd4ec182661e3275fce9b07453af607d81051d353aee3c786f50a6a153a75cc1af0f213ade3c587bb004e1e2a75ac6a71ce53aae7558b6c9d533aa45dd4eb39d562dba758ceab16e13abe7548bbc9d5b12f42744eab96d2362c5b54ea9976e36445dc4ea79d4e1e32734c5351cd13a9e6ec87e5026939ee73d8b809d4b39ec5c14ea39cf62e12750cb9105da2e4a74fcbd707162f6265ec39b073e32f474d4e9d9b1e0caa74dc37f06ee35d274cc5b50be13a5e2d687929d2b06dc3c84d678f1e15342aa8d671cd13a4e1d481989d231e341a481349d1f1e942128e7706fe35d2746c1350f193a2e25f80bf0f253a263ca84fb0bd53a1e1d287e5073d3a1613e830e9d0713ec2f54e819af6004402a4e7f8d221a646b94e7d82d6068273dcb7d1b1a2dfa73cc79501c208a273bc42519b610a273ac69b1ce71bfc3ad4e718d2a1a8c6b94e6f8f1a03ec0878dd89cdb350424b8d3b0f2207d4735c7750f4939a62978d769ccf0a141854e6580b2015c3d34e638f1a04c40998c671cc333346ba4e5f88b618ca72ec78d069e010c0984e4f868e393a72dc70106e21e7272cccd919be0e8a72bc7fb06da37141ce4e5587461fec1ce4e539a7635ca728c6ab1ae5393e142839c9c9b35cc2b3848d0b0d392e39b87749c9308ac3f782289c8f10dc3c54e4581060662721c3490f1939061d483af0ec538fe169830e9c7b10ac3d24e3b9b2235d271cc2a7054635c271bc03d008a1e2c24284a69c6b10a43d24e3381b60374718c5eb0f2938be125879a9c5b1e540b1822e9c5730746164d839b062d22714cd83168d389e6c18b449c4b360c5a14d819b0227e2711cd8113ed38866c089f49c3f36044f94e1d9b0227c270dcd8113dd36de6db898e9b7736ec4bd4e199b7625e270bcdbb12ed38566dd89749c2736ec4b94db39b662552708cdb312a5383e6d989509c1b36cc4a74e0b9b6625326dacdb5128538266da89409b6336c44934e079b6224926d6cdad11e138166d688ee9b8f371c46a4e039b8e234a6d3cda7118938066d388c2987730ec45a4dff987622ca6d4cda91149370e6e188929bfb370c4484dab9b5622026fdcdab10fd35e66bc88549bf335e44294da59b4a210a6fbcda5108137d660f882c9be71e843a14df18f3e0fd26f7c79f078137b63cb82409bd71e5c11f4de9872210541894de78f4a0b8c214842719320e441894de58be21e526f1c0290f1537861da87909bbf06d43c84ddd88fe129a6edc1eb0369376609d878c9baf120c04384a7088a1e2a6eac79503be08b26e9c30b192e0c3a6e8c79d058a09441344dcf8f3608cc13c82469b9b1a7c3ad4dcb8e721d7a6e4c6fb0f1d37161be83851ae930de041819c9b072cfc6c18b409b0327ac6c089ec9b6b36c44958db5186d36c66d68db11b8936d66d88db511f136b66e38dad11ad36c66d68db111b5371e467848311a1371647a890b121a339c4774dad9b5a369c4634dad9b5a30ec45b4dad9b5236b44534da99b8636a444a4dc3911a223c6dec4610f1d36de6dd8db712f936ee4b78d8712e136de6db8db51b6225ac4ad8dc11b76243c47b88f911ce236425088d09b7736cc6db8da91b5a30ec6d88da712d637044b689551b7e25044948dbb112a229c6de88b7118e) (ReplayFast.packedGroup 6 0x38566ff89869c33259470c4e1792c6385a7f6cfed1c29384e4af8e149bff37fc7094fed9bfe2582708c93f1c213e7e49e8e109c1f24ec7074e0d9272383a7f2cfe51c19382e49a8e0c9bff37fc7054fe5926e37fe6ff891a9b5f37fc48f4dad9b5a36ba702ce051b5d37fe6ff89009ef724146ffcdff11d13d3e6ff88ec9af335e47a75023a0463d3a715cc1b1c5537e64148df89fc720ac6fc4da19b423f8a6d1cda31ef536866d08fe49b47368c7cf4ff19fe23fb27d4cfa91f493fc67f88fee9f533ea47d34ff19fe23aba7d4cfa91d513fc65d68ff09f532eac7d44ff79fee3fca7fccff91fe93eb67d68faa9fef3fdc7514ff99ff23a927d6cfad1cf53fde7fb8b7a9ff33fe45bc4fad9f5a2dda7fbcff71d613fe67fc8eb29f5b3eb47554ff796ba3fda7fccb5b1ff13eb65ac8fac9b2f2a846cb4fff9ffe3fa2800d0011ff5400e8018ffca02b40548085017a02e3eba807d00f14d2404a80cca41203136066c08fea9c47388c8054e219c42403270fce1f203d387670e90209f633ec44eb8e1a9c2725747094e0b9266382a6d4cda91b8d37fe6ff8e029b5336a46d34dff9bfe38026d4cda9187537fe6ff88a31bfa219c6fd4df99bf237d441f4fa39dee3e8a855c2af21531a043cd4f5d9832306c7154fd58a423f527c8cc531f21375e0418dd69fbb3f743c64d899b123d727e1c1d51f85429e37d878e9e37036c78d50a587aa1e8a651c73b19453ade75b8de29cef39dc3d250a39b0a01e2850cd9306c9427e0e98792a13b07343c9509b9b0e03da84cc1c90f25425e21287a4a12b16c43c950938bde1e52848c5530f1d423e2a7878ea11b15443c7508b8be61e52844c5ed0f2935fe6bf84f2a10f16a43c950858b561e4a841c2490f3542061ea87a2a0ff1dc43d2507d8ede1e9283dc0250f1541e609c878ca0ef04dc3c6507582621e32839c5850f2141c62d78792a0df160c3c8506d8b161e42835c5890f2137be7eb8deea0d3362c33950678c461e6a832c4270f49418e0e58792a0c310b43d2505f9b1e1b7282ec22b0f29416e1178794a0b30f7c3d1505787b21e8a82ac3dd0f45414e1148794a0a308b43ca504f8aaa1e3a826c4390f15412e21a878aa09309943ce504784d21e72822c2670f39410e011878a9afb35f423350418c4e1e6a81fc6210f3540f6312879a9acb187c3cd4d6b9ad6359281dc1710ada1e42689c7931a22344c2d7503984fa0e6a81bc6330f3940d604780911ae140ce6c4865ea06307ac0fa902f8f261ce43d2502d83d607d43c98dcb0f4940ae38987110f513e763d18fbf876a3f326b2cd651f7d3f5e7eb8f9ca0531e341a48130a04f1e0c6e6502584fa0c2a6bccd7910d5408e6bc88689f633ec44ff50219f62280280fcfb11405407652b8a5aa037295c52e501994ae296280bca7f1505405653f8a84a02729fc5404faf9f5e2a4a808cfaf1529403e7d78a909f5b3eb45b14fab9f562e2a7d4cfa917653e9e7d38bc29f4b3e945e54f9f9f3e2fca7bdcf7b17f53e867d08c08a01b3ec4502500b9f62281a804ca5714bd401e52b8a60a00b295c531500394fe2a1a800ca7f15113ffe53f8a8a9ffb3ebc54b4ffb9f5e2a627fccfad16c93fde7d68b669feb3eac5c64ff39f562e3a7f8cfa917693fbe7d38bc49fdb3e945e64feb9f6228227f4cfaf15353f9e7d08c0a9b7736ec4c64fe59f3e2fd27f1cf7b17f936de6db89a49fc3157c2b0839a9fbf14e42988d769fbb0cfc08e81389fb703e40808d749fb30e6c1d1827519061e9a7ebc3b70f453f5630186f70db93f4e79381ce9fa300ec3c54fcf811606727e6c3db0f453f2e07f878a9f8f120c7e34fc98d2e3cea7e0c6a71f813f1e2b9810b033134566b28d151aed376e6ed87909f8b1e3409881011cc53f0e0f5822e9f831be43b34fbf9a2235da733c0db1ccd3ef625e8e969947328c208877899ff33fc74b4fbb9a02340c74b4fb99d2631ac0ce4fb780fe35c27dac4b7097a35ca7d9c5650af138260fb85cb0f2136d63d1834f07a937de34d877d0ebd369612682530f4d37062a6878e9b67129c2548dab89023cea6e1c0b51ae136fe79587a49b5f36bc4834db79b6e36ee6dd8dbf1b5a371c6d38c3b1b52370c6d58d7910d221943c68db30f1600fc4314db39b7e36b46e38da7187636a46e18dab1af221a4432844710c536fe6df8db11b66259c6e089069b7f36cc4b48e1112ce36fc49e4daf9b5e339c70289089b5f36bc6bc88691b56370c6d48c3b1b4e371c67388ea9af335e46d28df5105620a46fb883b0f6620f26d9cdb31b6a381c48c89171c121f744984fb18f1a27ec0b389fc9f5f3ebc3c98fb10f2a2a3c0f98a8c9f5f3ebc3d28a8f0b922a327d8ca8f1e2a2a327d7ca8f1e262a327d6cb5f1b122d827d5cb890d522e1a7d4cbaf1b1e2ec27d3cbc11eb62efa7d2cbc71b262f227d0cc05180e3e847d1c7410f253e866038ef718093e7e5f787a3075e2fc27bdcbf717f23dec7cecca30f493dee7bd87a29f3705ac0ce4f9985aa0b5c3af4f979aea3a6c19e839c9f2b11e46b94f939d3638f27c8c30b061e374c6488f8f995235c27c6c5290f513e2e09081170f4d3e2656285fd158d3e1e56f8ae10c36183c3d44f85807604c27c1cf211d813e062c387909eff1e742fd845d0c713dae3ca81631ed53df66c68d729ef72fdc1db8bf89ef3))) (q (q (ReplayFast.packedGroup 6 0x387450a5161958a08d4563515f890613928aec73d0de21d8a8adc5610f1d44661449118a2b316d479787930406377a8abc4830146129a8aacc610f4d3d467a8879aa2a711648a8c47d09c9453e2778d491eb145363cd845908be1e2c3ce8dcf807a373a8a5c7a51e26425a8a4cf130f49451e4de8fdf1375328e6648ca3226235d28a2c79b04f63b827c1c7b5020a3e0a8a1d0eb1d8145061138e30a27f11f43c5513d90c643ac432513b97b237145eb51399326047c4c85137890a11142534e518d5a394289ac4ad2267027404b8d70a263361c76c512f999235d2891c285224544b648c80b3122d44ae58a862f162534366868d0b20e144a628c85211db934266868d0920d5394e6808e52a24f1e447908edaa24b3c8475c5123851209f488c879ca2431e3c37a85352119447e0d09079223b31bc730511b8bf6444a88cc79b088a17ec6b2511786160c3c6538e38a22b05b40d051138906021c7aa4f95890e3e52886c2a3221944462bc808701fe1fa40d150f986760d046ba4eaf9722441c5c94ff597b23b645eb4ecf88ba3b3a762cec50f1542b634986ff0ecd3b162228ec4a20f1acc8834ca199423a527f6cbd90e162f5a6bccfa51af2383470b89891fda384c4d78e151c3a42b470c898b133e26d46dd8db7134626dc6c089cd1fe642bc7fa89c91d52287c50d8eaf146a28c45168ffb200e402480d90131fd23aac80b90b31f5e40446cc8ad715a62b3c5788aed15d22c2c5838b031b8e2c9459090f8a21f08ec74e510d8622327482c510b86221fd41874f8b9ed23e2c6ba510980b23da46ba8121022e3992883c6b11ae544166538d70992332446b85103891635ca880c2e905de1e9a87dcaf315de42dc87d50ff850a0d341cd50fda1e21e4287dcb0b160e2c8c58f90f99c3640845a98b51217637f45d18da6a1e343c43c650f78f4a16d43c950f588260c3a879c7210e4e35927a4c2851e9143c67909078a1df00f43c550ed895643ae01f84470f1543a603e80891ae1439e1dd8fcca1cb1e340218ec9869a41d2677cceb19de3b22871c2b50f45438657f8b1ca1bf2bfc58b50dd95962b926ffcdff15d5366e5658aea9d673acc6cd500fa01e366a6cbceb31b2d40668078d96a03728a480d4fab9f56406286dca2920313ec67d88a109d5f3abc50b4fef9fde27026d4c9ab138142fe7f789c69c2b26ac4e3500b930a265a709c98513393f967f28e129c17382c709500da01a402c7f5cfeb1bff37fc7fecffd1d673acc751cea31f573eac7facff51d5f3abc7d3cfa71fdf3fbc7d2cfa51c2a3fb67f28fec9fab1b947ea4fe59b5e3f927e1cfc30f2935e66bc90bea047408c6d44e05a04638126d6d0231b59436681190bea01b408c806500ba046402a7f5d0231fd537fe8118dfe9ffb408c7fe4eb3a0463aca751d0231d453eae8118faa9feb408c7fa4eafa0463aba7d3d0231f4d3fbe8118fee9f4b408c7d24e15a04638527f6d0231fd93f968118fe49e9f408c7a74f7ba0463dea6d7d0231b5d435e35a8684a1ab1ad426450d38e2a14f2868c2170795433e17a80a0a19b0e3412150cb871a0542864c38d024d431e1c68048a18b0e341ba50c3878e0f12860c3fb07f136c61fb82109b5b36b46d850bf9b5a2482702ce05217d3d3e7a7891c9ef73dec48e4da99b52247285fcda9124536be6d48dae9fcf3f9c6084da197be368285ecbdd1b4138065ef8e009bf72f747004ff19fe22f526d3cda717a93fde7fb8dfa9c07380c6fd50bb9fee2e6a85cce031735360e5948d829b8f2ca46e350b7964e371a85acaf7161d42ce57a8b0ea1632bdc5884d959b2a2b727ffcd9515b5404e8098adaa00b40147ff4ffba00a3fea758ceb11ff542be5118a389f3f288451c4e11944228ea6c0c9d11b0136de6db89b89c0f381c7084db19b623e7a856ce071f3d3d3e7a789029b5336a44814f7b9b523dea6facc13182d37e641d8df8987720f46fc4fe3907a3f8a7d4cfa917a53fe67fc8c3a9bf73fe45ce4dfd9ff22e5a7d6cfad172930ee7d68b989b5336a44754dad9b5236b27a7cda91e9d3f9e6018fe69f4330047d04da197ce3682700cbe51b41368e5f18da29fe32ea47f84da7974e3fc27fbcb571fed380e5aa8ff69b072cf46c14dc79676360a714cb391c51386e59b8e289c4f2cd471350219666389a712cb311c49407e5978e24a01b403458c500ba0162c02806d00b15f93fae7f58ae6a0173fac5714dff9bfe2b327f5cdff1591365655a8d94a0272acc6ca4d9f9562367a7d7caaf1b3d36765568d9ca0232aac6ce4d9b9552366a6cccaa71b353ff67fe8d989b2f2a8c6cc4dff9bfe365a7fecdff15493ffe53e8ffe9ff729ec7ff500194f240027f4ca772001400e53a90029d5729cc801501594e2405280bca6f20293ace7599016a01f29ac80b4dff9bfe403a759cdff14d9401652a90049d63294c802500794a2401a73dca4f200d402652690089d4b292c804501b9492406a80eca4720353a8e751901ca033290c80e4dff9bfe4062751ca451bff37fc5134fab945637fe6ff8a0e9feb37fc5094d8193d23602711c9e71c453fce4f28e229c43278c7104ea993c2388270fc9df1c3d38764ee8e1e9d5f3abc70e4fb193b238726ffcdff1f613abe4ed8dff9bfe26fa7d3c9c31bff37fc4d44fef935a37fe6ff89949f4b26646ffcdff1305) (ReplayFast.packedGroup 6 0x472c8b0878aa55702046b852a99746369a953c1d50f25330e8148cc31cc54a964c9917313214a8e3d2873923054a8620483af0ec14a7e0eb92829f971e3487584451f9640a267cc4a719f212a294ec1f523354a6e4de89bb253314dc0a38792a447058c91152978efa382481881eb1cda1e4c6e58fbb1cfd411e7989049208e36f47aa86070f154a561dc9054a52712a440984aaa5230d24840528f97464a367008ba11f514a2e5f08e9f1bf54a26570861515bd4a1e1558db49efb123c7be52859fae3ca2941c1eb04614a0637f879ca4e3121c938527f854649f6171830ca4f7107c1ce5279892e1e4293bc7a305460ecc77852759f461d72939c16f1e563a3a938cf3b095149be92383a90eb549b60ea92210f253df624d8f7d226549ae8dd878aa4d316cc2da8791076a1e92933c45f0f1d3a4e7498199248e1a9c3ad526586da0d041cd52638ae60682930c79102da06846338ddea4bf0e741cd836d1d35496e92d84e4a4bb352c786525b9a0213b292cce090461495e72d839aa4ab39c42744e1998da39826c0c36f207145d63ce86431eb240dc6a485f71ae544f601d8e36a1f70d243c6521f85ba0c42695cd2b243e43ea8e8d21f1a5647428dcd1b9227a45d26bcd1b9243e44f46958d789ff3487c7fc500da27a46e48064feba37244f47f54ffda37244f47fe4ea3a37244f47514fa7a27a46e47d34fa5a37244f47d24db79b6e3602811d13d2045381689e8e049e9f44f47a74f7ba27a3dea6d7d13d1b5d42fe89e91b9217d384e8dc8e129fcb44f47f24dad9b5a386286cd13d21b1380e90f8e029d6746e489e8eb29bff46e489e8dfe9fef487c7fb50bba43e42ea7f8cd2b1fe1402e8dc900a9b4f34ac6d34fa99a563ea285cd21f217137f690f8dfc9f5b487c7d64fefa27a46e47f74faba37244f47d54d97a27a46e46cb5253a3722622928d1b9131536ee6dd89a2a49f0b5c16a875aa49b3cf43d24d019a02350c6b94f4d875e3f5c7a6524b856a42a2924c0ff0f19491e1d787a2a48b148c083878aa48743ac3c6512f99b644ba920c00f0f4d48fe3c883b9199a377a836c16921213b967048ee520da3a5c6a08fb4a47b17242da905ca4773ed4275520581b619f49024ec98f1a00f47644ef584f23bd46b252398ef61e9291bc163246b09f491152338a6614b43d452318ad64252730ccdf1cc1421e3c990851036421a917c45f0f1d48b68ce878aa4572c543168b12a45317dc8195227a03e389486fcd1921bd48966348d74a4470d241cd52218d2e381e39f875e9b73075478c503b82ee40ec3c94db79b76269c6db4dada27a36b44988db91c0d34665958d191659487e5b990ab16e934ae5e88e5b179d36ee6dd91b9a3721e2c3c68981020e25fa8dcc78f1302148c4bf513da27a1e32703d0d91c0d45868b091b90f3534b66968d2b1ea948761589202a4373eec2575219a0f21f0c6ec52178fee415290ac8e52266239a853d0a702c61e32909cac5046e2b1a74ec1091d393f4e7e98792a423025404d8d70a41f16cc2fa4f939f261e92906cda91f61482e0438198a413315c77952078f1608cc8214cfda09633f47aa50a7a14e1e3c38186ff0f3a1e8c3c6834904fa0e6a902d0ab24070b4c8125201868e0a141cd51ff8cfe19f484091fd868e1e6a8fdd03b0aca06828fbd1f70f2547e637d878ea3ef39a483851f5a2e641aa88ac0f9222947ce6de9048a3e33f6c8f7ccc91bbd38267898e08a3db08d43cd51eb8772377a8f4c0fd23cf05b40cd51e5856636d28f1c4590a3637028f0ccd11fb546d61a291b4a3bb1e941d58e9b23b9477e0b980fd0341477671e83cd0749476e3d283b502da3e4a8ecc4e519f613a28ebc173033d47561d88ef0a3a73f5c7784ec3868e3b0a8e8caf316162c8c70d8dc716a642ec87d8da7159e2e8c6cc8dfd202e2d4480e9021145a2c7c50a8b071c3a2bb44e28ae115be18648a351cf969a0a245a55131a26237128cfc2cd233d470635391c10f39473657087f315bd472e562823d158d472686d9018a38f1e540fa9050a38b467c18a51c3923212fc48b5163a02e271480e91631459470613c91bca37f2e445c982f305e235c28dec6a90d3e0c2a68ccb150ff22c4a77dcefb1a32423a8ddc0ff033146763ce845d233946e65628607158d46de58a8b1304b2093c3d351b5867e35d28d9c5750eb546c65748b02a35f0da479851ad89c637028d2ca2d234946ae34f916ea2d31cf439a9168a3532c5412b8b12a34f239424e88e6a34b407480b5199898246628d1c10301fe1e2c22c91971dd146862d2908ca33f0b146b8519d8f3a19048b8519b8f2a058c82d51999e0612e46c58d72a313040c07f91891b81465e2d2908e9fab363c7ea4f8581fe3e128cac7390ec5464e5c886af172546466de8dc0a31f40c43b1518d9dd21e2a8c5c3691ae9461e8c384e8a31311643c551878a8e421a8c2c27d061d460e7288e6aa30309f43ce517f8de61bf46bb517d9a2e41aa704ce090f4945ce2959172a2eb43647068e17131245d28bdcb1504aa2c4a8bccc9d1de5394e4c98f65132135166a28e52a2ef2e445c982e105ca35c28bac99b1c26264c705857f11ce408a8b9c5251aed45c62fd9036a2df1ce43b0516d82e205ac74b516b9ae63ed423d84eca2d31e940f88792a2cf0e041bc8d74a2cb130425c8d72a2c7)) (q (ReplayFast.packedGroup 6 0x4cae6559048a4a339a48474da182c6414a8e8cf8923a13ea67d48da09c033ea47004dbb9b7626da6d6cdad24a14ca6291810b0f15442602b9108a35707848d551598b7245627c1cf830f19328e66d8ca2a21b44343d1530fa61e1e92962d2c50f4549b60f0926ca5d7157c97551e3a3c61e3a8f2d1e50f4533be22c878e9a3b347467753278df61e3a736ce091cd94b1e1b692c6a53b4a743ca5219a4321e328c8d15b23214b4e1f3840a9a7b0ee46ba4d598df21d6a981cb03160a4c0c57d500d85ee418298fc5b5263d3efe3d182b11f7d42ee3218e5e9bff1be43bd875ea07b40f46998d64a61f08049874e3d9f4638f26cad0650fda418285fc34f05564202857caed15d22c1c5818b2526014c9622d84e49f13472c7c4879c991f13ec23f84e4a63b0e6c7f0931c997f491c1ff8fa30ec54c869908cbf22b7456c98ec1690f2932fe3c78cbf060e4c7464792470f460ea46e64cbf87a61e8a8e3c7950b66424a647d3210612256417d8b91060e2d2c7158c8f21561df43c188250d861e1c36086bd0f4a3de43d18bff0f2a2a7c15182ab05620f4c1d7816922aa471c1cd839d20a641742028cbf19a630343ae8e9b1fce4a2c3c68cc321d636b49288dbb0f2245a43f787930e7e361c4d389b70f1a29947b08e09147a23fc57c879b0f1e274c96093251b6e273440a858f1fe612bc51290af09064c4c0ef81891d62287449892bf20f228d4967848108ee3d946388e7b237235cc4c98c3b1fd226bc4cf8fa71b2e42fc7d789b31c3e36544e48a151d5228b450c901d1462405c7528d991d562b448088dff15b22b5458190b515e62bbc5858b07164a2c846c18e2916a642ec8068d59207e34f43088f291aee167c302907b1b7a3584847500d95f21e6c56390411fd618548708adf1c4e40345a88e251bfa2d3c96953239f5a2e92990d0ab06120bec18393210efa1e0c41286c30f0e1b0435e87a30f2a0aac15883d3079e0ebc8e3915526460ea43ae53238f2a1e947d1931f20c238d41bb81f10f264c8c1cd9053197e3a6c6c3878d198643ac3c891690e7e1e343cd9325102a12bc0c49079090211dc7b28d73264e35648208d3d0c223ca46bb859f1ab642426accd590c3a35dc3999068a64f1e6c81f8d651a7a18447948d770b3e358484853258e7e129c25484811e754c8e0b1878ca2ab4ab43c751c7875e1e543d291c71dd610247d1878f255a1d72990d3210f454c7638186fb07354c86990931d0f2a140c71890890b223c4c3c887a5040617243c9531da63a1e3a61cc5910be94c761d483af25723732990c3af06124c8498e83a9187246ae0ea91ab0f2530e611881630f194c761d783cf05f638d41ff8fa30d3e1d82990c3af079e0bec3ca85031c6242242c883a9264238d47d1869f0ec14c861d583a90f221e343ca83af079e16d479791590236045479093211f461a7c3b053218f1e0f3c77983a90f1a0f4c18183071cea4c843ce931d06d205941d28cdf06f2337484c904918724552990c6fb204d4c7e3d28f131c694c763c69247075239d43ce92351cb6373298dc7950b2216e48495161a2c2129a8cec79d0d36467298cd055034e066a98bce7f0eb53e167c2878ca62b456c0b18e30a627282c81d8a0ca24b44943c853118dfe1a4c3ad530f876a38f2986ccb50686497a984c37726114c2e08080f91d363e5c984c3691d0d4c1e222844b1d6d4bf604392fca60b446c3ce530395f2473486e5301964238a497791cea5ff49fc7ab830b061e0b7471c5209a0ce208481f4c5d98ba482297ec78b088a446a97dcdbd1b814be63ce845d1eb1491692292e6a39f4a2c8e78b512551446e043878b08ba446a67fc369246933ee67d8cfe9b8702b46e152f79cd2421484a873d0ad235da97ac129074d4bce6698fc4a5e338a49548b5125df40847138d1916353b3e07f81031d9e1e2a976c16f03354bae8ad839d069a1e32974c6931c0d325664a8d70a5cf067c3e9819aa20f0b94170910725cb36146b850838f261ce48384e2f8f161e6c7179083046a111c7aa5179993e45e2971d17f1aee1cd43b152e189f611f42534dcf9b9e1e6a925c7a32496420296fc4fb22a54b763d182b12101397e3ce85fb1cbd4a4694887a2a5b7315c6b852d78a024b5a96cc77f232932668408c9920a9325e1d79054a3b71e941da816f02da476c6b88c971d1d4b5e34f84e49fef42dc5918e1b16a62c7c8108b511fee2c6c80f8b4f1ff23fc496acba51d423eb2969cfad174a3fc2968c7a50f164b2461d8fe31e5600647474e8ba1b2381474592149b130eb415382cd04723622967c919122e470c7818792a41b35d419d83b120a9405680b901514ce436c960920c9d17246474589169c7726ec8a3929b18da38ea966cba125973ea45ed52c98f1630ec00b8fe2a4a70fac8324e179c2e494a8eac33b23a94b1e1a083ab1d3b08ec74e52c586820eac82a51db82da1e941da91db194e3a3a961c23d0f154b064de853713754aa65a98ff71bfa4aa28f8d1f115c14afe27e9152a57b31c475b52bb890235ca956c6fb0e061e3495692230f4547c630c8ade9cc303e40808cdf1cc247c295cc6fb0e061e3495692230f454ace3c8837725654a0e0ea9282a56f0b1416e830ea41703fc90552b5a1d641d2959ce9b25633c84957c16d1bbd4ab637f827d0f39458640a84aea397) (ReplayFast.packedGroup 6 0x2c0c978d3a325e14f5e15590ab207d489e8709226a5e32c8497853d58f2605d43c980ab1ddd3d1e22f84e6a42b3d8490a8790a39739a430b9232a73f175c9cf4db79b76274c6db4dbb9b5a269c6dd4f899f121e6c8e58f470f394f4e3c584450c063d529e8d0751cde46d277ecefd0f294f3e139827f0f4d36b66d6921392b613fc4ac512d9c0a38347078931225a408a7a3cf4724261e2a9e6cb0715d22c945818d8326014f2e9458fe6a7934c047f353c7868e393c1429059278b10541864f4b8de61cf43af4d699ada35a47a54f35851209f43ce845f1e69473661d80191fc5473e9d193c31646386c6e38aef1d3e2f846fd91cf1a56408457c8b1f239a2ba45844c47829a311c0a453c395e62c2c5868af9239a2bb29e0ca311d494dee786937b1ae54b366fe8fad17464b329dfcf3b25254ef60588f2b1ae20ecc71a53bb891a3c329c8c48327214ee6281867d1bad3ede0458fb6a76f111497053b58f1e44a422c8dc0a587181c96153b39e5641829d8ce5920c54ebe1b3836b1ae94eb6883830ea6a71e4c97381d926a63f3c7938fdb07e63bba9d5c5211b814d76353935ca75332ec6598df51fce44ec6fd53a79a8a3cda9d2c6a50e521d6a9d1cb4d05122d2a648cc5519214ac61a28791256246d29d0c795076a49a43c893978b22422a9ccce09206239aa9cfce0920b94e567eb8ef0a7274e4c3d151ab88260e929c9c6bf272646ac36086490f364e748f2878ca7270a248d582b127261b0435f80e1272a4e7c118939d27320e6c9cb839ca73f058c3c6539da48e0ea43ad539b9e5641929cbc38f082e0f829cac1e10d821afc8d5875b248e4e6496e51ab9cb61e348d586fb0f1d46ae1449222a72311fc0cc5393a726058c3c651b3a65246cc0cc53938d7e4e4c07087a30d821aec9c891ab20a61e949ca907f272e4e1c92392dd27330d243c653979cb61c5c1449257073e0d0489886fd0f1d4e569c986bf0d821e8c7a6875b255a1e3a9c9c7a307520ac487d9080a3571e940ea879323561ce47a68e6aa7231e940708e09272208c491e92a6a723058c3c64edfa11a37046af8e68a6534ca43c7537789ca4ddc76f538f8ec2208c3b1538da2b6157c829538b95d240845848b1ea7133d6c84053878f0e1d6a9c2d2ad1b99458e3c98a652582458a9c1c69d26b94e061d487a2a40f3df425650ef9b7a11648779206a6ff4b0c821537d8f264664831537b9ce248a2920c7911d2a1fb476d4c338f16378c6199240a6f30e4c832527ba29249ea9bbc6a31f694dd66f187b720f54dce20a83a49d933b243c55371850a0ab416a830aa5b70a149754c9f9952327c96d514189fe456c8a0536f8f1a3c8490c4f1384063c4c3c885cb0f4944d63c88ef3206a44d29b6c78d007a4cb29b5c6a905a60b54739879ca6cf4d9c3c64d939b263d928a4c21f22b638c4845881f22914da627f8221212547be70c91eea6cf3f6c8784ce98f3633a469f84930f5218f48205209a4121e6a9b2c3b502d640ba9b1c489245149f60d38790a6c3035c9b08f57054a49f29b0c30f06160aa4795535f8fce066a916c03b008648b29aec45f09c948b6916879aa6b713ec2fa53598f460d3c77853579d363e4c64e9064a6ab1bec3b1535382d63e6c861cfcf1f6d319620d8c651bde082c8618212a6a3497c74d87fb07454d3e3c786f721214d363c681632051441664e91049f773eec6b9534b8d2e48ea9a4cf3b0959364e6c991729bb31e347608dd9268f03e48da506b9e423d948354f6da2b643ec83a5341a2b6058c8454ee59dca1e3499f85770aea15c4923872d26823db29a2c7871c614d0e7be8ef2a68303fc3c582ab0f361a0415891369edb3db4155879a9edb1a047b6915b0f1a0ac471b84ad226e1e2c9a0931506923a9c3bf8ed120aa1e943ce83b1076a4b1c13e879126123cec6ba8d8d18e238e40408eb6a6831e343c293149edb1e341a4878d05561e6c3409075056238da8fad1f50f213b963c692470692420299ed09f19c63bba657cf6f195e427a97dcafb239a2be275dcebb25f54cee79d87911efa3c8474a52979e764a5c3c853338f26354c39e91f6a67f4cfc99981d509f61e52999c4ff09f63dac3c6533fa67e13fc27d8f6b0f194cfe3d19247267e390c84082ab0f3642ac999879d26764cf43c6923702c6396c772533fa48e4cec99e878f0f461bec99f908121560aac3cd878d02c63b9677285752676370426684fb0e5a13fc3d1856f0ae241747048e971f7a3f2c8188f6d25254cfe72187a2a67b1e8c72192dca67713ec3ca4ee58e5a3b9427d87949dcb3b948ad818b09fe491c2f2933920b93b9627d879522b613fc82e8e090ade3ef43c887a30ade15c49238f3b1f023f5c82a83490f193ef63c9873f1f793aee2af878ea66713fc2bb85750ade15c49239333031613ec3ca81df03aa1e3c3c9872d0e563b4435386ff08be423c75d84e722b641743c985a50f2a1e8c77293398f461e341a49055035641e2772c7930f223b948b9878d069241e299bd15b21f63e1299ad15b0f4643ec82a81a720f1439e3d182a321cd4cce2ba8ed109fe456c27d9052a6630b7c16d87a6a65f1e3422284470f364cb61a79074a487117492152ab811a4aaa7a2c78f08be3702921c04324861e6a87ad0f51d0d43de1f183e921ed490e921803b1e8a3d526d0c1e11b41)))) (q (q (q (ReplayFast.packedGroup 6 0x356272ec78d0cfa19e43cd8f3b1cba0d3c95a92cca8ab407470a94549df316cca3050119f4637c27d7cdbb1fe64fac51a8e7b1fd23ebc9f38af116164e2c4d989c91d524fb45188ea51d5640449f48aed160e2c946db8ffb202642d46e38b9f1df251ec89692f124262c0c4cd91a515d151f62da9460a8f72e448838b92a8f30dec6ba547789f6424a9facb0b27862bea70fce1f27e93e0e80f8da31f41392e3d2848d1e7639447254e1b9c364f8a9e8cfaf27cd506e581941a9cdf39bc9e891b51f0551d607f936ca59b12ac40c84b09f1b264c4c885271f19489e2818f7b8b223dea8f5c7911e4247ac6ba52efa5de489c9665473893635caa38c0c1267951be47288e72802123c6b9546d8f1e114c299908e9ef716e42fa4d199a321e32673c08701fe51aa68cccbb1a313d3e7a78ce71ef5346607c936ea34b26bc8d25459820203e479787911e2a39847b7912f28b1360e07c81730341371e6e38d831a322c8aa2dc79d165a516a8d8ceaf236151ae0ec8f42a34f469c6b988e5093e239a82bcf150b6a3cbca349352a7bb1e447b78fd319b24f7280fcd9b1f122c245908b1b25de407c966d3e527e24b3264dd32908b237029a9c79126a60eec7798c9b20ad51a62dc94690f2131ce1dc9124a0432c94a32d4651642489c9f1902118e551a61dc811d22b138764e9878f1c2a387287bc79303ba3c546b890f71fa5519e3c7908d101a4242881c495220546969f989c52349514ea298ba0a51b3eb4946543d9c1650f2a32ce1b1c52346458f54638e721d9aa30cde5102e4222a2fc79d165a46dc954545d9326364c4c84f8b962a2c4c8d48259049e3e2a706ce0d2425516e8bd92a8a8b3456466d8f209dfb46549568efca8af33247ed518382023f6c79083bf1bbd46763ce86ff233936663cd8a65271626cc9f787932582272471193eb146a39ec7f48faf27ce38147069213133626bc4e28e2127da28c47528eab20224fa49e18db71d62404c57c90b5262636649f98aef283e2c1c80c8b2521b6360c7d88da92016382c8118919122e131426193da99f71e9467d9182a80b50148055455a80e28b28d8d2f1236235ca703c6911c0d514ea098faca8a3184481f544f8f2a16e42c690929aab05046ba4eb99d721fac76d4e1d9c3a4fd46aa544d86d23c826aaca2d1aa93c463d28f1120fe1cdc3978d72a8971e941f7930ea893320c6648c64a88f39541d1879d1cb6502a90fc2c7243d51167c59078a8871e7437f845d1a8d5106a1d9018a87f4ebc75f543da01650ee8b190daa873484c70791c3204550de81093e4a86b382c80554338f460d2496e543189fe140c829542f8d221cdc3b251d1995231746b84ecd9d9a1e529e0cea927824742766c5031d993be64728f7d11cd4d169a287949d331e543bf8e98a85b1e74a16904907423be466e823b282950b61b4836d282950ae3d2836b06ce4ff27aecc0f1eb94a8e3d2877d254550a68558ef098e74f949f8928f9bfa3eb4947509da13a31cc777542795de507a884d10918654dc606b9370a84b0dac3d293af077e3e4aa11c38704ee0e92a10c78b1fc630ec00680130f4d507e6cd8b091f12506e592941aa39b47343c5541da7e626bc9898d98a837360c9785419903e422a9bcd14926f1505e6368c6f1edd50567c190f0a827407c9f84e01882e0e72856c73f215935565f0901d202e36649f98ae916062c8497792f11c524f946fd93e31bfa2f645eb8ba31aaa38048a38ba11b523eb47d893f121b6489ca08d01921b94f2e9e58f78a3a33aac8e8940fa0224fa29edc79b15f23e1c9ed53458a064d128d2ce1d1b324fd48d2540d8f460ed464b53cd8f362be494493cc9c2f00ec70b4dc39232370c48b53db960e4f6aa05c69b270d499613e9264a81326f44dd93f7828a4fdaa03ce1d27e950168118e0aa8071dfc39c938ea803239424d88e6a7ff0ed477853fd9f260ec46ba53fb9b324fca6bec4491af94fe63f89060a7ef04f43d34f9f860a0e726a3c6930eba351c7ac4ff7870e09dc1ce4e17807a43ac3cd8f0d09514c0e3c690790f6a3b2a8b1cda91f614dd69ba878aa50f4a1c3d153598f460aac9ac52cb8e7e1a4c3ae503d9b362c247c48b1f25de2c6c9f2901f1bfa4fc45d18fad17423ea26adcd5b1ac240f27d4cfa91d3e4b2a9e0d3ed27814c4e98991629f133e249815213a426385a9d1d3a31fed40569899014a3a34c4c9d191d0a373484c8dc4d79a4263e249d18d789fd74c4c9098f891fd53ff698992131ff93a8e98992131d453e9e9098fa69f4b484c7d24fe5a4263f92705d2131c153ffe7c48ffea1bb3e2486e4e03a746380a759d31324263aca6cdcf891b3542e69d190b89fdf484c7f74faba4264c4c7d54d97a626484c6cb50139f12404a7d8d3131f6136de6db93131f3d38469898db71c214fd69898a14a7e73e2456753f1a7462d3a6ddcdbb139936b66d689a0a7df36ec4e753eda62628629f5d31314394fa67c48ad2a7cf3e2456b53e5a7462d429f1d3a316a54e2e6d6899ea7b32c1c5748b2527b146c694491b0a42f485c7e64eff9dfe41e29dec7a501564ef28d6d15b235936d633e867f1b6a1e6a695c5210a3235da954d3a315e62bbc5868b231c36360c9548d2b16a24bec9c553e184fa4c229efc3b51bbd4f767908ca0a187430c0ce4ca19942377a9edcae927b3) (ReplayFast.packedGroup 6 0x1e8ca1893270a064e747038791281643ec9c4878d0f4650c499390551fae0ed43d28ee30e7237dc3ce878f0f4641541dc855f1caa0df47ed933525cd502ea1893270f1a491c1d58e4128161ce43ce87a5069250c499385031c0e1e443c7855f1caa0dfc1bb93669c0f16448e35389a2b64e72834c61320d14e763c687a3069251c4a18932728c249a482a869f273951c63c780db0f1a51c4993850303be1e8c905878b271250c470382311e2a446434d86990f3a36d42af834919ce41543c8929f2062069461b8cfa9b6b3c546da850303be1e8c905878b0692415472a8fd7082e33243d28ee325464a5c1be84791fe23f6c72284aea2333c5428187a31b961d7c3d290310f2230e42af90fb20aa105c8545471a48e37329c4c1630f19339e2818c38a64f1e5406d932699f741547eb81ab228633eaa23cd7f246550a607c81a118de41e28fcd0eb22c14c9e3c6879503be058c829521b888a45829e5d3cb0f49430e646816f218533ee34c81f51c124e649518cfb0d6e486aa18c7a30f1a50c499391f92852511c673855f0f1d339e3c9879119ce1e2c0b581d906924e2473e8f19075643c4a389118a7130d243c9879119ce1e2c0b581d901f20404280938921123c4c7ec91eb196e4d4a9c4c10101f21e4c3c88ce70f1605ac0ec81eb1fb247aca388f9aa88f50a42c89446a64f1e8ca18932728621e34a1493890f261e44673878b03b205ac912819f1f9e0eac8ad91199fb23c54a304fcf87561e4c3c8816b22b607648fc821f1fb148963c8915b0f261e3c37d8501244a3c540f59088a44b04043c9879119ce1e2c0b5915b03b248947ec8fcea71350a42c894469d672c5412d8b129cbb140484454299e121e340b187949c47271470a929b1ca650d2a35c3ab23d53f663c98cbf28ce3dbc0a0814723d53b363c8879302d607640809224a88f50c4a238ecd0abe1e3a766d44722b63c22a23d43123f2511c76692470f1a1e4c7ec93b9250e1e6a7ecc78f03b246240cc54479e121e340b187949d9b1e3ca188ecd270a1e3a9d8c27b074d3bde1d590809c4b076405881c51e4e0eb48615431a8621e8a941ccdb19aa0e8aa38c79302d607640f59471250550c63c694310f221e4c0ec8e2502020eac78c4e258f1a0d243c981d91c4a3bdca1887911f8605ac9d88f19248e41e481490f1186239643c78e75288e1e746698cdb07363dbc831828303fe02bc7ec53b186921e4c3c8816b00fe022c0ec819320aa32641dc8f271ae23f6c1f993b0a8631e8c77b8e250106021c3c584830f1a1e4c0ec8349286251ac711859127721e6ca14916121d61e3c8549057240150a60418591010e1e2c03f808b090619e48ff942903264cbc72e84b11b1a3acc6b84e239dee3c22a35c10107564cbc8ff9160a0af334c7314ef79c4a01fc045878d0f2607648ad81630fca1e549a294610b223c4c3d1879102d63d047e98d711dee0fbc3d290570d3e3cca7a0c7910f460eec7a08ef0a44b04a49124e258f461e4c3c68e250f221e3c0ec946b1f36491c73a879d0d3e1d6c72d9234a8d71e343c98e250f2251ac08081d91f36456c0b181290f461e543c9879102d607641d692251e2a5182912c791244a377a712ce250f454fe63d28e9b27f23a3a854c39d1caa0a148ce879a9c4b1e4c0ec878d1b06389485487950b22140c98a834923fe388c3ca850326361e92854c78d1c4a1e542c88503262a1e4c85481d91b060d2471191bb033204049a88e9b0f3a0e74a238307050a1e2c9c491189c47491c1d58e9b288d42a63ca850326361e92712c69f1c4a1e343c990a923fe429c93750a981b6076485390a90f16388c72884450f3649bc8f24e5183b2058ca18823103e21e9485390a90f16394478a85910966125c24693171e76392c7a6942ea62f429c0ec90a90f164c5c9238d2f23663d5422c878e9ca311e42438e512725388e0b1823103e21e9478a859128620d2471190eb088a1e3c3cd922724020a1497992ea9c471e948b084a9090e3cec725942f1fae491c82a50a983b249bc8dd4ff18692395487584451f8a3fc43cd4e258f1a058c78450dfa826437c71252258f260eec912542787560f3c7c9522587723c9c99e9225213d4e8e59593a29d673f5c1d987a50b72392a7fecffd1d66509a871d0e321514e4e9c986c4a7e30a143cd5479a2ce1e9c1c19478a37f35c48df945aa51b504c9468fe69fe30da47614f5ba48e3d6c82a50b99e2a3e4a991d437163637f4a0993232171380e7018ff0a17342e47f84da7a172369a712ce2527e14fbe9f78e229b7736ec7f953f3a7de3fca6d6cdad1369384e6d689b2a7174e2c4d94fe59fca384a705ce0b1c25402e7f2900a9d673acc9f9500fa01e4fca714ce2927c5389e71393e49b3f367c9f34d9d9b3a4fa2711ce2327d53fce7f993ea9c4338849f64ea99d524fb2707ce0f24254d4e9a987a2a0af415c3d14ce99a6e33a29e3d3c70f453d467a88e2ea8b316e4a2c52278efa489a8c1d1830f21351e6a3879c9dbf3b7c3c74c65993a31929abd3570f4951dea3b8794a8eb51d43c64d19996a3462a24cc9d28914ffe9ff87a2a73307d49cc53638cf64d8a8f7ccb123dd4cce6a79332a56b396c1b94eb99d721e42a30d4610f29485e90b87a29b2b36543d25389a48e4e229b4cf1526d136866d08794a3ab47543d14d598d4e)) (q (ReplayFast.packedGroup 6 0x35ca388ecd07561e4c6c1913b14ce269c54e88ff01b2034427f8349075230349238bff144a09f49ee855f17c2395467f8ee32616495c4e991671fb6394c73181810f4a37d43ad8ccd1996332498d8fe71db62b7c9ac8791147e37ec6178af928121a947d753dd8f460eb4930878f01b651c4766879309fe0d241d590891c663c542c893dd0f220e9c67394591e853b363c980db09fe1e8c8ad91412112164478a87911d9a3d0aa38c4ff0f460d241d483ab248e381c3c891152172456c2af91190f3a500c3d28e9b1f3e4ffa9ced4251e1949863d18349075a0eac9238fb924c2456c3c7855f26d63d243cd939d0f263f2ca388f271ba6120c03f80830306064c83190791cb231b470c8f211aea39543c88cd10f3a16446e24dd38f461e3c92383a91ba6502aa38d4710f45374e3d183490f1e3ee4923936b273a1e4c7a4879b24c2157c8ad83a9075a09f467f8ee324ae374c7ed9329249206043ad8fd31c4a364427184e120c6423c9e98fdea73b1e8c7dc878f248e4dac7a4879b24c2157c8ad834907524e7403f80870f163f2c6fb828904fa1e7437f915d0bf64bf49278d2b2156448c6b190409bef1e8c1d492471f72495c97f8df6a73b49843c787a31f72491c9b58f490f3615742ac855f22b60d241d483ab28524e747e5932924921e2c88c879d28861bfc9c7845f28063b142fd946d211e1e9423c8f95209616642d28e9b1e1a33a41ce82891efe410468e8d3909ee35fa88cc27d24be495c6fbd1950f494e763d1834924c2456c3c792470abe0ea47718eb50f393b8e1d593f19caa4fc491a5261a4c21644771816324b149863d1834924c21e4c1d68791273a05aca308f151e823f4aa05ceb50f3949869308ef90b22058c92c52618f460eac3c8939d28fa518468b8f15249a49829cec7a30752491c0b190a7231e08c285cd47d2112345c85c547185463bc464e83109b8b1e8c7788f0b1c7212ac6c68dc4a17f42fc3d153b9a64e0662926c7a328c251f4934924d263d5096246847909613b8e2c88e889b8b3cec350922899cf1e4c0b587a30f4a08049de8eee9a3344c48838f36a6df1e341b3836b1e2a4dbc68c8ce71b8a3b8ca124dbfa7aa16e46df53dd8f261e440b593dc99cf3a6c74383671f2d379e6f38fd2a3071e4410091829bb30b841728fb6a7ab3c549ea50f7a2b61e548a4908b27ab16cc9ea52af8f2605d40b991fea6f735cc240937aa61b1e4498693e11e424abc7cb4e2b94ca1e4c9608dbb146a39ec7f493d1271627247548a311d4a3aaca078af328de3814a1c899b135e4c4c9fd8aef161a36dc7fd901321624f346b9845f0d4e3ed423b84eea7974f2c71553a9a75238aa7bccf791c5537d66fa8e2a9f5304b40979256a5ef4bdc3c94fada1c2389c6fe8ba31f5a3ea26eac7390b6a39aa969c79d0d4e397a8ffcf2b27f1493e1d692471f72493c72083110e7236fa771cee328b14fc6669911ea4b34d6c92c8e82a4c349847c951c9a392407a784c79502c63c226cdc9c927dd50fe4cd8daca41b48343d1538d8e7e1d729eccaf11d56405c585940f27f6371c57693d8a1531e2c07f90749f731e347dc87870f2a058c78453579ae205cc9ab5389937a26ec94d8d549ad70e548304fb98f461e341a48fb900fe020c04584831ad6456c9c481e30f460ea43c6920b0f1613f492590551932420493e8d7125ce0b2c3c78cc51fb60f9c2058cd321520c249c64cc599a20ee48a191610f213ee66b5915b1e121e349c487a30752078c3c7819d033204047dc8d6b22b6482c3c584fd0abe43ec6629055210250fc3d28d9b27e20ee49b391ff275e4b4a9f8c79126364fc49d78cc9060e0e728ffc7a3075242040b78e389b370b549c44d6ba7121e8c1d4878d069242046b583091b4135ae9c48d6b01161e8c1d4878d1b360d2464c807f010613f40f1920b0f1647fc82a878f210237549739329020203e487b8163198a1e749f892fd275e0d9c3cd8cc919a23764122839ca1ef345c87b90889bab1e341a4927d02c6345c3c9816b0f22164498a4c9b9a2e1e4a6b5c78d27121e8c1d481e3033204047dc920b0f16366c1a4905521020b543c78d6b1935366e9c487a307521e341a490810612366a93ec48302fe4cbc93e4d9ba7121e8c1d4878d03c61e3c37d920b0f16366c973932908b237026cdd3890f46078c1d4878d24161e2c3c786fb069213f49258d9b1baa339c041848320aa06943c89161088a4a1c3cd4ce78752078c64d4d9ba7121e343d183a903c61e3c37d834920aa482c3c58c9b1b364b9c99484591b81366e9c487a307521bec6cd8ce702d61e442c893b9250e1e6a673cfd70f2649a46738791076a1e948948ee29b3711646e04d17a4d2518293ed07922c249f26b5ce5b081644bc18383a4a87f0ec4a1f4cc58f460d246629055225e395276ecedd1ad6345c7945441a01651046cd4cc585b20dbc2054c9b993606629f8c16305aa102c9f88cc4a8a7514c7d45327a3121e3a991cb2126453eb65d090df1f5939b67368fbaa7e346749f854319caa1e727c4cd9b1f11479e07c91e69dfb3bf43d251cba396183473453898f1a1e8c1a4878f271250c49938e5b0dfe40e43ce53278df61e3aa18c78d02c6456c3d19431264e51c482a926928c151c63c6816322b650c499385031c0e51f43c887a526424ffa9c4d38928e2) (ReplayFast.packedGroup 6 0x4e76354911704fa1a9c3ce510b9f72396c37f879d05a609f48858e84a1eb1e8c0d0878d260a0d241d5924721723ee465f8e5b214e49848ad878f26d61bfca30879d1e5e09f487a87a4a217104c74352618746336c88f5305a1721e8c1d48fa3248e1e149aa878ea7671e940b7816d276542e685c877f0f4a1e8c3c68349260a020c043878b24c242fc82a924b0f360ed43c88591276d49863d1878d1f7242e43bf87a5069249dc9828fb71b1a021c3c5808300fe3d5c79e84830326498488584ff20c20f3c1da83130f220a143cd8445273a375a830d3591de21e6c8558dd6a2171e8c1d592471f721e343d2834924ee3d5c97f831122163a141e7879b0f3a41842228377072a371487e5261a1721dfc3d1930503260eac3c68fb90f4a0d2479e807f0b221e446ca837721e20e5406192fea60b1e8c85c878d06921dfc3d29305286642fc905905524961e6c3c583b50f2216449db53058f461e3485c877f0f4a1e1492383ab075a0ea498292610f1e4ca407c80ff1d361e2c70784ff01ae036c6b583b507621e447ed939b27c2393c3ce879b08ba3f2ca2185fb1d8a33f478692709c1f1e3493080ff0f161e8c1d590b90f0a1dfc3d280f91d364ca47dc878f260a0ea41d69247069249dc70783cf076a480c90f87910f3a35c437f8ecf08ba36149ea915b0bc64b6c1ce879b05123f2ca2185fb1d8a3dfc8258f0d090e3e548208f3b09aa347668e8d391afd383e3d1834926b23bc47b8879b21564eda930d0b90f0a1dfc3d183ab13a64c145ff83a9181a4f2c1d6878d06921e940d0878f24c213fc06d8d6b1fae0ed41d88e0f02e650a43c9915b2741383e7dc80db153a28944d387a30f1a42e43bf87a50f0a0d2493b8dc321b2035c47f87911ec2408c7078e1327e628d46db8a3d1cf6401480980d901a213fc81d8ea1173e3a6c6ba929b27c227245958ea914623a9480093d1273641e48148ff7073a0e8c7278c3105fa335c3cd8af920ca2c4c85a8f15190242dc8458f810f4e15642ae84911af63e1c5788b0b1646386c6d38ba31bfa50dc58f8b0715da503c7558a67038e29929cdd0b90efe1e9487b9149273535ae27f87a30f1a0d243d28ef105f2418471a8e9b229250a2930cfb921721e143bf87a307561e3c3c681a120764c141d483ad248e1e941a4927724c23f5c1e783b52406487c3c8879d1ae21bfc6c2817527aa05e43c98e9b259635ac3c88f81092e1e74727937b0f3535ae3d1878d075a3ee485c877f0f4a0d2493b9261079e487c6b883b50f224c140b184fb21ed498685c877f0f0a1e8c3c681a1260a0eb41d58fb90f4a0d24778926102f250a47958d6b25fd49863d28e9b1f26418417b84fb24f54c163d183ab0f1a42e43bf87a50f0a176c3c7930501f23b3c74d879d04fa3a1c72d9188a60b1e8c1d683ab21721dfc3d281a10b221e4488a83b502de4ece74d93b2a17342e498280db09fe49843d1878d217e0d24925879b20aa375c2c8878f0f2249141dc83b5249a42243d28f151e5e4d4a85cd30501ae036c27f92610f461e3485f834924160674925819920aa42043cd878b18d61e3c0808305088a42e43c98f9b02ea1e4471c859122c2363493850b98f1a0d2470390b90f22456c2af8fe107724d9c669839ca60b4c14043878b00fe120c93087a31f721e3485f8349193241543cd8fb71eae11143c7845927724ca488d91130f3a181c13e8e3f194a411c8228e5b23223aeca2b53b98f461e341a4926119324ee43c99305010e1e2c045807f01061e3c22c8fb71b1a3ee485f879b088a41547eb8f572496120c78c92e70f2240ec2c884ab1e7618047aa8e470a424bf43ce86ff0d423d6481b828925fe0c3c6ec8dbf1e5235a468a907ea5fb1e44982807f01161e8c7dc827d1c7e4bfc6ec8dbf0f4a39ac83f8f290e6a3452982d3b90f2649843c693998f4650cc85f83492416492c7cd879b0f1611143c8859125c14ee63d193b906921e329dcd3b9010e1e2c3d192610f1e4204155879b088a4154934878d2732456c2af924519da4ca49824ced8106021c3c587a321020aac3cd84452156120c25384f7095615742ac855f22b61e3464c8fb71b1a41547eb92e720f240ec99a8f290f2233b429585251e7645fc835879d25fa1a846958f1725f141ae9328cff20d549162af915b0f1a021c3c580830f464204155879b088a42ac82a85d924fa067c9229305a8ae4c129ccd3b9010e1e2c04187a324c21e3c84082ab0f361114855924d25c21e340b182311f72420485590551fae01fc64c8f57010e1e2c04187a30bbe164493e8791033e4e647678dd9230a1e729dcc7a31c8649843d1878f03324b7482a908124d242ac155879b2772456c2af92491f961e2c9ee87910b224b82a2bce5519fe515a9eec1990f1a04043d1908105561e6c7e59055265206741dc936526ce45b467f84d51d8e1e729dcc7a320aa49a4a3090a727721e32930d2610f1944ee6c68f0d0f354f6e3cd93c31b8e2be457792a9160e44ac59293daa8e33bc417b839ca4c31e8c1d5834924c213fc06d878f28e2060c0c980c122763bbc8318f1526d242242c8915b0abe1e4472c90f0a277064c3d1834907520eac9238e07249a1e448ad855f21e232ec67f879d28061e9479e8e9b076a4182a38c78f0f460ea492394711d6a1e72a38c7a3075a49843c78fb901b6))) (q (q (ReplayFast.packedGroup 6 0x1bfc9658d951b0a323490a9439133626bc98993fb15de4f349bd4d95a28207643c9878f03c61bfc3d18fb923561e141a4877f0f4a4bfc7958d951f461a9c3ae4d95a8e20e546ca541d83be2a740ec8a65144a274c3c787932582269c89c938b13923aa45188a3f1d4a3aaca078dbb146a401c7f493d10f463ee41a492771b8643647508b9f0f3a0b4c13e93e11d0a4bfc95b90f11e420bac90a815f02ca3b6ca1c809513365074a2f4c6ba3561e8c8a0877f0f4a0d240ef81d90f263bc427d93a0a35745040ec879303c61e3c3e987a32356456c87d855f20f21e3463592e720aa4c6481d8fd724d21e4479493330b2214ac29291731f0241ac8bf879d25d23cec35087291ce531ae8d591410f1e1e8c0f181d90f2643ec8ad855f03be491c1d5910b18d60f3ca3887910b2216cca3b54718f1a1e8c8788cff0f3a500c3d2837728e23652635cfb922821e3c923936b0f460eac8d581e303b21e4c87d915b20f23db43c690eb1862157c0ef8ef11fae49a463587910b22381c27f84f71e92480c188830b0f361e741448c85189a1bfc7399403215a1a8492787a51e76361417590731e1a35cc6c981190bf241043d38d7b1ee931ae3c687a321e24ffc67f87a528061e728d5c78d0f460d243d1914103c61e3c0ec879303be5184a3e8d171df23c543d290551de21e44923817d0756377c790810f1cee0be47c98fa3197e3e648d551418f1a45041a487a2a2831e348a08c6b032641543d19329210242ac03f8c991eae0aac3cd8e392172326c3c880870f161114241904722361e3a64dc0870f16020c222859125c1411e3ce8cab26520ee47ed8cd504fa411a635cc6b2282021c3c580830f461e3485f924b20aa4b9c64d8f1922b649f42e8881719da1e3a64dd141010e1e2c041879b0f461dfc3d283b50f2216449db4f19a28231ac3c680870f16020c3d190bf0f364b9c82a924b276e1e3440b859124fa1e440b18f19193531ae3d183a907564504043878b0106120c85c878d18d6445c8ad932f1e7a4a0c3c8878f22161dfc2f187a520c2129ca129277081a3edc96d913aa217491c7d1938f197e1e74982c27d24ad3cf688b855f0f1d445e635878d0f4642e47d1914100fe022c7dc878f222e1dfc3d292771e7a3ce47ab8793260a16cc27d906121160f3c06d8310a60b42e48a0807f0f463e8c635878f222e1dfc3d2878d0756021c3c580830f224c147908ea721d64ffc85592e0a22f1e8c1d492471f724e3c719936b222e1e72635c7a307520eac92390b91f4616443c88c6b22b6176c3c79355250531ae8a085910f22205c3c687a307520eac92390b91f4601fc0458fb90f1e3e649418163260a3c8475390eb18d61e943bf938f28c24dac3ce915904fa0f3c882831298d71e443d18183248e021c3c580830116120c9ff924121560aac257879b1efa18043529032a60b42e47d192470f460ea47cc878d2282021c3c58cdb19aa3a1c144828504fa1e6c3ce86ff25a54a0e94190f0a2831e8c7219141260a036c85c8c6b0f1937863d285811bc131ae27f87a3033a0664840905518d61e3c08082a7060a44bc885839d074a456c72d9188a2171e8c3c2855f2112345c797879322161e928a0c7a31c864502766c5b31bbd452e3d284ff0f463a6c8a583b1274235d41f68792a297452c7785141a28242e47d192470f460ea43c78f9907564c1406d878d01f23b343bf87a51d364c9c87a915b07460e7466a830523aa3f6a87ac7a509fe1e8c767908b0f3a4f847ed83b123aa452e17c914aa7331e9474d84ff0f460ed49ff82f9060a4e64747532781f21e9474d85910bb61e449ff8305074a396c9934ecda28203e485c8fa3248e1e8c1d4878f1f320eb41d5930501b639049c78e5b0f3a09f491a83a51fc23b3474d947d0f4945068a090f50f1945063d181a1207642e47d1924707521e3c7cc89d3181a0eb41d58fb9260a036c54e80d711fe13fc5ff8b9f144a1e344d391410efe1e947bc8ea11fce45b48868793222a1e4451e85b3211641c48ad854528524d44930875d1d361e7466a86931c9e1a847298e2aa22b1e9427f911527fe476c74d8305273345241ce510d8f460eb488551db8f4a1e8c8ed93fea2db1e940d093050b9a16443c8911527fe45b474d8305074a396c26c875ca2831e343d181a121723e8c92383a90f1e3e641d683ab260a036c27f8e411cb649848ad91411d9a42242c8947d1a2e3c543c891db1de13e663c29354a1eb0d243d1510b82ea3ce693b8f38a60b1e343d18fb9260a442c99490f51f323d243cd910d21723e8c9cc920b033a41543c9878b207649a42228e97273a13542c88ec70f221e74861911784fa445a87ac7a306921e327ccc78f21723e8c169879d0dfe3e643bf87a521ea442c982878d01f20404840920d1d360bfc66a8e86a2174c140cc539da5ba420485592e0a1eb0b4c3ce87850df23e628d5c7a31f72396c37f879d05a609f49018e8507a646aa982d0b90f460ea47d183ab248e1e341a4930521ea4ca407c878f273a1dfc3d2910b0eba46b49a886a70f394e763d183a90f1a43d43c780f9260a0d2485c8fa30756491c65f938f1cb6429c885879d0f4a09f47438fe119b65184a348d74a1eb1e3498290b90f460ea47d192471f72068481d90f50efe1e943c7910b0eba4e740ba816f0f261e442d984d91d2d) (ReplayFast.packedGroup 6 0x3a22792c2ab0f3642ac8a0859308fe3f2c27d84a6a8071e4c3c8816b04020ed499e8ddf258a3c82772cee5228139963c78e652282164c3c68fb928061e9423f8ef121024ffc7eb9269075606543c88f250aca15e428d851d0f16364c9818ea702c600f477c879b0f3a1bfc7aa92cb24f14a0e25393151f9539968a085930f1e1e3423f90ab05561e6c73294030f4a4a0c2b285b30af24ca49ad943d09f638dc7b6908aa6b7450423f878d21560aac3cd8e650b2615942bc93290b664d6c7b684fb1c6d4d6e8a0859326b5500e3bf92d90b6a500c72d90a71bca1e7413e8fe0a5074504719847f0f1a42ac155879b1cca1e441538593076a41549628185032a4a0c8ad81631d3230cc27f93991c6e043c7464c338f2242ac3c6859318661e7413e93e11e423a9c92090ec9867164c3c890ab0f363d5427d9343895a45249a14e658b264cfc64b84a71f96456c0b18c6aa4831e4495b913324814dce9b9830ca6c30ed496292829d231e3415880d7243e4504994851b25ce1e2c0af8165007602a47488c3526c209dc7328c33192a410a9b0c78b01ae4d841868c5905ce39946f1543d8f1a164c2f4943ca78f4f1c3ef9258a21f0db48874ef99c660b4c13e9203062613fc20a8ef9272d50f671b934ca45736ec51a8e7b1fd2384c4e48ea914623a947558d9f1b6e3ac47ff940f15e642c470589af138a501c516901d202e4fec57792a9161a507c9159019254a50f2a2ad3fb286a515480b52599c9e37a490052e78f1a4ca428d8fd1205139fe5ff93ca9df3456c72a514f8f3a1bfc27d86a708be453c77c4d038f16146c22e8ec49a2f456c0b18d169c6738cc3c74e83a89e1e92726c34f0f3549e67eb83b51f0249e47265101972244045c94f739f463dca9dec79303463bbc1d693bc9c6745042c9855f0f0a38cc74152cd894e4b3433a924b1a0639fc9374e838f1a3a0c3c2855f25ce058c92c4e838f0a157c74152e7a5ce1e8a792cf250f214b9e3c681df0f0a157c8a092e71a2e06441a49054a5cf07643c951c98f3a45ec596940714663a9480093d1216a28b480e8eab202a503c9fd93c328b62bbc59190bd1c363ec48e44e4d9c9a1e4277ccf3b1df24d22984c4ad1df3203c2584fb9a48e420298fd269263d3d5635093629ebf3d7c6b851ab8d52101c3ad5445a88a1e328a0d1410f193c2639c8e40a28345047844ecf8ef646528b8c79d08ba45c28a0d1411d9d4e5e2d9939698d7345c9d08c6aa28345048d5818926521e3c3d1915b249243ec2af878b210241543c682ab28ae1e6c3ce8fcb08ba17ec23e8f549d9f1e348a091ab031207643c9878f03be03e40808ecf0f3a3ee43c88ef90f0a1dfc3d2920d04fa4c227dcd1ab228206240ec879303be1e8c7dc834920a93ee61da8d1718d71dfc3d251aba28207643c981e30f1e1f4c3d191ab0f0a1dfc3d28c6b22b643ec2ed85d30bc61e347b6907921d63ee4a1990bf24964b9c82a93190f3633e481d8c6f1fae4ccc8fa906b1b1e1bf43ce8e9b0bf20e741448d651aae4b2c9144fb9a28203148a081e303b21e4c8d587850efe1e94635915b0f1e1e8c87d878d248e0eac94187911eda43ac2f185db1f7242ac15882ab19f212a43cd84971b861e7437f92cb26f5370e8a081df153a07645328a2513a61e3c3c992c11b7628d40f191ab0f0a1dfc3d28c6b22b61e8c87d878d248e0eac9418a3d1cf63fa49e88fb905561e6c4d39277075a370c86c879105623d8447f94391c2627247548a311d4a3aaca0793c31b6e3fec8098af9216a42ac7b690eb0bb64f8472992fe9f733ee48a081e303b21e4c8d587850efe1e94635915b0f1e1e8c87d924707564a0c93b83ad20f23db42f185d30bb6480c90f8ef10f3a35c47eb86ff259636149148285278a4b6a914c7910f3a1e3487590fb0f4a1e4c3cd92291c2e125c9bd52298f363c343c7879d0dfe1e443c6915b0f1611742fd92291e7635cc8398f811b26044c2908e9b211e412c1ce859d05123dfc68e9040a4531a842439228a5071e8c1da928328e131ae635878ca5ff45040ef8a9d03b2299451289d30f1e1e4c960938b13923aa45188ea51d56503c86c88ff1f72078c3bf87a51d421e145ff8c0d27961e8c5cf827d256e4bfc90a9439133626bc98993fb15de507c80c90db1f6236a480592e1259131ae8a091ab0efe1e940ec879303be1e8c1a48c6b20aa13ec9d04c6ba282077c0ec879318d61e442c885b309f6422a635c7a318d60f3c8d583ab228205f43c283490efe07643c981df25d2507427f93992116043c78a8ecca83b31ac97487a32282077c0ec8793079e0eb41d5817d248e50742d984fb211550763d18fb905562be48a081df153a07645328a251b6e274c3c78793258236ec51a8ffb2026269c89c938b13923aa451890071fd24f4485a879b056223fc0f191ab0efe1e943c2834924ee370c86c8c0d17fe3de47f38ea127962e7c51f941d1d4a1bfc9658eab281e4f0c6ca8d85191a4854a1c899b135e4c4c9fd8aef279a4dea974d141018a45040ef8a9d03b2299451289d30f1e1e4c9608dbb146a269c89c938b13923aa451890071fd24f443d18fb905561e6c2c88a3f1d4a3aaca0793c315f236dc7fd9013216a0ac447f83cf03c646ac3bf87a50f0a0d2493b83ad1b8643641d5817d248e30345ff8f791fce3a849e58b9f283a)) (q (ReplayFast.packedGroup 6 0x4bc29efd3df0f2148b68ad922c9d9742348ad922da1f641e29abc78f1f264ff474d83cd1cb24a6466c915b211a0e9422f91809e471e4c7b78f2326ad3bee3c585191df542ee85d879c9a77491c8d54d319a6234ec2574e75a1f60f82719c3491eed438e0b187a3250e4a443cd90ab1f96129aa0cd4191c6134f678a81f528c144968928f011a79501647f901d203628fc7d88f61280a36a28fecf1503e2422a7bdc7811ef53ee68a085931f7131ce3c8836d06d231cc6ba4d55a53235527dcc7a31f721e348fe915b02c64d128fed1fd21c63ee47198e5b0f0e39d41b78dcc9ceb396c3c7878d06921e1c3ce8e750d36101491690751d96319c9d78cd120a938ce3c68fb91c66456c0b193449c6738cc8fe878f0f1a0d247dc91450f1640e43c6919d21fe1e6a8a2c78d06923e12871d2470f1a50cc8fe50a59eca363c8b951fd9f72140c3c391fd262a1e328fec7a323fa3ee4281914108fe38cc72190a50752492a852c78d094e38dc8148fcb19820a143cd51fd8f461e343c78fb90a06450423f87871c66390c8fe8e750f3a4294871867d0f36451413d878b24ae146c7f892cd0af142967dc8787228239d43ce8e331c861e34281847f094e38dc8148cc104f6415a8a2c79b007a08cc8a251fda2823ee4719847f0a06390c923878d23fa429471b9029060e330282bcfcb0f3533061cd839d1982415a8fec7a321c619f48fe90a49f733ee43d14f679ece1e327dcd1410b263ee49e382b10f1a0d247b153c79f720ea49e3915b1c864874973877f0f4a3ee416a878d02c6340c200936309fe4de417c9080a6c73ee4973877f0f4a1e3c8a08e430f1a3ddc3c882d50ea6487423f93c722b6058c681836f0f3a1d5c7a4879b26c6453a681c40b09f60f943c993a120a94f1e7dc83a91c66390c973877f0f4a4f1c3c68fb91c661e3c8a08e431b021e7423f921d25ce1d4c68191111f7238cc3c791411c8636043ce92e70ea61d5c9b1847f26e213fc98482d50efe1e9490e921f06d60d9c68194150f223cec6c693290a363d8c3c680d901a213fc7fb914108fe42ac15183051c7238dc874839d20ee0e2488453719f7238cc3c791411c8636043ce847f243a4b9c3bf87a50eae1d4c16a8f490f36340c9b1921f06ce0daca0a914f0f2148760f18fb8a5cf45042c98fb925ce035c90e879d26e21e6c9de914108fe1e3c37f8d03266e3d12973d2e709f64c543c652e79c6645043c78e43277a3ee423f83a905aa36043ce92e70f1a503478e857920764164681879b05560a147338f492402393c1f084ff1e3610047eb931b26de1e4278ecfb91c6645043c78e431b021e7423f83a91e3a340c3cd82ab21493c768a0878d25ce38cc7218fb908fe0ea416a8f1d0f22429464b90ab07724c0c08793af081613ec1d18e3719b639ba78ed40d22823c742dc8f1aa81b1e349738fb91c6645043c78e431b021e749de847f07520b543d2940d0af240ec82c8d030f360aac92c83e0a0b3021c07f81a2a81b1e947dc8e3322821e3c7218d810f3a11fc1d4940d1a064f1e3cd82ab278e4162a06c78d0f4a4504719878f1c863ee4a06879108fe4b9c75e84011e3a13fc06d9369238e50aca0b93029e3b3ee48a0872d0f1e38cc7218d8108fe0b547a4914f0f353af67218d810f3a0ea490083a30f36340c75e8f1ca5cf078c7dc53bda282164c8a0878f0f1a4ef497384fb26294ef67dc83a90f1a4ef48ad81631d114ef68a0878d069211fc9948f1d8f1a13ec83a8e372156429290fc78d0692102c1d1840d20a93ee67dc878d06921e8a772cb9f0f4a4f2c75093da9f733ee43d18ee525ba0eb43c6877f0f4a49dc15880d7243e35c48a081910b263c743c88195243a1e743c786ff248e4ef4354875d1f463a44921816309f643da921c78d1f0a4b9c81492430f153a4623f9140a77b3b947dc87a325ba3dc43bf87a505623c743c787912282164c93b8191032a0614923808301ae0c4423f840f05d6106c9de8e911f653ee63d1878f1dca035c158921d1f723ad43ce4ee58f463b94732879303b21e348a0859308fe3bc48408185075a0eac0cb819528061e449b5877f0f4a475493b8f271e7e13ec8a48fd3213e4cf479c8d7518da31d475390a321d612642584f3f8f1a3b948408ef11cca4dac3bf87a524ee38cc8ea879303b245040c283ad032e0654a0187910756164c23f907520f243ac27d84b11c6e123424c8f3f1b1a0b1c78692590f353cfe3c98f2703b235c48518c711aea39641f68f3ea6d745043c6859309f64c543c68e650f2607647729081075a45043c78fb926d613ec7788185032a500c3c8859308fe38cc885907521d638dc258848d26221e6c92c8e671d054c468a0936b0b2638cc78693110f3a480c902923526d2513c6f35403a10245043c685931c664ffc1dd87a50efe500c8ad81631d11500e885907903563f4a772c78f1cca1e4c0ec90ab05460a9c79382ab0f363b943c691410b2611fc719940325061dfc3d28f2522b6058c27d8e371bae44dc8a4908b0f1603fc7468f550f3a0b4c9f092c700b63adc0638c7122964ff27aac2ab0f3642ac8a0847f0dfe3d549a48d8d0d2638e43ae8fa321ed3c9685582ab0f3645042c9847f1f9613ec2535283a282164c23f84fb2505500e3c982a3054e3c9c0ec878d28061e943bf878d2282164c792915b02c6) (ReplayFast.packedGroup 6 0x269c7f39139224a384c4cd91a9139226bc75489c51462501c7528a2d1d564074a07901715e64fd49fd90b116462bbc9548e1b217a407c80c90db1f6236a4a1a8f4f2592311e22c847d09d931f692383a90efe31f43c981d50f1e3e642af876d28c131f692383a90efe1ce49aa878e9e131dfc7844cb9997205f43c78c7d188e157c94c93fd09f63deca35878ca7fb0eac65c9299248e1e3c1d48c471f323e8c63e93fd0f494a66923878f0752311c37d87851a7635643ce855f19b2339494c94670f1609f47984c47988e0eac65c878f18fa446494c917f1aea51a43c65119a48e0ea43c791191d6a1e741d581891972310463e8ce323de1e949a882231c7a06fc8b751efa48e0ea43c791191d6a1e7462383ab1972310463e817d0b72337c8f7827d074947be1b4946b0f19337e66f91ef1ae938f63d28e9b27fa336413e83a4a233311c92383a90756062465c8c410f1e31f4671877f0bae1e948bf90cb22de1e740df827d26ae396c8ee517f8f4a14dc94c8793037e4ff2623d24707520eac0c48cb918821e3c63e8ce3188e14dc29892990f2635d40ea81bf1b2245fca30877f26ae1e92623d24707520eac0c48cb918821e3c63e8ce32196311c3ce81d504464d443c987a50efe4462671d15b245a38646718e591caa35d43ce8cd10d4e3ad43ae877f1c79338e8ad8e5b0745311e63e8c4119720ea41d5916f037e311c3d2877f28c1311e865879d04fa491c74d83a51cb642349ab877f211213743ad50cb8f1e1bfc22f908ca2df31f43c78cb907523ee41d5924703ca45bc0f487a52196311c6718cd926ae477437f918098fb1e3c6208cb907523ee49238f15043631f40dc81e50f2607a40f38537219636c4623814f19c6337c66c8c45041a083c1da8ef126ea0e8c1d2915b22de40329bac78f0f0a1bec783855f211a137484452d98f263ed46b9873f210931061a4878c98f312dc2698f0d095d35663c28d58997332e41a4878c9a330ea43d2877f075a0eac9238f990ec2390435486a51cb61bf41898d19074931fe63f8c791ca94f0e20a8e5499730624636878f245a274c4c88cb91b0e06445128db702fa06341d48fb9126230341d683ab248e1e344d38e8d20f24e2c1118c7927e62a7451a93c3188207040de81b9028204fc9c48a67122e4b644e48ffb21b23aa48098e0d1462266c80389af1fd227149e89407145a4024755940f15e642c49ba877f1fea4b8c7658be1220216e4a305101a7ea371c596879d1d1a41e46258791147e377c9ef8e95194240741e78df5185e405c5ff93fb1fce2bbc6fd9101232643bc3cd8af904fa47c45838c5f15d22c948db8b031c364c8a877c78d1f7243bc01e913f25ad317e62f8c6301264712880cb9f2202516ca2f80931ae13b2e3bf92d90f3a43ac3c7922d248e1bec8138f071d96519c8d586a50d2e137c26e90ef0f165064844879b0076207478087911bbe32847be827d072e0f3c2578f3106263c3465292e4a5e342247e8c81d1c614dd63d293df153a274c4c8938b27e628d44e48ea91462401c7f493d11b6e3fec8098fb912624364706899b135e2714a038a2d20123aaca078af321624fd46e392d90f3a1e3c9168d8726ea1e6c57c8fd1160e2c94978931528cd3f464e9938b13923aa451890d91c1a266c4d789c5280e28b48048eab281e1e3c5768aef23e24fec8bf901728ce3f44a0253758f1e43bc01e908d262a1e2a9facaf327e94c567dc84fb0b224b7c3aa9314a5e330343c591cd007623fc5ff92f0988331b44d39079044631e43c7922d19763ee43c981e50a6e07a40f390cb1b62052c6228c4116264b64596937522de1e9463593dea2df1e4c2da87930efe45bc39c9089099e42129baca9d14ca274c4c8938b27e628d43c78793258227247548a31200e3fa49e88db71ff6404c7dc893123864364706899b135e2714a038a2d20123aaca078af321623c54106937518d713ec9cb5375953a303451f931327f651845ff877f0f0e2e7c75092a90f0a4f2a96cc78f0dfe117c76553c3832228944e98c6d1322269c9c593f3146a062483c8223153a3a346258c790f1a1e3c9168c75197636dc0be818d07523ee44988c0d248e1bf49e1879314ca07948e192c125b214dc7fd81e921b227243d28f791d96519c80990cb1c1a3aa46de845f0f1647340a5899b14624dd43ce8b2d006a3d3c62289af200e1e6c57c9435236e27147f484fb18d636a4a0393d1272e2ffc7d88a2d216a1e4451f8ddf1fce406c80490db202a34f4801900f1b3a1e1c3c28ea1173e473a9e1c78f07521bf40c88a2513a631b44c889a727164fcc51a818920f2088c54e8e8d0f1a43ac9168c75197232ec6db817d031a3ee44988c0d075607040de81b902824e2453389171d96519c4e48ffb21b236f43c591cd1d52404c706937500763d3c518899b0f362be447f9435200e26bc70a8da91fd22ffca038fb127a228b480d90b52012400c80b940f27f64f0c5778dc7160e2c9497883a917fe13ec22f86fd153a0644512817d181a0eb41d592470f4a37d43bf8fe70eb639046e693a528c24c6c34b84df0ed62e7c99d8769147e3d042578b9317b247249728f0ca5e32a744c88fb912624364706899b135e3d3ca1a8e15280e28b46d48fb12036405c9fd84fb27be3d842c88ea3262a50649a290190f0a2e7c7c493cb1d42))))) (q (q (q (ReplayFast.packedGroup 6 0x266c4d789c5280e28b480e9003281e2bbc47f8f610b2236ec51a8e7b2002367c6db90051ffe2bcc85893f5181a4b848e68d97283e2ffc9e5527f831239747b6878d21d63f449c3827d21f6456c92b8c7d28d61e941d483ad248e177411285e7256e49fc3ad926d1ae21a948de8d8521560ac46b98497252534f63d2891723864b3c3c982e3076606ec0e18e34a7874f0c7784e5da70e3f4413e878f28d61e947508b9f18fa3de465c89bb032228940be818907523ee44988c0d075a0eac3c689a727c20d2472989d31cba2ffc93b8fe727964b3c86c8e0d133626bc69e91a7044a07541118a651f2e3d9c72a8a3d2626366c15893c51ee1366e9c58d9b146a27247548a31200e3ee449890d91c1a266c4d789c5280e28b480490011d56367c6db90051ffe367457990b127ea23fc96f8f61239a3ff28d3c3ab075a0ea40c4817d0322289465c946b0f4a31f49c3878f1fa21e3472e8c0d1ef22ffc7f393cb1a7a26ec4d393e11ca64e2c6cd8a351b6e0d244e989c91d5228c480390051f7224c493b92cf21b238344cd89af138a501c516900920023ffc7508b9f153a4f448d388ff280a13ec2c892df1ec231ac81190032116299ca1a940f1e2a405c6d48af327ea4fec7d890b115de507c80c90db1d4628f41da92d0a34f06445128cb907561e34a3587a51fa24e1c9f0834907523ee41d68e5d24ee06340c4817d18fa1e3c6068f7917fe3f9c9e58d3d04fa0ac478291d51ae235d496f8eb78f1600ec00a8eb69a7b09f469e8a9d1f721a5c35291a704fa13ec35386a90f1a0d2493b92cf13a64f8472989a7173e26ec498859118d6422c3c98a671e2a4b2c1588f711e0a46f418991d5081e35c406f80d3014a0b9c6ba90991d4e02e47b452cba716366c51a89c91d5228c480390d91c1a266c4d789c5280e28b4804900127a236dc8028fff1d56503c57990b127ea0d2493b8ea111fe50148119017286a4fec6d48aef237e3ec4a0f8d85203235cc86d93cd147a0ed49ac4d3d8d2e1a943c68225269a17848de90eb21560ac49df4e5d98fa13ec97881d50f2616cc61c4fd18f1e157c3c28c7d09f630e42c885b3254e38c29c3c78f248e0ea434f93870f0e140463e8f0722324ab47e88e5c98fb0ea49238c7d1e2a086c69e869f270e1e1c3c68e5b1cba456c91a86fb0f1d34f6a3587a50f220ed40be8d3d1db631f410d8f15075634ec94c878e9a7751843c28d3a9a7b51ac3d28ea1173e0ea47dc89310f2231f4100879323864364706821b153a06445128db7147e29947589013040e08141da8f79197226ec0c48c0d0756491c0d48991287e266c4e48d9b146a39ec7f493d10f1e48b469e878517fe274c9e58fe71d5228c47528eab281e2bcc9fa90b109f61e344d38ea727c20d249ac89af185e3d9c3cd931302ca4fec577945f279a1bfc353845f259647649bd52998abe34ee98d878c98fb491c1d48c7d0f0a05f4a3587a50f220ed46ef83ab0f1a043c7c98fa326aa1e3a63ec17d28d61e943c883b51bbe0eac3c6931ba7c23c82a35d0fb0efe51ac27d8f090f26075498d83a9248e1dfca35875b0d4e1e7463e827d09f63c243c9878f03aa390465c8191144a05f40c483ad07561e4498e90891e2a491c3bf875b0d4e1e7434f827d14ce1e4c69d8cbf21324a64151917906254c761d5915b263a3f741b49366a5331e44923877f0eb61a9c3ce869f04fa13ec5968d3b197e26ec844876d0ed237d45ec9299079e3bcc6ef8c5d23a230d46308e39061e02f4656878d021e3c841b48cff2142313ca3c546b82fa51ac3ce917f1ef63c542da8cb90efe46a49508fa321321e4c2dc8e5b18fa06240c68fb9075a0eac13e946907a60a8c81c83a5247e13ec7745469a8d61e7463e827d02fa45fc7bd8f150b6a32e43bf91a925423e8c84c87930b721e4472d8189031a3ee41d683ab28d240e41d2923f1de20eec27d8ee99e061e7413e8e5b1dd213a46de8c7b20920b146b88c5718b63a5475b8fa90f1931ee3c58c7b19ba30fc6438cad1aea35c400a909b016e3adc6188c4b0f4d51a61a4878ca7833cc43c551a9a8d61e748bf8f7b0f1e16e43c8869f0e9e09f48d491d38f1a0d249ff91d31a3146a61d48fb90d4a0eb434f947b28d61e7463e827d173e1a5c8bf8f7b0b6a1e4c0ea8a9d14ce16e451f8191144a32e44dd89d31b7628d473d8fe927a236dc75890130f1e1bf43c88f15165a396c5f0817d126230341d583d3079e0ac415582a3074a2ffc6ef88ff0f362be4967946f1d1642d4811878d134e383470592b31e42384c4d791a9275227249e0517fa8d61e7463e91199cb6456c87d9038a8d71bfc3c74f7b8efe1e3c9fe879303aa51829fec77f255a51f263ec3a90efe491c63e873926aa1e3a63ecc7d1bea491c1d48d59165a1e747f6877f197226ec0c88a251b6e05f47dc8931181a0eb41d5879314ce07543c789d3153a3e6437d8f070abe409c6dd8fa30e6e1a945cf8a3528f63fec80994611e2a16e484c8791147e466473d891921b2383494c83cf05620aac1518bff18ba23fc3cd8af91fce35c4a3790230f1a269c70591391c2626bca1a89c9138a36a475491c8a5331dfc13e8fb91a7613ec49886a52332246486c8e0d153a274c6dd8a350b7228fc73d8fe927a21e4478a8db71ff6404ca3d8b9f0f1e30341899179193e32a46b88bff0f1a) (q (ReplayFast.packedGroup 6 0x1e4c92391ab197e1e7493f83ab18721e440b58fd91bbe3bbc7b78ef30f16045408d8f21187a31846728cd9279e3cc27ccd247075235643ce923524fe0eac78a85cf1f3232fc8d5878d25c20f3c85582b105561e6c9db878b271e4c7c71a87930b723cbc6ed87911ede09f4a358f20a71f48d478a927f05f2058c11852e1a46a0ea47cc926f0d3e491c8d58d590f3a4b840709024a5c31e3491a83a91f3249bc34f86970d4a491c8d58cbf0b9e17546ac879d24fe0eb4970879b271e4ff48bc827d062545e678a8f2b0f4a16e479785b522f23e3c77753fd9b0a3c349db84a725261e2c241847f1e7603fc0d0816f0f214e3e91a90eb088a1e2c07f934ca5c33ee435291c1044e51d43c592e1265e46243c752e188fa4b842588d3724b611643c74f998df61e3a91ac78f0f1a48d43d284fb24fe0ea47dc83ad0756491c75a879d1f3209f41a4938f0f264ff49788f152112424c8ad91191caa442c67f926f1cc61a9498e932901fe03e47ed812b28ae1e2c8b38d910b2211643c88eb9211e07fc6178cc327ee3f7c020879b08fa4f4a661d37d08fa13b298ed31d0b221e429fecf990f1a0d2492383a91d6a1e7491a87a509f649fc0c1818503023cbc844915b1dc54e3e92383a90e723c249c793fca5e33e643c68349248e0ea475a879d246a1e9493f83ab25e2456c88c938f1caa442c67f8cc324de1cdc7b790eb0d4a38649168e6128ae4c32978c7931f321e3492383a91d6a1e741a4827d246a1e9427d927f075a0eac97890890f22373472d83a51e023dbc657909f1f46336c6f891251e420ff481a91332422315c6308ca1219e027a780d24707523ee475a879d1f3209f43c6834907560eb493f92350f4a13ec97890891b9a396c1d286fd0f26337c70c8f011bbe32847eb83cf193e3bbc7d18ca31e661ae468c4c9f8f3a3c0c62b8c9f1ae20b1465683131e621a7c8c64dcd8f26491c75a879d04fa32fc8d58dcd1fb23dbc77793550f153e6692383a91d6a1e743c692350f4a13ec93f83ad0756157c7cc8f070df64bc48448fa30e721aa434f8f151e5e3dbc777879304fa3f643c593559e2a1e44a3591251e42327c6ef83cf062551ae3ce836919ca3cc2982c3a9248e4c1291ad2350f1a0ea427d946b25e2491c1a493050f3a09f49aa8fe10f1d4d5692383a907564c143ce878d069213eca3592f122b6396c1b4926f0f1e1a9434b855f1caa398c875930d9de23dc485593bf8b224efa91ac78d075213eca3592f122b6491c1e783cd0f1e3ad42af879d223248d472a91ab1b9a37a28acc27d074d51ae3c7878d248e0ea475a879d28d61e441da84fb07564564844915b0abe43ec98684211ca9456675a879d0eda45649aa931aa61b456c2af827d261951ae3c884fb07520eac923946b1e2a42248ad878d260a1e7413e878f2532157c985922ca60b3ad43c7538fa2b64e3c3b1879d0e3a4c12a35c791076a0eb41d5927327be51ac747810f0f1951ae1d583ad0f220ed493993df1de63cac628946b021e1e32a35c3ab075a0ed493984fb24fe0ea49238e9b1f263e8c65f938f1cb61e7413e946b1c62474c2c9878d07a64bd40d0546b9cb6456c38e8cbca3a73ccc34f91d30f1d49ce0b69272a7574eac3c7527fa48e0ea493f879d1f721a9ca3583ad09f6349485582b105561e6c6b68cb922b63f2c9b087930f1e1bfc75a845f26ba1d742ed84e923b23d646a384811f464a4c683919919e637cc26390d50e8d4d866929247075249fc3ce8d591972456ca3583d30f4a06243c693610f2233d43c74cb98f1e349415183a91f7213ec923927f0f3a1a9ca358cb9075a1bfc22f875d1a173e8c35390cb1a1635ba692c3a91f7213ec923927f0f3a1a9ca3587a519720eb4692879b068e3b243c790cb1a161bfc22f875d1f4649dc6b74ec9a4fe1e74692879b1f721a9c0c48ec90f1d454622d91509d93456c96f8ec89a4b49fc3ce946b0f4a349468592670f1a0ed486987909a17432c6858ed09a4b0ea47dc84fb24fe1e74353946b19720eb49238d250f1e432c37f845f0eba47646a38fa326f6362c6b74e5d89f64e847784d25a8d61e946928791076a499e87d8ef09adb1e7435386f10eba35b49338f589a4b434c3c64d219a42349423b923a9a9712346a550d38b220ea47dc84fb24fe1e743538189248e1e3c37f845f25be4d747b68d4721a533d62c88fb909f61a9c37f845f25be4d747b6938d21a747643c584811e76385a6a5c49726f54a96952879122721e326b7cd6f23b213a46a585a519e21e4c6f98f030e8a1d1c86990d50a7633d4263527fa4fe2a743c78e5d21f63f441d5946b0f4a456c9a8878d031248b40898993270e4a6451e8f6d21d6274c4d3827d24ae0eb47dc8d3d173e31f480a82b1266e02943c591bd25bd40567b0859107523ee427d8191144a32e44dd8dbb146a39ec49890d91c1a384c4e48ea914623a94800899b135e2714a038a2d203a400c6cf8db7200a3ffca078af321624fd43d28ea1181a23fc8119435202a4fec57791a7096211f48e68d97283e39fa8d3c191144a32e44dd83a91f7224c486c8e0d133626bc4e29407145a40747b088ff204650d480a93fb09f61e947509247091a469c252925d1f931a947e4525da1561d7427284eb24ba45328d3c191144a32e44dd83a91f7224c486c8e0d1c2627247548a311d4a) (ReplayFast.packedGroup 6 0x3b8c73e81a10f161e743c8817528ea35c43cd8d8d1a96385a965c3490f194c3698683490f1933be24192ab09f61e2c67784e4a61b1e4c98692cb274231548af879d08be1e3a8afc3a91e121dfc1e782b109f64524155879b21564edc3c5915f1b7a1e941d69247284e3cac84b8e350d4e18c493a515f81fe1e32a13c3a91e121e1413e82b105561e6c85593b70f1613ec8a483cf0efe1e9493f83ad0756491c9838e9b284e0e947d18e5b0eba1a948af934324e54c1e0408179002a06849838ddca12f1e7413e87a51c723cac1628e35212e32ac1c9904898ab0ea4784878727420aac57c879b079e4b2c9868fb912621e4c8e190d91c1a29946068bff0efe3de47f387a51d421e145cf927f075617842c88593153a1e4451f878d134e289489c8e131b6e266c3c789d31d6226bc22f845926264fcc80989cb0f3a2cb43c593fb146a3aa407f8e7b146231547f48ea51c724f44755917b216a503c8e753a1a5964c348ad8f090efe1e943c98ef109f64e84812cf091de21e143bf87a523aa36f43c39277075a0eac113878f08be11643ce878b04fa409478292ab26e6097c6b883691aea03f400a907aa59713ec9658793261a3724784877f0f4a3bc41da879124d23f5c684915b24fe3ee472e8591246a089c79d8f991f02139424191faa5974c343c9915f1f723c2415884fb246a42ac1e7930d1a121dfc93f83ad07564d0c96592730bc22a7291ac6a509021392965c79107523ee47848787056213ec1e78793261a37248ad91c314ca30343c2877f17fe4f2c7bc8fe7173e1e9449883ad248e51bc9a18a250f1a269c89c878f13a64b0496586a721961bfc91a875ca4e71e443d2914924e606847798483240d4d0e3c884fb215606142c9847f268531563c8915b02de068462a8c51043e3b6c78a8d3aa2bf456c63581630f1934268ad8f091a124ca43aa8dc09a133ee427d84e508fa1e2c07f878ca3474ca47ed8ed127c21e726e4c7931f7213ec756530d8f264c343c78dc90f1937a635486a70f3a39546f490389b933c243bf87a51b923bc41da87910b22468a9c2cee328521e7474d86ff073a0a2496951a3a3460ea47848dc91de249a43bf87a5076a3f5c3c392770f0a49fc7dc83ad248e4e14684915f1a161e7472a827d20724f0c2068de924ae0c34354908d09fe1d7429b8d6e9a173ee435386ff21961d7429b84fb1a15457e1d48f090efe1e946e48ef1076a1e4493487850f0e49fc7dc9247245a178c8af8cf50f394e1677892690f0e1dfc3d287851f724e1491685e322be1e7435386ff1ab1457e1da87911fae395481c906b1bd247ec354915ea70b37047688e5b260b40e43ce51a39e12372477887852652468c2f18ed10f1a442ea2b879ca3473c241d487851b923bc47dc92470f1a515c3ce86a70dfe468c3ae4d598eba423c91ac5a509d1372678487851f720ac485582ab0f3613ec7e58ead1b663724353879d20720da491a4dc98f1e0ea47dc8f0909f6139423e878b0906323c3c883cf0efe49fc1d683ab248e37243ce86ff0eba3e8c9d9924903413726784878520720da491a4ead8d2e3ab2986c79307523c243c287870efe1e941d683ab248e36f49178e5b0f1e117c22c879d1caa4d441b4930d056242ac155879b09f63f2c91a91611b66137c9c652359e121dfc3d287851caa0dfc1d593670f214c363c580fd04fa49dc7828ef11ae24aac6f4801504be41ea6d9c4fb0b2236ca917d039245e1e72784cf0906921e32957cf2f0f4a49cc3c885b3255d47fe0ba91fe9e133c24778930d075248d46e48d59044e442c784822109f649fc1d592470f1a4c143ce878f1caa40e41b49457255a4e146648d7520f246aca0b8de91df94c3691a8d591e12089c6e483ab0b221e44778930507721e749b3836920713c2691a8d590442089c27d8dc907520f4c1e782f9060a442c71a92571e1249bc353930d0bba173c6ef878ca61b372491a8d59044e0f4c92383a909f60c141ce839b19a60aac3cd82b11f9642ac1d5930d276e1e44a0a878aa61b42ac05384a70952120479d86970eb60c1492b4d59a46a372493f8d5907a64c3435486a50d3e1a9c34b8f490f3a1e6c15890ab04fa30f411892571f96390481893bf0f2130f691a81630f194c366ac83d3246a37241d492470eb64c143ce930d02c61e32986ce5b207135661d48dc91f32491c3ad8e5b246a4c143ce92370f193e66354869f0d4e40943ce4dc989f61e346e48f99248e0ea46ac879d246a49bc986879b04f20aac8e08227044230f465f8eed0f1d30f67cc85911dda1e3a986cf99261a48d41d48c3d1dde0bf417c8221044e3e649238d59197e3bb43c74cbfa46a177465f83491de132fe3c892472356390465f927f07560f341da83b926ca1e949b387391ede339466c8fd9278130f691a8e411f3249fc61e8163046130f68188791261b1644776878e9ddf48d4937869f248e46ac77782b101c20c42777d23524de1a7c34b86a5248e46ac7208eef0442087c81883110f220f4c1e790ab0b224c349db90eb0f16492483a4eefa46a0ea4937869f248e46ac7208cbf1f3235643ce927f07563bbc1888313044e03540718273187a30e41cc87911de23bac1dc93650e724d9c7b787930f1e050c8c48efe987b157c3c74eef8752390465f8f99248e35641e78e350e72377c2af878e9bbf))) (q (q (ReplayFast.packedGroup 6 0x1e6c57c82a7077240e454e946128fa3c5479787930336067c0ed84830f1e30349ae8fe70f3a09f478f815f02ca3a540878e8a9d2b120c9ae879d0f221e347468e9521d6314461784af1ae23df404c82c50d4a48d46d291531b7a1e2c00f90449d171e4489c938b1f7224c447f8e8b1c1a266c4d789cb27de28d46db8a3f1cf640148098a671fd24f4485a89d31d5228c47528eab281e4fd46e384830f1e4d743ce827d259e49fc0d688e518e6408c74394351c2a501c516901d202e4fec5778b07164a44bc6c7910f0f163b9c222923525ae12bca3d925b173e4a2470e512f89061e4c3c88f21225e337c66e90991e06324c8f984ec9e3f1e3483c8cff24ca3c7a81cd0550f221e340b190792672043c98c81ad090640e43c7935d0f394b2e7dc930d0f1a16443c88593102e49fc8ad9079021e4b2c82a9319267206b424190390f3a4d743c7503998e640e2965c55f0f1d4c361a4878c9e1316443c8878d24fe0d247bb4dff8d4e37fa6bec64b08ae35f293fc3ab24fe3c243bf87a5261a4b2c8c185910b261e343c8834904020ed47a1927727fe4acca258c90a3073c2496585db261a1e143bf87a5030216443c691a3196e460a965d2cb056242ac155879b276e1e2c92491490f3a3c2496582b121563ee4155879b276e1e2c1e784fb261a1dfc3d2927f075a0eac75b8c8f090606848ef91fe991f4d743c74eb79f7245243ce86a71d6e323a8a4c3a91e124b2c15890ab05561e6c9db878b05460f3c1e984fb261a1e143bf87a524fe0eb41d5924704fa45247c98f392692396c1d28e9b01fa4c1a8a4cf0925960ac485582ab0f364edc3c583d309f64c343c2877f0f4a49fc1d59149040247f47e593510f2249247b691610f1a11fc8ab94289f271e947c98e3501fa4c1c79553499f461fc41f78f390eba4aac0ba86a50d2e4d2423f924903414d269a49134a59713ec965930d07523c243c287870efe1e941d683ab248e47548aa8fa307da35d46c3879d04fa37a43ae86a90626103c7218ef09bd3396c6f483490f1937a6778840d0749361e3538d86a2ab3c243c2877f0f4a47541d591551bd24c3c8ad8e590f1a35d47ed8c6d24594c3e784877f0f4a45546f48ef1076a1e443c392770f1e4c3c27d92cb261a1e1493f83ad075647f4768879d04fa31fc7828d712122396c9569257197a508c8458c4f028231d409f85b3209e42746de8459016e1e9c634878b18a6378c01a878ca1231e94848814126ad37a61a4878ca2ab45541a4878ca2ab1e3c27d92cb07523c243c3877f0f4a1e147dc83ad248e49dc7788fd7076a45548ad85d31bd23c8c3ce845f0dfe423c688875c9e471e347dc8f090f0e1e143bf87a51de2456c6f485d3076a1e447eb927724fe0eb41d5827d1caa515c7828417245a3c8c8358cef23f545561d48f090efe1e9477883b50f224c3c27d92cb261a1e143c3927f075a0eac92391fd1da21e7413e8f051e4616cc8459155044e42446f485a70eb94c3e27d92cb261a0ea478487850f0e1dfc3d283ad248e3e649878d870f3a09f41868e431de24f0c9b9915b1cb6424420781411e120ea43c38785248e0eb43bf930d259613ec7cc930f1b0e1e7413e830d02e61e9493f8ef1278649ec1da937322b63dbc3c88e5b1b8216cc812908a9b0f361c3c787a51f72117c37f90fb0eba423c93b8fa3028235ba987c78f07523ee478487851f321dfc3d291d509f64b2c98683ad0756491c74d8d7507da4c3c8ee879d1da2117c37f915b21f6174c933875d211e396493b8fd71a2335bc688917ca3bb3c243bf87a5261a0fb413e8369197b13ec784877f0f4a1e1465e914923b93ade22f878ea59713ec994930d1e121e143c3877f0f4a49fc7dc83ad07564b2c15891d51d6e3cac9318183030a05cc74d93f91aea0f341f69065229247f43c78e4f266e1e6c3c693850f15498e15892630f1e4d743ce827d1e0a35c487d9276a4c74ca424192629d6f3c243c2877f0f4a4b2c15891d526524c3493f8fb9075605d403d81a10ae61e3c994935d0a361e343ce8eb727c235d2965cf090efe1e94965927726524c343c2927f075a0eac3c68e7d090615cc77181a11b0645240ba8e9b1e563ce48324e7d87523ee449883ad1e121dfc3d28787259649dc96790d91c1a269c709878d1cfa23fc994930d181a1e145ff93cb1d422e7c93f83ab245e45240b18165153a1e3c4e9935d27e61e745968e1127c2394c4cd89af13963aa451b8e5d079e42ac15584a70f362be4222844b0f164b447538f4f2636388c3c88a3d280e3d846358e7b14663e9c53390051d4a3ec47f490131d5628bc9e8940f203a42d480b93fb255246fc7c5930705d64fe272ec3a91f7224c41d68f090efe1e943c39277259e436470689a71c264fcc1d5878d0f0a4f84729899b135e272c7548a3704fa384454e930d181a2ffc9e58ea1173e47549ff8e5d1e0a4e2451e8a671ae248544e28e7b1ff63fa4811940720264f44a1a8a331b523a947d88eab145e503c80e8af327ea405c85893fb15de507c80c90db1f56289428d92c8a45f1e341d49247205243ac25384b121563bc49ff8de90f221394246922f0f1e396c92e4e7d9e121dfc3d28787259649dc994930d0f0a49fc7dc915b0f1a40a48758ee3094e42ac7788de909ca15243c74ee3a65240a43c683ad248e120c23b857308fa) (ReplayFast.packedGroup 6 0x4e443c5935f0f26483c95c855f1eda43ec81c51a3a34613ec3c6927f1a0243ac25390ab25213406696934d21153f1e84591a309f649fc7e3908b0bae179c3c68d2d24fe11f49c8878b044651d43cd8fcb1a01422e27d8d2d24fe422c241847d08fe1e2c9af87931c6248b49cb91e8a45b468c3c68d2d24fe3db487d90eb245a492c949522da4fe422c23f8d2d0906066c9168c6f1c62174c7de52559f6a49527ded27f08fe34b4241819b20764d7c7de8fcd1b561e42718d27f1a5a422c241847f26be1e4c0cd9391234613ec71890931c0e456c2af90fb1e5e49a43c887a51cea3f7478f92ed054e1e7479586ff263e100c7b9508ba34613ec3c68d2d24fe422c7188f6d21f643ac92584a6a117468c696878d21160d248d184fb0f1a49fc85f879b2612207c3d285d31e2a44f469693df20aa492c8408c990f2249a425393b7054e1e4c875878b24a63a349af80811e5a4aac79c8d8d1e76419485f879b1f72492c9db878b0f2632643d284fb06ee3b44352879d09d6443c781920d1c3205cc84c508b89f649fc8458f6d21f643ac92584a6a27b1e347dc84fb234649fc89e878b08fa11648a984ed1a52111485f879aa27b1e3469684fb234649fc89e8f0921f21e4499a94190f4a0d249ef533589f6468c93f8fc6a1f3468c696878d227a3c2487c879309f649fc9cb8fc7a1c61e3289ed13d21f21e4c69684fb24fe120c2b984771f8e066c81d933523d24e5c2d9822328ea1e6c7de8f0d1f9636ca8f4d27f03361e448f48fcca66b49fc2b9878d1a5a120c0cd903b08ee44f487c879309f6468c7b685410ba6425425e8e171b564cd43c8513da1f21e4c69684fb234649fc89e85731f8e483c2af8f6d21f6152c81c909324d2415281cc78d24fe34b47dc847709f6468c9368e171b5640e2907c78d1a5a13ec8d1927f0bea483c78a92690b6a1e943c88f9d27be0a9c9588e771e5a4bb4795513da34634b43c68f0924fe468c27d8e3121c61e3287cc78d1a5a13ec8d1927f21f215cc28d8f0924a6438c71852538f1a13ec8d1927f21c61e2c3c68d2d1f7213ec8d1927f211650643d2925326ba1e143ce93e10692443c925920d227a4af474652538f4a3c543c68d2d09f6468c93f818f01020234929879d0f0a4f841a4910f24923ce4906931b21d6505c74650f98f1a269c6968fb909f624c447f91a324fe28949af848321f2067c0ea81db153a30344e9935d1e12422ca0c93451d121e945ff90bf173e1e149e5879b26120d249258c9920aa4f7c9db92691bc21e4451e878b14ce264c7b0945a9e133ee427d8f6d0a9243ac78484e4a1f3120c0b990f90f1a468c77687a50f1a13ec8d1927f0efe438c8494eed9f7213ec9ae879d1dda0d2413e934124bd3bb627d87851dd943e60b9848324a61e7487c91a321560aac3cd93b7255e1e2a87cc78d24fe0d2484052539f7213ec9ae535fa6be0662957cf2f0f4a3cb478a808d258e4abc1d983b11d364aac9298d749f9b05bc93f877f0f4a0ed49ef8fcd258a43e41538e3907d64eca784cd2909d949261a4924b2722129a9efc3b520a93786a0c8de121154c6e78a85b524d216cc3d292af0f224c6c9ef4d01869234b427d91a324fe422c2fa877f0f4a438c9258f77090611fc9c892930f22066c0ea8dab20763ef269bc677092e4a4a696cd2d0f1934a626984b1094e34a469b4d2d81fe1e2c8d18fb909f64ca43c7915308b211f42768d2d088a1e6c93f90be9a5b12c42538d2d1a6f34dc680530d81fe1e2c7e584470f360a1466051a3a4fe468c986878f24923c2437d91890f193c263c6878f24923c243cd930d26523b443ce827d196e49fc1a49080996f49fc9868cb70f4a3ee49a382b12156205c3c680ff069246243c590551cb61bf422c92df088a11f47eb83a5226248d43a784af274e13b2924cfb9261a49fc8ad92490abe43ec3c6878b25be4154353910a9e130aac93f83472101468e2c8878d1c661e4265bc1010f194d1e9a3877f0f494d1e3c285db261a4d1c65b91a30f194d1e986934707623f6c3c65347a61a49fc82a93470f194c36986927f28661e3296ec34925b94c963539324a61b49fc98690551e121e942c887910f1a3ee42c988170efe4b2c8738d171e5e069ca30816320f1345e0cd848326ba1e3a873d2cb1e1216443c8927f261a41543c68593102e1e74873810f1a2d439e9658f09261a16442c9881721ce345e83c879107761e3493f8d170f2605ac0cd8e8d0f2205ac3d2877f1f7249fc6dc94611e2a1e3c3c69079189609f40af924b21020a9c74a4d178f4a1dfc68b50e79fae205c2c885931e121e946fa930d2596439c3bf87910f1a49fc0d3819b033e120c63994611b720784111924b0f261e3c83a87391baa1bec875875f1a62488425786a51f7531ce2c887a50f1a205c2da85bd0b7e31cc3c9545ba7163814706899b135e272c9f78a351cf63fa49e88db7200a404c7548a311d4a3aaca078af32162023404092ab259e45dca2d902328a931ce3c786fb03b6120c3c881ab035a0eec7eb87a50efe3ee493f827d18e642fc92590810f3635f474e878b1dce111496f93ab28ce48d42768dc11df612bc34b910324b633c46a291290f5234fc79b863f27ae1d3437192e29d3b3a749558f21058a094479850e78efe3ee45ff8a250f22269c3c6927f21ce42fc925908120aa)) (q (ReplayFast.packedGroup 6 0x461c91b51b58f1e4ab48da87a524fe07543c9873904362a7c0f08c0d04320d240b1878f0eba372c923877d173e2ffc9489055250e50cc47f90831b7a117c22c879d24ca395491b827d28ae461c0cd816d18ee512483d825f061d420e7dc93d915f21e6c7eb82a7248e29945128db713a61e3c3c992c11b7628d47fd901323864364706834917c2420c23e848110261e2ca3d84e91d5a03fc7da946f03364a24811903b034a42cc70593331e521e4451e8dad1e3e39ec4e48e2126263fa49818a3127f64f448528ea527523aaca0d940f2345420e7dc879b1fae491c3d287930e720d243c784e509ce13d427c84bb210650fc842819b1b1e40ec0d291f71e521e442959078a1071e6c1a48be10f4a33fc9d4879d1656420c0cd932901fe3b12841d3d915f21e6c5328a251b6e274c3c78793258236ec51a8ffb2026470c86c8e0d207606948418791147a14b47b08fcd1cf63e1c81189c91fd242cc7058f1f1d524f449898a3127f63a94755940f27b62e4417b9449073942167eb92470f2650fc0cd903b034a3ca47b29078a36b4f6493f81d50f26470c86c8e0d0f4a1ce43c792c104362a7c53281e1181a08641a4816317c228946fa89d30d521a9c936869f0d4a1a5c7cc8f490f3a23fc5cf946f21560a9c3cd8af924ca39549828cff04fa408ca3d8fcb1ca64eb4705943513622714a0391b509b648f426784dd09ea13e481d90850a5a14cc7c3943f03360f3c5ff94731fce12ac4d3939127161e446fd857b0ad62f646b99069205550fe99480ff1fb64f4c6c89250a36b49b40b1927f04321a7c3548f490f363f2c353879d19fe1e3c1a48e5524ca2be47cc90ab0f4a075410d8a9f03c22f844e991b527b229945128db70f264b046dd8a351ff6404c8e190d91c1a394ca1f89c911fe1a9434b946f2046382ca1a89b11c4228c48038fe927a242d44e29407145a4024755940f27ea371c7e5869f054e51ec8558b9f0d4e2cb460683491bea1e940c4817d079e2ffc7f391e728e612bc23e92bb239a4a245768b07164a386c7f754738d2e1a947e49473224d3fbe9ec90d91c1a23fca3790231c1650d44d889c5280e28b47f78fb12036405c9fd84af08ee4aec8d8928915d22c0c590928f21ba40644d38ea2a3cf35d46669078a36b1e4c39c91b50f1603fc0cd903b1d2e134c8b091e6a36b486c8f3c79123ce46d293fc34902c649fc0cc91bb020203e43c592530d4e1e7472a9187246d494e7dc878f02c64b4c82984ff22a549fe7dc816324fe414c27f83490f4a1e3c73c9253265203fc07c878b08fa454c9928459188e1a9434b879d246e33fc72a8e571fb633348a1904d1a0a35cc6988f1120fa34d46a084ae9e231e9441390311e221e42929c78f02c60d2498283ab24a6209c749879d19fe447c72a52538f1e058c1a4930507560ea4923875d0d4e1e7467f911f1ca94c1672d86ff26094ede854913da49645829a5cfb91a464d2a77bc3451ded48ee7dc8fc9092e48ea71bc3a924d53afe1a48ebe9c3f501c70f89d5258236a295cc7a31a5a4ae43c64fdda0ea3f7471b4f15a156491c1a49080a7b33ee4498538ba7164fcc4e48ea9146e28cc8038fe927a238447fd9013216628b4804940527b14a369468df49f733ee43ca8f15227a036c829513d9f721e540b1878c9e2b3ee40ef87949ee7274c75453ad854e4eb2a39c48f28e54c7e7ea878aa30f0da41c78d7519924152936c0e105623e62686c78f0f263434297908f09ae4212736ce091cd94e4667f9265069243c28a0c79322823ed491d92bb09064e4439f819b24da40ec8c352eda5a61e52710cea91c42275496089c4a29b1e6c155834f229942a6854878c9e3f269c4d74ec1a2b64b4c82e526b88fe120c23e926a9f7f3efc3d28f0f02c61e327b6d0dd1f5b3a845cf8fac9f7f1e9493f8fbf1a59468626691a0a65b4ca498484b1265a1e6a726d0ab0cee4ffc72687a29b5f36bca1a8da91f62436c7b653bb88fe163c8b093bb0961486e23e921a9c0f381c185532da1d64cb28f0c78d20ea47847604fdda156420273ad2ab237549a62c7847f0af1354e6a68d532549468e57791a2a65b4cb43c64d43899e350a6bec5631af93cbe34f875a9c0f1aa4168875a98f31e943c887930b8a082a662c79b0896011a663ccc71989350e6a18c789cbf395472f4d7d89f235f29efd3df0f45424e8558682a8733814a1c4fcd934e384a7dec03d08fa1e2a8f4ce090b6a416a91ec79309fe133c91e8e96a72f13fc27d8f0e9e57362479551978f1e4ca407f878b08fa11648cb84eca153111422590a8a7630d1c9d8522d875a02349af51f98f1a41d478591f89c631e540fa905a9a033f249c68f3aa61b1e34875834902c64c349a650398d4e1d747a385a5219534ae3c784591a56423a947d0e11c4e437c94750fb9a5a1e8a7b6d0191b2e470c53352d3a5a64ae43c652d39a5a1e8a660ccc120e94a06144827d25024b4a72fc39d07460a2472d8e5ea5731e8c93f92dca4a349443c751659232459448b541b95e22ba4585941aa41f1e8c1a493fea3472c2458392fb15d14b7696e87a2a52b36a48e4547b9d4251ec3d251b58f4646d494a8d749f8f0b242054f778f223ddc1a487a29eef3ddc3d152bb88ee4aea845d03b0aca066a696cd2d0f1d4d2e68f934a9a5b34b493f908b1f8e468c241847d08fe) (ReplayFast.packedGroup 6 0x75473c88ff1c0a38347e693f320a613fc7e593bb144a28d473d878d06923fb44d38a9f1c223ac480980e320b607b40f78e091daa2e7c8b084b1215619dc786924b1e160c4c9ca91651b0a0eb48838c9d204646e48bb907f1ae23c7c711871b276a0b6c4e58f7323121e2ca108c3126da3e94a048af92529494e3c68e090f260754932930d04fa0d249dd839d230e46d41d6848324a6060c8b091f920f242ac7868e19062636148318c9d1f1d414695692eca2c74ae43ca81630f193386670842ea5df4bbc6d150099d4a402451e8a2f2272458a8e0c2ab2381463e95c87950df6463c7df90511d9e4a9a961d2c323d9373e3cd834f1b9d495622f9254a0073aac8018a67203a385451650818f460aac8404d538d4e354c75a5147a48e49bc6a9c8270eb949a62b2933f24d14b560b081f920b9359e34b84bd18754e3634b938c9a1f1e8c1a490551d8a1c9438d8f529dab3b543ca4d77a2a63ee43528fb498631e3495c87950692058c9a68c3120f13fe62fb8fb4a7931e947bc8ea12791437e71390df1ff14c2623f93089c3f386c9774eaf9d423abc3d24e159c2a387aa09cf8928253f8e53289d3254a1e4c8e19023286a1e3c9608da91f62436c80c8feb21ba3f8c8f88d771a1e359a7fccff925a93e9e7d289d30f1e3854a038a2d203a405c9fd8aef283e406486d8fb11b523e9c6a991469c0f09f47034e03a0721e728b1d43522c54b5696a8e02a2d711648b54dfb8f3a117c35386ff206d504e58d94131ff22e8c7018dfb1fce37d47ae8ea11f054cfe99f9223248e3cd43c65223a5a61e5291dd23b261141b68f4859720d94f4e3c5847d1abe4f4a76ac1d51da93b163c780ff0f161164994834920aa058c94394570f361e7423e8ec49b3f50cc6cf8a251b6e488c3c7816306924c144e988ff21f6454c54f878b01fe3c54241848124d64d7c8a081e10f262994a008c0d23864b046e59439204636ec3d28f791c162ffc9489055250e28d475093df1fce36b43cd8af91ff628f44e4928920263c7c73d8ea921664c4c7f48a3127f64f447528af11d562c2ca078dc7215e2e7c1838309073a105c82e4f158f1e43ec911816306924c148b8935d229a1e747e58d810eb61d7c78a91610f224f7c7e1902e9b3f488c3c7816306924c1479a875b1b021e7423f935c9e6b15dc2b8943321c5488e3c7816306924c1427f9223267e1d6c9698da0a44713fc0b1922325724172911ca2509fe1e3c0b18349260a274c91181f103ea07ec0fc879314ca1e4451e91c321b2383479a92b9153e36846069291056223fc27e84f509f23d848118b9f1c163c7c98993fb20aa274c3c792c11b7628d473d8fe9238643647068fcd13923aa45188ea51d56367ca0793f523462c941588f6105562be43cd88ff1b6e3ac47ff8af32162371c7bc83491fee3a8420b8bff073a395472f8fe727960a1c3ce8b2b239e4c049ed942122562c0c67b89a71f1a510279ac349083a3cd41f082b11a59488e70484ff0f1e058c1a493050f4a49fc2808f34a4ff49fc9484f3582c636848298dcb254d49fe8da927f230e2e7c79a9223196a32c46c78c8309061e3c3ce935d09fe2cac0b183490f4a494c5f08a251bea274c15182b1054e4b3c47f90fb21b22a7c6d090531c1a30340ea879314ca4b0439c89a726724d3483c8bff20aa1e4451e94491bde30c47f38f6117220f2481190c9245604946fd8d131fe94f669ec938a9b5f4f646d74fb99f72311a81ccfb92071465e7dc91969a433ee469051519f72454292acfb924a93ab67dc8eaca80b4f64a02522ba7b248aa711d3d91c4550d69ec94349c174f647054e0da7b238326ccd3d91b314d767dc935c9e8f3ee47a353839f724e0a9bbcfb926ed4afe7dc92be9fcb3ee4272516b9f7245aa8dcd3d92371454e7dc91529af34f646bc4feba7b23faa751d3d91d453e9e9ec8fa69f4b4f647d24faba7b23eaa6cbd3d91b2d30ee7dc84e6a1a33ee42764d499f7213a28b8cfb909c93cd67dc93d909061e3c3ce935d1e8e13fc22f8b2b02c60d24982925317c228946fa89d317ae0e7472782891e6a1e6c8b890371a921e2c2fb85f9010a020404688ff21f645dca378a9f1b42414c7028c0d03aa38343c98a6523864b048118bff1fce37ec4d393390f2228f491552239f724f64241878f0f3a4d7427f8b2b173e058c1a4925317c228946db8df513a6320c91180850102023447f90fb22ee2a7c6d09053181a07543c98a6523864b0486c8dbb1c1a28d45ff8c9920aa4a1c7fd8fe719922be480989a726724d3483c8e130f2228f46f78c310042006c4e48f611cf60f248688c3b1d523e947f490cd042a3f945188f1f1b524f4463c8ea526263ec485a8c491d564fec86d8ded281e406456f93f523463e2486e8b2528365192911cfb90f1e1e749ae84ff02c60d243c5907925a633343c783491b42326482a928703561e6c6f792810792488c8628cd32569461e0b18349236a494c9328e55246e33fc13e8c83193241549439187286633248eb908304324e449a69079289237bc618830f0792434416290c7042a4aac63c8c431989420e0cf911d20f1475e3f791d6a4ff058c1a491b524a61aa4353879d24ca395467f827d24fe075410c830f2722512482a527f8692067c88e9078a4a70d240b187bd030e04040c980f90f16494c353879d1caa)))) (q (q (q (ReplayFast.packedGroup 6 0x39c495d845f26ed49563bd86fb0ebd39fe60687830efa39fa738c4bd08be348c6938e711a3e49544098c3aa0a713fc27d90529d9f4cfc512528da55a1d72833c7930a6a1cf48434f5b88be1a9c6a45217a42e3d6c8335413a55a451a6fecdfd17462f847c4941316363a7c9464ead8e7e3ab42a190869c6f078471b52dd8f1e4ae43d192dd1d9e11fc7ee915b20a639e476a8e3109fe1e4c3c8878d0b1e49a42a4932d1f9245c27eec78f0f463f741d4933f255a065c0ca8ecf25ba4ae48f1919b1ed613fc3c681631daa38c43c987910f1e4e3423f935d0f3a1e2c6e7858f261a4c2491d93bb1b7a3f2433d903321d64dfa8cdc0e11ed53f767ee84ff1ed53f7696e92b91fba466c3c64fdd9ed6038423f8ecf0f4607d40f8821d0f221e4c2c792690f1a4ca41a48fdca61b11fc3c7935d0f3a45c43c68fc92612373a7b5d2dd25723dac3c64ecfa5ba1e8c3c792b9267e1e94767878d1ed6058c1a484ff01c211fc2c7930d2702438a986d05126724c14413930d216a1d7299cc77b20a13b3e3c687a50f223b3c96e87a30f1e4ae40b18e2d1f8638243c9873926723b1468786fb23113b3e3d1878f267e0ea40ca9051255a1dec6a9879d27231e340b19390a5bb1e3c0f0933f20a24ab40ea87930322062c3d1878d25ba1e944138d531d9e1d743ce923706da058c948934d28660d241b490f1215643ac23f879122c2159491e52dd8f1a4b740c8858f1eed4b760ea8793267e0784828878d03223ddc2b2818b0f461e3c96e847f24d214740b190e306924e5c27f905520f24e7c7eb933323e94b760c892dca1bf438486f4dcf8f360aac6e75173a2e6047c3c85051a0a21e3a85acfc9096142c685890b525f62bc2828c7a320a24bb48ca8f2f0f223efc3b18fa31dd60be43d2920f0f193cbe97690511e5e3ad48b180e10562381a8b1c9a70f1a46547bc8c0d25da4144797916317fe3f9c95c87a51daa1e4c3ad86a51a022a7c53289d3258236ec70891c321b238347e689c91d5228dc7fd90131d421a5ca3787631f461aa45cf8eb5165a1e7447f90231c163c7c4e294071466402480390011d564f44a0793f515e642c4997901d09fe465c3c594750f362be49848a25145a362451e91391dd6501479590171b0a4b249fd8d731d46468c9449019164a506c7c48f6c9b131e743c58d890f264b046dd91c321b238347e689c91d5228dca3788ff2046382c78f89c5280e28cc803900920024f445328e111ff6404c755940f15e642c49fa8ea1173e2cb498993fb23462c9470d94111aee42ac1518e3922c246fc8bd92bb163e4a24a1b8ae91bfa2c0c5d18b1b28a535de3c5879d1e5609f418951978f1a4ae476a879309fe465c22c847d1f7235dc8b085a51a8616842cd90ab1a6a3934847879b1dee3ca42908d932431407699792b9153e274c97690511e5e458c8ca87a51daa1e4c9608dbb238643647068fcd13923aa451b875b0d2e1a94a3788ff2046382c78f89c5280e28cc803878d134e402480093d114ca3aaca0793f51ef2303480e8bff1fce34043b1873d1d421aa45cf8eb5165a41748c791c11c1207ec0fc8a3d0f362be46a18e07215640f49498fd50b1e4a9497b8a25286a47c498993d91b522bb49fd8fb1160e2ba486d8b25160640647b6ce1b16423db2703ce070f3940f63ce878b1b1229943c992c11b7638448e190d91c1a3f344e48ea9146e3fec8098af321624fd4a3788ff2046382c78f8ea1173e2cb485582a32526163c512931327f6468c5778b251c3650447958e39237e0c3c8bd827304fe40f4a1090191f4a50eaa08cea128de2e7c6c292c91ae63e949448da915d2506c7d88b0321b62c84a088faca65f4ae48289163232a1e9476a87930f1a1d6c3b190eb265e1e2c07f9028a65f1114997879b232e13fc8e0501da0a24bb479792b922c646543d28ed50f261d6c3528a650d2e51bc5cf8a9f13a63ad43ce8c0d24da23fc5ff93cb26174b046dd91c321b238347e689c91d5228dc8118e0b1e3e2714a038a33200e3fa49e8827d24ca38447fd90131d421e344d38cff0692394c7cb930b201243c4a1a8eab147a36a4a078fb127ea2bcc51790b1203a405c9fd8aef283e406486d8fab144a473428d9268a32b4bb482887631f461d6c35292b922c63ad43ce91950f2607547e18ed520b6414c73c87911c1213fc7e492530f360aac9ca92651d86393c1a383690f1a51d49868fc50f163ef47dc84b122c2163c9258ef1236a0eb4a2b818320f238649be5395a0a21d6c3548f2f1d6a1e74929879b04f24bb4155831322c646543b187350d4a1e6c155827925721e4c0ea905309fe416c7048fc30f2239e476a878d28ea45341a7928726b23bdc3c59395075a327423e8fb9220e41fc9da87070e1244a438c8d2b1ea23b746788ccf1912354482f8def1aaa4b0c1e4853b1dc2433429f8447006e435c8b08deb1a66424a929d0510eb61d8c7d192b9232a1e4c9768f2f22c63f0c3c88fc903aa414c27f8ed51bea39e482d8a670d4a1a5c3548eb50f3a30349298bff1fce4edc13e8f0aa613163c984513da4d644f29dbc78d07560d1493593b69e174ae40ea905309fe3f0c3c88e791f964eec3c6834920b638243ce8f0b090611f495d926b0f16362c39783ad260603fc0d0903b02ea3ca46b88f6504a246ba785d2b91f8628f44e9879128de) (ReplayFast.packedGroup 6 0x38a47138fe518762cb4589859d1bfa1c94a334c6d8f1a4ae43ca834920aa058c1b491e10ff60db49959287252242ac64c930301fe505401a803919a21e448c5810d18de31b40cd848301024aac00e9161233e13fc1878f9126623294740535fa6564ae43ca878d252242ac3c7834902c613f434f91530f1651d4981879b1f964d7c241938322c21e743c892c728994d7e3c692b90f2a058c995878f09fa1a7c8a9878b28ea1e6c1a490552606334457c80ff11fe396c6db929113a62a7c4d3935f03324c640cd879314ca07843c88a3d18de470c9608f611d6236ec8119439202628d47058f1f1c2639ec4e59313138a3fa475493fb280e4f44518900921623aaca0791a327ea2c946e3918b0f3a2cac22f86411ce2386c7f29037251239fc3be85f915d21e945818fcd164244847f190dea3174b1c8c5532ba8661e327e3c79d1f8e0b24995515ba2b638027e6c7a31c630aac718879105623f347a583d121f642ac734879b22b642a496987951daa3ab427f881309ea3b047048d2725ee158c3c9879b0e421c9c39290f3207e414469791cb1f6a48c46b952f78e4a43cc6ae90509cd34b4c3ca82ab0f36456c76a8e3125ba1e447e68f4b07a242a487d90ab0e4a41443c6855b0ac61e4c3cd92d30f2a1c8439390f3207e3574308860b1dae184c734908725ee1d342e18ed31fc93f367a58bff07a24b4c54f879505561e6c8ad8ed514ca38c451e8791054e0a8c96790d91c1a3f3415888ff1ec2408c7058f1f13964fbc96e8a25146a39ec7f493d10f2638845188ea51d56503c9fa8e111d62404c85890fb181a3a848558fcb1f3e3de47f38ff92512274c989926f15da4fec5cf93cca4df456c18483071c0338047604ff98f26456c75684ff10263b0420b839d1caa0a243ce8dfb0d4e3fe47a34ead9d5a4aec8b04f9fa2b6107420c8f9f1d813d2e9698a9f1c621e4415382a3259e43647068fcd056223fc7b090231c163c7c4e593ef1c2228f43ca82ab0f36456c76a8a651d62404c96e8a25146a39ec7f493d121621e4c7108a311d4a3aaca0793f51b8e2be487d8c0d21563d2c3c689d326264fec8d18b2524de3ab4691916125764a245ff92ad15d22c0c68f834920aa491c9909413173e4f2268fc72520a2491c1a490549a470aac3cd915b1f9549be969879505561e6c8ad8ed51e9638244098d271f9649ba693c7931a4e348c68f8d670a864b62937d0fb25a61e5495682b109fa2e7c4098a9f05561e6c8ad8ed514ca38c451e92dd144a1e4415382a3259e43647068fcd11fe3d848118e0b1e3e272c3c98e2114623a94755940f0f1a274c98993fb15de3d2c9f78a351cf63fa49e893f51c223ac480990b1181a3a845ff926f0692415492394131ef24f2c7f3930b279a1e749bd86a7096e3d1aa09c4211aa650c2937d2d30f2a1e34956926f05561e6c75090fb25a61e547188791147a0ac447f8f61054e0a8c967902325ba289454f915b1daa299486c8e0d1f9a382c78f89cb27de28d473d8fe927a23d2c3c689d326264fec3c98e2114623a94755940f23464fd459284f909fa42aca098cb30dca35346a7881319762ffc95689a709ea13fc0fc81fb15f2303435484dd0d4e3bd47bc8fe7207a3f5429086031a56491c21d92171aca33ac31f92329deb1a9c3ce86a908464ce41878d5d1de932ce2ad8bff25a61e544d38b9f09fe274c704879b22b63b543c992c114ca2be454f8c0d19661aa426786a720ce4bdc3ce8b2d254a47c470d94351b322ba46d48b031f622c8486d901921ba3eb47f38f7908463a1265dc6a51965504e27e8b9f25a61e543cd915b1daa29943c98a9f1f92504c659d2d30f2a4ab493750338e5217fc819526f8e4a0d249379054a827123424b8fc913a63d8447f8c0d069241545ff924728264dec9e5930b0f393d2e3c682ab0f3638c43c882b121564b4c76084ff24361e2c182830105f2456c76a879321f63d2c6598cbb1cee334c39c8ebf1bfe3cc466e8ce09e970aac3cd8e310f224b4c76084ff22b63b547568fcb1e953ab63c984bd1d593d2e969879505561e6c76084ff1c621e4415890ab22c22a7c8ad8ed514ca28f415382a3259e43647068fcd11fe3d848118e0b1e3e272c9f792dd144a28d473d8fe927a21e4c7108a311d4a3aaca0793f513a64c4c9fd91a3164a2bbc1848b9f24360c147088eb1202642c49608af921f6303475092bb25122ffc4d38ae916062c847148f4b17c24f3474f92c51fce3e5c7298f5d239a3e847f592ee9e973d2c923872520a13d2e1a490549c6338c49238e330f1933566d5916099a7334c66a842e9c6343ec3d183b522b64b4c3ca81f520ba0be4718878d1c663d9e95683d3075606247b38e772672354c9c8879ca1f743ec95c8da10f1943ee3ec878d09fe42ac87d879503c24a743c88f4b21f61e540f0926b22c24a1e0b187a3250e415a7a5c3a90f4538ce71987a29fcb0d240b192b920a2491c9bb87931fca120c23e878b01fe41540cd903b1e960ed49b287a50ebe49549824f4ba0a2491c1a4881320aa3f5c6a4847d0f163d2c828834902c64ab4981875f0b361694794908f1abe45ca7f2d2b902c6414492393770f263d2c1a48c3b1fca13fc82e8d9f1c121bec3af902d0b4a168484793291abe415483c8fd722e63ca29bbce4903aa13fc9359170a8c71a7c95694629ce3)) (q (ReplayFast.packedGroup 6 0x4a0427f8ed50f2646843928e3122b63bc29cbd433248e1e3495c87950f1e0d240b1878b08b211f41d49051255a1d2c413915318761e9427f90531daa4e5c82e939f03121e4c3c8916920f216848d085a51c6234ac778852b25093e16a19878d25721e543c7834902c60ea47c2878b255a49b48a387a5257e3dc415880e11cf241740c4841b21ca0c34940879aa57f1e3495c87950f1e058c93683491f0a4afc3c554338f1a4ae4a19933f0f261e540b18e4909fe0d249438fc303aa44f43c8533f8f1a4ae43ca933f069241549488163193243ec3d287391b021dec7e0879d06de09f41d3870b1ea607848f44d81a5721e543c6878f193238dc1a481631b021e749ae84ff1b4132663c692b90f2a0d243c792ad267e41540b18c990f4a354c99c879d1caa33fc9328cc928c64d9c3c854638f1a4ae43ca933f19321e9499c878f255a354c3ce923728c642fc3cd9433252242ac0b185c525ba461c636905d0f1613fc90d4c99a5721e543c6878f255a4cfc1a4905502c632646a99339083250c264cd2b9153e1e343ca89d3134e0d2464c9291054e4b3c86c8e0d1c264fcc3c792c113923aa451b8e33147a39ec0b19433267e41447bb8ed514ca3fa49e892dd144a28c47528eab281e4fd447f8f612046382c78f931327f6468c5928aef1c22401480990b1255a42fc3cd8fcd231241e49438ea1271a3034a318b9f15f22ffc7bc8fe7279635f4391871f27ae4c7c2418813257636ac84592891a6e34e4309860b15d2506c5818b211c523eb486e901921b63ec46d49435132615f42938ed7288e425298fc78d06924ae43ca81630f1e4ab49489433217e1e6c7e6933f1eee462483c92dd144a4a1ca3190ab20aa458481c84ff0f3a417413e8417074e31b498f91e0a7972ffc6068f791fce4ae43ca878d02c63b545328f611d42274c3c78a9f27964f3498592bb1c05518e95c87950f1a1e3c956933f06924154948816306120c1c82e8e490f26518c3d290fb082e409c1ce5433a8661e32a31c77d28c54cfe99f878d28664cac3c692b90f2a0d2482a8fd72522058c93584ff09fa368482e8e491c121e4c767915904fa495420b86a90d4a1d443a687a5275a39aa767d2b9153e3b3c6db878d0f2a058c93584ff1c9229944e9878f0f264b046dd8a351ff6404c4d391c321b2383470989c91d5228c48038fe927a242c427e92ad069242ec93f93030f1549563c7834902c6456491b84170f4a1ce492a526ba5721e543c6878f26564ab494890ab069232640b1926b03aa42048a9878b28ea4c0c07f879b20ea3f2c81d935d22c21e743c892c726325054955801f04fa374281dc78f22a61e2c07f87930692120c2409319033640ec63791711ce2450474d879ca2e31e3c8a9878b22e23f943a4879102c61e6c7e58793069241547eb929121561e3c74d879d1e523d6a74dc34902c64b1c8ac92371d3648e27f2c1630f1e454c3c5879306923f946e5845f0f4a1e749638e9b22b142063c692b90f2a274c3c7926b03aa1e4c96089a7238643647068e1313923aa4532932b22e2303447f8ecf25220d240b186a90d3e1a9434b87510d4e1d345cf946f0f3a42041539287246e456413e90230f362be4a3d8e0b135e271489c848308fa1e2c98180ff258e3cc40cd8cdd223944e63c692b913a636ec51a8a31200e2a7c6db8ffb20260d2482a8fd7252242ac64c878f17fe269c8b08791147e44e471994350f4a37d46d48fed0e163f9c79b91c91a623d7a935c78d25721e5494890ab069238b49358e750d4a1a5c3a8874d250e44f4257879103d639b273ac78d25721e54716834920aa1e3c0b191530f1651d4981879b03563f2c89e8790a2e30d2464c878f0eb238dc0f0917122a64d746de878b0f3a39d413e8fc6a6574cfc9958e5b1d9e36dc3c692b90f2a0d2482a8fd7252242ac64c89d30f1e058c54f89a726be42041539287259e43647068e1327e628d49e9879d08be1a9c9bb879314ca4b047fd89c920263aa451890071fd24f4485890bb0f164c0c07f927f22e2352473884831c6e4c640cd8fe50f2240ec3a48f299e52165c2e290cb1c621e92794c7930f3a1e6c794933320e2346c8b98d571aba48246fd86451dad49fe3ca878f0f3a117c0b186a726ee29943c98b2b0692326494882a7259e436470690810f364a1c47f8ecf215641544e98a9f09fe13d440984f91b4241747a38c0d1fca06ac25b8791147a3d8475290231d56382c78f940f26264fec93f91750e461c9438f94511dbd49fe704878f08be2ffc93f8fcd083a42342968ee4a1771e74353879521021e6c82a90bb22a2367c72f84ff273e417420b927ea7a74ae43ca878d06924cfc767935f21021e6c9958e5b252242ac82a878f02c60da4636878b08b211f49e991e120f24ca47ed8d91198e494427f8e490f254786995935f18da1e2c23e878d25721e543c78459153e274c4d3834919324a4415392cf21b2383470993f3146a36dc1b4836d1ca6266c4d789cb1d5228c48039005202641540b191e106de30343fd908115f21e6c5cf88ff1cb63f5c8558bff19a204ac7908f651c7635d43c88a3d021a31bc6388f6124363a940cf8df909fe40040ea900b1f56365c82e93d10f2629949899003201e3e2470490b11fd6503c6328f2921c22bbc8d193f517220c3c5928b211b8e3e9c354826104ba) (ReplayFast.packedGroup 5 0x2a7c606928d1f461aa435286970d4e2e7c5968fc908fe11f495d84d3144a1e2c48c83ab28ea3b5451a8dcf20462be43c98a651cf64a247e58e0b1e3e388c9608fe91b12272c989940727a23f9c75493fb146640245788f791eba2ba47558b0b26723e84581940f17c24f849a88da32346394c8e68b2516423fac70f4fc99f0a3c3c3c89433248e1e3495c87950f1e40c49468fc90d2e1aa49568fa320a209f41a4927702c63c143cd8dcf229a0aac9ac878b21a249641898fd70e4a10541d58ed52312519c9d8879320f216742cb83691eca41ba782c3ad1f9645848558f0d1e0a4b92787d433248e1e3495c87950f1e0d240b18f0f076a4ffc94e81f521f60be47b34fa38d3e4a32818d2b9153e1e543c68163206250cc1d4924720a2209c3d28ed514ca3e8c51e8a2513a61e3c3c992c11b7628d473d8fe927a23e1447f87911ec2470c81189a71c0a383470989c91d5228c41d58e0b1e3e388ca0390091d56503c9fa931327f6468c5928aef1b6e3ac480990b1255a4e345ff8c0d1ef23f9c74f9397069203fc83a80390e9630c4a3a8af90f360eb48a9930324ee3a846e384ff09fa204c82e92d5173e07eca0d90bd25161c9481c879d165a09f47c58e1b256e407c6b88d8528224b24786903328ba365aa0dd1a32836517c9448f47096e4dea6e3d43320620ea492392b90f2a414441387a51d421e341a49277153e058c76a8a651f4628f451289d30f1e1e4c9608dbb146a39ec7f493d11f0a23fc3c88f612386408c4d38e051c1a384c4e48ea914620eac7058f1f1c46501c8048eab281e4fd498993fb23462c946db8eb1202642c46e392ad271a4e5ca3a879b1f961d2c57c83ad22a63484786916125764a245748b03164238a466a90271cfe437c86e901921b63ec46d48fa5286a4b248e68e531ae24d4475993a299ab4ae454f87950f1a058c81894330752491c82888270f4a3b545328fa3147a28944e9878f0f264b046dd8a351cf63fa49e88f8511fe1e447b091c32046269c7028e0d1c2627247548a310756382c78f8e23280e4024755940f27ea4c4c9fd91a3164a4e5ca3a8af90f364ab49c68fcb0e963484786916125764a245748b03164238a41a480ff20ea335470b8db71d62404c8588dc717fe30347bc8fe726062e7c980941b1afa1c7c39287231f5a359481f90dd1a72184c305901921b63ec46d49435132651742be85271ac24d3c76b9446a0634ae496e87949f471e3495c87950692058c7d19433248e40c482d905d0812414441387a51dd60be49ff515388fa1e3495c87950f1e11649cb9433248e0d240b183a928ea41443cd92ad0e96209c8a98c3b0f4a))) (q (q (ReplayFast.packedGroup 4 0x45847eb906f0ad63c328a6c3a9286543468189433248e4ae43ca878f0f264fc486883a91b7b1a9494653f1a0a23c3c3d29433248e4ae43ca878d0692058c241847f08fa38dc3c593390756075407f93f0a1a31e34a19878f21a236f422c845f229a1e2c1d4878d25721e541a4816326061e4c828827d1e1e1e948188f852866491c3c7928d1f464ce4354869724ca33fc72a8cc1285a447470c90eb0f6a1e448fc916127760f3c786922d062636140ea8c9d1ae244146549062a1a31e4c3c692b90f2a058c8688fc30f2143463c692b90f2a058ca198f850f260ea4923878f20624a34868834920a209f478787a5267233048758e5519fe49943548fa31c92038c06a916121560eb47e181d51de20c4c6649457193a322c6ba94451bde05cc09f83c326fa43046539010a0a33c3c3d29433248e4ae43ca878f0f3a0ea46a9d2ad1aa53c3e8189433248e4ae43ca878f07524a34353879d25721e343ca816328663c3c3c883a9248e1e3c818928d0d2e1a9435492ad1f4641441a4827d1ec213fc27a84f909ba133c82e8e491f324e7c7a4830f083e1e4c8438e311d2e1e6c72a8dc10ad63f2c38f87231ae64f5c6ad91ca9ec31e3495c879513a6269c7c288ff1e1e1e447b08e051c1a384c9f98a3d1d423a7c8189433248e1e3c5ff834902c6) (ReplayFast.packedGroup 3 0x4a248e6899b1e3e4c4c75293d115e235e46d78feb27f63aac5858f89281e468c810514d8f1a4ae43ca878f21a2414413e8f0f0f4a40c47c29433248e0d240b1914d251a4ce49a58dbd255a499467f8e55198243aca0a878b1f7245ac698908f25ba3cec9c893290312064c83691b51c593cee6988e550f1a33fc3d287911e7617148b0872f215641f48378ef10e1a4294a2b9078a11f1e3c22c87a50b3a16542d1908f1a1a4ca429090f11db21e44397907ca82b1e341a4905104fa4ae43ca81632866491c78787a5229a4ce466090eb19fe49943c790311b7a43449a58f852606373ca0a87b51eca1e448fc8f3b0b8a)) (q (ReplayFast.packedGroup 2 0x3e1447f9433248e1e3495c879513a61e3c5ff834902c62a7c4d390d123864b0486c8dbb1c1a384c4e48ea9146e453423f847d08ee38dc24093f1144a1e2c7578c0d251a3e8c99c8d5314ca0eac07f947514624c0c6e78fe70d2e2e7c5f0923719fe395459690f115f2401c66692bb28de462c7298a3d1fd2) (ReplayFast.packedGroup 1 0xf461e3495c879502c650cc787905109fe414c82e8e090f4a491c1d492dd031a4ce48da5051a0a23c3c6fa87a52062))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2100000000000000100001002200000100020002000000000120100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2100000000000000100001002200000100020002000000000120100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2100000000000000100001002200000100020002000000000120100000000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 53, 56, 97, 113, 128, 153, 157, 168, 188, 248, 253] 0x2100000000000000100001002200000100020002000000000120100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ false
    have hv : Q7.OrbitH7.ext p d 48 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 76 ≠ false
    have hv : Q7.OrbitH7.ext p d 76 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 84 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 19 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 124 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 59 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
