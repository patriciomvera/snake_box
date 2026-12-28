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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0xe1dbc24e)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xea1b432863) (leaf 0x13be704de)) (leaf 0x1fa3ec6e87d))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x10d613424)) (leaf 0x1fa3846e89d)) (.fork (leaf 0x1a224447889) (leaf 0xb6d662ca)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0xf8dea25a)) (leaf 0x1ce32463887)) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0x14c868)) (leaf 0x19e23c2780f))) (.fork (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x126e46274)) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0xcf597242))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0xee5d5254)) (leaf 0x1f62ec5989b)) (.fork (.fork (leaf 0xfa1c436865) (leaf 0x14fe9828c)) (leaf 0x2023f47c8e1))) (.fork (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0x11a62d26e)) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1422644b819) (leaf 0x11e80c)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x1318b2)) (leaf 0x1ee3646b8d3)) (.fork (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x17aeee2a4)) (leaf 0x1ba3344e88d))) (.fork (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x12fe584ae)) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1ce2dc53827) (leaf 0xd8daa352))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(inc h 14 2 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(prev h 39 7 (by decide))⟩,(up h 126 [125, 110, 62] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(prev h 26 5 (by decide))⟩,(up h 110 [112, 126, 78] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 1 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(inc h 20 6 (by decide))⟩,(up h 99 [100, 115, 67] (by decide))⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(pinD h 51 0 (by decide))⟩,(cycle h [7, 39, 71, 103] (by decide))⟩⟩,⟨⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 33 7 (by decide))⟩,(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 8 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 17 6 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨⟨(up h 54 [56, 50, 62] (by decide)),(inc h 45 5 (by decide))⟩,(up h 128 [126, 124, 112] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(inc h 30 3 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 76 [75, 80, 12] (by decide)),(pinD h 5 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨⟨(up h 46 [48, 62, 14] (by decide)),(prev h 36 4 (by decide))⟩,(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 11 5 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0xe7dc838e)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xf21c434849) (leaf 0x146685286)) (leaf 0x1fe3dc5f87f))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x113e2026a)) (leaf 0x1d639471863)) (.fork (leaf 0x13a2644a815) (leaf 0xbbd70238)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x12f8ae)) (leaf 0x1c2344668c9)) (.fork (.fork (leaf 0x1fa1f43d83d) (leaf 0x14f8ee)) (leaf 0x19231c24847))) (.fork (.fork (.fork (leaf 0xc21642a849) (leaf 0x12b64f278)) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1c62cc528a3) (leaf 0xd45a1340))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0xf3de03be)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0x1e21c436869) (leaf 0x1576a754c)) (leaf 0x3905a0ac15021012))) (.fork (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x11fe3846e)) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x1762744d893) (leaf 0xc8589310)))) (.fork (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x10960b264)) (leaf 0x1f23846c899)) (.fork (.fork (leaf 0x19226448889) (leaf 0x15787e)) (leaf 0xb0559232))) (.fork (.fork (.fork (leaf 0x1c21842f821) (leaf 0x134e6227c)) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0xdd5b324a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(prev h 15 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 52 [56, 60, 36] (by decide)),(inc h 42 7 (by decide))⟩,(up h 127 [123, 95, 63] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 28 4 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(inc h 3 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩,⟨⟨(up h 62 [61, 30, 126] (by decide)),(pinD h 54 1 (by decide))⟩,(cycle h [35, 36, 99, 100] (by decide))⟩⟩,⟨⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 35 2 (by decide))⟩,(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(prev h 10 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(prev h 19 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(up h 56 [54, 52, 120] (by decide)),(prev h 47 6 (by decide))⟩,(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(prev h 31 7 (by decide))⟩,(up h 118 [120, 126, 102] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 6 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 25 4 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩,⟨⟨(up h 68 [72, 76, 100] (by decide)),(pinD h 62 0 (by decide))⟩,(inc h 0 1 (by decide))⟩⟩,⟨⟨⟨(up h 48 [47, 16, 112] (by decide)),(inc h 37 7 (by decide))⟩,(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 12 7 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4602c02803) (leaf 0xe55c3250)) (leaf 0x1141b3)) (.fork (.fork (leaf 0xce18c23827) (leaf 0x141e7c284)) (leaf 0x4007e8f41d83705e07c))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x110619268)) (leaf 0x1fe37c6d85f)) (.fork (leaf 0x1a62cc4d893) (leaf 0xb956b2d4)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0xfb5ef25c)) (leaf 0x3a06c0c918c31044048)) (.fork (.fork (leaf 0xfe1f43d86b) (leaf 0x168eca29a)) (leaf 0x820f41081d))) (.fork (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x12964b276)) (leaf 0x1e23a458871)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0xd259d244))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c07807) (leaf 0xf0dda3b2)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0xfe1c437867) (leaf 0x153ea028e)) (leaf 0xc3))) (.fork (.fork (.fork (leaf 0xaa12422805) (leaf 0x11de34466)) (leaf 0x1f23a472869)) (.fork (leaf 0x3605c0a013225044018) (leaf 0xc458123c)))) (.fork (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0x106e06262)) (leaf 0x1f23646b8c9)) (.fork (.fork (leaf 0x18e23c44887) (leaf 0x181efc5f6)) (leaf 0x1a2334648c5))) (.fork (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x13e8cc)) (leaf 0x2023e474879)) (.fork (leaf 0x1762b45582b) (leaf 0xdb5af24a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 17] (by decide)),(inc h 15 2 (by decide))⟩,(bitC h 24 1 3 (by decide))⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(inc h 41 5 (by decide))⟩,(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 27 4 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(prev h 2 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(inc h 21 4 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 61 [62, 63, 53] (by decide)),(inc h 52 6 (by decide))⟩,(cycle h [14, 16, 30, 32] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 34 5 (by decide))⟩,(up h 120 [116, 88, 56] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 9 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 15, 71] (by decide)),(prev h 18 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(up h 55 [56, 51, 63] (by decide)),(inc h 46 6 (by decide))⟩,(forced h 32 1 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 2] (by decide)),(prev h 31 3 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(inc h 5 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(inc h 24 6 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩,⟨⟨(up h 67 [68, 71, 99] (by decide)),(prev h 59 7 (by decide))⟩,(cycle h [98, 100, 102, 104] (by decide))⟩⟩,⟨⟨⟨(up h 47 [48, 63, 111] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 124 [128, 116, 60] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 12 3 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0xeb5cf252)) (leaf 0x1f22e45b899)) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x1458da)) (leaf 0x4007f8fa1ec3b86f07e))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0x116e2626c)) (leaf 0x1ea394718a5)) (.fork (leaf 0x1ae2644b887) (leaf 0x11d88a)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1308b0)) (leaf 0x1b634c49853)) (.fork (.fork (leaf 0x1fe1fc3785f) (leaf 0x173ee02a0)) (leaf 0x1ca38c32863))) (.fork (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x12d6534a4)) (leaf 0x1f23dc5b877)) (.fork (leaf 0x16a2b452885) (leaf 0xd65a5348))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x12d8aa)) (leaf 0x19a31442845)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x15deb4294)) (leaf 0x6a0940a805))) (.fork (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x13a844)) (leaf 0x1e23bc7586f)) (.fork (leaf 0x1ba2844e89b) (leaf 0xcbd90240)))) (.fork (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x133836)) (leaf 0x1f636c6989b)) (.fork (.fork (leaf 0x15a2744888d) (leaf 0x2b7)) (leaf 0x11a884))) (.fork (.fork (.fork (leaf 0x380400610bc1702c050) (leaf 0x13866927e)) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1de2bc5588f) (leaf 0xdfdb824c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(inc h 16 7 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(pinD h 44 1 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(inc h 29 3 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(pinD h 4 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩,⟨⟨(up h 63 [55, 47, 127] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [49, 50, 113, 114] (by decide))⟩⟩,⟨⟨⟨(up h 45 [47, 41, 37] (by decide)),(prev h 35 6 (by decide))⟩,(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(prev h 10 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(inc h 49 5 (by decide))⟩,(cycle h [2, 10, 18, 26] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 101] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 119 [120, 117, 55] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 7 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩,⟨⟨(up h 70 [72, 78, 86] (by decide)),(start h 3 (by decide))⟩,(pinD h 1 1 (by decide))⟩⟩,⟨⟨⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(inc h 38 7 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(inc h 13 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0xe3dc024e)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x13f6774ec)) (leaf 0x2023f47687d))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x10e615428)) (leaf 0x1fa3746689d)) (.fork (leaf 0x1a626c4b893) (leaf 0xb7d68236)))) (.fork (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0x12e8ac)) (leaf 0x1ce35c63847)) (.fork (.fork (leaf 0x1f21e43a869) (leaf 0x165ec4298)) (leaf 0x13225c0c817))) (.fork (.fork (.fork (leaf 0xe214426849) (leaf 0x128649276)) (leaf 0x1e23bc76871)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0xd0d9a244))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005802) (leaf 0xefdd8256)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x1da1c43684d) (leaf 0x1478de)) (leaf 0x5b036))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x11c63126e)) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1722844c889) (leaf 0xc2d7e23c)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0x105e04262)) (leaf 0x1be35c69897)) (.fork (.fork (leaf 0x3105208c11021441004) (leaf 0x17e6f52a6)) (leaf 0x1e23b4588ad))) (.fork (.fork (.fork (leaf 0x1be1842f857) (leaf 0x130e5a4b2)) (leaf 0x1f23d474879)) (.fork (leaf 0x1762b4558a3) (leaf 0xd9dac356))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(inc h 14 6 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(prev h 40 7 (by decide))⟩,(up h 126 [128, 118, 62] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(prev h 26 7 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(inc h 2 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩,⟨⟨(up h 60 [58, 52, 124] (by decide)),(inc h 51 7 (by decide))⟩,(cycle h [11, 12, 75, 76] (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 34 3 (by decide))⟩,(up h 120 [119, 118, 56] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 9 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 5 [6, 1, 13, 21, 37, 69] (by decide)),(inc h 18 2 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 54 [56, 38, 118] (by decide)),(pinD h 46 1 (by decide))⟩,(filled h 26 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 30 7 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 5 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(inc h 24 4 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [86, 88, 118, 120] (by decide))⟩⟩,⟨⟨⟨(up h 47 [48, 43, 111] (by decide)),(prev h 36 6 (by decide))⟩,(up h 124 [122, 116, 60] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 11 7 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0xe95cb252)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xf21a424829) (leaf 0x148e8a288)) (leaf 0x4007f8f61dc3785f07e))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x11562326a)) (leaf 0x1d638c51863)) (.fork (leaf 0x13225c49887) (leaf 0xbcd722e2)))) (.fork (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0xff5f725e)) (leaf 0x1b635469853)) (.fork (.fork (leaf 0xfe1dc3783f) (leaf 0x1706d95b0)) (leaf 0xe21b42884d))) (.fork (.fork (.fork (leaf 0xc216424819) (leaf 0x12c6514a0)) (leaf 0x1fe3e47b877)) (.fork (leaf 0x1c62ac51883) (leaf 0xd55a3344))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0xf4de23c2)) (leaf 0x1ca354648c5)) (.fork (.fork (leaf 0x3c0400710dc1b034030) (leaf 0x15aeae55a)) (leaf 0x10a20c02803))) (.fork (.fork (.fork (leaf 0x19613c2684b) (leaf 0x121e3c272)) (leaf 0x1fa3b46686d)) (.fork (leaf 0x1762744d81b) (leaf 0xc9d8c240)))) (.fork (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x10a60d264)) (leaf 0x1f23644c859)) (.fork (.fork (leaf 0x15623c4688b) (leaf 0x158880)) (leaf 0xb255d2b8))) (.fork (.fork (.fork (leaf 0x380400610b816028020) (leaf 0x13666527e)) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x1622bc5588f) (leaf 0xdedb624c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(inc h 16 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(inc h 43 5 (by decide))⟩,(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 28 7 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(prev h 3 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(inc h 22 5 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩,⟨⟨(up h 63 [59, 55, 31] (by decide)),(prev h 54 7 (by decide))⟩,(cycle h [38, 40, 54, 56] (by decide))⟩⟩,⟨⟨⟨(up h 44 [48, 36, 12] (by decide)),(prev h 35 4 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 10 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(prev h 19 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(prev h 48 6 (by decide))⟩,(cycle h [1, 2, 65, 66] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 101] (by decide)),(inc h 32 4 (by decide))⟩,(up h 118 [126, 102, 54] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 7 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 25 6 (by decide))⟩,(up h 108 [124, 76, 44] (by decide))⟩,⟨⟨(up h 69 [70, 71, 85] (by decide)),(pinD h 63 0 (by decide))⟩,(prev h 0 5 (by decide))⟩⟩,⟨⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(inc h 38 3 (by decide))⟩,(up h 125 [126, 127, 109] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 13 3 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0xe6dc6250)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xf21c434865) (leaf 0x1438d6)) (leaf 0x4007e8fa1e83b05e07c))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x13583a)) (leaf 0x1fe37c6785f)) (.fork (leaf 0x13a25449885) (leaf 0x11c888)))) (.fork (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0xfc5f125c)) (leaf 0x3b0680cd1943104604c)) (.fork (.fork (leaf 0xfa1ec3a86d) (leaf 0x16bed029c)) (leaf 0x7a0ec1a833))) (.fork (.fork (.fork (leaf 0xee15c29817) (leaf 0x12a64d276)) (leaf 0x1fa3e47a8e5)) (.fork (leaf 0x1422744c821) (leaf 0x123816))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0xf25dd3b8)) (leaf 0x1fe2fc5b83f)) (.fork (.fork (leaf 0x1de1fc3886f) (leaf 0x1488e0)) (leaf 0xf3))) (.fork (.fork (.fork (leaf 0x18a13422805) (leaf 0x11ee3646a)) (leaf 0x1d638c658ab)) (.fork (leaf 0x3605009912c25044018) (leaf 0xc6585308)))) (.fork (.fork (.fork (.fork (leaf 0xe210418829) (leaf 0x1328b4)) (leaf 0x1b235464899)) (.fork (.fork (leaf 0x19226444887) (leaf 0x1857032aa)) (leaf 0x2023fc7c8f7))) (.fork (.fork (.fork (leaf 0xc217c2e821) (leaf 0x133e6027c)) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x15a2ac5288d) (leaf 0xdc5b124a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(inc h 15 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 52 [50, 56, 60] (by decide)),(pinD h 42 1 (by decide))⟩,(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 111 [103, 127, 47] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(pinD h 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(inc h 21 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨⟨(up h 62 [61, 58, 54] (by decide)),(inc h 53 5 (by decide))⟩,(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 34 7 (by decide))⟩,(up h 122 [124, 126, 114] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 10 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(prev h 18 7 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨⟨(up h 55 [56, 63, 119] (by decide)),(pinD h 47 1 (by decide))⟩,(forced h 56 1 (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 2, 98] (by decide)),(prev h 31 5 (by decide))⟩,(up h 117 [113, 101, 85] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 108, 12] (by decide)),(prev h 6 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [20, 32, 56] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 108 [106, 100, 76] (by decide))⟩,⟨⟨(up h 68 [67, 76, 100] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [123, 124, 127, 128] (by decide))⟩⟩,⟨⟨⟨(up h 48 [47, 46, 16] (by decide)),(inc h 37 5 (by decide))⟩,(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 12 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0xecdd2254)) (leaf 0x17e2ec5589b)) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x14d69328a)) (leaf 0x2023fc7e8e1))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x118e2a26c)) (leaf 0x1d239c718a7)) (.fork (leaf 0x1422644b895) (leaf 0xbfd7823a)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x102dfe260)) (leaf 0x1ba35469895)) (.fork (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x1776e72a2)) (leaf 0x19231444885))) (.fork (.fork (.fork (leaf 0xc21742d84d) (leaf 0x13d8ca)) (leaf 0x1f23dc7a8d9)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0xd7da834e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xf7de825a)) (leaf 0x19e32463847)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x14b8e6)) (leaf 0x11e22c0780b))) (.fork (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x124e42482)) (leaf 0x1fe3c4778cf)) (.fork (leaf 0x1ba2844e895) (leaf 0xcd593242)))) (.fork (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x10c611420)) (leaf 0x1ba36c6689d)) (.fork (.fork (leaf 0x19a2b44e88d) (leaf 0x2bf)) (leaf 0xb4d622c2))) (.fork (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x13a66d280)) (leaf 0x2023f47d8dd)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0xe0dba24c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(inc h 17 3 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(inc h 44 7 (by decide))⟩,(up h 128 [127, 126, 112] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(inc h 29 7 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(inc h 4 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 23 5 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩,⟨⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [66, 68, 98, 100] (by decide))⟩⟩,⟨⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 124 [123, 122, 108] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(prev h 11 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 20 4 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 50 1 (by decide))⟩,(cycle h [5, 7, 69, 71] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 33 3 (by decide))⟩,(up h 119 [120, 127, 103] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 8 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(prev h 26 3 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩,⟨⟨(up h 70 [78, 86, 102] (by decide)),(start h 7 (by decide))⟩,(prev h 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 49 [53, 17, 113] (by decide)),(inc h 39 4 (by decide))⟩,(up h 126 [125, 128, 110] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(inc h 13 7 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0xe2dbe24e)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x13e6754e8)) (leaf 0x2023f47a87d))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x10de14426)) (leaf 0x1ba3546689d)) (.fork (leaf 0x1a625c4a893) (leaf 0x11b886)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081f) (leaf 0xf95eb3d4)) (leaf 0x19231c43847)) (.fork (.fork (leaf 0x1f21e43b859) (leaf 0x164ec2298)) (leaf 0x1322540c815))) (.fork (.fork (.fork (leaf 0xe21842884f) (leaf 0x13b8c6)) (leaf 0x114a27)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x122894))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x12b826)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0xfa1c43684d) (leaf 0x150e9a28c)) (leaf 0x54028))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x11b62f26e)) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1722644a889) (leaf 0xc1d7c23c)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x105603262)) (leaf 0x1be35c698c7)) (.fork (.fork (leaf 0x3105209411822042804) (leaf 0x1538f6)) (leaf 0x1722dc4c897))) (.fork (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x1306594b0)) (leaf 0x1f23d4748d9)) (.fork (leaf 0x1131a7) (leaf 0xd95ab354))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(inc h 14 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 40 5 (by decide))⟩,(up h 126 [128, 122, 62] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(prev h 26 6 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(pinD h 2 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 48] (by decide)),(prev h 20 7 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩,⟨⟨(up h 60 [59, 44, 124] (by decide)),(inc h 51 5 (by decide))⟩,(cycle h [10, 12, 74, 76] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 48, 56] (by decide)),(pinD h 34 1 (by decide))⟩,(conC h 9 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 9 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 54 [56, 62, 38] (by decide)),(inc h 45 7 (by decide))⟩,(filled h 19 (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(inc h 30 5 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 5 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(inc h 24 3 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩,⟨⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [75, 76, 91, 92] (by decide))⟩⟩,⟨⟨⟨(up h 47 [48, 45, 111] (by decide)),(prev h 36 5 (by decide))⟩,(up h 124 [122, 116, 108] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(prev h 11 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x1298a2)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xe21a424829) (leaf 0x1448d8)) (leaf 0x1fe37c5f87f))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0x114e2226a)) (leaf 0x1d639c71863)) (.fork (leaf 0x1aa2744a885) (leaf 0xbc571238)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0xfe5f525e)) (leaf 0x1e234464891)) (.fork (.fork (leaf 0x1fa1f43a83d) (leaf 0x16fed829e)) (leaf 0x19a32c2684b))) (.fork (.fork (.fork (leaf 0xc21642a819) (leaf 0x12be5049e)) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x1c62cc538a3) (leaf 0xd4da2342))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0xf45e13c0)) (leaf 0x19a32462885)) (.fork (.fork (leaf 0x3c0400710dc1a028030) (leaf 0x157ea854e)) (leaf 0x3906a0cc19021022))) (.fork (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x120e3a272)) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1762744d88b) (leaf 0x120890)))) (.fork (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x109e0c264)) (leaf 0x1f236464859)) (.fork (.fork (leaf 0x3103205409011221842008) (leaf 0x18c7112ae)) (leaf 0xb155b2b4))) (.fork (.fork (.fork (leaf 0x1c21842c821) (leaf 0x13f84e)) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x12681c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 52 [56, 36, 20] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 127 [111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 28 6 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(inc h 3 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(inc h 22 3 (by decide))⟩,(up h 104 [100, 120, 72] (by decide))⟩,⟨⟨(up h 62 [58, 30, 126] (by decide)),(inc h 54 6 (by decide))⟩,(cycle h [37, 38, 101, 102] (by decide))⟩⟩,⟨⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 35 3 (by decide))⟩,(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(prev h 10 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(prev h 19 4 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(prev h 47 7 (by decide))⟩,(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(inc h 32 2 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 7 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 25 5 (by decide))⟩,(up h 108 [100, 124, 44] (by decide))⟩,⟨⟨(low h 68 [67, 66, 72, 84, 100, 4] (by decide)),(inc h 62 7 (by decide))⟩,(prev h 0 3 (by decide))⟩⟩,⟨⟨⟨(up h 48 [44, 16, 112] (by decide)),(pinD h 38 0 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 13 0 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0xe5dc4386)) (leaf 0x1ea2d459835)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x142e7e284)) (leaf 0x4007e8fa1d83705e07c))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x11161b268)) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0xba56d2d8)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0xfbdf025c)) (leaf 0x1b63346584b)) (.fork (.fork (leaf 0xfe1ec2d83b) (leaf 0x14e86c)) (leaf 0x1c628c31823))) (.fork (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x129e4c276)) (leaf 0x1e234458871)) (.fork (leaf 0x1422744c891) (leaf 0xd2d9e244))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c07807) (leaf 0xf15db3b4)) (leaf 0x1fe2fc5d89f)) (.fork (.fork (leaf 0xfe1c43784f) (leaf 0x1546a128e)) (leaf 0x6604c))) (.fork (.fork (.fork (leaf 0xaa13422805) (leaf 0x11e635468)) (leaf 0x1f23a464869)) (.fork (leaf 0x3605c09912c25044018) (leaf 0xc4d82302)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x107607262)) (leaf 0x1f23646b899)) (.fork (.fork (leaf 0x3185309611021c41006) (leaf 0x1558fa)) (leaf 0x2023e4788e9))) (.fork (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x13365f27c)) (leaf 0x2023e45c879)) (.fork (leaf 0x1622b4558a5) (leaf 0xdbdb024a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(prev h 15 3 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 41 7 (by decide))⟩,(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 27 6 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(prev h 2 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(inc h 21 5 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩,⟨⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 53 0 (by decide))⟩,(cycle h [17, 49, 81, 113] (by decide))⟩⟩,⟨⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 34 6 (by decide))⟩,(up h 120 [104, 88, 56] (by decide))⟩,⟨(up h 80 [78, 76, 72] (by decide)),(inc h 9 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 39, 71] (by decide)),(prev h 18 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨⟨(up h 55 [56, 63, 39] (by decide)),(inc h 46 7 (by decide))⟩,(filled h 37 (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 2] (by decide)),(prev h 31 4 (by decide))⟩,(up h 116 [124, 100, 52] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(prev h 5 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(inc h 24 7 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩,⟨⟨(low h 67 [68, 65, 75, 83, 99, 3] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [116, 120, 124, 128] (by decide))⟩⟩,⟨⟨⟨(up h 47 [45, 63, 111] (by decide)),(inc h 37 4 (by decide))⟩,(up h 124 [128, 92, 60] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(inc h 12 4 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x12a8a4)) (leaf 0x17e2ec598ab)) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x14c69128a)) (leaf 0x2023fc7e8f9))) (.fork (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x117e2826c)) (leaf 0x1de3a4738e3)) (.fork (leaf 0x16e2644b817) (leaf 0xbed7623a)))) (.fork (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x101dfc260)) (leaf 0x1ba354698c5)) (.fork (.fork (leaf 0x1fe1fc2f83f) (leaf 0x151872)) (leaf 0x1d638c35863))) (.fork (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x12de544a6)) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ca2b452885) (leaf 0xd75a7248))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0xf75e725a)) (leaf 0x1ae33c648c7)) (.fork (.fork (leaf 0x1ea1e43a835) (leaf 0x15eeb6294)) (leaf 0x1322240c809))) (.fork (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x124641274)) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1ba2744d895) (leaf 0x121892)))) (.fork (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x10be10266)) (leaf 0x1c23746d89d)) (.fork (.fork (leaf 0x19a27446885) (leaf 0x2bb)) (leaf 0xb4561234))) (.fork (.fork (.fork (leaf 0x1c619431823) (leaf 0x1408d0)) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1e22c456891) (leaf 0xe05b924c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 44 5 (by decide))⟩,(up h 128 [127, 126, 124] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 63] (by decide)),(inc h 29 5 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(inc h 4 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(inc h 23 3 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩,⟨⟨(up h 63 [47, 31, 127] (by decide)),(pinD h 56 0 (by decide))⟩,(cycle h [49, 53, 113, 117] (by decide))⟩⟩,⟨⟨⟨(up h 45 [47, 41, 13] (by decide)),(prev h 35 7 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 82 [86, 66, 114] (by decide)),(inc h 11 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(inc h 20 3 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨⟨(up h 58 [60, 26, 122] (by decide)),(inc h 49 7 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 33 2 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 8 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(inc h 26 2 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩,⟨⟨(up h 70 [66, 78, 102] (by decide)),(start h 5 (by decide))⟩,(inc h 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 49 [50, 17, 113] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 13 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x128820)) (leaf 0x3643c85b0b416628849032)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x1428d4)) (leaf 0x1fa3d4768dd))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x10f617268)) (leaf 0x1fe3846f8db)) (.fork (leaf 0x1a62cc4b893) (leaf 0xb85692d0)))) (.fork (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0xfadee25c)) (leaf 0x3a06c0d019231044048)) (.fork (.fork (leaf 0x1f21e434859) (leaf 0x14d8ea)) (leaf 0x14226410819))) (.fork (.fork (.fork (leaf 0xe218428849) (leaf 0x128e4a276)) (leaf 0x1e23bc58871)) (.fork (leaf 0x1be27c4d88f) (leaf 0xd1d9c244))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e04407807) (leaf 0xf05d93b0)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0xfe1c43786b) (leaf 0x15369f28e)) (leaf 0x60040))) (.fork (.fork (.fork (leaf 0x9a12422805) (leaf 0x11d633270)) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1722844c819) (leaf 0xc3d8023c)))) (.fork (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0x106605262)) (leaf 0x1ee35c69897)) (.fork (.fork (leaf 0x12e23c44887) (leaf 0x1816fb2a8)) (leaf 0x1f23dc5c8b7))) (.fork (.fork (.fork (leaf 0x1be1842f84f) (leaf 0x13165b4b4)) (leaf 0x1f23d45c879)) (.fork (leaf 0x1762b45588b) (leaf 0x12589a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 126 [122, 118, 110] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(inc h 27 2 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(prev h 2 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(inc h 21 3 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 60 [52, 44, 124] (by decide)),(pinD h 52 1 (by decide))⟩,(cycle h [12, 16, 76, 80] (by decide))⟩⟩,⟨⟨⟨(up h 40 [36, 48, 56] (by decide)),(inc h 34 4 (by decide))⟩,(up h 120 [119, 88, 56] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 9 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 3, 71] (by decide)),(prev h 18 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 55 [56, 53, 63] (by decide)),(inc h 46 5 (by decide))⟩,(filled h 31 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 2] (by decide)),(inc h 31 2 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 76 [80, 92, 12] (by decide)),(inc h 5 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(inc h 24 5 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩,⟨⟨(up h 67 [68, 71, 75] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [91, 92, 123, 124] (by decide))⟩⟩,⟨⟨⟨(up h 47 [48, 39, 111] (by decide)),(prev h 36 7 (by decide))⟩,(up h 124 [122, 92, 60] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 12 1 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0xea5cd252)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x1d21a424829) (leaf 0x149e8c288)) (leaf 0x4007f8fa1ec3785f07e))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x1368bc)) (leaf 0x1d2394718c5)) (.fork (leaf 0x13225c49817) (leaf 0xbdd742e6)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x1005f925e)) (leaf 0x1b635c69853)) (.fork (.fork (leaf 0xfe1dc2f83f) (leaf 0x1736df2a0)) (leaf 0x1ae34c2b853))) (.fork (.fork (.fork (leaf 0xf21842c819) (leaf 0x12ce524a2)) (leaf 0x1f23dc738b7)) (.fork (leaf 0x15a29451885) (leaf 0xd5da4346))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0xf5de4258)) (leaf 0x1ca32462885)) (.fork (.fork (leaf 0x2003886e0d81a028030) (leaf 0x14a864)) (leaf 0x11221404805))) (.fork (.fork (.fork (leaf 0x19616c2684b) (leaf 0x122e3e272)) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x1422744d895) (leaf 0xcad8e240)))) (.fork (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x10ae0e264)) (leaf 0x1ba36c6989b)) (.fork (.fork (leaf 0x15626c4788b) (leaf 0x2b3)) (leaf 0xb355f2bc))) (.fork (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0x13766727e)) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x1de2c45788f) (leaf 0xdf5b724c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(inc h 16 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 52 [36, 20, 116] (by decide)),(inc h 43 7 (by decide))⟩,(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(prev h 3 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(inc h 22 7 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩,⟨⟨(up h 63 [59, 47, 31] (by decide)),(inc h 55 6 (by decide))⟩,(cycle h [41, 43, 105, 107] (by decide))⟩⟩,⟨⟨⟨(up h 44 [48, 60, 12] (by decide)),(prev h 35 5 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(prev h 10 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(inc h 19 7 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(pinD h 49 0 (by decide))⟩,(cycle h [2, 4, 66, 68] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 32 6 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 7 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(inc h 25 7 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩,⟨⟨(up h 69 [71, 77, 85] (by decide)),(start h 1 (by decide))⟩,(prev h 0 7 (by decide))⟩⟩,⟨⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(inc h 38 5 (by decide))⟩,(up h 125 [126, 127, 61] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 13 4 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a05404805) (leaf 0xe75c738c)) (leaf 0x1ee2dc53897)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x145683286)) (leaf 0x1fe3dc778df))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x11361f26a)) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0x16a2744c895) (leaf 0xbb56f238)))) (.fork (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0xfcdf225c)) (leaf 0x1de37c6788f)) (.fork (.fork (leaf 0x1fa1f43d86d) (leaf 0x16ced229c)) (leaf 0xfe1dc1f837))) (.fork (.fork (.fork (leaf 0xf21842c857) (leaf 0x13c848)) (leaf 0x1fa3e47a8b5)) (.fork (leaf 0x1c629c528a3) (leaf 0xd3da0246))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0xf35df258)) (leaf 0x10d1bf)) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0x156ea6290)) (leaf 0x2702e03c04005006))) (.fork (.fork (.fork (leaf 0x19212422809) (leaf 0x11f63746c)) (leaf 0x1fa3c4768eb)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0xc758730c)))) (.fork (.fork (.fork (.fork (leaf 0x1621c420831) (leaf 0x108e0a264)) (leaf 0x1f23846c8c9)) (.fork (.fork (leaf 0x19226444885) (leaf 0x1887092ac)) (leaf 0x119802))) (.fork (.fork (.fork (leaf 0xc217c2c821) (leaf 0x13466127c)) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1622b45288d) (leaf 0xdcdb224a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 10, 66] (by decide)),(prev h 15 6 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 42 5 (by decide))⟩,(up h 127 [123, 119, 111] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 28 3 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 3 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(inc h 21 7 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩,⟨⟨(up h 62 [61, 54, 126] (by decide)),(inc h 53 7 (by decide))⟩,(cycle h [27, 31, 59, 63] (by decide))⟩⟩,⟨⟨⟨(up h 44 [43, 48, 60] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 122 [124, 126, 90] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(inc h 10 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(inc h 19 2 (by decide))⟩,(bitC h 30 1 0 (by decide))⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(inc h 47 5 (by decide))⟩,(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 4, 100] (by decide)),(prev h 31 6 (by decide))⟩,(up h 118 [117, 120, 126] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(prev h 6 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [32, 56, 88] (by decide)),(inc h 25 3 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩,⟨⟨(up h 68 [66, 76, 100] (by decide)),(inc h 61 6 (by decide))⟩,(pinD h 0 0 (by decide))⟩⟩,⟨⟨⟨(up h 48 [47, 44, 16] (by decide)),(inc h 37 6 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 12 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0xed5d3254)) (leaf 0x1762cc5589b)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x1468dc)) (leaf 0x2023fc7c8e1))) (.fork (.fork (.fork (leaf 0x820fc1e821) (leaf 0x1378be)) (leaf 0x1de39c718c7)) (.fork (leaf 0x1722844c897) (leaf 0xc0d7a2f2)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x103e00260)) (leaf 0x3d06e0d81aa3104a054)) (.fork (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x1528f4)) (leaf 0x15a29446885))) (.fork (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x12f6574ac)) (leaf 0x1f23dc7a879)) (.fork (leaf 0x1131a5) (leaf 0xd85a9350))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1321640c815) (leaf 0xf85e925a)) (leaf 0x1ae32463887)) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x161ebc296)) (leaf 0x13e23c0f80f))) (.fork (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x125e44274)) (leaf 0x1fe3c47786f)) (.fork (leaf 0x1ba2744a88d) (leaf 0xce595242)))) (.fork (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x10ce12422)) (leaf 0x1c23746a89d)) (.fork (leaf 0x12223c46889) (leaf 0xb5d642c6))) (.fork (.fork (.fork (leaf 0xd219431845) (leaf 0x13b66f280)) (leaf 0x1fa3ec7a8dd)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x12781e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(inc h 17 4 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 128 [127, 124, 112] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 16] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 76 [75, 80, 92] (by decide)),(prev h 4 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 23 7 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [66, 70, 82, 86] (by decide))⟩⟩,⟨⟨⟨(up h 46 [48, 38, 62] (by decide)),(prev h 36 3 (by decide))⟩,(up h 124 [123, 122, 60] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(prev h 11 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 44, 76] (by decide)),(inc h 20 5 (by decide))⟩,(up h 99 [100, 107, 67] (by decide))⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(inc h 50 6 (by decide))⟩,(cycle h [7, 15, 71, 79] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 33 5 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 8 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(prev h 26 4 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 39 6 (by decide))⟩,(up h 126 [125, 122, 110] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 14 0 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0xe25bd24e)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xda19431825) (leaf 0x13de744e6)) (leaf 0x2023f47a8ed))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x10de14266)) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x340580a012223044010) (leaf 0x11b806)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0xf8dea3d2)) (leaf 0x1ce32463847)) (.fork (.fork (leaf 0x1f21e43b869) (leaf 0x14c8e8)) (leaf 0x1a624c29813))) (.fork (.fork (.fork (leaf 0xc214427849) (leaf 0x13b846)) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x122814))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0xeedd63aa)) (leaf 0x1f62ec5589b)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x15069928c)) (leaf 0x42004))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x11ae2e26e)) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1722644b889) (leaf 0x11e88c)))) (.fork (.fork (.fork (.fork (leaf 0x14e0a413807) (leaf 0x104e02262)) (leaf 0x1b235c69897)) (.fork (.fork (leaf 0x14a23444885) (leaf 0x153876)) (leaf 0x1422744c895))) (.fork (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x13065927a)) (leaf 0x1f23dc5c879)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0xd95ab248))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(inc h 14 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(prev h 40 4 (by decide))⟩,(up h 126 [128, 122, 118] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 26 6 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(pinD h 2 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(prev h 20 6 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩,⟨⟨(up h 60 [59, 52, 124] (by decide)),(pinD h 51 1 (by decide))⟩,(cycle h [9, 41, 73, 105] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 119 [115, 127, 55] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 9 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(prev h 17 7 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(inc h 45 6 (by decide))⟩,(filled h 1 (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(inc h 30 4 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 5 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 3, 83] (by decide)),(inc h 24 2 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩,⟨⟨(up h 66 [68, 70, 82] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [74, 76, 78, 80] (by decide))⟩⟩,⟨⟨⟨(up h 47 [48, 45, 63] (by decide)),(inc h 36 5 (by decide))⟩,(up h 124 [123, 92, 60] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 11 6 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x129822)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0xf21c434829) (leaf 0x144858)) (leaf 0x1fe3bc5f87f))) (.fork (.fork (.fork (leaf 0x820f41d835) (leaf 0x11462126a)) (leaf 0x1ca38c51863)) (.fork (leaf 0x16a2644a885) (leaf 0xbbd702de)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0xfddf425e)) (leaf 0x1e2384688c9)) (.fork (.fork (leaf 0x1fa1f43a85d) (leaf 0x16f6d729e)) (leaf 0xe21a428849))) (.fork (.fork (.fork (leaf 0xf21842c855) (leaf 0x12be50278)) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x1c62ac538a3) (leaf 0xd4da2246))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0xf45e1258)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0x3c0400710d81a028030) (leaf 0x157ea8290)) (leaf 0x790da1ac35061092))) (.fork (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x139842)) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x13a26c4981b) (leaf 0x120810)))) (.fork (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x10960b414)) (leaf 0x1f236464899)) (.fork (.fork (leaf 0x19226444809) (leaf 0x1578fe)) (leaf 0xb0d5a2b2))) (.fork (.fork (.fork (leaf 0x1c21842e821) (leaf 0x134e624c2)) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0xdd5b3364))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 52 [56, 60, 20] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 127 [119, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 26] (by decide)),(inc h 28 5 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(prev h 3 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(inc h 22 2 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩,⟨⟨(up h 62 [58, 46, 126] (by decide)),(inc h 54 5 (by decide))⟩,(cycle h [36, 40, 52, 56] (by decide))⟩⟩,⟨⟨⟨(up h 44 [42, 48, 60] (by decide)),(inc h 35 3 (by decide))⟩,(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(inc h 10 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(inc h 19 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(inc h 47 7 (by decide))⟩,(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 118 [120, 126, 86] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(pinD h 7 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(prev h 25 4 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 62 1 (by decide))⟩,(prev h 0 2 (by decide))⟩⟩,⟨⟨⟨(up h 48 [46, 16, 112] (by decide)),(prev h 37 7 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 12 7 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0xe5dc4250)) (leaf 0x16a2cc52835)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x14267d284)) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x110e1a268)) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1a62cc49883) (leaf 0xb9d6c2d6)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0xfb5ef3dc)) (leaf 0x3a06c0d019231862048)) (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0x1696cb29a)) (leaf 0x1422741081d))) (.fork (.fork (.fork (leaf 0xea15429815) (leaf 0x12964b494)) (leaf 0x2023c458871)) (.fork (leaf 0x14227c4e899) (leaf 0xd259d338))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc07807) (leaf 0xf15db256)) (leaf 0x1fe2fc5d8af)) (.fork (.fork (leaf 0x1de1c437867) (leaf 0x153ea053e)) (leaf 0x64048))) (.fork (.fork (.fork (leaf 0x18a12422805) (leaf 0x11e635270)) (leaf 0x1f23c4748c9)) (.fork (leaf 0x3605c0a013225844018) (leaf 0xc4581300)))) (.fork (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x106e0640a)) (leaf 0x1b235c64899)) (.fork (.fork (leaf 0x14e23c43883) (leaf 0x15587a)) (leaf 0x1f23a46c8c9))) (.fork (.fork (.fork (leaf 0x1be1842f81f) (leaf 0x132e5e27c)) (leaf 0x2023e46c879)) (.fork (leaf 0x1d62b45582b) (leaf 0xdb5af35c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(inc h 15 3 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 41 6 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 27 5 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 2 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(prev h 21 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨⟨(up h 61 [62, 63, 29] (by decide)),(inc h 52 7 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 58, 10] (by decide)),(prev h 34 5 (by decide))⟩,(up h 120 [128, 88, 56] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 9 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 23, 71] (by decide)),(inc h 18 5 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨⟨(up h 55 [56, 51, 119] (by decide)),(prev h 46 6 (by decide))⟩,(filled h 35 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 2, 98] (by decide)),(inc h 31 4 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(prev h 5 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(prev h 24 6 (by decide))⟩,(up h 108 [107, 100, 76] (by decide))⟩,⟨⟨(up h 67 [65, 71, 83] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [100, 108, 116, 124] (by decide))⟩⟩,⟨⟨⟨(up h 47 [48, 15, 111] (by decide)),(inc h 37 3 (by decide))⟩,(up h 124 [128, 108, 60] (by decide))⟩,⟨(up h 85 [86, 117, 21] (by decide)),(prev h 12 3 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5204404805) (leaf 0x12a824)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x14be9028a)) (leaf 0x4007f8fa1ec3b86f0be))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0x11762726c)) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xbe57523a)))) (.fork (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x1015fb260)) (leaf 0x1ba3646a8d3)) (.fork (.fork (leaf 0x1fe1fc3783f) (leaf 0x173ee05be)) (leaf 0x1ce38c33863))) (.fork (.fork (.fork (leaf 0xf617c2d853) (leaf 0x12de54278)) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x124818))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xf6de625a)) (leaf 0x1ca35462885)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x15e6b5294)) (leaf 0x11e21c07807))) (.fork (.fork (.fork (leaf 0x1961342580b) (leaf 0x13a8c4)) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x13a26c4a88d) (leaf 0x121812)))) (.fork (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1338b6)) (leaf 0x1fa3846e8db)) (.fork (.fork (leaf 0x15a27446885) (leaf 0x2b9)) (leaf 0xb3d60234))) (.fork (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x140850)) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x1e22c4578ad) (leaf 0xdfdb836e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 20] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(inc h 44 4 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(inc h 29 4 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 4 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(inc h 23 2 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩,⟨⟨(up h 63 [55, 31, 127] (by decide)),(prev h 55 7 (by decide))⟩,(cycle h [49, 51, 113, 115] (by decide))⟩⟩,⟨⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 35 7 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 11 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(inc h 20 2 (by decide))⟩,(up h 98 [106, 114, 66] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(inc h 49 6 (by decide))⟩,(cycle h [3, 7, 67, 71] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 5, 101] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 8 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 110 [109, 112, 126] (by decide))⟩,⟨⟨(up h 70 [66, 78, 86] (by decide)),(start h 4 (by decide))⟩,(inc h 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 13 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0xe45c124e)) (leaf 0x1762cc51893)) (.fork (.fork (leaf 0xd219c31847) (leaf 0x142854)) (leaf 0x2023f46e87d))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x134838)) (leaf 0x1fa3744e85d)) (.fork (leaf 0x1a625c49883) (leaf 0xb8569236)))) (.fork (.fork (.fork (.fork (leaf 0xc210410811) (leaf 0xfa5ed25c)) (leaf 0x1a232462889)) (.fork (.fork (leaf 0x1f21e43a859) (leaf 0x14d86a)) (leaf 0xc216410819))) (.fork (.fork (.fork (leaf 0xe21842884d) (leaf 0x128649490)) (leaf 0x1e23bc68871)) (.fork (leaf 0x1be2844f88f) (leaf 0xd159b244))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a03405805) (leaf 0xf05d9256)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x152e9e28e)) (leaf 0x5d03a))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x1388c0)) (leaf 0x1f23c4748e5)) (.fork (leaf 0x14226444819) (leaf 0xc357f2fc)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0x105e04406)) (leaf 0x1ae34c63897)) (.fork (.fork (leaf 0x2904a08c11021441004) (leaf 0x154878)) (leaf 0x17e2ec5b8b3))) (.fork (.fork (.fork (leaf 0xfe1842f84f) (leaf 0x13165b27a)) (leaf 0x1f23d46c879)) (.fork (leaf 0x15a2ac5182b) (leaf 0x12581a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(inc h 14 7 (by decide))⟩,(up h 89 [93, 81, 73] (by decide))⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 126 [128, 110, 62] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 110 [126, 78, 46] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 2 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [8, 32, 48] (by decide)),(inc h 21 2 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨⟨(up h 60 [58, 44, 124] (by decide)),(pinD h 52 0 (by decide))⟩,(cycle h [12, 16, 44, 48] (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 48, 56] (by decide)),(prev h 34 3 (by decide))⟩,(up h 120 [119, 104, 56] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 9 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 38] (by decide)),(inc h 18 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 46 4 (by decide))⟩,(filled h 28 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 116 [114, 120, 124] (by decide))⟩,⟨(up h 76 [80, 68, 12] (by decide)),(prev h 5 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(prev h 24 4 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨⟨(up h 47 [48, 39, 63] (by decide)),(inc h 36 7 (by decide))⟩,(up h 124 [122, 108, 60] (by decide))⟩,⟨(up h 85 [86, 81, 21] (by decide)),(pinD h 12 0 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0xe9dcc252)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x1d21e434829) (leaf 0x14968b288)) (leaf 0x4007f8fa1dc3785f07e))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x115623444)) (leaf 0x1da3a4728e3)) (.fork (leaf 0x16e2644b893) (leaf 0xbd5732e4)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0xffdf825e)) (leaf 0x1aa34c49853)) (.fork (.fork (leaf 0x1fe1fc3b86f) (leaf 0x1508f0)) (leaf 0x1aa34c2a853))) (.fork (.fork (.fork (leaf 0x1b21842c849) (leaf 0x12ce52278)) (leaf 0x1f23dc738d7)) (.fork (leaf 0x16a2b4528a3) (leaf 0xd5da4246))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0xf55e3258)) (leaf 0x1aa32462885)) (.fork (.fork (leaf 0x3c0400710dc1b034050) (leaf 0x15b6af55c)) (leaf 0x5209404805))) (.fork (.fork (.fork (leaf 0xb61342580b) (leaf 0x12263d272)) (leaf 0x1fa3b45686d)) (.fork (leaf 0x1b62744d81b) (leaf 0xca58d240)))) (.fork (.fork (.fork (.fork (leaf 0x7a0d419825) (leaf 0x10a60d418)) (leaf 0x1be3746d8d3)) (.fork (.fork (leaf 0x15623c45883) (leaf 0x18ff182b0)) (leaf 0xb2d5e2ba))) (.fork (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0x136e6627e)) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x17e2c45788f) (leaf 0xdedb636a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(inc h 16 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 52 [60, 20, 116] (by decide)),(inc h 43 6 (by decide))⟩,(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(prev h 28 7 (by decide))⟩,(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 3 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(inc h 22 6 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩,⟨⟨(up h 63 [59, 55, 127] (by decide)),(pinD h 55 1 (by decide))⟩,(cycle h [41, 42, 105, 106] (by decide))⟩⟩,⟨⟨⟨(up h 44 [48, 36, 108] (by decide)),(inc h 35 5 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 10 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(inc h 19 6 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(prev h 48 7 (by decide))⟩,(cycle h [2, 4, 18, 20] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 32 5 (by decide))⟩,(up h 118 [126, 86, 54] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 7 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 26 [25, 30, 18] (by decide)),(prev h 25 6 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(inc h 63 7 (by decide))⟩,(prev h 0 6 (by decide))⟩⟩,⟨⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(inc h 38 4 (by decide))⟩,(up h 125 [126, 127, 93] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(prev h 13 3 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a05404805) (leaf 0xe75c7250)) (leaf 0x1ee2dc598a7)) (.fork (.fork (leaf 0xe21a432829) (leaf 0x144e82286)) (leaf 0x4007e8fa1e83b06e0bc))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x112e1e26a)) (leaf 0x1fe37c4f85f)) (.fork (leaf 0x13a2644a885) (leaf 0xbad6e238)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0xfc5f13e0)) (leaf 0x1be33c6588f)) (.fork (.fork (leaf 0x1fa1f43d875) (leaf 0x16c6d129c)) (leaf 0xfa1d41e835))) (.fork (.fork (.fork (leaf 0xc21642b849) (leaf 0x12a64d498)) (leaf 0x1fa3e47a8d5)) (.fork (leaf 0x1c22844e821) (leaf 0x123896))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x12c8a8)) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0x1566a5290)) (leaf 0x7f07e))) (.fork (.fork (.fork (leaf 0x18e15c24847) (leaf 0x11f637270)) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x2e05009912c25044018) (leaf 0xc6d8630a)))) (.fork (.fork (.fork (.fork (leaf 0x1621c418829) (leaf 0x108609264)) (leaf 0x1f23646a899)) (.fork (.fork (leaf 0x13224444885) (leaf 0x15687c)) (leaf 0x2023fc7e8fb))) (.fork (.fork (.fork (leaf 0xc217c2c851) (leaf 0x133e604be)) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x1da2b45588d) (leaf 0xdc5b1360))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 10, 34] (by decide)),(inc h 15 6 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 42 4 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 28 2 (by decide))⟩,(up h 111 [127, 79, 47] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(inc h 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(prev h 21 6 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩,⟨⟨(up h 62 [61, 58, 126] (by decide)),(inc h 53 6 (by decide))⟩,(cycle h [26, 30, 58, 62] (by decide))⟩⟩,⟨⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 34 7 (by decide))⟩,(up h 122 [124, 126, 106] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 10 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(inc h 47 4 (by decide))⟩,(filled h 62 (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 99] (by decide)),(inc h 31 6 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(prev h 6 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [20, 56, 88] (by decide)),(inc h 25 2 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩,⟨⟨(up h 68 [66, 72, 76] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [125, 126, 127, 128] (by decide))⟩⟩,⟨⟨⟨(up h 48 [47, 44, 40] (by decide)),(prev h 37 5 (by decide))⟩,(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(prev h 12 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0xecdd23a2)) (leaf 0x1f62fc5d89b)) (.fork (.fork (leaf 0xfa1c43686b) (leaf 0x14685c)) (leaf 0x2023fc7c8f1))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x13783e)) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x13225c4a889) (leaf 0xc057923a)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x1035ff260)) (leaf 0x1ea35469895)) (.fork (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x152874)) (leaf 0x13a25446885))) (.fork (.fork (.fork (leaf 0xc21742a84d) (leaf 0x12f65727a)) (leaf 0x1f23dc7a8b9)) (.fork (leaf 0x10e1a5) (leaf 0xd85a9248))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1320640a809) (leaf 0xf7de83ce)) (leaf 0x1ce35c648c7)) (.fork (.fork (leaf 0x1ea1f43a835) (leaf 0x1616bb296)) (leaf 0x12223c0880f))) (.fork (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x125643274)) (leaf 0x1fe3c4778af)) (.fork (leaf 0x1ba2844e88d) (leaf 0xcdd94242)))) (.fork (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x10ce12266)) (leaf 0x1fa3746d89d)) (.fork (.fork (leaf 0x15a2744680d) (leaf 0x63e)) (leaf 0xb55632c4))) (.fork (.fork (.fork (leaf 0xea1a432863) (leaf 0x13ae6e280)) (leaf 0x1fa3ec7a8ed)) (.fork (leaf 0x1131b1) (leaf 0xe0dba372))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(prev h 17 3 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨⟨(up h 54 [53, 56, 62] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 128 [127, 124, 120] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 4 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(inc h 23 6 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [66, 70, 74, 78] (by decide))⟩⟩,⟨⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 36 3 (by decide))⟩,(up h 124 [123, 122, 92] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 11 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 76] (by decide)),(prev h 20 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨⟨(up h 58 [62, 26, 122] (by decide)),(inc h 50 5 (by decide))⟩,(cycle h [7, 8, 71, 72] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 33 4 (by decide))⟩,(up h 119 [120, 127, 87] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 8 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(inc h 26 4 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩,⟨⟨(up h 70 [78, 86, 6] (by decide)),(finish h)⟩,(prev h 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 50 [49, 52, 58] (by decide)),(inc h 39 5 (by decide))⟩,(up h 126 [125, 122, 118] (by decide))⟩,⟨(bitC h 23 1 3 (by decide)),(prev h 13 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0xe35bf24e)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x13ee764ea)) (leaf 0x2023f4768dd))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x10e615266)) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1a626c4a893) (leaf 0xb7567236)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x12e82c)) (leaf 0x1ce35c678c7)) (.fork (.fork (leaf 0xf21d434859) (leaf 0x1656c3298)) (leaf 0x13a2540e815))) (.fork (.fork (.fork (leaf 0xc214426849) (leaf 0x127e48276)) (leaf 0x1e23bc768b1)) (.fork (leaf 0x3705009d1342504601c) (leaf 0xd0599244))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac0780b) (leaf 0x12b8a6)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x1da1f43886d) (leaf 0x14785e)) (leaf 0x5602c))) (.fork (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x11be3026e)) (leaf 0x1f23c4748e7)) (.fork (leaf 0x1722644a819) (leaf 0xc257d23c)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x105603404)) (leaf 0x1ee37c6b8d3)) (.fork (.fork (leaf 0x3105209411821441004) (leaf 0x17def42a6)) (leaf 0x1f23645c899))) (.fork (.fork (.fork (leaf 0xfe1842f857) (leaf 0x130e5a27a)) (leaf 0x1f23d4748b9)) (.fork (leaf 0x1762bc568ab) (leaf 0xd9dac248))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(inc h 14 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(prev h 40 6 (by decide))⟩,(up h 126 [128, 118, 110] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 26 7 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(inc h 2 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨⟨(up h 60 [58, 52, 44] (by decide)),(inc h 51 6 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 34 2 (by decide))⟩,(up h 120 [119, 118, 88] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 9 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 21, 37] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 54 [56, 62, 118] (by decide)),(pinD h 46 0 (by decide))⟩,(filled h 21 (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(inc h 30 6 (by decide))⟩,(up h 116 [115, 120, 124] (by decide))⟩,⟨(up h 76 [74, 92, 12] (by decide)),(inc h 5 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(prev h 24 3 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩,⟨⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [76, 92, 108, 124] (by decide))⟩⟩,⟨⟨⟨(up h 47 [48, 43, 63] (by decide)),(inc h 36 6 (by decide))⟩,(up h 124 [122, 116, 92] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 11 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0xe8dca252)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x1d21c434849) (leaf 0x148689288)) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (.fork (leaf 0xfa1041e835) (leaf 0x114e22442)) (leaf 0x1ce38c51863)) (.fork (leaf 0x13e2644b893) (leaf 0xbc5712e0)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0xfedf625e)) (leaf 0x1ae35469853)) (.fork (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x1706d929e)) (leaf 0xc21742884d))) (.fork (.fork (.fork (leaf 0xf21842c849) (leaf 0x12c651278)) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x1c62cc558a3) (leaf 0xd55a3246))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0xf4de2258)) (leaf 0x19a32462845)) (.fork (.fork (leaf 0x3c0400710dc1b028030) (leaf 0x15a6ad558)) (leaf 0x790ea1cc390610a2))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0x12163b272)) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1b62ec4e89b) (leaf 0xc958b240)))) (.fork (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x109e0c416)) (leaf 0x1b23244c859)) (.fork (.fork (leaf 0x113189) (leaf 0x18c711620)) (leaf 0xb1d5c2b6))) (.fork (.fork (.fork (leaf 0x1c218428821) (leaf 0x13f8ce)) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0xde5b524c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(inc h 16 2 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 52 [56, 36, 116] (by decide)),(inc h 43 4 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 62] (by decide)),(prev h 28 6 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 3 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(inc h 22 4 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(inc h 54 7 (by decide))⟩,(cycle h [38, 40, 46, 48] (by decide))⟩⟩,⟨⟨⟨(up h 44 [48, 36, 60] (by decide)),(inc h 35 4 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(inc h 10 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(inc h 19 5 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(prev h 48 5 (by decide))⟩,(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 32 3 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 7 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(prev h 25 5 (by decide))⟩,(up h 108 [100, 76, 44] (by decide))⟩,⟨⟨(bitC h 3 1 3 (by decide)),(prev h 62 7 (by decide))⟩,(prev h 0 4 (by decide))⟩⟩,⟨⟨⟨(up h 48 [40, 16, 112] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 125 [126, 127, 117] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 13 2 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0xe65c5250)) (leaf 0x16a2944a835)) (.fork (.fork (leaf 0xd219c24829) (leaf 0x143856)) (leaf 0x4007e8fa1e83705e07c))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x111e1c268)) (leaf 0x1fe37c6b85f)) (.fork (leaf 0x13a2644a893) (leaf 0x11c808)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xfbdf03de)) (leaf 0x3b06e0d019a3104604c)) (.fork (.fork (leaf 0x1f61fc3d83b) (leaf 0x14e8ec)) (leaf 0xe21a418829))) (.fork (.fork (.fork (leaf 0xbe15c29847) (leaf 0x129e4c496)) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x1c22844e899) (leaf 0xd2d9e33a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0xf1ddc3b6)) (leaf 0x1fe2fc5d83f)) (.fork (.fork (leaf 0xfe1c43782f) (leaf 0x1546a1540)) (leaf 0x73))) (.fork (.fork (.fork (leaf 0xca13422805) (leaf 0x11ee36270)) (leaf 0x1de3b4758e3)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0xc5d84306)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x10760740c)) (leaf 0x1f23646a8c9)) (.fork (.fork (leaf 0x13222443885) (leaf 0x184f022aa)) (leaf 0x2023f47c8f5))) (.fork (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x13365f4bc)) (leaf 0x1f23645c879)) (.fork (leaf 0x1622b45588d) (leaf 0xdbdb035e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(inc h 15 4 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨⟨(up h 52 [51, 36, 20] (by decide)),(pinD h 42 0 (by decide))⟩,(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 27 7 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 3 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(prev h 21 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 61 [63, 29, 125] (by decide)),(pinD h 53 1 (by decide))⟩,(cycle h [20, 24, 52, 56] (by decide))⟩⟩,⟨⟨⟨(up h 43 [41, 47, 35] (by decide)),(prev h 34 6 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 9 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(prev h 18 6 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨⟨(up h 55 [56, 63, 23] (by decide)),(prev h 46 7 (by decide))⟩,(forced h 56 0 (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 2] (by decide)),(inc h 31 5 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 6 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(prev h 24 7 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩,⟨⟨(up h 68 [67, 66, 76] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [122, 124, 126, 128] (by decide))⟩⟩,⟨⟨⟨(up h 47 [43, 63, 111] (by decide)),(prev h 37 4 (by decide))⟩,(up h 124 [108, 92, 60] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(prev h 12 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0xec5d1254)) (leaf 0x1f62fc5d8b3)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x14ce9228a)) (leaf 0x2023fc7e8f1))) (.fork (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x11862926c)) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1ae2644b817) (leaf 0xbf57723a)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1025fd260)) (leaf 0x1ea3746a8d3)) (.fork (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x176ee62a2)) (leaf 0x13225444885))) (.fork (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x13d84a)) (leaf 0x1f23dc7a8e9)) (.fork (leaf 0x15a29442825) (leaf 0xd7da8248))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0xf75e73cc)) (leaf 0x1ce33c648c7)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x14b866)) (leaf 0xd212414809))) (.fork (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x124e42274)) (leaf 0x1e23bc7386f)) (.fork (leaf 0x1ba2744d88d) (leaf 0xccd92242)))) (.fork (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0x10c611266)) (leaf 0x1fa3746d8cd)) (.fork (.fork (leaf 0x19a2b446885) (leaf 0x2bd)) (leaf 0xb45612c0))) (.fork (.fork (.fork (leaf 0x1c619c31823) (leaf 0x139e6c280)) (leaf 0x10ea1b)) (.fork (leaf 0x1e22c456831) (leaf 0xe05b9370))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(inc h 17 2 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 44 6 (by decide))⟩,(up h 128 [127, 126, 120] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 15, 63] (by decide)),(inc h 29 6 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(inc h 4 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 23 4 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩,⟨⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [66, 68, 74, 76] (by decide))⟩⟩,⟨⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 124 [123, 122, 116] (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(inc h 11 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(prev h 20 3 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 50 0 (by decide))⟩,(cycle h [4, 20, 36, 52] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 33 3 (by decide))⟩,(up h 119 [120, 115, 55] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 8 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(inc h 26 3 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩,⟨⟨(up h 70 [66, 86, 102] (by decide)),(start h 6 (by decide))⟩,(prev h 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 49 [51, 17, 113] (by decide)),(inc h 39 3 (by decide))⟩,(conC h 6 (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(prev h 13 6 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x1288a0)) (leaf 0x10d1b3)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x14167b284)) (leaf 0x1fa3d46e87d))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x10fe18268)) (leaf 0x1fe3846f8d7)) (.fork (leaf 0x1a626c49883) (leaf 0xb8d6a2d2)))) (.fork (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0xfadee3da)) (leaf 0x3a06c0d019231844048)) (.fork (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x1686c929a)) (leaf 0x13a26c0e81b))) (.fork (.fork (.fork (leaf 0x1a21c430851) (leaf 0x128e4a492)) (leaf 0x1e23b458871)) (.fork (leaf 0x1be2fc4f88f) (leaf 0xd1d9c336))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e03c05807) (leaf 0xf0dda256)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x1de1c43786b) (leaf 0x15369f53c)) (leaf 0x43))) (.fork (.fork (.fork (leaf 0x18a13424845) (leaf 0x11de34270)) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1b22844c819) (leaf 0xc3d802fe)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x106605408)) (leaf 0x3d86f0d81ae3184b056)) (.fork (.fork (leaf 0x14e23c44887) (leaf 0x181efc2a8)) (leaf 0x1fe3ec5f8bb))) (.fork (.fork (.fork (leaf 0xfe1842f81f) (leaf 0x13e84c)) (leaf 0x2023e4748d9)) (.fork (leaf 0x1d62ec568ab) (leaf 0xdadae24a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(pinD h 15 1 (by decide))⟩,(bitC h 24 1 0 (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 41 4 (by decide))⟩,(up h 126 [122, 110, 62] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(inc h 27 3 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 2 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(prev h 21 3 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(inc h 52 5 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨⟨(up h 40 [48, 56, 104] (by decide)),(prev h 34 4 (by decide))⟩,(up h 120 [118, 88, 56] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 9 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 3, 71] (by decide)),(inc h 18 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 55 [56, 53, 119] (by decide)),(prev h 46 5 (by decide))⟩,(forced h 32 0 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 98] (by decide)),(inc h 31 3 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 76 [80, 108, 12] (by decide)),(prev h 5 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(prev h 24 5 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨⟨(up h 67 [68, 71, 83] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [93, 95, 125, 127] (by decide))⟩⟩,⟨⟨⟨(up h 47 [48, 63, 15] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 12 2 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0xeadce252)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0xde1b435863) (leaf 0x14585a)) (leaf 0x4007f8fa1ec3b85f07e))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x11662526c)) (leaf 0x1d2394718a5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11d80a)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x130830)) (leaf 0x1ae34c49853)) (.fork (.fork (leaf 0xfe1bc2f83f) (leaf 0x1736df5bc)) (leaf 0x1b634c2d853))) (.fork (.fork (.fork (leaf 0xbe1742d853) (leaf 0x12d653278)) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x16a29451885) (leaf 0xd65a5246))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x12d82a)) (leaf 0x19231442845)) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x14a8e4)) (leaf 0x9a11406805))) (.fork (.fork (.fork (leaf 0xd61342580b) (leaf 0x12363f272)) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1422744d88d) (leaf 0xcb58f240)))) (.fork (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x10ae0e41a)) (leaf 0x1be36c6989b)) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x2b5)) (leaf 0x11a804))) (.fork (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0x137e6827e)) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x15e2ac5388f) (leaf 0xdf5b736c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(inc h 16 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 44 0 (by decide))⟩,(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(inc h 29 2 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 4 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩,⟨⟨(up h 63 [55, 47, 31] (by decide)),(prev h 55 6 (by decide))⟩,(cycle h [41, 45, 105, 109] (by decide))⟩⟩,⟨⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 35 6 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(inc h 10 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(pinD h 49 1 (by decide))⟩,(cycle h [2, 6, 34, 38] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 32 7 (by decide))⟩,(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 7 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(prev h 25 7 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(start h 2 (by decide))⟩,(pinD h 1 0 (by decide))⟩⟩,⟨⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(inc h 38 6 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 13 4 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0xe7dc8250)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0xd219424829) (leaf 0x145e84286)) (leaf 0x1fe3dc778bf))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x11361f43c)) (leaf 0x1ce39471863)) (.fork (leaf 0x1aa2744c895) (leaf 0xbb56f2dc)))) (.fork (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x12f82e)) (leaf 0x1e2344678c9)) (.fork (.fork (leaf 0x1fa1f43d85d) (leaf 0x14f86e)) (leaf 0x820fc1e83b))) (.fork (.fork (.fork (leaf 0xc21642b819) (leaf 0x13c8c8)) (leaf 0x1fa3e47a875)) (.fork (leaf 0x1c62ac528a3) (leaf 0xd45a1246))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0xf3de0258)) (leaf 0x1141bf)) (.fork (.fork (leaf 0xe21bc36851) (leaf 0x1576a7290)) (leaf 0x670ae13c24045086))) (.fork (.fork (.fork (leaf 0x19216424809) (leaf 0x11fe38270)) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x17627c4e89b) (leaf 0xc7d8830e)))) (.fork (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x108e0a412)) (leaf 0x1c236464899)) (.fork (.fork (leaf 0x13222442809) (leaf 0x188f0a2ac)) (leaf 0x119882))) (.fork (.fork (.fork (leaf 0xc217c28821) (leaf 0x1346614c0)) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0xdcdb2362))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(inc h 15 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 52 [50, 36, 20] (by decide)),(inc h 42 6 (by decide))⟩,(up h 127 [123, 119, 95] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 28 3 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 3 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩,⟨⟨(up h 62 [61, 46, 126] (by decide)),(pinD h 54 0 (by decide))⟩,(cycle h [29, 30, 31, 32] (by decide))⟩⟩,⟨⟨⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 122 [124, 126, 58] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(inc h 10 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(inc h 19 3 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩,⟨⟨(up h 56 [55, 54, 40] (by decide)),(inc h 47 6 (by decide))⟩,(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 4, 100] (by decide)),(inc h 31 7 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 6 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(prev h 25 3 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩,⟨⟨(up h 68 [66, 76, 4] (by decide)),(inc h 61 7 (by decide))⟩,(pinD h 0 1 (by decide))⟩⟩,⟨⟨⟨(up h 48 [47, 40, 16] (by decide)),(prev h 37 6 (by decide))⟩,(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 12 6 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0xeddd4254)) (leaf 0x1f62ec598ab)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x14f69728c)) (leaf 0x2023f47c8f1))) (.fork (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x119e2c26e)) (leaf 0x1de39c718a7)) (.fork (leaf 0x1b22844c897) (leaf 0xc157b2f4)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x131832)) (leaf 0x1be3646b8d3)) (.fork (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x17a6ed2a4)) (leaf 0x1b23244c889))) (.fork (.fork (.fork (leaf 0xc21742681d) (leaf 0x12fe5827a)) (leaf 0x2023e47b8e9)) (.fork (leaf 0x16e29c51827) (leaf 0xd8daa248))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0xf85e93d0)) (leaf 0x1ae32463847)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x1626bd296)) (leaf 0x15e23c1780f))) (.fork (.fork (.fork (leaf 0xde13c2580f) (leaf 0x126645274)) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0xced96242)))) (.fork (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x10d613266)) (leaf 0x1c23746689d)) (.fork (leaf 0x16224447889) (leaf 0xb65652c8))) (.fork (.fork (.fork (leaf 0xd219431825) (leaf 0x13be70280)) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0x16e2d4598a3) (leaf 0x12789e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 17 5 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 45 4 (by decide))⟩,(up h 128 [126, 124, 120] (by decide))⟩⟩,⟨⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(inc h 30 2 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 76 [75, 80, 108] (by decide)),(prev h 4 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [68, 76, 100, 108] (by decide))⟩⟩,⟨⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 36 4 (by decide))⟩,(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(inc h 11 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(prev h 20 5 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(inc h 50 7 (by decide))⟩,(cycle h [7, 23, 71, 87] (by decide))⟩⟩,⟨⟨⟨(up h 39 [37, 55, 7] (by decide)),(inc h 33 6 (by decide))⟩,(up h 119 [117, 127, 55] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 8 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 26 5 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 1 6 (by decide))⟩⟩,⟨⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 39 7 (by decide))⟩,(up h 126 [125, 122, 62] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 14 1 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1eb2621cc6118861e2a623cc43188e1e3a630c78306421e1262fc7a90f7e1f0462287a29887310c61e877a9887310c584876a988730fc621875a987f317461f874898bb1d043a18c5785f6191a626cc55189a20c262ac823183a2092626cc4d1896311c40f880f18b631543e187ab0f5a1e6c3c683390f0931566288c4d187e310c5848c47187a207c62d8821101231643fa87dd18aa1d243ad8c570ed61dec3c74c5b901e203434687b298b3203c40686930fc9315e61f8c43161230f440787dd0fbe1f343df87a918aa1d243ad876b0ef61e2c1b6878498ab1f34407836f0e8531366288c4d101531463fe8c150ffd31366268c4718961fe43fd87e518a21e343d68b030fba314e3e5868f0f992c0e58187c298a31f943c186870f09312e6238c4b0f25311e6238c3d0ef9311e6238b090ed9311e6218c470eb9313661f8c4c988730fc621874a987f30fc6208736987f30fc6278c3b0e421c8c38b87190e121bd4377866d0de131366268c43188e312c61e8b090fc62c0c3e187e10f9a1d2c3ae876d0efa1e4c3d6878d0f1e1e143bd876b0eb61d241b987429607312c61f8c411886311c5848c3d188a2c0c62487910e421eac39b87c50e961e9c3ae878d0eda1df2625cc4b187a1dfa625cc4b16121dba625cc4718961d7a623cc43188e1d3a621cc4318821ce2621cc3f18861c9a61fcc4f187e1c2a627c703181e1c12624cc490f6531366268c3d1612312c6238c4118861f1c3e487b3188a1eac58187910efe1dbc3af874f0e721c94624c7170cea1c62581c7b30f061a143c24c458f661e64344879a989b31346238c4b187a2c246208c3f0f5e1ec43cc879b188a1ce43a7875f0ede1dfc3c887930f0a1df43b6875d0e961cdc581870b0e420cec38c4b038e062c0c3824c45988630fc39287270e321c2c5b58704989b313461e8b091896311c6208c43187e30ec3ca87970f061dfc3b7875f0e9a1d3c3a087390e4a1c9c38b870d00321bbc37a4c479882311c39d4c418e5e30443984c4d987a31343c04c3d8ee6306c3ba4c4d961231343b84b098ec6304c3b24c4d989631343b04c4b9896311c3a887530e821cec3978b090e6131366268c4b0ea931366268c3d0e7d31366268c410e5931366268c450e2931366268c490e01313657c8af70dd9312e61e8c470e7930f66208c3d0e5531066228c410e2531166248c450dfd312657b8af50dd5311e61e8c430e5130f66208c3d0e2131066228c410df9311657a8af30dd1310e61e8c3f0e1d30f66208c3d0df531065798af10dcd30fe61e8c3b0df130f65788aef0dc930ee5778aed0dc530de61b8ab898732adc61bc657156930ae615896e986b30ac4b64c33985625aa618cc2b12d130be6158966985b2594615c64f12c530a600486b50015309e00486b30015309600486b10015308e00286af000d308600286ad000d307e00286ab000d307600486950015306e0028683000d306600086810005305e000867f00053056000867d0005304e000867b0005304600086790005303e00086730005303632c86510ccd302e32b864f0cc9302632886590cc5301e32786570cc130162ac800a9807155c0054c018a86002a5ffc54100152ff629f800a97f714f40054bf98a76002a5fbc53900152fd629b800a97e714d40054bf18a62002a5f7c52f00152fb6296800a97d714ac0054be9801614a40044be78016149c0044be5801614940044be38016148c0044be1801614840044bdf8016147c0044bdd89e2001a5edc4ef000d2f66276800697af13ac0034bd5899a001a5e9c4cb000d2f462648006979f131c0034bcd898a001a5e5c4c3000d2f262608006978f12fc0034bc58976001a5e1c4b9000d2f0625b8006977f12d40034bbd8966001a5ddc007096200125dcc007095e00125dbc007095a00125dac007095600125d9c007095200125d8c007094e00125d7c49d00052eb624d800297570fc40014ba987de000a5d3c3ed00052e961f5800297470fa40014ba18752002a5cfc3a700152e761d2800a97370e8c0054b998742002a5cbc39f00152e561ce800a97270e3c0014b91871a000a5c7c38b00052e36189800697170c440034b89861e001a5c3c30d000d2e16185800697070c240034b81860e001a5bfc305000d2df6180800296f70bfc0014b7985fa000a5bbc2ed00052dd6175800296e70ba40014b7185a6000a5b7c2d100052db6167800296d70b340014b69847200225b3c23700112d9611a800896c708cc0044b61846200225afc22f00112d76108800896b7083c0044b59841a00225abc20b00112d56104800896a7081c0044b51840600225a7c20100112d360ff8008969707f40044b4983f600225a3c00903f2002a5a2c00903ee002a5a1c00903ea002a5a0c00903e6002a59fc1b500092cf60d98004967706c40024b39835e001259bc19900092cd60cb80049667064c0024b31800a06440034b2f83020002596c17f00012cae04b8008965302540044b2781260022592c09100112c8e0478008964301840024b1f80be001258ec05d00092c6e02d8004963301640024b17800201540014b158002014c0014b13800201440014b118002013c0014b0f800201340014b0d808e0002585c04500012c260218000960f01040004b05805e0002581c02d00012c06015800095ff00a40004afd804e) (ReplayFast.packedGroup 6 0x36a603780651b49369e1fb81449b4b070c0e38c069b47192421386c5083d36861e4864699d309ec1448ce89b3f018c0814d9d817a02c46054d9b81be041265bc351196e0b8c3294d99827219326cbc65b087e0f3c21a862f0b4630326cac5eb0c6a330a6c9c64d026205026c8c63b0b4a178a6c7c63f0bc5363623a847d1ab1362e26984d9181136263268087024a04fa6c3c1b9038607c2685c07f1a16301a6c2c0b7017619726c1c64305961ae41634d8182ea19526bfc5ed052e196a6bec55d0c3135ee2728d689af3071c65a4d77822a19226bac0d90c8935ce08f864a9ae3023409f4d6f8caa061c0a681749adb196c098827d196935ae1c286bb070535a62a985d89acf04c409481330cb6192c2f5862e9acb05843294d63870a1b041c44d618ae615b46064d5f822619226aec39b1999356e2bf8583181935661af83650cbd355e09681449aab0bbc178865e9aa7191411180ca9aa311941624d4f825a050a6a6c5770ae230326a5c18904c535260658644969b19140658b4d0426302a6a3c1110c91351631d8c689a87190c3378d418042190a67bc50919ed34c66988a1c9a7f34c450d4d2f9a5e29ea69ecd2f14f934ee6988a1e9a7334c45104d379a5e29fa69ac4f51a670d9c1c14d31942e308450c4d2f94ee309c53c4d2d8c9204c40884d299a521912695c3cf17d534a66378697019933f667e8a349a4f33f45194d2599fa28da691ccfd147134860ef82af04cd347e52381d11491347654f82591541346e2ce859f01fd2f161bf8383178a2e046044d1998d2196a68bcc2504093456128824d1815344e224864a9a2304643244cff886210cc67f86489a1f09bc07f4d0d82ca194a685c3690102192a684c3970a020e0a683c26b0d2e099a682c18b03d9340e65985d917ea152c6064d01834a067c6034cff81be041a67eca2f184628c267dc64d011204fa67cc2b716c60aea67bc5670c2133d627c8505181133ce322809d016231ba5d5c65b0c5e18b45d58cf1975e197a677cbd506662f44324813119db18b432d4beb87923032674c5dd0db217625f9c4e309d2194c66bc18d03d1334e09681290d3e04bc6698cd7184a2fcc674854b0aa2153c329818d04ca098c5af8beb19da04fa591c6450192032c5918cd499db19140468089196e0324065809b19ab2d6c6054beb99d22fac32d86350b3a19242d38cd50bd213ec30d4ce98cb618d42ce86490b4e179409f8087011a0c7466a85e909f618b45ed838499b30bd424b4bd789ae13446044bf381b2191266bccd3025e04a4096869f19ae2fcc5eb864499bb088466e4c038ad2092432a4bd78446192432d8bd70bd2300c66c8c0d184e18d42ce85a719d217942a485470ca633b4065803d196e0e6409f4ced99da032459180a3181633bc5af818d04c533be0c6826499db00f465b8399027d33a632d86490b4e335266cc65b0c6a167432485a707fe33642138425172a0cac67480cf019619ac3218323083133a611582290bca194c5e584d718112f5e601865b0c6a167432485a70c5a18bc5eb865519ca30341ff8cd9084e2e54674822b04521794271865299d707bc35381ea99d3033c065866b0c860c8c20c4ce78d52090c62f826499cb15cc2c1822319c309a4354826497af19242d3863517ae167430d85670c8d2f5e2ce864917ae140c6708bfd181a0ffc5ca84250832338e5e88b7f1811300e32d86350b3a19242d385e70c5e15b4601857f044609a413286a90caa142430d4ce18c92109c210840119bf2f446044bf381b2191266bc65b0c6a167432485a70bbe178466b8bf301b219125f9c65b0c6a19242d3862f17e6191266dc50d18112fce3698653045a2fcc2ce864919b600dc321832319be30341ff83af0831337e2b6857f19bb06341324cdb8da6194c1168bf30c92169c0658cd9181a15b42bf818d04c9336632483ff077e109a66bc6490b4e167431a85df0bd2335632484db09aa3024200832b0849334e217864d02521922668c1290c99333e32680d9011233360a0869f027d332e2d885a90c920a0432d4cc9837a331e17c8654998b0ecc1d58c0c9987167430c4cc184de09d430c4cbf837e07b265ec2bd0cb532ee6138c0a9973068c0ce8c06996f00dc01f864306460d4265ac2bb0cb532ce2ef86d50bb932c632680d9028932be5758afa96072c0c4f84cad960627ba655cb0313d932a658189ea994f2c0c4f44c17982e22b2652cc171155328e60b88a89943305c4534c9f982e229264ecc1711453136626884298ab31544174c9b98aa20b264ccc551055325e62a8828992b31544134c5198a22022649cc51100d32466288804991f31444014c8d98a22002625cc4b0fed322e62587f4988f311c3ed4c89988e1f62621cc430f49321e62187a298c331843c44c8598c21e1a61ecc3d0ef1320e61e877696132c243b44c8196121d9a61fcc3f0eb1317662e874698ff31743a24c4198821cd263ecc410e65313e627870898f7313c3834c3b98761bda63ccc3b0de931de57686e098eb19642064c73804a190a638c1170c9131be068864498db0c84036835105ba190a635c4330b3a1762634c4310b4e176a633c653029a061c0b04c658a021842631c5eb0c29317e127825318152c0e4f28c1913cd305e44f8c171141312e62387df18962c0a623cc43188e317a625cc471896)) (q (ReplayFast.packedGroup 6 0x3832728ce511c99394e7298e4e9c2338447074e719ce239ba728ce511a45394e7298d249c23384467e4e719ce2349a728ce511459394e7298a2a9c2338445144e719ce2289a728ce511a71394e7298d3a9c2338446984e719ce234fa728ca091ca1394e5038e529c2328147084e71940639c2616c94d1859396672c8e429cb7396c72a4e5d9cba395a73cce791ce939ee73d8e129ce739cc48d8e769cfb23d473e4c17982e3912652cca51cc9328e6518e66994332847414c9f993e3a1270ace151116327264ac811192932363f38c8c987f30fc6304c819902321261fcc3f187932066408c82987f30fc5844c8199021d5c63f871b18f931ee63d8c770de535fe6bf8e069dfb06ac273865296eb2b9c5748cae9b2f0f246cb4dcf8d8e373a5a6cb4d18dd31b60338c6c9b93307c6e44e1f8246387a70ec12d1c3933a66e38ce897532ea45ba4d439a8631ca67cccf90cb53bee61181b6982330440244ef98242192a77bc11d0c953bd660e80989de70adc32d4ef1889a192a777c3e50c8d3bb61f086469dd70f8c3234c15982a0e42774c4450c953b9e223864a9dcb05e432a4ee382c6194a770c6290cb53b7e313865a9dbb008c3214edb819e191276cc0c90c893b5e21086489dab112c3254ed388521922768c4270c913b3e21186489d9b30a42ad4ecb98360c52764cc270a893b1e61084ce9d8b12443294c0f981e0b52761c2b90cb53b0608d864a9d7f0afc32d4ebd8926194a75dcc250a653ae616386429827304c02b4eb78282193275ac1450c993ace09f864c9d63050c3264eaf87ce191a756c2cb0c853aae16486429d5305dc32a4ea7983e0652752c17d0ca93a8e0bd86549d43007c3214e9f98260c0a74ec48f0ca53a6e2468652973b039420486489737192c5cd8b9d08953a660c582629d2f125c32a4e9580e201cc6034e93983e12f2748c1290262192c2f5865a96732ce459d8daa9d1f04a4098864b18c6196a746c5790af6197a711c37f07122ef45ec8e229d17191411180c898cb167c3208c649d13062c0f44c4f989e1c7a743cc4f0e39385670a88b29d0b385445a4e839c2a22da740c90b121d39fe48589109cfb242c4864e7b925a24c273cc92d126539de496892e9c27384c4a04e759c26250a739ce13127d38467088a109ce338445074e0f9c1e2902737ce0f147d38367068a709cdb38345394e0b9c162a12735ce0b150d38267048a8e9cd338245484e039c062afa700ce01158d38167028ad69ccf385445c4e659c2a22ea731c90b1225398648589149cbf242c48b4e5d925a24d272dc92d126d396649689389caf384c4a24e559c26251a729ce11142539467088a149c9f383c5214e4d9c1e2912725ce0d14e939267058a889c8f38245494e459c2a22f2721ce13129139067028ad898ab31544204e3f9c062b0271ece011591313662688589c770f4c1e58c0c9c7336fc0e886329c6f026c0518c0a9c6b138421885de9c67096c12e8c0a9c6300d43214e2f8cb62f1c5e4862c9c5b334c3254e2b8142190a714c4fb1b69389e2d3865a97fb2ff46064e2580d6301a66bc18d19ad388e5c58c0899af0a7414f864501b208941368b630c8e388401b803f0c8613a427086c719ae386c0f4808d18960c6c1c4837f17b23172710c6450192028c5914e1f8252051270ec129025e196c32485a70c59386e04481e899af021c66b4e1986ce344a70bcb83170e344a645c36106ce3022625cc5705e60be46b7864298f304cc22c864898770f7c3234c5b8c8e0f241f24c51873604fa620c31f1b6931761a8835b09aa136c5c18c0898b3369432d4c4998921eea626cc4d18ab315462c8c4318c230f45848c3f18ba3104627871d0e321914628864300721c5a628cc591886318461e8b09187e31746208c4f0e3a1c6416f871698b331646238c511036316c3dd4c5998a22074649881b18b21fc2624cc49188a321c3de4c499892313c38e8c4118ba30fc5848c3d18c231143cf4c4f989e30ec63b86df0dba31e437786690de131466288c4b19121f343e58c8b0d1e1f9270ac645115e036c4584e139c26192c326893d025e24ea709ce130cb624f422b893a9c2724f46cc893a9c23282c60f8a0c9c1f28f42858a3a9c1b29b46128a6e9c172a0c6e38a809c132a2c6148a8c9c0b2b4c56a8e051c0f17cc3254e0595aa35fc5694e039576167c55e4e019586332c5624dff81be040a6fecc071b4a07146d84dfb98163454109826496e3345465e4b7596ea2dc432f4df99996169c65a4df7818202e432e4df592e2119c4b94df39306261424284790cbd37c606880c9043636726f7c035019137b66ce8d489bd710943244de98caa119417b84989bcf0b741aa4de58c9a03646ed4de3984630226f0cae315c9377e046864c9bbb142430a4db38c860b2c1aa8b851b65376e09f864c9bb302cc057865c9baf36740674dd5816a03146054dd381fe041c13c8dd181c6301a6e7c6490b720cfc2124dcd8f320cd43cd4dcb84ce2d4c1314dc980de06526e3c2270aaa194a6e2c2c50c85370e0968129025e196c32485a71b7d37066208c5c9b7f18bc32d4dbd834e07a26ddc97108e225ca6dcc19b03d536de0f681e9034236926dac32b1b670ccc6044db18c62196a6d7c62b0cb536b6133826316c62d4c6054dab8caa05dc337817c998f09141238cc707bd) (q (ReplayFast.packedGroup 6 0xcbc6044f599542317c54f4f57908e02fc4224f558396060c0f84f5386460b741a84cdb8a1e336a7a8c3571e9f01dc03a8c069e9b30746ad4e9b831a3a6a7a5cb99172e3b527a4c3ad076a358266fcb8319bd3d1e3248d9d1abd3d162a986529a8b154c6a24f439b3a351a7a0c5a71bd53a6e0c7818b1d36195279fcdb50b5e37aa79ec1071db63cee5938cd49d37194c16e84651d353ce62ec85db0b3616bc6044f378a92153c6064f3597423032799c4631d753cc65238f2514913c565508d5b153d35466a8864297eb17645fa85de9c9b30346b08c829a7b138c6b44b09831a194a641c5a31b7d354616e8d509d73053c75c4f258a2e3c9259bcb371a21312610f82171815313e550857d153d39a67348c4f191e326441e8c49192a218c67e8c9f1906326c41f885310d23154626885710d6305c4408d37161234f443e8e0b11a6233c72688e911ca23846928e611cc639fc69d8e7b1cba39e463f8d391a4e30bc4bf897d12f626544c8898d135e26ac4d38e131392271478a4f2f82ae345a796c4db181137de6ec8df718153cae2d185490bb53ca624084770cbd3c9e2a485ad0bb93c962888c089e47376466a4f218652302278fc1cd03a6197278ec9b9092a26da78bc997132631dc78b4f1b8a8e168c2f04f19831a08941314f17935e26ac4e389c31e2b39d477fce5713fa27ec77f8e7114be3912789cbc118113c4678886449b7b06346de4f119b3a3b6a787c0370c8530fe01c82df0c853c0630586051d2538fe322803d1c8f089476c4ca7994e27da64bc9a3138134fe69f89ba9c13268c4dd4e7d92ee2622618c977131d39ce7398c30985b39cc6164e7f91ba39fa697cd2f1cf9392646e8e7c9cd739ac4624e159c2a2312726ce6b1195348e42f887499fb217c43d4c819072212a64ac83910a132366468c949c87390c69fcd3f1a6334c46408cfd1a463934697cd2f1a7b34f4735ce6b1c923824734ce69192e31266248e4697e713845f94c49989238fa70fce1f0c99313e6278f009d0f3a1c61f4c879d0e321a621ce8718853c367438f009c873a1c7214d3f9d0e34fa698ce871a6132067438c8099fb3a1c67e4d239d0e348a726ce871c9934be7438d2e9a7b3a1c69e4e6b9d0e39aa724ce871c9138267438e089cd33a1c7344c979d0e325a723ce871c8d38fe7438e3e9b833a1c6e04e019d0e3802624ce8718913c2e2c283c49e1316141de4f078b0a0b9a782c58507f53c0e2fb845c988f17dc2074c439886311a780cc430fa9321e6438f009b8337043e84e019c021f4261fcc3f0fa13c0661f87d6989330fc6244e419c822b7a741ce8315bd30de5548c36990b2a9c61b4e67954e399a725ce4b153939167228a9c9ca339446424e779cee321277fce5114a9381e73b8a54960727345814e13939a384a63bc9cb1c2531f64cd89b298ff26644d94e59933626d2615cc2b130134ee69d89809cbf397c72c4d259cbe3492737ce6f1a492c2646b88ec9c0723544764c9391aa23ba60bc885182d3136626886c991332246494c47988e380a641cc891c0537066e087b6987f30fc3db4e01987e380261ecae115c931ee3778c7a993b1bc463d4e3d8de238f2736ce6d153538367068a989ca7394c64e4c859ca6295a738ce5314a138467088e7098c338445264c9d9c22294a738ce71149d3a167388a4a987f30fc3cf4c43987e310a6e0cc3f1b8139065688e409d072b3c7204e05959a381261bcab3186d399e5588c3698732abc61c4e65955a30e2725ca651c9539165318e4a9ca328047284e7793fe3942581c9e31605384e4f08b02995b277c6564e7593ba32b2655c9db1955395e4ec8caa9953275c6544e5593aa32a2653c9d3194d390e72189bc9a7f34fc4d24e439a7e2682698cd31131534fe6988986990332044bc4d31990225d2615c961185534ee4af8c2a986b257461a4d3992b630d2619c9591865349e4ab8c32986325546184c2f92a630c267eccfd185d30b64a78c2e990332046164cfd9902254272cc92b1cb134964948e589cb7249c72d4e7b924a396a72ec9231cb939e64908e789a47348c73d4e73923a39ea640cc811ce5348e640891e9cbf242472f4e6f920e397a730c9051cc1383e4818e609cc724047314e4f91fe398a73fc8fd1cfd3a0647d8e7e9c9b39347404e7d91ee3a02640cc811cf9393647c8c819902236a697c8df190332044614d3d9902231a60bc89d182d329644d8ca49a6f22646524ca3912e328a705c895194532864498ca0993f22446504e6b9cd6327a70ac88d193d32066408e149cd7223c640cc8110e5392643b8c8199022172704c861190332044244e69909a32066408836992f320441d4c9b9032326a64cc8171931391e7238c96992b204c64b4c8199023252723cc811029324e3f98c929c071fc46494c918fde3242647c7ed192138fe71f8c8e991b1fa46474c819902323271fc7eb190332043e74c4999021f4a621cc431891321e6438c48990332043da4e018f723206640879c9b8332043d04c4f989e3702743ce871b8132be5748cae98f71b7463d4e3d8dbe31ea61bcc371c7930e661c8e00986f30dc71f4c399872380a725ce4b1c8d39b67368e689c1b38347044e4b9c963922736ce6d1cd538367068e0a9c97392c69b4e6d9cda34f2706ce0d1a5d392e5358e4a9cdb29a47364e0d94ce) (ReplayFast.packedGroup 6 0xe5c2188c6906a2371c61f8ed8a11f191430680d90c86423c3258d5d1ed1423e32285630aca15ac84585fb211e086c321859b1a12143c2d290911b6218cc63c84511a0e192412682ab212f345484acd9d2127038463850918c8a086c06c8f4d04cd34261798c8b1a11423e32280d904c542367c181009fb339347ec508b8ace062c32a4f718d8a0d627edcfdb1ee2190a844c065180d421e52f8e44a10b048c3255083908e3e244224cdb8cb617ac66d5081865a0d62715c645187e0b747158e8a96ff0d445bf8352a0ff102c774507d8a923e4283dc1311f6541e6438886f07a2035c32550778c9616bc2d68c8b1a56409a80dc0d9203541d67c48c6e9d4b36ac7548ea518ae37142378642a0e73e0c6bb4b9397222e4c7c0507186a61b0c1aa506f95563474733506d930a11fc4c1506b8c920ff476950699d6a1a4475b4de3865a378a833c129028d41962b38654a0c734541325061833a417e0e381eaa0bb35fc309505b8b3e09bc3085059973a04027a7c1232032192a6f1c3371bc63d3a82bc1b903d94156190831d0205414e7e58642a0a30be43234d0f9a1e03fc2cf85090c21413e121821904c5413620b8106a097099413182431a2941261bf903f0711411e67a838296cf2c945b34d359a6a39347bd84fd06fd41161228e989937371c14485d8982f04c43264e698cb6169428b8f5d8bd633b277fc5630c7e35842cc8fa0a02f070c0f74bbf977e405c77f4f17977e405c78b4fc99f92405c7ae8bbf1cd1394e80b8e529c23405c7084e85a02e3a12721cf5d1f92390a698cfc91eba34c2626cc4d182d34fe7ae8fc91a7d3a1e7ae8e86990f3d746434dc19eba3702700cf5d1c0132567e48c949887310c64d4f0d9eba3c3273bd0171ced394680b8e509c972efc7254c819f923202722cbbf1c8939b65df8e6c9c1b2efc7064e07a02e381a738d0171ce1318680b8c609a5f3f247ae8d2e9cd73d747e48e6aa0873f2441e50419f9220fa62acc5510ad40fe5c1903d97b2302281dc32100da0e5c1c2503981ba3bba81bc27d066e35da81ac4571d6d40ce6458384a063191401b8e46a05f135421885af1965363e2a385ab1b1d40b606c902b8316406a66ac3cd078e197a5b3cb6719a940a61378104a04f192c77386cb1dd14096128821304d1408e0a984670ca540862308e92a03f3954654901d9742382280dc22304c5406627d8c898be21852629c1231b352e760748b9d0c95313662a885b1899310e7ae8c430fca314c6444ba1939e2e844e8501794463bf45124bbf952e300c54a4c5598aa3f267e486430c8a20d405488329f93191c41a83b710653d767ae864499133c346444b9997323ba27b8cf711f92194a801c27720052f0e5e18bbf1b8940567a68dbea0273b6c33b8c6ea02316942ed500f8b4e38d2806c0e11815402e3cc8f4f0f353fee7fd80d90c8940264b8815312e5401e0558d16a00b2d946054b6996d236aa5b8cb710cb5400e0518f6b843e3daa58dcb1b1aed400627185da9fff190c0a68ea09ffb192463c8ed31dae10142d38f789ff704947594ff984ce1a8c1344ff78ae636fa7facd2b17173b9c5c58ed49fe72e245c68d129fe32e741fe81069fdf192c6958ed49fdb3e247684c799b3231e27f5c09f1fd303840804fe78b5a176a6cbc65b0c963b9c6898d2b0b06365a7e1c21d1f853f96073809f020d2e061bf8b810705352e1108d4a9fc7322c6894fe195423d3454f4fdf93ea063c4f94f4d9e9a317a7e8c5091fa219527eec9850d42260a7edc97102b225ca7eccc8b07013f5e0988eb09fab04a47584fd38f9a0da43e54f739cf221e47408f7311c13f460c38fcc9f9f291c52481d703aa301a7e6c50b0a0207a25d0c9b90d4a26da6c1cd8317423bb27e5c0a101fd3f264b8846f12e53f1e2a6846d1d753f164dc89b702e605a432e4fc3842a302a5fccdaf17f233b27e0c1310c913efe6b085b31b613ef64c2815b13053eee12a8ebe9f7317bc2f38f7897fb3a440998f8097372e6c5fe4fb7937205c44db4fb186d63ec26b5c0a50142190c1798faf1ad53ed632a84a11f0d3bfe61889ad139239d473e89a9138a3bfa7d9c64d01b23ad27d8cd0b06c630846044f9b814a02847cd8c3a9f5f110c7764fad974e0fe27d5c5470b5a17827d4c5d90d9a178a7d3c2251a9537be0508dee9f4b190c1798e4d0702360c5c48c091f4711ac7494fa18bd618625b0cb611d453e7e74886189f333e641c14f9d864201a41bf8f9b85e6190a7ccc3db1dd1336e66d8cec9f2f062c32a4f958abe15946064f938b4a168c6458d2b1dcd3e462d185e298f331e432d4f8987823e227c7cdc71db53e364dc816d136d393618c832518112e7e32d8d131dce2e7c7264f8b908e37544224cdf97b6337a7c4c3bf18193e1e2328e969c5f196c7178d909f0b17ac30b4f8381ca037c7744f8181ca037c6894e33954238cc54f4f7f89f6141c7bd4f7d8cb6169471785de9ef73024645831907113de632d812d0c953dde645864b1812037c1b18d729eeb0dac1b18c089ee7327c4644f7192e2053c4b94f6f8c9236d460484071da53db6190807b06a13dae0a58d169d4f05247534f6985e63d9e18d837e9ecb194c17982f90c8619547b1c03718cd38ee4388e3b10dd37b633580a71bd93d8661f8d489ebf08943294f5d8e2e30fc38c4f5b864e)))) (q (q (ReplayFast.packedGroup 6 0x3d0e7a1864896633cdc2f24d9f9686086c8254d71849a341a726c0a3013634546fd8d07847a341a68cc99d1fba39f27efc9c5195a3e947ef5067847a19526b9c65b039e04ec65a4ecf8c9236d4767503d8426086c6054b1b9d8a1b4474e4b1f963e2c6a7efd06f1fbe27ec843502b847a40aa5fccbf919da34ac2d2903c96c72d8c5b28efa9ff734ac7738ef10bde10146065057995a421c4fd8fa59cae32ac5d089bea02b17bc6064f8581c604027a6c18d03d5365e2d284d50bbd41fe6da8ed69f9307247e44f419e8219227e4c1c51e4a306c603503d9dce2e2c81e500b8c9617ac76a4bff867e37aa7cacf95181a179c30c4f639ec6194a66cc65508ca33625fdcbfb17fe36fa772c5010c292e7e5cf863b0cb5392e665810f1d9d394663b89c71cea27f44e18e5713f639444df8e5513f2394c7258a611a3e318265dc273034606ec0aa8dc89a171f343e58fd31a16192a71dce3b20f232ea65fca5d208739b45524c999932410a803c157200d2c360ac86429f4f21c41e8886e9a9f048c6a7508793fa3944738908698db31b44c24ddf872e3da282fc271212d340618f8c08979f2f6c6048bcf179a3b2259ed025167a340482f501b8112364a845c5670caa158c2b5864501b2422c80d8acb1bbe180c32086090c0e18d46578fa71a0e098c56d865b1bc2194c6e3821b1d0634548378c1d1f2a2c342718cbe98d707ac1578eb6997f191432a8cbf18d61772586cccb0b5a1924098909698d71f9468f8d1504aa095c126899d0ca6252c52c89f30c8a036442d86551fb627446358f571b3a364c0458085011202343d9880f1ed210cc32188d9014233cc70f80e1187e00c43258919110e19747e9804b00223bd464e83d1161a21c46d58ee5037206ec0ac900b1d8a3f24636c483130531ae2188648997f03640438cbf055e3ada847c5ad0c91377e2b1856b0c8a03642b386551f4e194c2718ddf0c8a158c06c908b0ad6098c10d8dc70ace19547d386531a0e372c847901b0aca157c7d485e30c9231ac636864b20fe31e4748813d0262365c32d8f4d0b4a168c6d78c0d1a562f6c60e8f4b17163b546058c09173a2d9404385071f0a40547d2507f81b2406c1318dc71f52178c6658c6d0c96086c6838eb5024e425c32d85a50b4617ac7c28c0d1a56141c27d8c09191641fa84bc649049a425a636ce1f0c9140560508dab054604126efc563211615ac3228d0701b2098c10d8dcb0abe15946ef90150cb6168c6068c1d18162d942d386490b4a159c32a8fa70ca6423c63690571ff635cc09190669ae7196c2b386550ad6159432585eb1b2e3d2c64583670a0e185c7d281bd1b5531b632285630ad603642b386551f4e138c32950159bbe19142b180d9211615ac131821b1a0e345460e8f950b5a19240988eb69bbf19142b180d9211615ac1318dc7211e406c2f086c70bc5423e8478ddf0ac619142b5908b20360364131821b1b8e159c32a8fa70ca6341c2cd85fb0aca40546368d731a2a038407390770c9135ce32d85a70c92037c3258c8b1ae531b6636865b1e9a36fc63c8eb698db3454070864909c631b280ad08f1bbe19142b180d9211615ac131821b1b8e159c32a8fa70ca6341c80d85fb0aca134480a8d15183a03847ca86490b5631b280ac65b0b4a405482bcc791d6d40960dc81c303d9423e6ef85630c8a15ac845859d211e409406c82630436159c32a8fa70ca6341c2cd859f0c1a17ec2b290570c86346472684e305ba0c6c6b88eb718f233bc1aa85bb086219240988d671e9a196a726ce4d1b3e2cf459881b903da369432d8f4d0b4a37f26cfc0d900c6367c08081230136192c68a8c5f0cb6169481a8dbe9c9b0bcc06c8e4d167a018c6cf81010246026c3258d151916196c6b9d0351b2d2cf66038d01037607a2726cc23037239346048fd903da0e041b1864b167a07140918e1d1ae534666108d7185e63da418d8d710702048c645864aa0af0284082810102460c8403780650c96415c6038c2119160e0475b83db18f23b9a82bc6551672415a6efc5630c8a15ac845859d204a0364131821b1a0e166c2cf860d0ace19546ef808b010a3da432180a11a3204140808123064201bc032864b06fe40cc62b8c21180e06e47548d8116ca2cb40b5801b1e4631ba68cc5630ad61914845901b0b3a40946ef860d1ed2190c05080d90ace19547d3865309c6098c10d8dc71a0e372c2cd859f0bf62e7468c864b1f32322c6108dd1183a03847ca86490b5a31b621885da9ba3195468a8c0b0cb62d946348dab0c9206e40dd8dd09a33314c07386491a2a3462812c0871ff5423e2b1856b0c8a03642b38655211e3e9c329508f8ac615ac322908b203616742cd859f0c1a036426e908f0cb640946838263049a371c10d8dfb1c6e30747ca8c6d18a2048c3258d090c9204c46ce80e118de34440808c3f00f20c841cb9033066e0d62684c4dd0b5a10c42ed4c518b3a167c3228c511a3604140708b270c9231bc2188c3f1ed931b626e859d0b3e3fec092839b1a36041463680e11abb10c4324508fa11e021c7fd508f8ac615ac322908b203613742ce859b0b3e18342fd80d90aca423c6ae83970c96028406c8d0704c6086c7a68d0919163e6481d90589a13143c2d28db10c66345412682b30556114484a86489abb1914050812318a63f2c324832100d2) (ReplayFast.packedGroup 6 0x26bc7ee899e9943328488850cf9cce433a83fd07f1edd39d673a90fe9a7334e48814cbf987e0d62890c9a7224143de67990f71f8637b280fc0a121a93e967d2901f197d44de19b8c08a26b1e643cd9117065a3022700c0a3218144ce16b8f2106b12d1e3228b472265311658f8d229b8337046228e00a267026c7a8512f81de44ba7c8c5471f212e8676c9013043e4302581c2dd06b9384e7098b031742271a770c65513a23b826a2c4e31a8939566188df5135a27144df8fa51caa32fe880910d197d44c63238eeb0d7a3bba790c3311e41351e6da8d46a0231354808512b9d0e44aa897c109202540262f5861aa10f19544e88fc5210d323e64790089fcf15247f3512d9d7a1ae474e4ee19f1a421a640cf371f512d665ac8e36a23344646404c8989e632226d7c65b1b5e3b842f485b5181144ae6468c2d190232647244c91a01232447e98e869caf395c8804b1f991a32026bec5ef1af93efe32d83c91f7e34aa59fcb3f163e301a894cc2d21de34ba893cadd16e9336e32d863919b544966038da5033607c264ec6431c7a327400780130cb9448e61889ad1bea44864e49120a1df43bc3214f3f8c923cfc604511f8ca63f745558d1d1cce264c8438fdf223d448658190569d533aa4147511f9e3a302288ecded1e2141ae72a910c980337ac600906aa0df41bc6f04d279a4e441288dc4df094214727efc653133a41b47ef4dbb81b241a2701c0351c052efe5df8c31216a26b46dd504f8316413a64fcc9f222144667438c8ca22f1e6419b879a985f30bc88751159812362c58d4e9f85c23a7a889c255030a0992701c037187e194c6c583529ca3191476d866b1aa532666918e149a3317c427b86129fef196c7f785b31fed2c6e329835317a62c6a7b9cc31135a37d44e18fa5137e440472a8e71221a297c6308a5d1cdb39b468e90429bfb37f47b94df59bea3462804d009193143868708e50977f37d48708bbe9c8737d46fe90091c8534c66fe90091bea34c269fcdfd1bea402469f4ca7a1c2329a646d009191930ae6fa8c2a9cfb37d473e4e77a1c239da618cdf51861381e8708e069a5f40246fe8d2e9a7737d469d4e6ba01237f47354e159bfa3852626cc4d1bfa380a649cdfd189a324a888cdfd1191443e6fa897aa21b43844fc4c5598aa2202621cc4310a9442e62a8882a21337f446651079bfa2342882cdf512f9440e6fa897ea20343844fd50ffa1c227f287ecc4310a543ee4c2848913053b064d5898d1b7727246dd4e2580c6389278bc3b5075a3032843d0e1132e264c4d889c71cea2c0c8438f1713f642d476050f9831635c2638c27d18e12cde59b8c709b77269c82bd0e120ad407e64b901ea0af271482b4fdb85f20e026dcc1c71b71313662a888718993156621885b18a937d66fa86531fb636ec32a4dc58c860b742368dc4a1ef3b646798fc29a8f378c6a350f5987e3b62598c4e31661310e6219009901e0e644064dbb9b7640243214fdf935626344e489a716063f7a837d06f1d053e5e2848f971f99427e3258451213d43ce7ef8e82a1e3157c2f78614a1df327400b8e3ca1db0f243234fdd932e26bc4d8899d1fba2642875cd8b21b2302265fce7118c2297c65f50e98be217a47bc50e78656362a6b1c3211ac5439660f8c06961b11bc58650e3847609046054f599f9207b2865c50921952d065a38b41187a3a0c7ac8e66972f30ec5cb8eeaa1c327d40c789f2a12b087432490951f853be663c8ef8a1bf31e47488ceca1bb31e475b4d63863a03fa7aec65b08a23d7283fc6490b5e2edc5d8843120fd2d865b08d8097e33bac61d8bf11a5542868508646a1af0dfc86b8d62a1b701a47e54ec1931a395c4d689c29fab3f543264f738c9624647d38f729e1f315c1798f0f1ffd305630f861d182a3a32659c4d506ae2f546594e27825204b4713864897ff17045ff4fb18c963ec476050d999ea40826afc6491a221a746af50d78a0a322a609cc130cb9414682886549ea319146ce90129d2b19246bb8e951ea1435632280372151434e8698644a18343046ea50d39c6e3c42868cb1b0ca5433e5658e82a19b1a6408050cb85f20dfa864d0711b6a0c7c74950c78c8a036474550c59c2e3022861cdb506ad43066148f88a17f19146a48c6f01363f0a768cd9d1baa3b4285dcc57217542f66f18d769fdb3fb432450bb8a16020c1bf50b98a1642de66481c106fd42d64cf8fdd13392f963258be50bde3fba859c49f1d3942c61cc8c791d6142be32d85b30a26160476f4e198c9617c470c50ad824e1932855c64505ba0b7c32990a984523b62844c06f2111428e09390a2a14f192c6958c8b1de21b3c77450a59a563bb2851c0d91d6541062859032986f135419983569c1b38345514bf997f2192a736ce6d186d315662a886a9887310c82050a1876e02b43214ded9bda19126a7cd4f0c993d3e0938f4e9f3b019c7ce4cef98f233ba64dc59f193541ee83d864ca0d341a432650038496400a809d0130c89427e2f58d129a33269c4d48d19133d427631b86149d873b0c34e8ebea13726444c689ab134e27247ef509985ea0dfa6facfdb1bea1952848c59f053641666bf86189a1303743264c519f02041a6e8c56b0ac6098a596c2dd16593c8e32d8d9919692cb618d83971ee33dc41a84ea9834e194a6f7cdef0c8937f645f8b9d1181)) (q (ReplayFast.packedGroup 6 0x184c8b190eb22d20e0c221911f22a63a0c89d8acb0ba2175458d51858c9a04c406c8eb71b7609a41318f19031e062c3298655230a142468a8d172046191c84582f91d2d37b60448399063a37b28c3c6490c9a049c83d4ded886632dc6f68ed8a0d3193406c86470c9219340988eb51d6e0e6483487e5230e19544a58f5711e6347c044864114b2462456d863f0c6a43e410d8223044a084c6ce8acb0ca62674605906f09c6381c46c8fe9013603840918c4d0642221c6af8b370c9624647378b191fa63e9c69d885b18de3c3462a90fd05c6323c474887d06b2213c7078e0b066e218c73d88e51bfa34e47278c2f18fa39746938ee11f9e422460f864305e64122703c4e301120e642198f53230633cc32151898c92193409881271d69461e32680d91a3e461c324864d0262252c7ab88f320d23adc75a87e50732022410d8223044a084c5658653133a302c8c488d9024e048c56d8647110e192c48c863f0c8218d436b850920f2432c84582f91fa641bc87c8a5917020c7c68c8e0720da43aa8c4c31d2196191a8c3c6490c9a04c411286971b76194c75b9185873214247b38643013a46142198fe90642432c32351858112138c1cc80b118de460e1718f6d06a20c747f45181973a04128bfc653133a31b484d517d8b5e13442ee517b83e21a2c0f64bd797ae3ce259ec18b1679400680086529a030c5c6805119831636d461b835b06ae45146048c3f1dfa194c60d8d87044a4464892512b986e30227dec85b1f79342e5ce83fd02013ef66438c8f192a21f470588e51c9e3974693884f10c621e464f88e11d0239e4617899318aa23a47078e7b1a7231346928d3b132e39647ee8e131f7a448c685912a9e27406430c8f130c2945e68b49048a08f322c82351738c8a431c61f9172a19b433407f5177a06613ec7b751758a1614040f88ea3166a2cec84451738ba60d425e5c4d3066641c25e1c64306360dfc5e18388977b0dd41ad8351177a2f2a5e1c35b06a22f0c5e5cbcb207d45c605086431c560b7c329818d16a145be6e58daaa2db19c4081516b87023e8c64550998a1242628adc6472196195274fc4a505e23a7a762c6531d8a3af416c915a9d2b430c74a504da1420c8482651698a0e0c7c1bf5167a1f2195274cce990ca934ce27d8d3298e319247488c709d13142c28085091d1219528b2c18b04d93d9e17a8f66a2c72ed45dc831720654586195833321d5420e84186491eae19128afc0b50c8938a62838e28a2bb190c01a80151a85456e24f8d58a2b343e46ce515785e60c6c1c45155985e39528a9c6470ace0be47754d218a16142432a818b1f9a34840f851519b1a43426c5c36106ea362c1ac514f86360d6a802ca5919513f764cb8fdc98e331c4324509d8ac6191a6c1c643075a360a874c4fb18f243a470c812d213a196a6e5cdcb200a099a5e3cbc717a20d6278ecc8b19be2f1c1ab514d88063b2a777c4351ddd446632981a1030e05246b24e7f8f663a0473f88f31c2a373488c8d229cef270c6918e571c2a39dc7248a5f185a45347294e0798aa324c7378d3b11d2383c73d8d3918fa3c34647910110fa382c4728e4f1cba349c4cb89af1c26213c4e786550f6626444d589c91cea415c70389a714be26347388c2f1cae39e44e18e811e3a238489a8c9f1d0e21e458f8864a29b41ac61889be96bf37546128f8896a3098c1328b5116bd375e6eb8644a29738247424b85970a38f28a4c1511b9132de65b803722093cbe05382431e5d38c632290a1076238c47454f1f948e3c7c52451479afe0a4c30c5059854241628a2c3570d7e0d6a896d12d0ca5450e5c38c08a28310dc3254f878caa0bdc7c3513f990a3a0a884cd050ca93cd619c8f3496b333848158b58a20f448c8374f35867e3a4a602c63518d143ae604831f21d532be7418de09feb192c8368c6d1fea3022837d06f195d2d065a08cae9bc337846574c3d987a32ba7fdcffb0c9537d664b8cab1ce2297c6fa8e6c9d5719542848cd89bcf138c6f34d899b1219126f4c643031e06340c586530caa138c16e84650ace0bdc74d8de91dda3aac2a4854f180a3cd2882c4e30ca531662f58c589ae7042c6b98d849b13193406c8d88a20721f48855101909e310a87fc5f10c253b064ca8e5d1cf226bc6938c2f1c2626447604d378c86028476c4ca9992e32a27ebcfd70c9932967cd86469beb297480e8c60a18b33bc8624bef97de191a618cc311be93fa604d8fe897df30ec7758bef1a5531166228e14a12702c4849510d987e3dc2722c2dd1ee141be837865a964739f464b4b5f96be2c8a654ccab1cee297c729901da0d640746544e11825a051a7fccc031ff13f3e6038fcf1dc1329e6538e109d0b329c7424e779cee3912703ce071c8932a6654910ca217442c6524c5598aa34da887d10b1a6d310e6218868992b310c43350fda1fa219a646cc8d192939ce739910e995b32b487f4cab9956440261acc35220530ce6199104994b32948834d379a6e441a651cca32211382e705910897cb34246374bf997f2196a5d0cba10c892ffe3638bfea1b32ec486c4bf197e2191a80fd01f0c892d1e5a18b469b7736ec32650df8262437a5f0cbe117c93eb66848faca27b42841dc513b9a1243d2761cec30cb5428e851864c9f7b194c4cf8fbd1d8144e65238fc91491444661f83509fbb) (q (ReplayFast.packedGroup 6 0xc5c68084d51e7140be8178c089f633ec41c34d87a236296274dd1491b4944363228ed909c64432830d15b0bc93fb63298fed20253cd679a86350cb641843248d8101ee41a432250618c8241841908647219619540c58f350c6a196c2188c371d363bf426d8d87224a190c7b4850b09f64464322512589c6194c26d864d064201bc03291252082192c09681231d693a6e1909061186e10c431f8647219619540c5864d211618d474d90b91e6a196c36b8f7106ae38a48bc83851ed2184c62b86431afe2f743388da921863a4c0ac8fbb1bf237ec3224df988621914321865b22b630fc2ee8edd199637e4008800d1d7e04f409a813704aa304a7ddd0610642191c865865508620d5c7148f690c861b5c1c2864d211642e43098bdd21863a4c0ac86350cb636a43388d7f186e45e462b8f710c7e062c74d8f351d66022c0428b651dba19147d9915b1bf604d42ee8011001a19746658fba96cb30fc3224d818c9a04c475a50b98c8e18fc19090610c160dfc8288c570c9a049c79a86350cb6432c85c8f690caa312c321818b208a194c3388dab04ce36042718b6500362d2c5868f010c8a41ec7d98c6f0c9231e40968dd5086230dc8bb864a9e6b193406c8644a0c3193483080d90c8941861cc90611d6540860c6818b0ca6408432a506187323a6c56586350cb6193436b863f06421ecc09380f9024603c456d88d90c8e221c32589191d6e364c837908b1f4e19242188dcd20c2173c79a8405183e2fb4838915b0c892fb671490ff1b69307e2e788f10c8218d432d8d1f1296193452c86d70fca307c2838e930c262fb47dc90831e6e3ef279ac5bf1b8e0e6431a865b1b261924218864d21ba1b5c5f08e191b4637ac7148db51e6a3b6c5f68f88a0c30e6431a865b0c8219346c98649086223c4323863f1d362b2c0938adb20de4374091864b01f223640788d1f1296296436b832120c22f8470c8bff0bba332c2d79075176a0cac1b08f6f20e2344c2fc8d7f1fb60e0432a82f30316409432190891b5236e475f8653049a0b8c3228b5f18dd41d632484310bba38643238be1123223c4443864b1f4e31544748e0f1cf634e43f28fd31e1a323c3d98dcd1d0e3234621887d1c1623947278e5d1a4e3f746268e6f1a76265c72c83211e7e141c7499075083a211c58f88651bfa30bc4c99123185a392470a885b1a4541d63248ed320e241d432986451c8f30fc723507585c611a483a506192962464443864b0c8e3e9c62a88e91c1e39ec69c8c4d1cde34ec3f28fd31e1a323c3d98dcd1d0e3234621887d1c1623947278e5d1a4e265c72c8fdd086218d431f8e9b15962b6c83783990c82196c68f8a590dae101c83085dd0836211c58f88651bfa30bc4c99123185a392470a885b1a454186326908b0dae3bf426d84d516123f3487f8c089d37193474d90610c8d3a6e2e9864d0baa18fc190835122e3191461f822301b245c486350619b1218d432d86410732418474d8de50c8941860348063035a01ac3218da51e9a07ac83286529d3703c409386350cb6353c32585d10ba6175431f86410dae422c1908e9b0c8601946d490611e9a33ac32a86531a1214247ed8d19204243746c9861306c2110479f4e9b85e63a6c8b580d90c8945ae6c990ab0c9241c41998e2922d6194c0d38c6b19b941860c580f1064201a4830839922e541868129061211133ae6758cb91d2e19540dc8d049d2f142474b4ceb99d63a2432a8e978c263f6c22191529e9b069c7a64c37886230da68bceb50212041288fc64705e63c5c7764bb197662ec46808350a2d3062c875ceab1bf537066e38b50a29f08947a890311db219243218c3f1b6a453a8adcc3f1b8e3b62671c35119c60d4a889c5150a26197a75cc645007a08940c68b509e833d0432d4b0989c62c226b2c6451dfa138c329822516a23d9461f837f071213ec62e4b838c8a2e245c18357228a3bf432982251db235947b190a11d713aae6a18b291a5137ee6b88d9f1bf52d465a88ed8a0cb063c0c590651d55412e2d284d10bb52f6e5ed8bdd19d93f8e86681010c962e742f58fe299b30994134818f1806336282ecf9d0142433283cd0790c8d42968528646a30b166c28386109f47135c7d15121932a26344d79120a2b326b44d590b513193f1e6b085871f8d461e32d8c3d1fc23a0c8218c84a273347c89c865aa0c717d46894dbba0d2196a628c32106ea31428a6c64b229a40cc27d8c08a29b192c7f98e1719164532828c24520a141a6834864d0c7e03646dd90a10142028c04d86471bd2418a6ddc64d0c9204c431f80d91d6e41a41cc8dbb230e190c18d90990caa062c6cf91591db5461e3268649026218fc06c8eb720d2461c04486d70c6a0e646dd91851806417412f904b049a444c18d90990caa3cbc6eb504b863a10cc65b80d30162412c8ad51138c9a036488990310ca5444e324864d0262314c46c90691b7618fc06c8eb7230e18d436b9185180641744a59031222541761328ce103be1954761850920b9444e324906909c6246447988870c8e192c7d38c5511d2383c73d8d39189a39bc69d8f570fca3f4c7868c8f220221f470588e51c9e397469389971cb2213c60180890116021406c91130732095c64e8dc1163e21946fe8c2f21d63cbc6eb50eb8c8e190468f86351bc2296436b8adb0caa273c2848d1905f2) (ReplayFast.packedGroup 6 0x218c43c8c9f11c2398c72e8d2711e637f4617899318aa23a47308e7b1a7231346928d3b132e39647ee85eb15b6416409e808b010a14244e8865514b2363c3218d2d06422cfc68050618a0e13ec71484311b6e41848384b3fa2b2272473a8c210c8a196c68f8de111b223cc7248c2d224633047418acb04fa35b465d8cbd03962cfc6d280e31f0a31c46bb828904e236145b38b1d223a012c0b78c109983456461889c51cae39c452f8cc10c8934b632586451f5e216c32d8d1f1bc2191c7d38919110e23643f283891916110c61b8eeb0c9223cc7ab8dfd163e30bc69189931c2a456472489c9185a39d46189123138a395c7388a5f1a5a2b2c7418cc19ee639b44dc89b714ba05a40b98c611b0a41ac8098b238ca626748368b229a5b192432d827d1ada32ec6d48da51f0a038c1448d77227601d41ac4d8f8bd6196c2f786470a0e13ec6c4831b22663dfc1c48c3708861924898911f07ea0fcc2a38d8f0b56356413e90ab0aea121c1ac8ec9066e02fc6964faf8c8e4284050864306360bcc7d78388982f14046bd808907323f448a085090caa141c27d850b1b1218fc60b84311d6a192463c81290262192c32d8cc10ca6061c7c885c3034e407c86f8d6703e2190c5d7857b1cd2146c18d91331f763dfa7c8c1310cb618fc74886190252192c32285070a1236247c8900321420284321864705e63dfc852854b1b21400e32a8645200604c432d812918f2142c6288f51047e41f46778d9122b60d6283ec64b19160e2462586469983305c75a8d7b011210c432481310cb604a43258e9118f20e647e8850709f6362431f8553198241f471785e3181234046458e1717160e241ac8b7316f20b6460a86471a560f641eb8ebb0916165a660cc171d6a35ec04484310c9204c432d863f1d221864094864b0c8a0e648a085090caa170c66090df1ace15b46729029214202843218ca51f8e43b488f50299d6a04a43258e9118f219142838c512052345c5fe8c6f191630fc5e34c179af63f4460b86531e823ad260bcd7b01120e647e88eb50a0e13ec31f8c170c9238a48618db720e21adc2ef901f0c85305e63c85090caa14040c3850709f6142c0948e91182e192c8178e691efa069c0f8502f9812340470b83569e8302241cc850709f618fc2a985e51e82196c09886491b6f16bc68090c29e8331e404483990a0e13ec2d285a718123404324914502523d026bdceb31fa2142432a863f024e048c30c864b0bd6196c0c58fcd1af618fc09386190246192c2f5865b1b2619226bdc5090caa140428384fb0a1618fc71484311af6194c0c38db7034e306c8174d7b8c8a35ec0d6828d20e234de16e82e31a6d3f467e884e30ca53f4677e850709f636247e8839909aa1b1c6808d7d22ea191c6868e2322f20e2461d8c8b1b4e192a686c2f30c8602843224f419d22385a8bac6471afa13ec77e8fd109aa340436384e30732141c6c491751c4645e41c48c8b0c9630ec6d3c1231b4e387c63c812d1e8145d62848655030e315c1798643029a45d401b8644a2eb45d46864d7d8a0e13ec77e8fd109aa302460d85090caa37e468086c70a02142c0c381f109c60e646c4863f214235f46338e29207e45e43248c571eea190c0a68d6f1d462d8459d864707b2334475a8127024618643258ef10d9e196c8928da51d4e2d3c78d4cd198f233447784f1b9ea219227bac4fb1a0236248bc82f30c8d319e85084fb0a1219546fc8d011fa20e642838d8906b6319c85582c305be191476c8c6f1ef60e2410f82170c963dd432381231e363c5c6148c0b1ea237545928b271df23b4a78dc1230a0e13ec31f8f1b1f56196c324914702623dda633d0a109f6142432a8d010a02142c0c381f11fa2022c04283992282141c6c4863f0c86053401d8c671a1a2cd45ab8b2f22ea315c025838919163dd4325812316723f9407f8d4321222d245808c0b0cba03540958ef6967319540c3908904c22ce28bac6430a1245d26bed0a109f634042838c091dfa3f441cc85090caa061c7118b8718ae0d6c1618643029a00ec6869175a2ea3a828a0d1411afa022418e84330732142432a850709f6362431f8c5906ae430c3248b650ca6154c6b48f530bca190c6658d03197604f407690bc96cb35f40448433063a31641cc835116ca13ec28390c30c920d5c8a085090caa362431f8d031c3e04f409380ed1772192c6ca8c090cb640dc6594d03863a141c75a8e1f1d2233bc8a64c59a28214046be831d08660e6428486550a0e13ec285863f1dfa13542718c090ca6306c0c381f118b2340c20c84010806192470f864a9a070c746c48d0319a63ad2681c4130a0e192c64583891de20f6432351418a02142432a850709f6142c31f8c791d6a450477e84d509c630243298c1b030e07c462cc12701f203ec09186191d4e316432551419afa0224219831d07320d445b2863f18f23ad48a080f5024e048c32386190c960eac2f786451db2088c68151418832049c09191410c312ee618e8bb9170e45e420c8c57058603d407c8ffe9987194c32a814d1ec62d846244d7d9afa192c6698eb69afb10cc31f8eb71d6631e46be8e91024e330a6bec31d0c920ff431f8419024e191c6be8cc51c5230026fcc089030e06a47e64e77a0f23edc73b4fbb9aaa191a66bccd7054d42e62ba8ec89c3331e40968e18a233))))) (q (q (q (ReplayFast.packedGroup 6 0x2f8c5f38be9183a3bfc6848d811c3e049c32586471a56447c3218d15209e09c4055864521ee3f0c89d863f225237b430a85cd177a3db48464eff983a196c13e81311de635b41458eff05260a743258d15051a401c3218da122613bfe145865b1ada35fc5eb808907323bfc5e086d70c292f0613e8d7f03463bf409884fb178240f45cb80df052a41542e68e949dff196c6b68d7f17ae02241cc86130c3213ec283903d172e068c77e827d0262037c14a90550baa3a5281ec123172d2f5e32d8d9301b219126facd1f14b237d2777cb9d020242847774e338ac644a631f8d7b0c2142a6850914506b642a432950879fba19547e289c71cea3a1c58f8d231c2a238c7408e79185e264c8438e671ee644a471950e7863a10b47b890e706b5391618d8e449a7b351431f85530862196c80c91851a7a2f5c88c836121860e646a78eb718f2191c2ed85990b5a3fea796cc371e5942a661f90a89c87191461f8df096eb0e6404483509dbb056476e50b78a1642da821c59f0b3a314a8aace7922a939c6216831d083145664c99158a15342a43225115a22a194a5ecc37117b13a7e1fa8e9e992f167430c4b7d8a0218425b6c6450c9202fc1e14bcf8c9a31e422d4d8b8c861914329803705c931d65ce8c749a4314046904bd997b2362a6f4cde90c8d36de3668db699b3338466c4df19be219126c1cd830c8d32de01a8cb69c23048c7084e9f872a3a7a87bd0f70c8943665da90d8977b0dc45de4f2f84363cba648cc871921312642d8c94965319148098ed916523122679c645006e33cc6248ed89fdf00dc18d8642a167194c2a990b29ed7167c3228375087231742e390b3202602fc76490310c86447c6148f5104863daa859d0b30ca52dbe8ad913b16de3b1c1a182230bb52dbe6c68f5e96d72dac5b78ec6a227114c5e3911322760b647af500b8c9617f430685990a0e18fc689900b1fde0dd4645836106ca0f1c2a385a30ae618cc5e78bc716da444c1fa8b7d0b2d359e63c8eb49727192c1cc8371206a344a89cc59d0b3e314c48c88d918aa23a46c487e50c963f4c7868c8f1eae440443e8e0b11ca398473d894b1a7231346928c2b132a396442784fb0a0e01a489a87b31d0e2c7c4328879193e23847318e5d1a4e3f7470989910a0201bc89c80d91cfa183c56d860d0a12274432a8a590c7e216c8188b931cfe26742e685bb086239e44d58acb1ace23cc61789c91d6e30c45df8e75010a022c4e28c971cae41ac7388c6114be29748218c851d062dd456e8e051872383452d8e851c12390c7db903d1be200748774feb9cae40c44ce86531fd604045ce903d137e41ac77f8e531cfa297c6548e09194e29748218c851d062dd461e8add1a3e38147428c3914b6383277fd06d18da429a81ec9b9136e3edc0b481731b0a40f476d4b938bfa16742cf86450142314c5cb86470c96183c2cc850709f618fc5c98e511dfe316c80885b70a8e456c5f78db106f6338a62dc5bd203e359c6d886531d6e38ac1cc8ce2972f191c3258b9718b60f241bb8b98a023191c32585db2022168c6048d01214e2fc45c3837b06ad39463258645014217f428384fb0c7e4504728835122b630fc62185db202218848174c438c8a02847454e518c8a0df4680831717e216942a385732022088c7458e511c0602fc5e98ec89727167432280a10b3e141c27d865b22823c0c71490c320e20c8461f8101021a31ba781c65b026216742cf86450142314c48c88d910b63d5c87e8d890fca192c7e98f0d191e213c431887f09f6141c89a87b31d0e2c7c67e8ca311ca221c64f88e11cc639743238fa71cfe39e4619894b185e264c88588e91cc239ec61a8c4d1a4a30ac4cb8e591fba348c70a85fd0b3218fc4798e49182e0c841be83751a020c6c0808bf118763bac5cb8f810a8e16ac1e3913d0bb60eec80f8f030ca6116c23d832f17263b1a8a0c3991b25305e28489d122b2272473a859d0b3e19140508c531232196c09885011a3e37843078adb0caa29641a88c3f1db231bc05b80bb12963adc61680850116448c7e28f731d06088c5654d7b9af6305c4a591410246246446c864b0c8e3e9c4438c5511d236243f2850101121ecc27d8507226a321c6478fd31d0e3234621887d1c1623947308e7b1a7231346928d3b0c7e049c30c85eb0cb6347c6f08adb20b204f4045808507323f4428489d10caa2964322885b10c621e464f88e11cc639746938fdd132e39647d790610c9223cc7ab8dfd163e30bc69189931c2a45646c78e4913920df41798c2d1cea190c8918b3f1812306c6968f0f133a39b47418acb1ada2e1665d8da49cdb315447487b3190e323c7438c8d188621f470588e51cc239ec69c885b10c621e464f88e11cc639746938fdd132645644e48e750c8a3d5c58f8d231c2a39246168c31138a395c7388a5f189a349469d89971cb2448c7b98e6d137226dc52e816902e631846c2906b18de325c61f8d31170a0d62696c65b1a3e37846d48cb51ada09fc56590891d063e347b94b3f8cb6347c47988d91c9230b48919159139239d43248de1167e33046d48e831ada2b2a6c7d141182e221c091864b0c8e3e9c42d85011af602243d984fb0a0e44d47e98e871b121f94322863f1fa20e6409386191f5e41843248f57163e348c70a894b123223646438c8f191a310c43e8e0b11ca) (ReplayFast.packedGroup 6 0x377c7b48643014219347b386550b361b5c2cf864918a63e6432d81311e9e135459f8e8f0c2a35fc88b8dc722b60d4419081011fd23e146e48cb502163b6a6e4cda5037605546e481db03423d146fd51178dae166c2ce8d890c8e377c66d859f1ece3da432180a10c9a19246298f991e9e135459f8e8f0c2a196c761888711e623647ab87e50c963f4c7868c8f109e1ecc88b8e87163e21946fe8fa7129630bc6224ec3999609f42ed4c458cb619246c98d7f026236240508c530c96458c48c8f570f6632d40f08a5918893a3e32d81271b012cfe845864c9e9f192c6c48c8b206634041908d630be23d3a7ccc64b1b123da432180a10c9a17ac65f8c8b206634041908d631e9f04047a78b9d1f3132fe26a864d197e049c8458614997f414c75a8cef06ad336e2ce86471b12377c7b48643014219343d988871ece1f9446c859b0dae167c21886c70b76171c2e6894b10b6422c32488f315963d5c629864b12323f4c8b18fa71e1a323c42788631bfa30bc66d8a59188a196c2f58c63024e414c75a8d17206633bc65f8c6e988b252c47988d910b643f488788e91c1e39ec69c8c4d1cde34ec43e8e0b11ca393c72e8d27132e39644c98fdd1b123f4c32489d10caa1f940988d931b02021404581271e9e2b6c30a8c63226a30246bf8e87188a2cfa66dc94b1b123da432180a118a6246446c885b1eae43f488788e91c1e39ec69c8c4d1cde34ec3258fa710fa382c4728e4f1cba349c4cb8e590fca3f4c7868c8f109e218c6fe8c2f22b23f748b1908b0f66274432a8cdb024e3d3c56d8ee518c63a3c89a8c091afe196c7438d93163e021404581e103ca078c0f38d231d8638547248c2d186240ec1b48e9b20de43e46f8825721c200c47e24e9b83c23b0c65a81e31842028474d832121123bec5b1816702d633cc6c2865318de128c61f8bc70a393a6e05081011f0a042c74d8c6f0ca630fc8bd503b9b123da432180a10caa0e0c1c2903b18ae0d147f48f0f1f92330c8bdc4a30a3a2f3474e4cdb9b02359c66d4ddf8c8e193484586d70b3a3624323864d1ece19542cf8ddf011245ec7ce8f690c86028401a90db20ba04046a18b810c962c846318b3d0cb53f3663c900ca2f71b5c6c486470c9a02248bd8ddf1ece19542cc859b0b3e142c27d85fd1f9a37e470886530c96138c6c98eb70c9231e4714843120ee37ac80b8d0b0142190c18d8b02a02f01f480b8e249f9b196c3238fcd0ca938960348e250c8630847c94fcd999e3f328bdc0d90c99377e3238f670caa16746c4859b0dae167c2808ddf1f3a190c050803521b641740808d431702192c5ce8b2b18c6196c7e4917b19113f260c58fc8991332246c491631812377c32180350142138480d8c571e1e3a8432981590946154c75e8bcd0a39406e6c48c630cb6458c6448ee506fe0e0c1a3843b0c9a406c79f4fc99bf645ee06c864c9f270bcc7bd4b9f8c96191c5cf8f931b7d2e7e32586471ac215b41e48f4b173e0ddc7764fcd8a16192c2f5864d011203640c58fcd1d6e40d48bd81a51f920ad45fc51538c9a04b475a4b81824e19326fac12719f53d9e2ce8d890a121f9446c85990b361b5c2cf8f670c8602846fa8647110e159c17c90cb07062e041908d63219a04043258919173a3f4c7d383671916193406c812715b637748788c631afe10ec221908322a640c458d8e8f20192c6e6268c5511d234944a58d3b133a194c8368c7f1e1a323c880887d1c1623947308e7b1a7226544d78e13109e216c4318879193e23847318e5d1a4e264432d8d1f1bc2193406c84d51d6e022473f8e79185e2c6c2e385cd068a2b2c8688e83179a361c84d4b1b9bc2196c5ce8f3f01c22c6c61f913b18de086c0858b709637194c26a8b1b19c6172488d8acb14b23f7c7414df58b3a36242848f670c8637d432685610142166c36b859f0c8e0be4865838317020c846b18127219a04047a78ddd0c962f142f58d7f0876110c26a91531a1242b41f983f5011604f46c684310b8e0d143248f851d3645443294d8d9a12135432180a102022e74866864b1e7e3e1474d86530aa6363274dc65b202633cc0858cf903b2077474d4d8d87ea0fcc68486430142363481883f507e60d941af8643222a3b1461f82d920462f9432f8d411d4230645838d729beb19342b0859d0142362428486d70b3e022403490db219a049c32586471bba0be41c18443215a454a82bc9c5195a296482b8df5044a2672856cd090c9a3acc2b085090dae42b4631865b1a123acc36b8561215a37747a7859b16aa10ec22083611b26403632484311e7d2d563238d8905f214247ed86c30705328e7058ca311123e9c43c4d119af640227a1c653034e08a47b24fb189b60c6c7d84d9d8c9236747a18d1116aa403269bcd370c89309642d8862a0a70c74190831b20a53bce21890c297c72f8c32d8d6d1afe069c3298efd04fa04c47798cf917ae02241cc8d091b02387c093864b0c8e30945a2828716a6302c07086450136367484a90bf187e460c7b8842d21a70c840804b458cb6342413e81311de633e468a8b4521a5309668481a70ca63bf46128b43209e09c46a6864501463f0c89d8edb1db218fc8948553017e406430a8c970b9a16f41a88bbd20e23db46808bd302023b245f3cd2b1f052f8e32d8d6d1afe3bf413e81311de633e45eb80890732)) (q (ReplayFast.packedGroup 6 0x37f461989971cb23f74709894b185e264c42d8d231c2a39246168d1f177e45644e48e750c1e2b6c30686551bc244f47c2838905e6190c6608e83159617342e58c169983190c89a8f7319823edc6048cf30ca626742718e6c9f0b37843248d1f0a02296427d89d10caa0c8418d837d1a023e143218c3b19823a0c565827d170a088c5f1828ea27b37843238ddf0c9a4334324859d1b26022c0428f6713a2362466d850114b223cc46c88870fca1ecc2cd84fb226a321c6478f572202443c4748e0f0b3e38ec62989191cf6192c7d3887d1c1623947278e5d186a313472f8c2b109e3f4c7438b1f10ca37f461989971cb23f74709894b185e264c42d8d231c2a39246168d1f177e45644e48e750c1e2b6c30685fd0caa44f4190831b1a02040432184d519823e0c74183d515961734781513d9bc2191c6ef864d1a3e433447988870c9216742cf8e3b18a623646c487e50f66166c66d84fb226a321c6478f57109e192c7e98e87163e21946fe894b185e24647d3885b1a4638547248c2d1862440488788e91c1e39ec43e8e0b11ca393c72e8c3518663f748ac89c9189a397c61589971cb2384c3078adb0c1a17f4280850b1ece19542cc838905e60f741ec864303162e5c7738ee9227a3bbc1dd8da9188e07c463a8efd170e2e3478183591c7a173461f8d3115963b6482b8e829fef3d9c4e890cd11e6167446c88871b121f946ef87b30b36336c27d9135190e323c3248f572202443c4748e0f0b3e191c3268e3b18a6246473d864b1f4e21f470588e51c9e397461a884f1fa63a1c58f88651bfa30cc7ee894b185e45644e48e751326313472f8c2b132e3964709860f15b6140452c860d0bfa19542cc86d706ee0dd4645836506c20d7c7fb84391dd63bb442d8ba51a4638547248c2d1cce347c6c98df1177e021404583f519822dbc6f08bcf1d06117c5658f070b9a42a462e8f21215638ac6c54b6f8c8e0ddc21c8eeb07ea2e9464584d506ea18943118b6f06b23c845e98f6b1ab1399e56d865b187a3cc45df8e6707ea444c2c68db09ccf2aac7888acb1d06399c78a8fe1075a3cbc3214f11a056413c1118f109fef377c86686490b3a167c323864d1c76314c3258d890b36322c26a836119b60dd41bb8f6713a223cc46c88870fca1ecc27d9135190e323c7ab9101221e23a470789191cf63e9c43e8e0b11ca393c72e8c35109e3f4c7438b1f10ca37f46198fdd129630bc8ac89c91cea264c6268e5f1856265c72c8e130c1e2b6c2808a590c1a17f432a85990dae3fdc76a8eeb1dda3d2c63a84111e0a3c24785913d22662db432d8bf91b7e2e7c5e38b7b1f592db64a58fa70c92193468f81311b2637c4042808b07e60fd45b68d5921723034614856f1d9a42545d686331bc142e624390b89fef16746c490cd0c92167c3238ddf0c9a38ec629864b0b36322c66d83751ece274447988d9110e1f943d984fb226a321c6478f572202443c4748e0f123239ec7d3887d1c1623947278e5d186a213c7e98e87163e21946fe8c331fba252c6179159139239d44c98c4d1cbe30ac4cb8e591c26183c56d850114b217f432a85990dae0f2421e8ff71a3e04c46c98085011637c48058de110b642546918e771c2a39246168caf1596093411e822322c94256479864910b6348c70a8e49185a2efc6608e831596173413e8c5d212a43d26f8c64909aa43e40c58dfb016203846af83371c860d627fbc65b17f236fc7fb8bc71ab630fc6f8818b1a0d38ee2ce88d9110e36243f28ddf0f66166c66d84fb226a321c64790cd0c923d5c880910f11d231344798e0f1cbe213c3078adb0a02296430685fd0c8e19347b389d10caa166436b90a10142028c04d8f9b0c8638ec18d82f310fa252c1c48eed1c1634ec5d188e51c9e396c69c8e1f0c9624647e98c8b214a10e474384d5184e16ac87d8b1f1c6e3edc857843d1cba265443285cd1a4e216c72c8dfd15963f744c88d2318ee30bc4e38e1522b239d47248e77185a32bc5a08ff7155532be7b386551f6e336c3078adb0a0229646ef864713a2347c87c8f73201632ba857c64306360e243248e1f0c96322c8508bc316f60b5c78e8d59215e437c1ab8ec31b020cdc0758d76a19b336c6c484fb0c8e377c7b386550b3638a421890cd0142190c18d82f321860d6c8a28f2d071230fc3298187170543366ef84310b3a362466d8e290bfa13ec323864d1ece19542cc859b0dae167c8668efd09c613542dc86531a020d6c61f8c210246366c0828b9d17423b3a610c6530c96322c1c482251ec943362188e2909f60d5c6db907106420dd435b91191a0230fc08090cd204e190c65d8c211a862e7432583cf16422cac84f8d13180e196c6cc81c3167e3b3c725810d19f23f0c0694b3f9f1231ba66dc6471bbe19347b386550b3a36242cc859b0dae167c7b4864319b62cfc74790f11f32048c82983851e9e0d5c8618cdf0bd2387475a4f4f8caa3bf42718f63044a194a878cd891ed2190c050864d0cb643c41908c371e9e048c0968eb4a1e3193432d8d891ed2190c0508fcb020243340938b9d0c963d3c8b190f1176e135419985af1e7232fc7018d7f1a862c845c28d6d1e7e3b3c7918f890506034a747cb3f19b616743238d891bbe3da432180a10c9a166c36b859f0b8a456c1a8835306420ccc8668f4e967f336c2ce86471b12) (q (ReplayFast.packedGroup 6 0x36433880f1014603f4077864319ce1424734865520563acc5ac8f47073244148b883589b7b191c8458dbd0cb630cc091864b0bd6049c30986d718c544868908d2722b136f661981230c96196c2f58647027a088c06c850b0a1214047448dbd0caa194c74c902b1ef60de45c9837b173a371414581009b8b42840508e371b8a309c8524f7b9cd20364619813d0a02142c6de86531c56191c7448efd0cb6048c32585eb05163dec1bb82f31a26190c5ce80a102013d1e27d85071c5244dc7a34f7b89f6141c32585eb1ef6190c0508fe302022e746898cef17b13dee6c485eb06363dec1ac8cef8c6a33ba619cd890446036432d8647186603fc7e590a10c860bcc67385091cd219548298eb3208a3a648158b59073238dc1478635184e069c8b88653178637146c185cd1f29339e6c4864701b23acc1cc8f689867362406c8eb30732088c32d864719f630cc85080a10136190c18d8f6921320bcc8ab850709f61954816902b19c2339c71b8b5b1ec23ab45c48c09178e36bc76f8bc917aa0d626d7c65b0db63a446d786489867191c06c82231d3209c461986db1a1e19548158f3d19c130ce32380d904463a64138826f0b3e184c284865520563cf46704e999806159c74c4c2b84de414a61ac0d9014200d47454ca1993e32844448fa71a45434e3078cda9dd336243258c8b0b3e3ba427d85f1070a3e0c8694ee99b12192c6458d0118120d5c8198b870bfa3ba2629ccb71db1441677e828f04524412760d15b0bb139fe81686549abb387c6ae4c7f9b121f92887d0fd221e21f470588eb11ce398473d8d391926349469d8c7f11c2398c73f8ec09d6304a475851438d3e0ab43258c630cb53d660d18f58a26f0cb489b4e69811237060d68e889e97191c3258f4b07923bb41bb8ee6a2034404325859b0a121954306865b0bd6166436b839906e2370483883990a12195428084fb0a16192c32d85eb0b361b5c0c581ed172640d473491429b831914325865b206a30fc323865b0c963b9c5cf8d2b22e2168c0c58dc10bb5431663c90c4a20303643224d9b8246366c3388dfe9fd3191c6ef864d1fd24334479859d11b2221c6c487e50f66166c66d84fb226a321c64786491eae440488788e91c1e167c71d8c53123239ec3258fa710fa382c4728e4f1cba30d46268e5f1856213c7e98e87163e21946fe8c33132e39647ee885b1a4638547248e73132637c432485fd09f6166c2dc85bb06ae2f548178621182d37c686686491bbe19340988fe91c76336c27d8f670caa166c2cf8df118123fdc87c90311e5e390c6eb86531b3a138c8404df19c7643346ef8f670caa3fdc6f84fe9a19a19242ce859f0c8e193471d8c530c96336c2fe84fb1ece19542cc832106ea34040808fe91f0634ac2d590fb1fee062c6fd50fba19a23cc44386490b3a167c3238ddf0c9a38ec62988d91b121f943d9859b19b613ec89a8c87191e3d5c427864b1fa63a1c58f88651bfa24648808fa710fa382c4728e4f1cba30cc68085990bfa0dd419081011f0634ac87d8991062e443c4748e0f1cf630d46268e5f1856265c72c8fdd1c26183c56d850114b23d9c4e886550dae196c798894b185e45644e48e750792196c78a8c3d1a5643ec7d3885b1a4638547248c2d186239f45df89c51ac22aac78890ce9ac30f2432d8f15187a34ac2d58fbf1ac22f345e88ec9017e31bc8098e03133a17347d28acb227d3fde86688f3110e19242ce859f0c8e377c3268e3b18a623646c487e50f66166c66d84fb226a321c6478f57109e192c7e98e87163e21946fe891922023e9c43e8e0b11ca393c72e8c33129630bc8ac885b1a4638547248c2d186227147fb91570c863d9c4e8910f11d2383c73d8c351fba272473a8c4d1cbe30ac4cb8e591c26183c56d850114b219542cc8d93010a022c89e8c4f19762b2c66083211fd533066c4864722ae190c866864919b6142c7b386550712315c6608efd09c6194c0c38b471985330666d860f15b6166c2ce88d91b121f947b3865513a2221c6ef84fb0a022964866864911e638ec2cf86470c9a314c48c864b1fa63e9c4a587b3226a321c6478f57109e3a1c58f88651bfa30bc880887d1c1623947278e5d1866264c88788e91c1e39ec61a8fdd22b2272473a885b1a4638547248c2d1a3e313472f8c2b132e39647098bbf1b260214045915719823a0c8938e05071244f46278c31138a395c321860d0bfa142c2cc86d71b522e5c6b090311fd6165c89c8653093e26144c18ff5090a11542298d549b5336241c482ef05e2313c68f8c3122ae190c3248c530c96274432a83f307ae3b9c7c18455020236a40378de304fe42247c68e55137e30e48358c6120622974329899d1c1a37cc52d8e7d2295378e32481310caa35dc6f183592276062c7978e43212e09845b482c099774334324827d0b9617343238ddf0c9a04c42ce859f1c76314c3258cdb0c1a17f46c484fb1ece19542cc859b19764354728865320e60c8468081011f063e0469586250c4611ec7638ec9017e351a839c64907120d5c1eb8de320e544f63238ddf0c9a4334324859d1b26022c0428f6713a2362466d850114b223cc46c88870fca1ecc2cd84fb226a321c6478f572202443c4748e0f0b3e38ec62989191cf6192c7d3887d1c1623947278e5d186a313472f8c2b109e3f4c7438b1f10ca) (ReplayFast.packedGroup 6 0x428c28585090bfa2fcc32a8e3320e2062c8b88e4d1d8141de8c283990c8a10c430a86190a160dc42cc8bf31ff641dc8388bf7078230fc6a985da9cbf17ac31a864d1cbe0e641cb864501b2428c7598eb70246191c8458e4518c6377415a850b2211397e72f86350c9a17ac2188e39186e0d5c71490330b36186c84586469c73193472f843106360c5c3218e391a663104838864501b2380c0508e8b22b6301271cc6350636190c18e83210c9a17ac1be8e3918c6186c093859f1f96191271cc64d2116191a72fc6350bd63bf427184db09aa2c2427086531cbe38e40f8904117264004601909d1e32191271cce5f09aa136c64586350bd6169c2188e391eba3c9428d831706562d641ad8b791d9538e631a85eb08a2169c71c8e5f1752076426a84db1916138c3298efd0562396c5ac903309f63cb43238c1b22ae33246258da50c86300c8a4859f1f41396e72f863509c6194c58484d50bd62e4c8008c030b12099a800cd011a660c5c7898cc90c8d2e4e32680d90c892ea672f86350c9a138426d8b091dfa169c0f58f9722c63c945d44e5f8c6a193427084d509b6322c5848efd0bd6169c218839907260e54361833f03d63b2c5d4cf5d056a3adc06c86449d9711447928519080e3b2c2278ba908553286326864501b2328432d8e5f0862169c5c986351b8e089411190009cbf191432680d90732428c75981230c8e422c722c65b0bd60e6421886351f4218542858bf3220132863228ca10176193406c81311d6e0e6472286470142190c18d8c371ef53916326864501b2404c69486530062138c7228642994319344a58fd31e1a323c6248ca1109e37343d98e87184a21fc8858ca311d6324c58f885b19fa239c7308e5f1a76191406c88f11c9e396c69c8dc50b3e355c48c8e5d1a4e3f744cb8e5919361a6c07d80f315b6191c44388d9220a2bf47d3908b1bfa2b2c6e382251a4631948948c2f0ca6385452c899309c6392468f8c05185a441a64dc64d0c8a036475983991936088c5c94c9b886219343228dc50b3e036475a8c791d660e645c98dc7044a194c271917d1936391479a8643006202846378ff115fe030c70c8c731da6340462b91789aaf355c3264dc58c9a191406c8dc5025a048c75a4dc591e237141cb8d1f14b20e644a58fd31e1a323c6248ca1109e37343d98e87184a21fc8858ca311d62c7c42d8cfd11ce39844788e4f1cb634e448c8e5d1a4e3f746498e5f1a76265c72c8e130c9a191406c90a31d663adc63c8647110e3e9c8458d231c2a238c7408e79185e45644e4917f11b239246168c311a7a2bf485080a10146026c7cd8de90c863454132826d05e638cc2c98eed0b3242946138dcf087e38dc6ee90669b9f166c3268c790d8610c470c8dcf20fe36cc0618f609a7b2b6c06c8dc7044a088c3298acb09c6301469e90f2a2ff1934323908b15b6191406c83fd0b3a03d47388e331b2a2f848828afd198a3784565822522fe3a0a6e2c9191b8a371c6198645044a194c2718c051c8a190c0188b1716262c545878c9d133a084c10d8acb12963f4c7868c8f189232844278dcd0f663a1c612887f2216328c4758b1f10b633f44738e611c9e396c69c8e5d1a4e3f746498e5f1a76265c72c8e130c9a036458880a118de2bfc5828dd91bee260c83c89911cd626ac47189c91d0239e4617898d134e271465690bb15b6191c4438fe91c6634bc7d4906f185a190473e9004a177190c050812721c60a448298647054e432c61b850b208242ec32a859b1dba3a4a6e2c64d0c8a03645c9c64515fa0284321831b186e191c7bdcf6922ae141c6454afd9db62bf476c4c338c8a191c88280a10c863da4179831b186e3dfa882c6450c9a088c06c90c715fa3b6a650c847108a030c32250f38cb6378468f90f29e63347c798865aa127424c3244cfd99fa3282664c2f90caa33241228c4a99332c7c64c4fb18c8a036471f510f9b8e191406c8deea0c7192c1b3906299e32e446784c359b02196a7c3c2f30c853a661ec84431d1145b62cf841523022e748b64d578246355a842d0850c8e03641118e991f0e414c0938cdb0c213e1e323908501b2088c74c90cb0caa411466d8610a10b0e6406c8eb70732191c06c82231d32421409681310c96192485186112032172c7c381ad034e194c71591850b9a36d48384f878c22172c096864b203204c4324822301b2191c14782a9230a17341328ce119ba063c3298f870c8638ac6da8c3520e142161cc864701b2088c74c865b01b2428c7598c63210931fe63f910e9b1336247d8508798fe421a8abcd8922ad3cd66c48f34a2f336248bc4d659b1235928b1cd8922c542666c49098a29b36248a650479b12411a699cd891a652f0e6c48bc2963f31fc58f4c8d98fe3232647cc7f191d432e6c490ca9fb736247ed50d79b12435a820cd89208141266c490489fb336247ec4d359b1234d27bfcd891efd40ce6c490329e8f36241bf4d6b9b1235aa7b4cd891ed134fe63f8d3e9a5f31fc6974e6b98fe39aa7accd8907093a266c4838096b336241c44ddb9b120dfa815d02b0cb6088c06c90450c8e3a6431a861118c6336c32583990d3e376a815cd8901b2088c32d8dbd19ce142c2848e690a0e19548278ce12056062c5ac8123027a192c7448f591e2219242d38f351eb92d6611181051e763b6a673c3210446)))) (q (q (ReplayFast.packedGroup 6 0x174c84c505ba116416a738c12718553b9631c8ee49c6338c473886451bca32c404490771c5939c632286491ce20e646698e910c8e03641118e1f0c96314c321915707623da41b38de91ba12f862b18f9a9ba33a4411180d9063a191c2ce843318ba45c46e88d7a98a70c74050843318a539c67188de50c893c4632280d91e21334e71880891bca1912718c59d024e42d4091864b01f63a4432385d50c6a196c32280d920d20c7483b83fd1c6210626ddc6351b753a4621986451d220e6466980d91d6d334e1cc86450c8e167466990a32169334e669864b18f218d432d81310c9241dc73883fd06822f846004e918c8a0c7432390cb0caa3a4485083b10826190c65b8eab18f2334c5f08cc517ea18fc31a865b1aea062c6948d710262367c8478ed097eb192c18e859d216a2fd426d84d51c653aae18e86450c8e3a441d88643196e432c32a859d1d5642d409380d91d693aae32383b12142191431f86350cb635d40c58fb31bf603e47554e918c8a191c845859d01b23a4475a8eb70246049c07d80890c9642d46ca90771b753a4618e859d18f2334c3258e710c923a44098865b0c6a365c8048507229938ce8a68601206530d683b8635186a19227b1c653034e3d8a873c6c91dd942d684c864697bb2f747ac4c7d86420c740834f7f9efe376a72cce5918fa42d44ca4cf799162d6284cc64d213233dc32a8c9921ce38cc0c586451cd2192c7d0865b21f237ec7268d9f16fa19247cf8f511bae424c3298dc71996138c2f14b7d8c8a33dc32a90990c9a32645be90e71c66062c734864b1f42196c6fd8c1d0c3217bc308850b20ee37e470d86531dfa3202734c64519ee195464c90990c9a439c719818b0c2213ec0918e1f1aae333c75a8eb30c92196c71383990862177c6cb8d011ac9439e64c864d21ce39a43248bd70c3235fc6b681df2132196c13e8f9f19ee195432290931c6637ea600cc01198939a664c864d2132439c32d8d570c9618447349076a1cf193464c8611213233dc32a8fa10c96048c70f8eb319f619241cc8e2921ce194c6de8d4b19ba088411e864522e238847f7843106b536f632690991c65439e64c86111f42192c32690991c3e19240918eb30732355c67d8eb509f638cc3228c7922e2088c8738dbd0642339c8864c99a11619327eac64d02463f52731ce4f1cc623c44718f5719313c867908f5b1aa9426632280d90c993d8e32982291ec5411e17c90469cbf141c325865b0bd616f48808ce31b61416e2cf905b0db6184a738c3fd0b3a39c288ccd010b5e135421885dd0dae446280cc6130dae185287fd0ff0dae406283bc6470c8a41dc32680d90c7e397c32d90990d86437485080a10146026c3218de91a2a37ec17982650caa08946a88652a1bb41dc36b864d2116191484c8399214643fc06c8e5f0cb643748a086c31aae18fc2188dcd05e63cfc28583710a12141c71485f917e6409c32a907f1bce41c468983d1031637ec87c915f0ca630fc5ce8b291de93cfe32686d70732437436184310c263a242f783610882110c79f8bff223e3a4c7d184730b5a3fb26e6d0770dae1934845864521320e6485190ff1296036472f865b1aae24643d98dcd190e323c6248fd31d0e3234612887f2216328c4758641228223c47078e7b1a72324c6928d3b1f4e21e44438c9f11ce393c72e8d27132e39647ee8eb7026e04d456d90dd0d86347c79a8a590c7e2aac650885b1a3a378421886432062194c271916920e22f2c7148db522c2184c63790c9204211a432a89d10bde00cc8418dfb1b3e3f148438c1d21de271c7208c0d1a5e39ac73a8e6518da30b447189911d0245528b4c64501b2190c8188653086230fc8ad917122fa31bc28491690ca931be63786432062194c27190ff0c8a184c2f78fdb2042436487586549fb710c4645907f1fb6459c5af5099a0ee1934845864501b21b5c31f8e5f0cb610c484c8ff1024e444418d831f0c862fb4818865309c641c48ad91710bba36dc87fc4fb21fd444672f865b0c8a41dc31f864d01b2426479a84312221426685080a10136190c6f48dfb0636426432a4ff1a0ee193472f865b0c8a3ecc63c907b1e6a036431f84311fe238646b59111986e432c7bd8655031637ec6b291111d5535ae18b831f1e7d41de32686472116191432690771cbe196c2188d6b229e458c30a861b1ed2049c2cf859b0c8645b47d990531c3244aa8a7c0d90a1213ec32a818b229e049c30782451f6635ec8168e4d1a423bf47c4514f8c32453c2e290cca29f38a428384fb0862430c838831b0c863fa4050915a9ad71914326907701b2397c32d84310bde17c46b585090a0e18042fe86551c66062c6fd90f91b3e393460e914f0ca6138c6db8b309ad717c4322864d20ee03646b58f690c8640c432984e31d82049c2ff8f891c5630ac7b84f898862177c2ec8db722b62ec2760ccdb0c2141de322864d01b2397c32d894b10b610c43d98dcd190e323c6248fd31d0e3234612887f2216324c65188eb07320e5c52c8d5721463adc8a0891918f223c46928647110e383c69d8fa7211639ec43c9185203234e464f8db520fe239c7278e5d1a4e3f744cb8e591c2641dc2f78ec10c2216742cc88d921063e246fe8b1f185e348c8ac8e15139239246168c311a7a3b6c6a480a1187e190c83882f309aa3f62760c0d90c8e) (q (ReplayFast.packedGroup 6 0x19340938cb10ba617545f08d090b263acc326864522e239c45ba4be1996217542e990990c9a191473890a317c22dd2658c645213219340938e71214603641118cb1011231e45ed864b1aba3d9483b8f430b863f04326865b0bd636fc676858d208a45c432a8bc721ad3d9677e84e309aa136c7b28cf69e8742646ae8f430c9a428c7388ccb16ea16448b84bdb8c9a428c04480d91aae387c5ed4d5da132428c3268e711aba41245f08b74a09342643268e71216e428c044822301b2049c1378efd09c6135426d8f650ca6412466b90a9198d35767a190990c9a39c40938cb118f2428c044822301b210c46ae85c30c92192c6c0865b0bd633b45f08bc721ae1954688904497c330fc8b88be1218d332e11190990c9a03648518e7104de17945ba8ccb1c563aa27a1d0990c9a036486950998c9a42647a18c0122e1430e1ab90c31c522f7480c4f438c9a3d0c8a0864b0b92048c3228de501b20e6486651418c9a3d0c83b86452282300484c834b1bbd450684c91710c9942663268f432132450483b864aa283450471690710c9a39fc6e8865b1aae03643224e7f8c9a048c7a18e2d2282167c2cd8db50c8a39fc8298cb716ea353c32d5099a132421432283971bbd421632690990b3e1b5c84285630c9a02240d68dc10c8a03641118de51d6e0a3c8a18f4d03d637bc32990650c8542160449084a133193404481ad213230046e886410cb6370432280d904463ae46f786530c8641946358cd8a10b370484286449e873d0c3248de921323a242cf90431f0e387c3068d091f3619126f4d1411e8637a431f86350cb635fc3224de98c923bf40d381ad0516194c3268de90c8a3f541cc835105ba190c6cd8dbb1d1145062ea85cd21313d0e324864b0c9a3d0c14591410cb6374431a85eb0b3a16642cd908b18c637747728655220231e45cf902b0c894406325864d035a3bf432d8dd10b9a18d4142908b18c644040d38653051a0a2c3228c5d01b234da62ec65b0c6a17ac6ee865518c637442e6859b0b321934718907118ba2dfc1a88ce317623e0c789905301d63efc78851419e86069c329828b0c9a192471891410c8a41a406c90990b9a172482751418c92450406c86449e8719143248f4304fa35fc600859f04460a3a827ccdb1fd2190c16e8c5d22ad35fe3268649026209f406c82231afe1954827909719c135fe324827d04460a3c2cf8dd11cfe04c428490191afe417c65e4e7f9806158c2b38e7e9e87193432d8dd10c6a167c7a1860d0ac642127a1c65b1ba216742e585cd0b32167c32585eb0c6a19347188c631bba19547a18f3318ba3d8c8808e5f16b2455c190864301b202846728be702013d8e325865b0c6a318c0448dc098bb0dd41b88ddf18b93cce325864d0cb63d0c31a85eb18c637442e585bd0b9a166c79991011ec645c41af836506ea3c746458bb71b622dac5f88b7b1d193cce32680891b813d8e325864d0cb618d42f58ddd0caa318c6e885cb0b9a44048ab864301b238ac7b14f438c9618d46318dd10b96173432682f31e860dec1be86431bbe02841a882e3218d306e3258c1b06c22cf47fd8f330ca93a4e2838e92a1ff192c87f8649086242d48c28fe71bbe16647fd836106e2403422090189d2716842348e9297630d445d88c41226e35da5a3c645168e37ea5edc64901b2049c62990a31ce2196c5ed8f8116b12f6e324865b0b4e03640938eb518f2314c7388bdb1eb238ac32990ab203e190a855ce71024e036462986491d6a31e432d85a717b63d6417982d721560b6c8508ddb0c963d1c1af83650c022eac6df8ced1d5e2e9c6784ddb9ce2049c13780d918a6192475a8c790cb6169c5ed8f592156026c05190a105b60b5c1798e2b0ca603640938eb518f2376c3008dbf18be2e447768eb11ff12e466768b9116ee2eaa7accf710bae31726edcccd02460e648298dda9f030e64179864301423e047ac8c2b20b6358a7c0c37d073203647a18e2b09c63dc2758ceed0b1e3aba823c18f03163a7432a8bd3208d4026280908b201140ce0f38262a08f411c68090d69a23158c6884fb3863630dc7bd4dff9bea193269ac2f31a69435e17c90d69767422c87f4e319c6219325dbcbb70cb538c67188bb29f0f19346cd8f870c9a048c7ea8dff07320c846ed4bb38c9a2ecc325812902463ecc3224cb789f618d42f48614976f168c2b98db097672ecc32390ff211619325d9c64d024e2ecc1cc8eb301b219125d9cbb3176e32dc27d9032996f191c1b38cb71d62455c3214cb78c9a049c65b865b0bea0d9c7c08d6701b21912758c3210c9a049c08380a10c8932de3268cb70246037c75883992162190c5d98bb709f640cc63e80a10c893ac632681231d6132de3238cb7193243fa65bc647196e19345d98bb7024e3f5c1cc90b10c8613ec2f88d3320660f6c19084fb0c9a049c611864501423f2c6e98d1b053609fc6bc86350c3542c6323836722ad32de2f883670c8e3e0c773864d02622ecc5db84fb196e049c75a90b1206641348459038996f191c326908b21fd300631f90b49ba318d485a4de986360c746cd86429d13167485a504786ce411a6bcc65b026235e2823c2f9176e2eec67a8bb3208e1b0c7444f8f8636190c6808317063e049c19086451ce2028408384d5201a16940848f8f0bc5314e1cc8eb299a7422c3094e2d8b96) (ReplayFast.packedGroup 6 0x422c618865b0dae17f42cc859b173e333c67d822520623b647b28643187e0bcc8ab8f7b06b2337c21c85a51b623d248734c31999a191c67d90cb13a2252c322864d01b2454c70f90990c96221c74888d9199e41dc479885b1eae1ecc837859b1c6244d4648884f10c637f4617891921fa3e9c43e8e0b11ca3f4c7438b1f19fa398c72e8d2722b2348c70a8e49185a30c44e28e5718aa23a47078e7b1a723f744e48e75132631347378d3b1cb2336c28586550316422c56d8a591596347468f8d932246021404590f91fd2089481890131db22bf47b28643016e30fc7bd8fc506b226fc7b98e5517a641ac741898518c2449c73e8a5d1c0a30e47068a5b1d0a382469f899f18f6057c0ae8f551b0a2c2c5838ea29fd3036466d859b0ca6138c2a98e9f1fd2190c8ab82dd1ef644cc1af8bd917a644b4859859519aa44c287cc64d0262191406c8ccf1c3e192c83b8e3120de166c666864719f6432c32a818b21f2367c5a38dd71c863674329913709c60d62837cccf22a633343238cfb219619540c5864d21323a4446c8c4d14b2191406c894b10b63744600906f0cb643e46cf8dfb1aae347c7c5864b123243f47e98fa7176641dc881887d1e1a221c32488f311d2382c64780b102622d1c72180e11cde383c472884f1abe2cdc3298d3b1cf6393c43184e31a7239746fe83591cb2349c617913700ea3b848724ccfa2a633343238cfb219619540c5864d21323a4446c8c4d14b2191406c894b10b6333c0448e3f0c96246475b8653133a3f4c7d388871bbe3c3462a8dd1180241bc64788e90cb643e46cf8dfb192a34940988d1f167a3e2c43e8d3b11e2018c4278e0b1c1e457443188e51cf60bcc6fe8e4f1a723dfc6178e5d1cb241b48904cfb8c9a33ec091864b0c8e42640938bb30c8a333406c831b0c8639840448ddf221e3adc6e891191f82196a730c6450c9a036418d8643206226744a58cfb0246246484c91531d22236432388870c963e9c62a88e910b63f4c7868c8f192a21f470588e51cc239ec69c812717663404329906d132a26bc18f9135062e3cc456d832114b2333456587b320ee3a1c32488f3191a3d5c7278863163e39746fe8cfd1a46349c6178c7f1c2a45644c68e491392269c61689c5164639f4656901d1956394c6308a5f14ba41bc2cf8f6719b61664080865506ea17f47978f83230e0f241e78f371fd141be56d8acb1ba230048374cfb8642193484c8e910c8a036467d80ff0b3e0c6c32190310ca633fc3258b9d186a42d25cec3210c8a193406c8cfb0636190c818865319fe192c5ce865b1b0241dc3244b9d8c8a0c8432690991d2203fc06c831b0c8640c43298cff0b3e041c5ce8eb518f2418c31a8f8e99ff191432680d92132138c74880ff0b3e041c5ce8eb518f2387c6ab8e2719fe19246d1865b0bba3744674854f04ee430476d4bbb862e2eec5da8ccd0c8a193406c8ef3086236d4271835b1c8e194a8a9c5010c8e454c322864d01b243343248ccd2146387c325812720f6402432d51538c8a193466680d919b5428e06c85010c82336c85a50cd8c8a333432680d9219a14043208cdb2169433632690cd0246191484c80d92146454c75a865b09c2300c63480a10c862cb432982250c7a19347138e35031a40cc2ff826d0afa370a596cccf165931a627090990c8a193406c90cd0246454c32d8ccd199e31a2601c4e10c8a193406c90cd0246454c32d90a3199a4264601824520a2195427f8fb11f6a190c04480a118d13ec611d84e10c8a193406c90cd0246454c32d90a3199a194c7d8809b1c6e2d3461f803d1fde3dc27d8cccd2132191432680d91f6231a271bc653031a19141128e37018e2d740f28ee2a19b192c66690cd201e0c6c61b8d350c8d403e666864d0c8a403c09386411bbe42d2807c64d0c8a036467d50cd8c9643343214c698c7a31a4807915b0b3e358c7b850cda132191432680d9014240c432984dd199a190483b910f219a3ea2666c3990c8a428c84c864d199a03646ab864b1d6e04c432490770c8e2ecc8458c79072e1b0c1a6834f1c022f7c2cc8c01216a3ae4329854f0bba45f4749907f1916302420d8d131de2306c2fc8e989c030e6432290a30c9a333406c8d570c963adc098864920ee0d041a68647176631e47008ed720fe3ff42d6859b202a334a700c3990c8a428c84c864d199a03646ab864b1d6e04c43249077069e0d34323908b18f2380432990ff0dae3c9c7fd836f06e242943098b95202938061cc86450c9a333406c8d570c963adc098864920ee08947d8803d1c023522666c3990c8a193406c8ccd0c8e192c3228ce1044a194c32d83992132193406c90a31d5e40d46e886550c6a166c84585eb0b32318c772850b06e22fe47738b8f1f2e062c1e683cf1a563bf40f685a317f63cac7928dbf067a0d247f983951736303c5d54ce18c8e196c1cc86450c9a03648518ce11ba218d484585991962192c63190350bd60dc47a58ee71ab6320c6954cb1873233343264ce18c8e0e64322864d01b2428c8458ccd0cb637442cc859b0c6a192c63185eb0a1240d432a8b9f19c13abe322864d01b2428c666864b0c6a422c2848c6299a7141c6694c53854a314c86550098c724022772c5eb1dc9439e32390e71d5d426684c86469ef3193431a8c351ef1426684c8cb10732428c3224cb1a132))) (q (ReplayFast.packedGroup 5 0x36470f864b216e049c6c0865b1bfe3ad432a818b208a08943298f5f05ba190c8b78f791a213d7e322864d01b2191c667812718f2192470f864b1b02196c6668cfb2132167c6ff8f5f1c623ad48628358a08b411431d8d109a5342642cf8ccd19f6191c66786450c9a036463c86491c3e192c6ff8f5f024e360432d8e311d6a34a461f8359218b422c7bc85eb0c36141c8625099999a33ec3238ccf0c8a193406c8c790c92387c32590b7213237fc7af81271b02196c75a8e9101fe041468b912f01c23b6c6948dc70426086c61f90e306b20a9c82390d31ef234446d64c798c9a191406c8ccf024e3ad463c8dff19f6191c84c8e91199a30dc2188bbb20ee192c7138d451ee2138c5848653044a40c48098cc91e32411413286430476090432a8b671e7a3b4479d8cf523022ccc14c8d889ee3193432280d92132333467d8ccf1bfe41dc3258d570cb63dc48ad8c049ebf138c7af8f649a8b1914667864d01b237fc84c843119f6333461b86471aae196c6a28653044a332476c8c3f22f20d6a667ccfb0c8e193484c8e910c8a333406c90cb211619540c58ccf20de167c2cd8cdb0c9241dc218864b2186048c6b28eb523022eec8748fcc99b741bc2cc86d70b361934323908b0c8a333406c8e1f0c96336c2fe8c310cb6454c5cf8c3d2069454e6188ccd0c8e33ec86589d11296191432680d922a6387c48c90991d22236432588871f4e31544748ccf20ee23cc7078e7b1a72216c7ab90fd10fa382c472906f0b3638c489a87b31fa63a1c648884f10c62c7c67e8e631cba349c7ee8dfd185e45644e48e75189a39bc69d8e591c26336c2fe86d70caa062c56d8a5915962aac73b8e431682375c89b83590d8e0d6a89bd137218a36725a0c21b0486098a73bce77168130f63269153011642645658adb186230f4741865b199a191c67d90cb13a2252c32280d91c3e246474888d90c96221c7d38c5511d2333c83b88f31c1e39ec69c885b1eae43f443e8e0b11ca41bc2cd8e31226a1ecc7e98e871922213c4318b1f19fa398c72e8d271fba37f46179159139239d46268e6f1a76396470989931a4638547248c2d19b6142c32a818b14b2313c8ab865309c63a7c1ac8c3f1c860b746948fb71cee08f432180b7017632146d58e5502de3c7a74fd0990ca6154c322864d01b2387c3258c310cb63334837864719b6422c36b85fd0b32166c5cf845508a638c46678cfb1d223a7c72183431852412c7748f2b17d53a7e3298e9f0aa6196c32585990dae166c1a885bb178e3c4c67b8b8705de3c848538f2921652f1e5e38bd31b62162c74e51578c8a193406c8e1f199a41bc323864b19b6) (q (ReplayFast.packedGroup 3 0x190c17990cb0caa062c6ab865b21a637448458e3b1f36377c6e385c70b222f0c61f8b50a1a7432c32a818b0c8a33ec32380a10c86028c04d90a10c9a333406c81bd048a0c6c869908b1ed235ec78c8dcb0ca60b747524d57a19619540c5864519f6028432186470c9a333406c8d571c9a192c6fa8c01024e41ec7d986489803193432280d91aae192c8658655031633ec72686470142190c17990a1199a300484585991c76151c8524df58c9a37d46ef8c00a197191467d80a1199a191c321831b219533ee326864501b2191c67d8ccf2132314c63c86490c8a34a405e8ccf0162438c84c82770b3e333467d86470c9a) (ReplayFast.packedGroup 0 0x3334322864d01b233ec85080a10c8e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2200000000000001100001002200000100020002000000000120100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2200000000000001100001002200000100020002000000000120100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2200000000000001100001002200000100020002000000000120100000000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 53, 56, 97, 113, 128, 153, 157, 168, 188, 192, 249, 253] 0x2200000000000001100001002200000100020002000000000120100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 96 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 31) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 31 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 124 ≠ false
    have hv : Q7.OrbitH7.ext p d 124 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
