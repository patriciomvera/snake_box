import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1f23a4728a9)) (.fork (leaf 0xe21a433849) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0xdf5b736c)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xde1ac33863)) (.fork (leaf 0x15226444809) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x110e1a268)) (leaf 0x19e31c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x87)) (.fork (leaf 0x1e61dc39853) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x12e82c)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0xc2d7e23c)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x129e4c276)) (leaf 0x1ba36c6a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0xda1ac3282d) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xea5cd252)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xb1d5c2b6)) (leaf 0x3485909a12c25049812)) (.fork (.fork (leaf 0xe214426811) (leaf 0x11b62f26e)) (leaf 0x3d86c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x13a2540e815)) (.fork (leaf 0x1ee1dc39837) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x103145) (leaf 0x1318b2)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xd1d9c244)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x137e6827e)) (leaf 0x1d2394718c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(prev h 13 4 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 27 5 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(inc h 5 3 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 34 6 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(inc h 16 5 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(prev h 0 4 (by decide))⟩,(low h 73 [74, 75, 77, 89, 105, 9] (by decide))⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 30 5 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(pinD h 24 1 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(inc h 9 5 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 38 6 (by decide))⟩,(up h 114 [113, 116, 98] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ee3d479873)) (.fork (leaf 0xf61bc35863) (leaf 0x14968b288))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xe45c1380)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x17a2ec568ab)) (leaf 0x19e2444788b)) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x115623444)) (leaf 0x1ba3646a855)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0xfa1d439855) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xff5f73ec)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0xc9d8c240)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x13e8cc)) (leaf 0x1be35c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0xfe1bc3582f) (leaf 0x159eac292))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xf1ddc256)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xb9d6c236)) (leaf 0x1ae27c4c897)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x12363f272)) (leaf 0x1b23544c859)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0xf61ac1d82b)) (.fork (leaf 0x104a07) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xd214424809) (leaf 0x10ae0e41a)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xd95ab248)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x13d673282)) (leaf 0x3b8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(prev h 14 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 71 [72, 69, 103] (by decide))⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(prev h 28 7 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(prev h 22 5 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(inc h 7 3 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 18 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(inc h 2 6 (by decide))⟩,(up h 75 [76, 79, 107] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 32 7 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 25 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 11 6 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(inc h 40 3 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1d21c434865) (leaf 0x145e84506))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x12789e)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x2bd))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x11361f26a)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x73066)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1021041e821) (leaf 0xfcdf225c)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xc658523e)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x12de54278)) (leaf 0x1c237c6d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1f23dc798d7)) (.fork (leaf 0xe21bc35867) (leaf 0x148860))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xee5d5254)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xb5d64234)) (leaf 0x16a2744c895)) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x11f637270)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x7a0d416825)) (.fork (leaf 0x1021e434839) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x108e0a264)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xd5da4246)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x13a66d4d8)) (leaf 0x1de3a4738c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 28 3 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(filled h 50 (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(inc h 21 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(inc h 6 3 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 35 7 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 17 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(inc h 1 5 (by decide))⟩,(up h 74 [76, 78, 90] (by decide))⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 31 6 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 25 3 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(inc h 10 6 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 39 4 (by decide))⟩,(up h 115 [116, 119, 99] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xe75c7250)) (leaf 0x1ea2d44a835))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1ee39c6b8c7)) (leaf 0x14224447889)) (.fork (.fork (leaf 0xe21442784d) (leaf 0x11862926c)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x19222424809)) (.fork (leaf 0xea1942a835) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1025fd3f8)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xcdd94242)) (leaf 0x15629c51883)) (.fork (.fork (leaf 0xe619431843) (leaf 0x134e6227c)) (leaf 0x1ce39471863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x110a1f)) (.fork (leaf 0x1021c434831) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xf5de4258)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x11d88a)) (leaf 0x1b22644b889)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x126645274)) (leaf 0x3e86f0dc1b63484d05a)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0xba15426845)) (.fork (leaf 0x14622c41803) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x10de14426)) (leaf 0x1a233c658c7))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0xdc5b1360)) (leaf 0x1da2f4568a5)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1428d4)) (leaf 0x1e23a4738c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 15 6 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 72 [71, 68, 80] (by decide))⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 29 6 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 23 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 8 4 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 37 7 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 19 7 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 76 [75, 68, 108] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 33 6 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 26 6 (by decide))⟩,(up h 103 [104, 101, 99] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(prev h 12 5 (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1d21e434867) (leaf 0x144e82502))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xe05b9370)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x2023e440879)) (.fork (leaf 0x19623445883) (leaf 0x2b5))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x111e1c268)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x5702e)) (.fork (leaf 0x1e61ec39853) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xfb5ef3dc)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0xc4581300)) (leaf 0x1be2fc4f81f)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x12be50278)) (leaf 0x1ba36c4e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ea3cc5a875)) (.fork (leaf 0xda1ac2682d) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x12a8a4)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x11a804)) (leaf 0x16a2744a893)) (.fork (.fork (leaf 0xe615429813) (leaf 0x1388c0)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1021e43b869) (leaf 0x1518f2))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x106605262)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x123896)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x140850)) (leaf 0x3d0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(prev h 13 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(inc h 27 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(prev h 21 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(prev h 5 6 (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 35 3 (by decide))⟩,(up h 110 [109, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 74 [73, 78, 90] (by decide))⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 31 1 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(inc h 24 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(pinD h 39 0 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1e638c59873)) (.fork (leaf 0xf61ac2582b) (leaf 0x14585a))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xe65c5250)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ee3cc5b8b3)) (leaf 0x31c2b84f09011e2284300e)) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x11762726c)) (leaf 0x1ba35462855)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x18620c21803)) (.fork (leaf 0x1ea1d439865) (leaf 0x14e86c))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x130830)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xcbd9031e)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x133e6027c)) (leaf 0x2023846e8d9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1ee39c5b877)) (.fork (leaf 0x108a0f) (leaf 0x14a864))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xf3de0258)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xbcd722e2)) (leaf 0x1ae2dc4b893)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x125643274)) (leaf 0x1be3746d8cb)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xea1cc1a833)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x10ce12422)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0xdb5af24a)) (leaf 0x15a2ac5282d)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x13ee76282)) (leaf 0x1f23a4738e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(inc h 15 4 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(low h 71 [72, 69, 67, 79, 87, 7] (by decide))⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(inc h 29 4 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(prev h 7 7 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 37 5 (by decide))⟩,(up h 112 [110, 108, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 19 3 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(prev h 3 5 (by decide))⟩,(up h 75 [73, 91, 107] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 33 4 (by decide))⟩,(up h 109 [110, 111, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 26 4 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(inc h 12 3 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 40 6 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x2023c4778d1)) (.fork (leaf 0x1d21a432849) (leaf 0x1448d8))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xe35bf24e)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ee35c5b897)) (leaf 0x19a2b44e88d)) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x114621440)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x610a212422843084)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x9611421803) (leaf 0xfe5f525e)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0xc7d8830e)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0x1021842f821) (leaf 0x12fe5827a)) (leaf 0x1be36c6b85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1fe3dc798e7)) (.fork (leaf 0xde1ac3384f) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x12b8a6)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xb7d68236)) (leaf 0x1aa2744a815)) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x12163b272)) (leaf 0x1f23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x620bc1682b)) (.fork (leaf 0xfa1ec3583b) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xa212422809) (leaf 0x109e0c416)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x124898)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x13b66f4dc)) (leaf 0x1ce38c638a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(inc h 14 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 70 [78, 86, 102] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 28 5 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 22 3 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(prev h 6 6 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 36 4 (by decide))⟩,(up h 111 [109, 107, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(inc h 2 2 (by decide))⟩,(up h 74 [78, 106, 10] (by decide))⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 32 3 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 25 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 39 6 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1f23d4798e5)) (.fork (leaf 0xe21b435865) (leaf 0x14685c))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x129822)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ea3cc728e3)) (leaf 0x16228448889)) (.fork (.fork (leaf 0xe214426849) (leaf 0x13783e)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0xf21dc39837) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1035ff3fc)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x122814)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x136e6627e)) (leaf 0x1e639c718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x2023e470881)) (.fork (leaf 0xf61dc39853) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xf7de825a)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xc0d7a2f2)) (leaf 0x1ba2844e81d)) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0x13b8c6)) (leaf 0x1c23746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1a233c2884f)) (.fork (leaf 0x18628c41803) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1348b8)) (leaf 0x19e32c6384f))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x12681c)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x141e7c284)) (leaf 0x1d239c64869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 72 [68, 80, 88] (by decide))⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 30 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 23 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 38 4 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 20 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(prev h 4 6 (by decide))⟩,(up h 78 [80, 110, 14] (by decide))⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 41 5 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1d239464869)) (.fork (leaf 0x1d21c434867) (leaf 0x143856))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0xdfdb836e)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xf61cc35863)) (.fork (leaf 0x1922a444809) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xda17426845) (leaf 0x11161b268)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x4f01e)) (.fork (leaf 0x1e61ec39863) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xfadee25c)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0xc357f2fc)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x13c848)) (leaf 0x1ba36c6689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0xfa1b43584d) (leaf 0x14785e))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xeb5cf252)) (leaf 0x1ee2fc5b897))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0xb2d5e2ba)) (leaf 0x16a2644a893)) (.fork (.fork (leaf 0x1a214426811) (leaf 0x11c63126e)) (leaf 0x3786c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x13e25c0f817)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x28c3183305609c12023806) (leaf 0x105e04262)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xd2d9e33a)) (leaf 0x1ca2b452825)) (.fork (.fork (leaf 0xd219422825) (leaf 0x13866927e)) (leaf 0x3d0760e81ca31052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(prev h 13 5 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(inc h 27 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 21 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(prev h 5 4 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(inc h 16 7 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(prev h 0 6 (by decide))⟩,(up h 74 [73, 76, 90] (by decide))⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 30 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 39, 43, 51, 3, 99] (by decide)),(inc h 24 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(prev h 9 7 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 38 7 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ea3cc59873)) (.fork (leaf 0xf61bc3584b) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1288a0)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ea3cc5a8b3)) (leaf 0x19e27c4788b)) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x1368bc)) (leaf 0x1b23544a855)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x12620c09803)) (.fork (leaf 0xea1cc32855) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xffdf83ee)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xcad8e240)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0xce19431843) (leaf 0x13365f27c)) (leaf 0x1fe37c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0xde19c2782f) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x12c828)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xbbd702de)) (leaf 0x16e27c4b893)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x13a8c4)) (leaf 0x1101d9)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x720dc1a833)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1548f8))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x10c611266)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x12581a)) (leaf 0x1161ab)) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x13de744e6)) (leaf 0x3d8770e81ce38863066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 71 [69, 79, 103] (by decide))⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 106 [108, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(prev h 22 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(inc h 7 5 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 37 4 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(prev h 3 3 (by decide))⟩,(up h 75 [73, 79, 91] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 33 1 (by decide))⟩,(bitC h 43 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 26 3 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(pinD h 12 0 (by decide))⟩,(bitC h 20 1 4 (by decide))⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(prev h 40 4 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1de39c6786f)) (.fork (leaf 0xf21a432829) (leaf 0x146685508))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xe2dbe24e)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ba3544e895)) (.fork (leaf 0x15a2744688b) (leaf 0x63e))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x113e2043e)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x79072)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x12f82e)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xc758723e)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0x1021842f859) (leaf 0x13d8ca)) (leaf 0x1fe37c6d8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1f23dc738d7)) (.fork (leaf 0xe21bc3582f) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xeedd63aa)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xb6d66234)) (leaf 0x1aa2d44c895)) (.fork (.fork (leaf 0xb215422815) (leaf 0x139842)) (leaf 0x1f23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xea1941a825)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1528f4))) (.fork (.fork (leaf 0xb212423809) (leaf 0x10960b414)) (leaf 0x1ce35c63847))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xd65a5348)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x13ae6e4da)) (leaf 0x1de39c718a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(inc h 14 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(finish h)⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 28 4 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(filled h 56 (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 6 5 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(prev h 17 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(inc h 1 7 (by decide))⟩,(up h 74 [76, 90, 106] (by decide))⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 25 4 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(prev h 10 7 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 39 5 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xe7dc8250)) (leaf 0x1722dc59897))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1be36c678cb)) (leaf 0x1a224447889)) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x118e2a26c)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ea1d432835) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xca15424845) (leaf 0x102dfe3fa)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xced96242)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x13f84e)) (leaf 0x1e6394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x2023fc7b8bf)) (.fork (leaf 0xf61d439853) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x10813d) (leaf 0x12d8aa)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xbfd782ee)) (leaf 0x1ba2844e895)) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x126e4648a)) (leaf 0x3e86f0dc1b63486505a)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xde19c27847)) (.fork (leaf 0x14624c41803) (leaf 0x15687c))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x10e615428)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0xdcdb2362)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x14167b284)) (leaf 0x1f23a4738c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 15 7 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 72 [71, 68, 104] (by decide))⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 29 7 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 23 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 8 6 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(pinD h 20 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(prev h 4 4 (by decide))⟩,(up h 78 [80, 74, 110] (by decide))⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 33 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(prev h 26 7 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(prev h 12 6 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 41 4 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1da394668ad)) (.fork (leaf 0x1d21a433829) (leaf 0x145683504))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xe0dba372)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x2023fc4087f)) (.fork (leaf 0x19623c45883) (leaf 0x2b9))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x13583a)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x6a054)) (.fork (leaf 0x1e61cc31853) (leaf 0x14c868))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xfbdf03de)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x11f80e)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x12ce52278)) (leaf 0x1c237c6d8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3e83f07c0f51e43505a074)) (.fork (leaf 0xda1942682d) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xed5d3254)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xb4d62234)) (leaf 0x1aa2d44a893)) (.fork (.fork (leaf 0x101153) (leaf 0x11e635270)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1422741081d)) (.fork (leaf 0x1021e43b839) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x109147) (leaf 0x107607262)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xd4da2246)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x139e6c280)) (leaf 0x3d0760e81ca38852064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(prev h 13 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(pinD h 28 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(prev h 21 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 35 5 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 122 [121, 124, 126, 106, 90, 58] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 17 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(inc h 1 3 (by decide))⟩,(up h 74 [73, 90, 106] (by decide))⟩,⟨⟨(bitC h 40 0 0 (by decide)),(inc h 31 4 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(inc h 24 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 10 4 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 39 3 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xe6dc6250)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1be35c678c7)) (leaf 0x11518f)) (.fork (.fork (leaf 0xa213c26849) (leaf 0x117e2826c)) (leaf 0x1ea3746a855)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1322240c809)) (.fork (leaf 0x1ea1d439835) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xca13422843) (leaf 0x101dfc260)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x121892)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0xd619431823) (leaf 0x13466127c)) (leaf 0x1ce394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1021c437851) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xf4de2258)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xbdd742e6)) (leaf 0x1ae2dc4b817)) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x125e44274)) (leaf 0x3e86e0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1722dc1c837)) (.fork (leaf 0x20220438861) (leaf 0x1558fa))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x10d613424)) (leaf 0x19a3144684d))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0xdbdb035e)) (leaf 0x15a2ac4682d)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x13f6774ec)) (leaf 0x1d239c728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(inc h 15 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(bitC h 6 1 4 (by decide))⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 29 5 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 23 3 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 37 6 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 19 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(prev h 3 7 (by decide))⟩,(up h 75 [91, 107, 11] (by decide))⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 33 5 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 26 5 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(prev h 12 4 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 40 7 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0xf61bc3686b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xe3dc037e)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ea3945a8a5)) (leaf 0x3183304e09011a2284200c)) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x114e22442)) (leaf 0x1ea3746c8d5)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x640a813024043084)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xc611421803) (leaf 0xfedf63ea)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x120810)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0x1021842c851) (leaf 0x130e5a27a)) (leaf 0x1be36c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1de1bc35867) (leaf 0x149862))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0xf0dda256)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xb8d6a236)) (leaf 0x1ae2644b893)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x12263d272)) (leaf 0x1b235464859)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x7e0ec1782b)) (.fork (leaf 0xf61cc3583b) (leaf 0x1538f6))) (.fork (.fork (leaf 0xd212422809) (leaf 0x10a60d418)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0xd85a9248)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xde1a433827) (leaf 0x13be704de)) (leaf 0x3d8770e81ce31853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(prev h 14 6 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(low h 70 [69, 72, 66, 78, 102, 6] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 28 6 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(prev h 22 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 36 6 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(inc h 18 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(inc h 2 4 (by decide))⟩,(up h 75 [76, 73, 107] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 32 5 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 25 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(inc h 11 4 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(prev h 39 7 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0xfa1b435865) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xe95cb252)) (leaf 0x1ee2dc59837))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xb0d5a2b2)) (leaf 0x1a22c448889)) (.fork (.fork (leaf 0xc214426811) (leaf 0x11a62d26e)) (leaf 0x3d86f0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x7a0d40e815)) (.fork (leaf 0xfe1dc39837) (leaf 0x150870))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x103e003fe)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xd0d9a244)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x13766727e)) (leaf 0x3c43c8750e61c630851062))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x85)) (.fork (leaf 0x1e61ec3b873) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xf8dea25a)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x11e80c)) (leaf 0x1ba2744a81d)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x128e4a276)) (leaf 0x1ba36c6a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x20238440861)) (.fork (leaf 0x15224444809) (leaf 0x15787e))) (.fork (.fork (leaf 0xda14426845) (leaf 0x110619268)) (leaf 0x1de33c6584f))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0xdedb624c)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x14267d284)) (leaf 0x1e23a4728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(inc h 16 3 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(prev h 0 2 (by decide))⟩,(up h 72 [68, 88, 104] (by decide))⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 30 3 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(prev h 23 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(inc h 9 3 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 38 5 (by decide))⟩,(low h 113 [115, 117, 121, 97, 81, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 20 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 78 [74, 110, 14] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 34 4 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 27 4 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(inc h 13 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 41 6 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1f23a472869)) (.fork (leaf 0xe21a433829) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0xdfdb824c)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0xee1cc33863)) (.fork (leaf 0x19226444809) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x110e1a432)) (leaf 0x1de33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x4e01c)) (.fork (leaf 0xf61cc31853) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x12e8ac)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0xc357f23c)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x12a64d276)) (leaf 0x1ba36c6a85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1da1b435865) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xeadce252)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xb255d2b8)) (leaf 0x13a2644a893)) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x11be3026e)) (leaf 0x3d86f0d81ae3484b056)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0xea1541a815)) (.fork (leaf 0x1ee1dc33837) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x105603262)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0xd259d338)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x137e684ce)) (leaf 0x1d239471865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(inc h 13 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(prev h 27 5 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(inc h 5 4 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 34 7 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(inc h 16 6 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(prev h 0 5 (by decide))⟩,(up h 74 [73, 76, 78] (by decide))⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 30 6 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 24 3 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(prev h 9 6 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 38 6 (by decide))⟩,(up h 114 [113, 116, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ea3cc71873)) (.fork (leaf 0xde1ac3182b) (leaf 0x14968b514))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x128820)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1722dc5a8b3)) (leaf 0x19e27c4888f)) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x13683c)) (leaf 0x1ea3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x11620c05803)) (.fork (leaf 0xfa1d439835) (leaf 0x168eca592))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xffdf825e)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0xca58d240)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x132e5e27c)) (leaf 0x1be35c6785f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1fe3dc738d7)) (.fork (leaf 0xde1ac2782f) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xf25dd256)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xba56d236)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x13a844)) (leaf 0x3b03e0700d91a83204c058)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1622b41882d)) (.fork (leaf 0x1021f43d83d) (leaf 0x154878))) (.fork (.fork (leaf 0xd216424809) (leaf 0x133836)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xd9dac248)) (leaf 0x3543a8570ac1562884502a)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x13de74282)) (leaf 0x3d8770e81ce38853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 71 [72, 79, 103] (by decide))⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 22 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(inc h 7 4 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 37 3 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(inc h 18 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 2 7 (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 33 0 (by decide))⟩,(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 11 7 (by decide))⟩,(low h 85 [86, 87, 81, 69, 117, 21] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 40 4 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1fe3bc738cf)) (.fork (leaf 0xf21a432849) (leaf 0x146685286))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xe25bd24e)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1be33c4f88f)) (.fork (leaf 0x15a2444688b) (leaf 0x2bf))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x113e2026a)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x7506a)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xfcdf23e2)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xc6d8623e)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0x10aa13) (leaf 0x13d84a)) (leaf 0x1be36c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1f23dc798b7)) (.fork (leaf 0xe21bc3584f) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xee5d53a8)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xb6565234)) (leaf 0x1aa2744c895)) (.fork (.fork (leaf 0xba1642a815) (leaf 0x11fe38270)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x15a29416825)) (.fork (leaf 0x1021e42c839) (leaf 0x152874))) (.fork (.fork (leaf 0xa212423809) (leaf 0x10960b264)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xd5da4346)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x13ae6e280)) (leaf 0x1ee3a4738a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 14 3 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 28 4 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(filled h 52 (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(prev h 21 7 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 6 4 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(pinD h 36 0 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(prev h 17 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(inc h 1 6 (by decide))⟩,(up h 74 [76, 78, 106] (by decide))⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 31 7 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 25 4 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(prev h 10 6 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 39 5 (by decide))⟩,(up h 115 [116, 123, 83] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xe75c738c)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1ba36c668cb)) (leaf 0x16224447889)) (.fork (.fork (leaf 0xa213c26811) (leaf 0x118629450)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xba1340e80d)) (.fork (leaf 0x1ea1d432855) (leaf 0x14f86e))) (.fork (.fork (leaf 0xca13424845) (leaf 0x102dfe260)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xce595242)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0xe619431823) (leaf 0x134e624c2)) (leaf 0x1e6394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x2023f47a8dd)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0x12d82a)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0xbf57723a)) (leaf 0x1b22844c889)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x126e46274)) (leaf 0x3786e0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xda19426845)) (.fork (leaf 0x18622c41803) (leaf 0x185703604))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x10e615266)) (leaf 0x1a233c6588f))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0xdcdb224a)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x140e7a284)) (leaf 0x1e23a473869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(prev h 15 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 72 [71, 68, 88] (by decide))⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 29 6 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 23 5 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(inc h 8 5 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 37 7 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(inc h 4 3 (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 33 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 26 7 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(inc h 12 6 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 41 3 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1d21a433849) (leaf 0x145683286))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xe0dba24c)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x2023f44087d)) (.fork (leaf 0x15623c45883) (leaf 0x2b7))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x111e1c436)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x5d03a)) (.fork (leaf 0x1e61ec39833) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xfbdf025c)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xc4d82302)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x12c651278)) (leaf 0x1ba3546689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1da1b43584d) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xecdd2254)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xb4561234)) (leaf 0x1aa2744a893)) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0x11de34270)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1021e43b859) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x104147) (leaf 0x106e06262)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xd45a1246)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x1408d0)) (leaf 0x3b0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 13 7 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(prev h 27 7 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 21 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(prev h 5 7 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 35 4 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 17 3 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(inc h 1 2 (by decide))⟩,(up h 74 [73, 78, 106] (by decide))⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(inc h 31 3 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(inc h 24 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 10 3 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 39 1 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xe65c5388)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ea3946a8c5)) (leaf 0x11018f)) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x11762744c)) (leaf 0x1ea3746a895)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x12222408809)) (.fork (leaf 0xea1cc2a835) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1308b0)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x121812)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0xd619431843) (leaf 0x133e604be)) (leaf 0x1e639c728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1021c437869) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xf45e1258)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xbd5732e4)) (leaf 0x1ae2dc4f897)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x125643484)) (leaf 0x3e86f0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0xee1cc1b833)) (.fork (leaf 0x2022043c861) (leaf 0x15587a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x10d613266)) (leaf 0x1b633c6584b))) (.fork (.fork (.fork (leaf 0x7a0e41a833) (leaf 0xdbdb024a)) (leaf 0x1da2b45588d)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x13f677282)) (leaf 0x1d239c728c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(prev h 15 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(bitC h 6 1 1 (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 29 4 (by decide))⟩,(up h 106 [110, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 37 5 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 19 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(prev h 3 6 (by decide))⟩,(up h 75 [79, 91, 107] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 33 4 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 26 5 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 30] (by decide)),(inc h 12 4 (by decide))⟩,(up h 86 [85, 70, 118] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 40 7 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x2023c4748b1)) (.fork (leaf 0x1d21a432829) (leaf 0x148689288))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0xe35bf37c)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1da394568a5)) (leaf 0x15a2744680d)) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x114e2226a)) (leaf 0x1ba3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x2402803004003004)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xa611421803) (leaf 0xfedf625e)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0xc8589310)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0x1021842e859) (leaf 0x13065927a)) (leaf 0x1fe37c6d8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1fe3dc798b7)) (.fork (leaf 0xde1ac3382f) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xf05d9256)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xb8569236)) (leaf 0x16e2644b893)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x121e3c272)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0xda1ac1682b)) (.fork (leaf 0xfe1ec3986b) (leaf 0x153876))) (.fork (.fork (leaf 0xb212422809) (leaf 0x10a60d264)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0xd7da8248)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x13be70280)) (leaf 0x3d8770e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(prev h 14 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 70 [78, 86, 6] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 28 6 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 22 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(prev h 6 7 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 36 5 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(inc h 18 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(inc h 2 3 (by decide))⟩,(up h 75 [76, 73, 91] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 32 4 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 25 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(inc h 11 3 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 39 7 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1f23d4798d5)) (.fork (leaf 0xe21b43584d) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1298a2)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ee3cc738e3)) (leaf 0x1a228448889)) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1378be)) (leaf 0x1be3646b8c7)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xbe13c0f80f)) (.fork (leaf 0xfe1dc39867) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x103e00260)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x122894)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x136e664ca)) (leaf 0x1e639c718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x5)) (.fork (leaf 0xf61dc39833) (leaf 0x14b866))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xf85e925a)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0xc157b2f4)) (leaf 0x1ba2744a88d)) (.fork (.fork (leaf 0x104159) (leaf 0x128649276)) (leaf 0x1c23746d89d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0xea1cc2a853)) (.fork (leaf 0x13224444809) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xba14426845) (leaf 0x10fe18268)) (leaf 0x1de33c6588f))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x12689c)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x141e7c4f6)) (leaf 0x1d239c54869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 72 [68, 80, 104] (by decide))⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 23 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 38 4 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 20 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(prev h 4 7 (by decide))⟩,(up h 78 [74, 70, 110] (by decide))⟩,⟨⟨(bitC h 43 0 1 (by decide)),(inc h 34 3 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 27 3 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 41 5 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1d239454869)) (.fork (leaf 0xf21a433849) (leaf 0x144e82286))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xe05b924c)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x2023c440871)) (.fork (leaf 0x11e23445883) (leaf 0x2b3))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x11161b434)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x5602c)) (.fork (leaf 0xf61cc29833) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x10ca17) (leaf 0xfb5ef25c)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0xc3d802fe)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x13c8c8)) (leaf 0x1fa3746d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0xfa1b43582d) (leaf 0x1478de))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x12a824)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xb355f2bc)) (leaf 0x1aa2644a893)) (.fork (.fork (leaf 0xe615429843) (leaf 0x138840)) (leaf 0x3d86f0d81ae34863056)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x4207c0e81b)) (.fork (leaf 0x10a177) (leaf 0x151872))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x105e04406)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x123816)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x1386694d0)) (leaf 0x3d0760e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(inc h 13 6 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(prev h 27 6 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 21 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(prev h 5 5 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(prev h 0 7 (by decide))⟩,(up h 74 [73, 76, 106] (by decide))⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 31 0 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(prev h 24 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(prev h 38 7 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ee3cc71873)) (.fork (leaf 0xf61bc3582b) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xe5dc4250)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x17e2ec5b8b3)) (leaf 0x19e27c4780f)) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x116e2626c)) (leaf 0x1ba35462895)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x14620c11803)) (.fork (leaf 0xea1cc32835) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1005f93f0)) (leaf 0x2023045f8b1))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xcb58f240)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0xce19431823) (leaf 0x13365f4bc)) (leaf 0x116a2b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0xfe1bc2782f) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x12c8a8)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xbc5712e0)) (leaf 0x1ae27c4b893)) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x124e42274)) (leaf 0x1141d9)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1021fc3b85f) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x10ce12266)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x12589a)) (leaf 0x1da2b4558a5)) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x13e675282)) (leaf 0x1e23a4738e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 15 3 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 71 [79, 103, 7] (by decide))⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(inc h 29 3 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 22 7 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(inc h 7 6 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 37 4 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(prev h 3 4 (by decide))⟩,(up h 75 [73, 79, 107] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 33 3 (by decide))⟩,(bitC h 43 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 26 4 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(inc h 40 5 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x114a27)) (.fork (leaf 0x1d21e434865) (leaf 0x144858))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0xe2dbe37a)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x17e2dc4f897)) (leaf 0x15a2744888d)) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x11462126a)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x2102202402803004)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x12f8ae)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xc758730c)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0x1021842f851) (leaf 0x12f65727a)) (leaf 0x1be36c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0xfe1bc35867) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x12b826)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x11b806)) (leaf 0x1aa2d44e895)) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1398c2)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0xde19c17827)) (.fork (leaf 0xfa1ec3986b) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xd212423809) (leaf 0x109e0c264)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x124818)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x13b66f280)) (leaf 0x1ee39c71867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(prev h 14 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 70 [72, 78, 86] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 28 5 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(prev h 6 5 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 36 3 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 74 [78, 90, 106] (by decide))⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 25 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 39 6 (by decide))⟩,(up h 115 [113, 123, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xe7dc838e)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1d239c728e3)) (leaf 0x16224446889)) (.fork (.fork (leaf 0xc214426849) (leaf 0x118e2a452)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0xda1341680d)) (.fork (leaf 0xf21dc39867) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1035ff260)) (leaf 0x1ca31461845))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xcf597242)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x13666527e)) (leaf 0x1e639471863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1e61ec3a873) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xf75e725a)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xc05792f0)) (leaf 0x1ba2f45089d)) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x13b846)) (leaf 0x3e86f0dc1b63486509a)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0xda1ac2684b)) (.fork (leaf 0x18624c41803) (leaf 0x1568fc))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x134838)) (leaf 0x19e32c6388f))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0xdd5b324a)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x14167b4f4)) (leaf 0x1f23a473869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(prev h 15 7 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 72 [70, 68, 88] (by decide))⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 29 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 23 6 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 8 7 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 38 3 (by decide))⟩,(up h 113 [114, 121, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 20 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(prev h 4 5 (by decide))⟩,(up h 78 [80, 94, 110] (by decide))⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 34 0 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(inc h 12 7 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 41 4 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1da3945686d)) (.fork (leaf 0xe21a432849) (leaf 0x145e84286))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x12781e)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1962ac45883) (leaf 0x2bb))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x1358ba)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x72064)) (.fork (leaf 0x1e61cc31833) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1021041e831) (leaf 0xfc5f13e0)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x11f88e)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x12d653278)) (leaf 0x1c237c6d8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x10f1f5)) (.fork (leaf 0x1da1b42682d) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xeddd4254)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xb5563234)) (leaf 0x1aa25449815)) (.fork (.fork (leaf 0xba15429815) (leaf 0x11ee36270)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x14227c1081f)) (.fork (leaf 0x1021e434859) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x10c147) (leaf 0x1328b4)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xd55a3246)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x13a66d280)) (leaf 0x3d0760e81ca38862064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(pinD h 28 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(prev h 21 6 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 35 6 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(bitC h 57 1 1 (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 17 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(inc h 1 4 (by decide))⟩,(up h 74 [73, 106, 10] (by decide))⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(inc h 31 5 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(pinD h 25 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 10 5 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 39 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x14c691520))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xe6dc638a)) (leaf 0x1ea2d459835))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1de39c678c7)) (leaf 0x12223c46889)) (.fork (.fork (leaf 0xc21442784d) (leaf 0x117e2844e)) (leaf 0x1ba3544a855)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x15222414809)) (.fork (leaf 0xfa1d432855) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1025fd260)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xcd593242)) (leaf 0x14227448821)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x1346614c0)) (leaf 0x1ce394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1021c434851) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xf55e3258)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x11d80a)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x125e44486)) (leaf 0x3e86f0dc1b63284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x20230440841)) (.fork (leaf 0x12622c41803) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x10de14266)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0x7a0d419825) (leaf 0xdc5b124a)) (leaf 0x1da2b45582d)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x142854)) (leaf 0x1d239c72869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(prev h 15 5 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 72 [71, 70, 68] (by decide))⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 29 5 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 23 4 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(inc h 8 3 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 37 6 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(inc h 19 6 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 33 5 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 26 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 18] (by decide)),(inc h 12 5 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ee3d4798e3)) (.fork (leaf 0xf61b43582b) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xe45c124e)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ee39c5b8a7)) (leaf 0x10f18d)) (.fork (.fork (leaf 0x19e14427847) (leaf 0x11562326a)) (leaf 0x1ba3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0xf21d439835) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xff5f725e)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x120890)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x13165b27a)) (leaf 0x1fe37c6d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ee3cc738b7)) (.fork (leaf 0xfe1bc3584f) (leaf 0x1498e2))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xf15db256)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xb956b236)) (leaf 0x16e27c4c897)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x122e3e272)) (leaf 0x1f23646a859)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0xde1ac1782b)) (.fork (leaf 0x102a03) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xb214424809) (leaf 0x10ae0e264)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xd8daa248)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xee1a433847) (leaf 0x1418d2)) (leaf 0x3d8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 14 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(bitC h 5 1 1 (by decide))⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(inc h 28 7 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(inc h 22 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 36 7 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 18 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 2 5 (by decide))⟩,(up h 75 [76, 79, 91] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 32 6 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 25 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(inc h 11 5 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 40 1 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0xda1ac3284d) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xe9dcc252)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xb155b2b4)) (leaf 0x12e25449883)) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x11ae2e26e)) (leaf 0x3d86f0d81ae3184b056)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0xba1540e815)) (.fork (leaf 0xee1cc33837) (leaf 0x1508f0))) (.fork (.fork (leaf 0x102145) (leaf 0x131832)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xd159b244)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1376674cc)) (leaf 0x1131e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x7)) (.fork (leaf 0xee1cc31853) (leaf 0x160eba296))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xf95eb25a)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x11e88c)) (leaf 0x1ba2f44e81d)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x12964b276)) (leaf 0x1fa3746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0xd219c32863)) (.fork (leaf 0x19224444809) (leaf 0x1578fe))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x110619430)) (leaf 0x19e32c4784f))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0xdf5b724c)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x14267d4f8)) (leaf 0x1e23a472869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(inc h 16 4 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(prev h 0 3 (by decide))⟩,(up h 73 [74, 75, 65] (by decide))⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 30 4 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(pinD h 24 0 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(inc h 9 4 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 38 5 (by decide))⟩,(bitC h 48 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 20 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 78 [94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 34 5 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(prev h 27 4 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(inc h 13 4 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 41 6 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13d2432c88f079e0f5c08983fb09f12166444814308b616323d2c2ed0f49134e39e84d30e8521560a183e890971b3c39e482f8e8a24c43a1481b90ba1cf240cc1a91111200628e881310b221da3fec82f11291eee3dc87bb09ed1f5e42e88948fa312fc24847a98e9a1ea23dbc77f0ef222823d4c75109f5161e2c388828f4b0bac27a478b81de03c427c478986920d1c27a439187221dc23b4c32d066613e2392cd051a2916762ce8b608def16745af46f38b3a2d7236fc59d16b51b762ce8b588a5714ac53846d98a5629ba35fc52b14d91aee2958a6a8d5f14ac53445358a6a298a356c53514c11aae29a8a5e8d5314d452e46a78a6a296a29cc53914891a0629c8a428cfb14e452046058a7228fa2ffc5391479176628f8a348aef15dc4f045d78aee277a2eac57713b9174e2bb89da87970f2c4e0453f8a7e26c22e8c53f135d15c62b889a28a6715c44d0452f932614bc29989848b9f14bc4c04529910214a2164c87f05910b1e43f82c6858b21fc16242bd90f60af2099c87b0265024e43f809285770aec35f888e8b9b1db449a87708b831e242dfc7930ee116ce448885d0da21f6a2d8c2e7086916863c9876a8b3f167c2d088a08b4713fc2a6854081cf039c442459d96aa000c5ab458d834a22222c1c07b00e115ce189805b063515664dc89bb0a771564045888c8a7328e42808a3a8a6b295c52c8145911205142e688908a63291c4698a488a5729942838a668a43289451189f9119a27ea28fc9e70a3e14dc2bb8a1f0a4227444f089f30a3e15dc1e58a1f0a4228845038a0913f227ec4f789df0b06273a290ca11141e271c46289c88a3f16342ce857713c614dc4ea8573138a14fc4db853b0a5614c429a85390a42147c6898d11128d147e28f89548a4314844b145398a7225b229ac53512f514c6298898a8a5714ac4cd453b8a7626a22cec9e713ed16362bb85370796282c50689f913f6279c4f989e113a6160e4e089b9118226ea297c52f12de13f44b8452f8a5e25ca2bbc9d70a0a276229bc3cb0ae6270a1e5c5770b0614dc299852f132a265c4c78983130a25fc4b983cb12e1160e2b889a48aef14fc4d945738ae615c429d89a68ae714fc4da4571933a140c4cf453f935613fc4d6453b8a5614dc4cc452b8a6214ac4c445318a6a14c44bc45358a7214d44b545398a7214ec6888d0f128914ee28f89528a7314844b045378a5614cc4c3452b8a6214ac4bb45318a6a14c44b445358a6a14dc6878d0d128514de28f89508a6b14844af45338a5614bc4ba452b8a6214ac4b345318a6214cc6868d0b128114ce28f894e8a6314844ae452f8a56259429785311a12341c49e45318a3e252a297c52112b114ae295852f1a16342449f452f8a3e2532295c95b0a4321fc4ab451f90f6252228ec009121a002a289c0091216002a287c0091212002a286c009120e002a285c00911fa002a284c00911de002a002c0051162001a283c005115e001a282c005115a001a281c0051156001a001c0011152000a280c001114e000a27fc001114a000a27ec0011146000a27dc88110fa227227cc87f10f6226a27bc87d1102226227ac87b10fe225a279c875001513c6439800a89df206c00544ed9032002a275c7a90015139e36f800689c71b7400344d38db2001a268c6af0005133e3568002899b1aa400544cb8baa001a264c5d3000d12a62e78006894316cc001447f8b62000a238c573000d11be2b8800688db14fc001446b8a6e001a211c535000d10862998006881314c400344058a5e001a1f2c50f00050f8e2868002879b142c00143cb8a0e000a1cec0070a0a00121cdc0070a0600121cbc0070a0200121cac00709fe0012193c00709fa0012192c00709f60012185c00309ee0002171c00309ea0002170c00309e6000216fc00309e2000216ec00309de000216dc00909da002a16cc00909d6002a16bc4e700110b56271800885a7134c00442d189a20022152c4cf00110a8e26680088543132c004429f8992002214ec47100110a6e2378008853311b4004429788d60022149c39d00110a461cd8008851f0e5c004428d872a0022145c2e300090a26170800484e30b7c002425d85ba001212dc2db000908fe16c800484730b5c00241f985aa00120f4c2d300090786168800483930a940004183854600020c0c2a1000105fe14f800082b30a740004157853600020aac2990001054e14b800082a30a4c004414f852200220a6c28f0011052e146800882930a2c004414785120022094c1590009045e0ab8004822b0554002411382a60012088c151000904360a7800481ff053400240fd8296001206fc149000902a60a38004814f045400040a582260002051c111000102860548004813f029c002409d814a001204dc0a3000902660508004812f027c0024089813a001203bc09b000901be04c800480db025c002406b80de0002033c06d0001018e035800080c3019c000405f80c6001202ec0610009016e02f800480b30174002405780b20012023c057000900ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x38c4424493892622522c8c591110922d627f85408cfb162c44246778b1e22122eac6771115101e339888a88031004203889e8ae319f42b88a2d145e28945118521116a15c4516852114462894517859b1422175245ac88301ee283c2eaca150ba915c64c789cf13a2263c4f38571140227a42e989850ab21744299898d0b9e25f445a897e93a3263c4fd85d4939f27e42eac9ff0ba9273659289691645272e60b875718312726445868b113906360c68886938f1e042e642f185e20bcc27a49c58c121ea24e1c88902e204fc2c649338ed624cc3b849c1912626ac2184991875a13d2074c0e9110926364c68990895b12b466c49bd895a335a4c7c98f143515662ac89bc930b26144e549bf8076017c18a4213841e235410949bb825604a4108433597920cd45e5466395ee198c57c4799982e1d4c60c4589850a1e642c480e493730c4c11f8314936f001427c49b596760a1459c49b3960a2bdc4768af893632f243898bca935f220c06588c7019126b6343867493571bac3b5445d902a117444849a982860fc2459c31b11660c5a4d3c0a501461632293c2b706b9015602a85271109269644983b91347116c2154389871217320d6c1ad11112686142869b1112221423280530b19267e0a08888885710cc47b842a933b1edc3b8499b911e0adc25883ce919f1d3c3a588a08fa31f4444a48a7911e0acc1fd83d28d43220c06988b3019d176644782b7094a0f3a29cc46302c610da142c88b0a720a1444445398d42221229bc56b0b1514d645388948a570dc43a9888c8a23223c1d4843f079d0fb61f68890826313f4288412f825e04c444342c991220fc41f482390da60b2228fc8cf13360f2e29585350a7e295429c851f13ce0f2c4f785d90a42280a28fc5d90a4214dc5038a1d0a3e28da4cdc16d14fd233e5498a91119e14c654085311505233e29f8a510d5a1b64340c16d14f914fe34088cf131e287429f85371411233e519898f1432283c5088a31144a233c511498f8a7e28142eac9e70ae314bc4f5453f8a5e0f2c4f8452f8baa263c4cd853f0ae22634297499b8ab226fa4c7c985139926364cd8885131a149c4c7499b931a01544c74999968e14245a44847970a00145c345e197261bac5ca444f988e1e646224443889e110c4478ca9101e32aa227c8871952113c65544439952110c65544ad895a33544218cd2895b223c2f08cd5095a334a2f0c8471129175e67a851319ed15de67e851d19fd14de1e589f50aee261429b89d08797175c2f08559079517864c289ce8ab326e42ac8883010e26ea0b6ca7302da29cc44585e114e905b64438a7502da224a4cbcb770da62de24cac223041e264e041807f111a1e04441498b89ee1b9c3b54989911e0e844324987911206d40248818846f2bdc11b8af8930b271c2b689c88b5f288c51285af0b5213ea0d4cbc317ae2f640d2cbc917962ef447c8bb481bf22240d280df0351260e27d850509f126061d582af07b110466468411191d25ee39b888c92f30d1419d84f892ef113c2b9482b905622524bac06d00ee08324b9c0a1013608322d8c89308b216c24b8c843111d125e24b889492df17844454843908612b444a496d8b3213ea4b5c31b0ae6223c1eb83cf0512044c27c49698d1e09ac4434967907e223a4b2c1e909f1258e21d8445113d2586368874692bf230c108495d910e058c4adc887024e06c40c949598442049c1094957819e0354345803d110d25563c584f90072035202ac0551111254e447844107560f3a4a8c3fb07fa13e24a7c3c3078213d24a6c89101fa04a41f7494b8ed20c52398c73111191f1e3e3888e89cf1d1c273873c8b5b088c27c45ab84de19d22d3c5ab0b5a22822d2c7ed0fd21f9c3f584fb0b4a169c4504949991a1fbc64749478eba1d8427d4945841a22f410844438886224a46bc3f311ae0fb24a1cbef0e422fc24a0c6070c16228244ec88b0bba18ac33a46e58dca1db2423ccd319aa2274423888c8cf3222c34d86230cf11fd634586748eaf1d6c3ab84fa8fe3224436384cb0fe21fd445048a5955e2b12113caf7044e2be2075c0eb110911b623688a48e731ce4446493f91260ed449ec45b11f524d63a389190e89216e429885a8edf1e143b7490d882e227a485c889035e235c40c49098fbe24bc3f1490788aa227a264c4c9110d16ce2e585b29203177447fc5b90b6923f61d0888e91f710ac44948ef997a143465f44e788de139a472c6e30ee5206e368881a91a703b444248cd8f2e20ba462cbeb18012306628850b18a522ae66f88aa916323ec24c48af8752124a456c67911151dbe371876e8a1f143c67448ab8a1e339a454c7e90fce2282453c49b11d212423f0c7e11121132e44887dd12761f82264c4cb099217ca452c54309f61b143a244398a1a10e2451cc8d07fe323a21cc43907ee1144239489d99a612cc66a489b8da21cf2287cce30a1e339244cc62d0c5613da44bc7bb1055216e42d88a0910318a431384f690ff188427b487d8dc621da36ac7930e8906be0d78888858f0b1c36a889088e311c427d487b912a074443d44e789ce13ea43ac8830d1621d243dc4a7093116ce44887bb0b6521e6314854090ef1e4c3ba45c58c46225226ac50f09a904c609885c5111d125624a889490eb220c3c28580812715b40494873874210c2437c2e905ca) (ReplayFast.packedGroup 6 0x297c6108a61186229944608a6d18ca143c6398a35190a15dc64a88ab13ea289a515cc6d1905287e6368c7e93df318461e89ee943b306c6154a1b97ea303250ccbf5180d285e5e78be294272e945dc4999974a2efa4c2c9991309281e4cc8846940b2bf45894a0395fa2c624ffc7bf15cd27f65698ae693072b4c57647a78f4e2b120b6c16d154125fe5438aa092fb05b454d4967950e2a6a480c901143e3022480c901143a2fda480c6dd14362f9236ec5e114322f422f0c5d314262eea2e9c5e10ba6259c36e8b6a8bc317845d345d39202174c5038b2a920321c45028b1490e3205c5018afe902f1efc4ff8ae88f7f1efc4fe8ad48f7f1e9c4bf8ac68f4f1abc4be8ab08d5f05b43578a9c8b0713fc00987890b0505b6353816d15111d96445816302f614b64d68886805b003c00684fd009e21bc01644e1868a1c5c38c833b1305137e28087b50c562402234c7a70a590e4e40b87be850f21c43b24095850e0252166c393059904d6234813486f713841bd42cb89c20b2a15fc4df057d27a629789e88a3714bc50a851b0e4b23bc51546a78a5e1a9c256c725142d110e22184ac944328842564a2d888628b2536ca21145929ae6458c9a94d3322464d4a6799163262532cc891931298e6338c7894c3319c63b4a5f986a27c252ecc15184d296e6098c2694b330546124a579826309252acbeb1805294e5f68c02949f2fb46004a4d978a2f6a525cbc717b529165e28bdc94872f1c5ee4a4193d62ec2506ca0d17651ec658f87b0947f2c843d84a0b9642282a51ecaf5161128ee5798b0894732bd45854a01959a2b7a28fc51f157927b628f8aba93d32854353452f93d214bc4f649e993d228022bbcced0aed28de6758576946b33b46784a3399d633c2340c681154928c63408aa28a3f1a0428f8aa68ab31564545468194621a042b8c6d90d5a15c429f8a52946315645474a2f8ab22a322bbccef0aed143e670850e895b33442564a2d999e12b24decccd1379289e66589bc8887329c2214a21994a110a4fbcca313ed27d665089f693e7327c4fa49f1988627ca460cc4113e1113e61f88c1089e312a460c8c118ad287e5f98a1d97c2286e5e68a19976e284e2f08ba293d72dcc4f54a0d96ea27aa4c6cb71131926165b78984932f2db44c2484796d2259a2f0c6dd0bc2211c5b3899716f5211e4238b888bc317845cb47b1966a1ec2505cb370f611aee59986ba94132cc435d46a9965e1aa24dacb2d0d51266659485d28dbb281c36e8999164e26d459e499993322d2a503cb11140b2bec501cae513ff2b444fecac312ff2ab44beca990d5f05b454246a79452146a0b6c8ef02da17fe35786a71496289c2ff416d82da29da477ca130e4b27a44fe43bb92fe0eea2ebc97d077515de39285770bae33ea2bbc5771a051c9639288ef0bae33e2477c5771a01110e4778cbb088632c2477c8ef198927de4fb8cb9088632ba4fbc8ef198527d64fa8cb7088632b24fac8ef198127ce4f9844f189d27ce4608c5a93e327c42278c4c93e3230462c49ef93de113c62449ef918231524f5c9eb13de265c5c149ef908e2e424f5c5e1173d26364c689eb132e2e024f5c847171d26362f08b9c930b26144c6899716fd26364238b8c930b17845cd496792ce26144cb8b7c930b211c5c549678bc22e623d8c59d0d7e26d45a246bf93322d4a35dc6f70d5626d45a146ab93322d42354c6f30c0a26d45a0460593322d3a2e9c6df0ba226d459f45d193322d322acc5590b9f1afc2b88a4f0d5515660b68a7a8a37146c299c6bb0d521814526451b82da29e21ddc5d3130a15642e885330b9e263201fc51b007e220a1d7c3bb11220ebc3d8888e92cb32cc22e8cb4906330ec61c883118720e1461d48318f062232153c003063615cc4b282a68d63129c25a8830898312fc2608961112104662808171027e04622a7c0030dce1b34358454189fe153c2a0495f89fe01e4038495989fe02b4048807091ff0884093895f12b11cce155888d05760ab44b387328b4f140447f45a58fce1fa42d385a490f3000c15683a5054d168e27f887885df0bbc2d0442b8856224a0c8c6170b45063e443818f11a20642055c5050155126624c88948923124444a449b893622521f4c3e91121278e1ae888c903b000c35847e58a1a20723e4c7c9111d1f763ee88908fbf1f9444847db8fbe2242370c0050dc1144e3ed889089cb144c27245818b02220a33ac67511152006399888c8f371e6c40049e180060a9a1e7c3cf111d277e280811886b70d6c446435f86be22321b0c36111190d961b2888c873f142c1cf436386c622322edc5070bb5277627f80708193032444140d381a6220a065c0cb11050336066888281a3034444149db89fa00b20d5c1ab111127661eb888e87a70f4c44743d187a2223a1eac3d5111d0fae1f5889087e70fcc44843f187e222421f7c3ef1121056e283815a88e7143423941a7834e22220cac195110d275e0c7888680cb140c032418b8316221a2dac191110d064e0c98886886710cc449442d885a224a218c431112510be21788928a1314042da42958a120a5221ac435112527563e5888e93a71f3444745f38be6221a4e8c5fb110d17d62fa88868f9f1f3c44748339066225233dc67b11151f163e2888e939f20d444a498f90622252416c82d11290396072888481c7))) (q (q (ReplayFast.packedGroup 6 0x1a2c33a896f1112317608e813713bd046e0b3811b13be316e09b888898b30d841b2807d055613d262bc85d106d31565da8bd317aa26c45d08a1298a72254261898e98a3165c4b64c4f856e10fc1894c4d831a04344eb4b4d88922d32088c20b0222083a625c2b10635312607980f5113d311e14584f8915f225425288ae988b223c21f899a9887027404b8208912f225442f88969613225462183c31612253a621c8950956126424d81db0f112c263c48b089883146c35388f797ba283a188c31111ee0c625dfc4ab13c52ec63ce876a973329c43d18774828f05340a388189467141c27d4915911a245440045d79466175c5d84a33911e175c6438a6b182628ca2acc965152e22244438a8311ea156458cca9f1565297e4b28b98948f175c5194a218bae2882418c83114bd27be523883113dd27ce2eb89f2889f20c42274a2f92ca28ba503cb63140d174e4b28b630776174c5df499796c6265a438c965077621c458c498d96c62632520cb63148128c64b28a3097c725942ac416d877625940b6468192ca1a022f0c96516c60eec2f049ff92ca0eec4ff481792ca0eec40b490187762d8c4b289008dbb0eec4b28b630dba2f8a4bec3bb12ca25f2576c3bb12ca21c458947a792ca0eec3d346af92ca0eec35746a792ca0eec353451b92ca0eec28d46a9948e2d8c2eb88310d511efe4b283bb0f7e2bb261bc51f140129b62eb8a6c8887175c2214a2d8bae28b24fbc5d713ed27d62eb89f494c7291c5314a61948e2982460c831118127c64188c3713e130fe5238c62987b291c632466d831a01640c9466b8cda19ac27d4c3b98060e7c44f4c3988b605042c64c3584b613e246fc1a711be06ba0c5c887007a099c0c544e1979213845e54c339126118c0bc88fa979b1e045e64c2f95ee08d457c4c2b911a0214258835a984f22543118c2590c220aa2cdca250b36288a60dc88b182b188c44586790d3624843394c13992a325c4a48c7d190130366468807191d30261dd8965152e1e9a603c31518070cbc198889e8eef1ba429dc7930eed0d6615d83590a761cc2066c883019a22f40684c01912611240b1843097ef175c6438ba714d628b44fa8bf58a1e2fce51388ab17c9248e32789230c992fb644889090da222a4409851297d71fbc206889097c31a2c4f6c0851105147e4b289ed17d62a545248be10a3d2fae518851e949323d45404a47912631741d78c5e92cb291c0978a488baf259444943bb97d60eec01f85d697d7221c2eb804107752f96679857697c315643404807900e201427d4bdd944a03dc5114bdb809e2f4601889da979f1644204867c979b155c3984915922a1ce25e3c45b086d2f1616189e0977700d44ed4bb985160ddc27c46598ad619624e8c07b12b111be39e89d10e8e11bc27d4bb78ad61cf25d8cc8714d628cc5d3cc95192e228c63d8c80974b2aa40e38aaa9747051432a4b9f95ee199457c4b9d956a2e6e54b896693d32acc55a88f51502259a28dc9e90a42146a5ccca971462222455b8ab911ea2a7c5408558972f2ea45de4b959552180c5554b93991a201c64748f5955206e455543ed91220fb447a83f0972331bc6404b8f80fe08ac1094b8d959e2b5a5c5caf70cce2be24a3cc17128e30625c4c12d07a912a632984a90c992e1e04780aa89872174261889096f30abc27a466187f22de22e3c74708de1cf22dbc5c70b6e142232dc65b0cc12e165128a23020b041408584f89707142427b4b8192de221a330c66111412dfe6078c2080e701cc4ee4b658ad213da5b1cb6305722d924e8c6c50e8e138c38745f58bea1ea43a14297852e227a2fac9190ac62dba235c5f508d627425becc7316f7321464a4a378a5613e2519ca6d13ea143c5138a33115628da5bcc3f7113d2dde32f84fa96eb2b5c5754b73962a224a5b8c28b108511c6442856b0e86134c238859096df1ea427d86c50e8d2db6255849292e3159c45a44b5896a25c215cc2bb057222325b5c77b0f0e22a25b4c45d08c61c1235bc6b70a9d2d9e224803d06252d8622e842e965712945954b5f910e26e457389d6927b058c49e4b5d880e24844564b5b910e11240968b5b02d606325adc887089204b41568b5703192d664b488ac96af059c27a4909921222421d3c5df0bba13da1d2c3a7074a13d25aac11f16a705044ef4b51823e05744ef4b4f862a23cc18c49778ae625dc5a6c80f110d169e2ee85a696971eb43d784f6964f1eb45934b498fd61fb427d4b4782c6221c4b787f4967b0ebc1d083b5111e21044164b378a76220a599c28511592cbe44381b50076063a595c4b310592c9e35a854e962b10b446f843493230eac4c84b1190be2242585c2ab13c12c2644a84ab03ba125a57ec88d095601f44f140cb9106099c03c80ca95f700d446b4af5855e2782579c3bf077a13d20c5c887089a04b40c588d903192b9e0d881b509f12b7e04289e291af0adc22683129087235c44844b3908612cc4474ad3910e00ec0da85b4955f221c133811f03192a86019817913b52a1e042888c8f671ecc3da84f694e31e0c1c2888c94df1e0c3be87811106112401e831481a7220c06988bf0199261621f82e708611aa64fe8a3b160628143d88b170d52281c5208aef130a2eac5098a4d160a26645ea8a17118a2c6c5f38bfb141226345d68bc117ae2fa45fe8a591822) (ReplayFast.packedGroup 6 0xb8416e8c7711150c2e279885310b61e3c4ce42c98d361932045c88d070a23c42c0808b06bd0aee65e888e852f0b7465440598a02222c02c81ab8c5a32a202cc059111a1b8402c888d03560a363be85cc835725dc1f9888b0916121423b805906160b242a38b5d0356223426b84db0f820aec65f89df18b613e4281828d108a1a1c33a83a70a9a06442ad88010c6e1d743368632851b22342a389df18b613e465c88910b9a140c0a2888b16ba2514444811918361a7434a88850f160a3433386690cca1edc27d87150b550a361aa8651121215b441187ab18362214024888b16ba1a5434e82d3111a17343bc877f1122107421f80390a060a14280858901ca1dac4e0828d0dd61ba422e8455052e0c5427b87f1113e021c1a28541045a20042ad875f09f61edc30087e50bb6179c2f886748f83122c242847700b20b244468511197e20fc4458cb911221d863d58cba8dc3271c441466d8b7a13ea2d5c6c70eba1b8220ec88f107e1eac65e43f388fa121423b80590592223412d81f90516144441f85ab083a0fcc3d5855590c220da2a3c88702ce3332164c1ab00b22234242847d024a173453887810efa0de4441888d111e20fc16485ab023a2234447883f0592222c5ae80a509f2151c15d8cbd0f5615522d5c2ef195d151e17785728593222c5ae888f025e029440789d30f560b221bdc68b06f3047c44341ab8616016423b848509160de441188290a8e0494447837b00b20c2c1bc8829091611f424284771046151c092888f035601641bc888b061620a4245847d090a11dc4118547024a223c3d580a516ba0b2608e85548357221c22481ab04b6223416487c119890b263be8781110629c405180170f561f0c44882bd05820b2c08e84f90072252c164873883570164446877d0b560de43d5848b090a11dc02c830b104620a42a380a305de06aa2d5c059111a1df45388477090a0bbc4b5437b8f820dea2aacc791121151e65f866d1116277c65c8891126e223c21f888d079e0f5412d82bb01fe1fec3fc84f90a0613ec3b08801122a155404385471106082c1d385aa8cdb2234445888702ce277c336826b115a267c44889370d3a1a54447844107aa1fdc3f9883b8f6e1732336c88d0cda20ec4438449196e063444180410aad19b6446820b0422021c07e866d0f821cc441d45578d12155c2c0483b8f0232dc441437980b2223459b82ef00b222344458477090a122c1bc80a3014e32e444885cd0efe1de463f8b5d1076222259bcccf0b99021e0438b368cdb221c44784410cda30d41e74cb7910e112465b4ccf910e059c3c08883199b00f42248aae9997201c28184f8998b0494447483b81460d5441b86950d3a20fc41d888f114210fc3f983d499870d544444379890a122c660837900b20494445888d111e20fc65d4c778d0e0e9c33a43dd98ee22221bcc477090a11f4245889107ba224402c888d090a11f4245837905761af40d589df083e109c1f483f103f2103427c857312ef29c42e64379911a20fc660837b023a22343a9888d0efa1e044418a71107e224400b8cc3025e0a2c15283c709f21f1c01c8b4d12ee0c5415e829306f20b02661c3f10e7133064ef8cbf82e222221eec88f07fe0fc4213841d024a0f720d5c059111a121423e80a5023a32fc1f481f909f217345388781110600e4188805700be06aa65fc41d0b9a271c53888830ae632bc27c473988b622221bdc88d0ea61ce21bcc37b06f132f63e4891b0f9d32ee311885f106d32e64cf89de996f00f40c6430b861632d62808ca898f3222422d8c7892970b9c4a54cb38072033214bc88f052e049410543dd93be0f741ea4cb18a0613ea14bc265111e049410683d505a60a5a657c25b04e222ca02cc0590a02222422d88910f2632a42b4881a995b223c15b896a9957210441b4ca98b421e4c0a8c6e91315016602c848502a2329e37585a0994b22240d588b90359328e08f8ca184ce082a64fc7850ed9326e1c18b66993304941e74c8b85721ad44f14353910600e41c180d082a322240b88430829b25bc218405980b2136c23b848508fa122c20f841d06a611244ef811d110e05440a68c8282a3277c4438b11035a269c02384f906de0da44b1414d9116188c5ae89df023a21840a687ab18f10536445883716ba210414281ad02a205341074c898d1e1a2c064803911052c4644582850c462d721a9c0a316220d4c641c43f111d2c46106820b05a6052c4b1836d10c222240a089ed912225863c9896090eb00e427c435582822c421a9c8411116186443088370f5622444cf405993da11244f6841d083e0d4c1aa808b1116135c26d848508fa122c4438be100b2222c443808b010a21d202cc43f0876223c40780851106046c02c8c7f8c46222a02cc8ad050a31e463f8145133e306c34a8885190622240248c5f00be01641884c838f56217c62b883d110613e41388311007e16043bd8bec98ff222444389df035a1634097804709f209c41b783690622227c01f81c30be531e644482851122267c61c81ad07d2011c0fc84f898ef0124636c2810b1927b64f6808518cf220c43ec78510f921d6441851910e931963d58c56835f22b414281ae98c7011c0d649ed890a122c17789ec98c304bc2da4c5f915a0a1440c49ed86a60d5418d857304e213e44f6811b9116188c445811b110e)) (q (ReplayFast.packedGroup 6 0x285c3fbcb9509c11f966388c8717ee29ac6348a6d1456143c64b885a894311d424387930ee223c424384750f26120c2448cc908f2336c25089e712e6305c6178abf159e30dc6148bdf0ed624cc3b886eb174229c44c987f706b6082c106888d17e20adc133826b044602744478c6911162c344fc8b2515c6288c3108a3b0d4e22b43d88a5f0d36222454b87f114822b2c50888f515922b6c4be88a515ae2bbc4c189fd0cca2c045028b1b162e281c50489b5131a265c5d68ba9178626645218bd9118a2fa44498c9d1046116c4488c7b12921f92250c9730132082c133826b1106222c2e0876b0ee2271c1ad86e70dd61ba43bd8787111a0adc27b8893111e187c33a8685104611fc250888908b6231c5f648f193260832463c867112122fe5328c8514da3254287885b93ea2fca429c88b10771754493867490473004444480b911622b4142869b1112221402980e48fef29c43c089930cda1fce04e820c8fe328bc54b8a9f13d22222342c88b0d2a1a144564195910e065445b81928b5303dc2d488828fcb2ff43e4ca59106229845328a6d0a1e2f944558a2713ea32546428c73187a230461887c39842301460747c18a92184433547b78cc2040c08489508f1f09c427c475f84160264108475d95c6198c5758b008e2b220c4fd8c408dcb30f45be46cf987a23046188c21181e2ff40d48be88d7b00dc0da81968d6b1e2c5c345ad844216b2336c883007a099c06443f187d208e41f8466b8ad222d2172c34705560b945e2466980660c4a333c88f09620ad44c4440181e603d4200878a8ccb2c1c4d98ae315d519363cb89328a2b1e8c49941318a2a04c22f8cb9f171613ea2f5ca710f0a0c422f3c11f032d16d66468c8f082224322d5caf70cd62be20a8c1510ed5156e18b88f10629149e3dd8c5689971d4c26a4485887e252a1ffc05b00ba0322045ca710f02149c4464059815a02bc27a4047890a11dc045804700b10e261ff8419112213e43fc8cb083d30dfc44f40599116188c447843f198a14441ea85d905660ffc20d888d09f222443f987f71112222c0b88ad316ba1a5434e883a808f11f424284cb008e20a40f44047891211dc4458059008e0e240534547937226fc27c45419862321446084f3987a31ca265c48908ee0164023808b1116122c242888907120c2c4488937197510a63be8a8702cd102e21d896318920dfc1c6839e871320fc27940478912122c23e84851116016423b808b008e14040d5413991e20d82023c047111e0494023813911050dee23189848273223c28882b7023722344e34047910632fc023837b13be046c66188368237173441f888d111632fc5388365023604e465c8b5d099622421bdc88b110632fc051837b115a0a141c4883f023a10a4205889109961732214c4f9085217321c4c04707121504445888306f622b414280a3197e102c4488c568a83047427c44cb8d2a1a745b54429911a29c415883648817222422d8c6318710f96448845b07d10e2644480a306aa315c1bcc89108b60fc21aac40b0fde2242023c88b110620a41aa8cbf01460dec09288ad111e222414287ab1122116c61c83f1035a102c089804709f10d564418829104614041aa888f1116144415c82b7111a2f343c083590eda1cc410584d10a9625a427b83e50ce90d5665f87ab112232e21a2c0e3118e0392185c17116a5059e538877d06c1022e0458829090a11f40b381e983d21eac66241e99112028c052888b1122116c1f883e9022608e427c837916ba0a1463189a682cf32fc04584850916277c0a28cb905de22443d5888f087e10c422e86d10995029e31185548117016423b8489014e220c04582b902cd022e053805908ee1214245848903d20de4445888306f60c2c4128b5d0cea0494447883f107a20e409789d5101217ac0458361010e16042c3877b099a1a74450430b824a0aea0f4ccbf13be32e40a28cc31211059e2e689c714e20d9209cc88702ce112415884f9165e2222053c0a70f2604e2091c6e71761029e1c4835500b2222c23b848508fa122c24480a7091211dc02c85470712048c1c4835500b2222c23b8489068a04bc092888f0576274c35a88091016226441b8b5d0d2a0c2a091c8870242048c44787c90d7a173453882ef16cd029e2ad85ab0a82029c4ef8cb9028a22444308c570fb61b3c44c40a7814e10a40f489768b57222c2a3877d0dca22642aa455b966e151e4468365117e0d7a0f4c9df083e109c18d857309f207a465d83e88a83222c23b848508fa122c3118c5b106e151c343811d0cea25bc4ef413991160e24242848b0a8232ec09c4541911614041aa893305721dc4538876b0dd60e242ad85410c5a262a2a0c88b0a020d541c4883712660ae43b88a710ed61bac23b848b16ba0aec21f82b3056e13e44468039062a0d0419e805d131604942d587710f0229c426b84db090a11f424585b511162d740a580c90c8a15022dac89f05a2330c4ef842710ba0fc22d5c9450c8a06422adc88702ce00f422489b909f226fc2da8c6102421f2209cc891023a04e46604547823a251442f80fd02520fc421389de8713016423b8485091612244108389111220fc447812502e2277c65c83f3828a24221c4c88d071222341f944f3911a0e0c1f9c08506c10e1644583a70fe90d562808296868b22341c1836485bb) (ReplayFast.packedGroup 6 0x1a9c52f8acb15b62bbc5f1897f173a2b2456b8665163628244c68bad186e30bc51d87b114822bac5808b17136a265c5d48bc31486231452b883114c6336c6348c73028e30fc2278c2d183a302c5fc8be717a626645038a0513fa3024027856b1421013e433873c8053224c47c8c0517be2e845678abf13ce1a9c52f8acb15b62bbc5f1897f173a2b2456b8665163628244c68bad186e30bc51d87b114822bac5808b17136a265c5d48bc31486231452b883114c6264c538812f0a0a007c00c8cdb1992224463e845908a6223c634840b18e6051c6428c3f14d6113c5368c2d0a1e30745f28c0b11562fe45138be713ea2f4c64a8999191a323c6068a071006201450289fd1812284450780290a02029427b89c10ace2d343a28bb909d61c843b1835b0ece0a1c15c8393109e1ef427887c68053222c4498993025e13d402784a1112629c40c38029006627044418309169a1e04345846b06b60e9c1bb846c8943142c02c88830ad61282285c9db079305e444442d5985230145ef893317422b3c2438abf13ce1a9c52f8acb15b62bbc5f1897f173a2b2456b8665163628244c68bad186e30bc51d87b114822bac5808b17136a265c5d48bc31486231452b883114c60d1c1a4876b0dd629c406d801f08f2336c2448cc908ea120c5de83c917960cd427086f11126142c5ca8c29180a2f7c4998ba1159e2afc4f386a714be2b2c56d8aef17c625fc5ce8ac915ae199458d8a09131a2eb461b8c2f14761ec45208aeb16022c5c4da899717522f0c52188c514ae20c4531899314e2336c16a87550e4224d23aac35b056e31a46398147187e113c6168c1d18162fe45f38c55140e28144fe88a51735142e4488c7d0816049421f8c4f09ea00a44e0873887932e846178acf157e2f8c4f386a712fe2e745648ad715d62c0458b89b5132e2ea45de8c0517be297c5658adb15de199458d8a09131a2eb461b8a3b0f6229045e18a43118a295c4188a6314e2336c5e98be717f2302c60e8c2d089e30fc63a87e513de287450c8a171426281c50289fd181228440a38125056e2fdc27a8c6f18d60f1c1e48c8d0626299c536850f17ca22ac51389f5192a321463e850b132629c43c0835b06ee15ac466450b8066220a191c3230635128634d8c510b2911b62b386d488a7224c0928c4f130a00a427a440b911e31a45c98c73117d0b561bb88670e8d051e4478c6918de321c5358a6d0a1e2f944558a27182627d206dc88b090e11d43f9875f05aa245406d84a108f2120c244814709b6224a0a3c9cd161a30bc5718acf157e221c3af890d14be2b2c56d8aef160a2c6c5048c3714761ec44c68a0d152e222464e889312de25a44f38973182e25d4282801f17be336c6148cc9144611b4205897312ea1d7c4b4890d12de22244498463028e020c1068233166d102e3af890d12de22244498463028e25a44ba8973111a17344e38a711326220c106823305ce300c0a6845308161e8c442876b0d3627a2236cbb50b9a29c44c9820d046a08cc115884d17421e4c3b589bf0dd61b9c44f880b074e142c142869d124e1a6c469888514220394602828f0ad219ac4f28b53110627e43c0878717e223c45548aab172a18244a084fb0eaa11b23f9c0970fe52d4e05e805902ae0c62426c793126513c6278884c966f224c2e6879314e21dac4e086eb0dce258c229880b071a1a6c442491588ea121c01080190b5a08344c985cc81b71e4c06d48f195022f8c54f851b173a2b2456b8aeb16022c5c4da8997175a2f0452188c514ae216c41885e1143228744f78ba9177a06a45ea8be917ce2ff45fc8c0f1816308460e8c31185a2304478490d911620ee4b4883a81b71284243847512e6305c617801f159e11e466d8c2909123324241876b12661dc45d089930416083416a8223013a08d444984db111627344b4890d10762c34445888713d2221c4448c9d12de2b8c5ef8abf124e1a6c44280db009a1b9c1d3856913ca1e244468bef0f0227ec48a49e98dce202a486cabf159e30dc6178993041a088c5718a3b161a222c4e687b11482082c4b4809d144608cc0a58a710dd6279c4438973182e25d400f8bdf19b632742298bb50dce015440589270d3619d45088889152e297c1d3896f0a362b2c3f88adb15922bbc56b8b0515d62c6c5808a09162e26344da8bad132e2f045d48a43177a06a45f48a53137e227c4d9839f17a60cfc5f38bff14b220c44f48a7113ce305c5ef8abf05fa10fc1ad8c690f0229844fd885b17f630446108c31118230f4639890d0e5e19aa486cbef14363074616844f187e24324f4c9c108b6117444886d10e0d27964ef830b028a22444338650937f10ec22a89c09017222c45685d50c420e9a229c88b101630ec4938453087605342ea434397920d0c5e549b397960cfc5e449a785fe2f2247ccbc911f22f2a4cfca7117421df4186835a931328744f7491593ca284428d8a5f15962b6c5778a8114462f8c0b68b9d15922b5c3328b1b141226345758b01162e26d44cb8baf186e28ec3d88a0d181227f45028a0717562f0c52188c513322f645f48bfd14b220c44428889152e014c5da8c5510b62f9c5fc8c111436308460e8c31185a23042278c3d187e298c63a890d8fca27bc50e8c05143123c661e844f14c630fc63a87e490b72a044438c0913fa28145038a130dba)))) (q (q (ReplayFast.packedGroup 6 0x2f7c5f48a53182e00946348cdb1852122466480530b1230140148a5717de20c419a8bfd14c22f4c6078be718422fe46188c0b1182307461e8c2d18e6113c61f8c9d028d061e06d806f05aa062444588d1030e0f144d7897685ab222c16a43039116008400c85ad041e0b56429807f0d16220a0c4c88500de222c5d881358dce1ba409a418581360e4a09ac69b08a6101a037c06f1116023e490812305a901be2438a1101b611e423a808f15c601bc2b6808900da01dc107818515021e4c60b8287161a2b3c2438abf1116297c5658adb13ce146c3f88ac915ae30bc5758c37111232742ef8921004a31a444780a517be11e466d8c2909123324241876b12661dc40148ba1111a2fbc3c089fb18121b9c1d3880b08a61a7434a88b50e3e24d441787430da61be43788c7d1086215c5da8bcb0d5209d44ce406f850e2c345678487157e222c52f8acb15b6279c508851b0fe22b2456b8af10cca2c6c504898d185e120c23a847901b60094447889309b6135c037808f15c62bac5808b17136a265c5d78c37147a1ec45068889193a177c490896f025e2f7c66d8c290912332409a81f703f60284119822b182e0624445889309ae136c444892112de120c2318b3683132ed42e6884d17822e845218ba9177a06a45f48a53031231a4447845508b6227c4488c7b136625245e98be717fe1f220c4c3030f461dac4e086e70312203c1d3880b08a62a0434e8695005222342b4866b0e561c9c38f87c5126a20bc3a186d31086215c3ff899c8607173453888930942258c1cf82fd06060d6c4e380c889431e4c4e04135890e284423c808f15c604d43c988891126118c037896f161a036c241876b0ee227044c9818901562a04014888d0ea61be436a89190e8d04d61438b0d159e121c55f888b14be2b2c56d89e70a361fc45648ad715e2199458d8a09185e30dc51e87b1131a28340378a97193a248405280db003e2f7c23c8cdb185212246648475176a173442689931742083c055818515021e4c602876b00521b9c4468bef074e202c3c087790efe1d4c3cc85690d3a27ec3a188f110ae04d213ac7ff191d04d655489411555023e4428889004200642d6808f050208740a18891026a09ce37385a0826b222c490880b0267191c32480a38f26226a037c88b1126135c4908b0d004a036c0978021003e11e423a8487013a01bc04b8185029e2a043c9876b0ee21b9c16a880b110a0a143c5888304e61e0413a888d026a00a40998ae301460872012c0250b9911ae04d80a1041d025e04b809d041d0f163458852804b224c4c98a7101b611e423a84870906136c26b846b12de2224012809f013a11641078883029e030c0778103110a193421f879d176226fc375889f06260f1426a402588d6120c25080db024a1e241a4888b08d6177c4908b0d14e204b4540884d0f261dac01487a50dce2b8c62782d508a62ccc013802509d62212250c88b1112177c4b7888d087e1e4c2d089c10dce116c1d3845309422242278c45b112113ae04788d2894315a4335871f105d11b65548aab172a271216ac2d5111511ae4c98a71090e11d41c9840b08d61e4c4868933087e1dac3758475090e11e44c98393133e305c2058b0d1116135c26d8a7101b604b45408be3024a279c0528c2f0a0a007c1438abf159e30dc5ef8cdb18521224664820f132a08cc1158ae3147600a43d8888d17de327452087810ef21dfc44189fb0d423104019806b14be25fc5ce84f515962b246028003055a2b6c56b831b15de19946018b1b176a2824374898d08a62d7434e869b152e28444788aa915562e544a0860910ae2dba235c459121a032222cca710f02223415b835a88a7188430f84f680533274143802913f627e43b5857d0afe222c373880b124e19ac1c24393911602841c9440b911602741c9c20f10750c8e010801f00320c8a143c9cd111500a64998487014a03e4602834706921dac06d8bdf08f2336c6148489199211d40148bf112861e041c9893514e2220c44584cf17422b3c55f89e7014a1a9c52f8acb15b62bbc5f1897f173a2b2456b8665163630bc5758b01162e1aec4c68bad186e28ec5058a41136a265c5d48bc3148603e44c986e903521be45f48bb514a62ef452b8831050e281c50289fd18122844205888b003e220c010878b03ee1a8402c869b0a0221fc5ae440b841e25a416a439392662e845678487157e279c05286a714be2b2c56d8aef17c625fc5ce8ac915ae199458d8c2f15d62c0458b86bb131a2eb461b8a3b141629044da899717522f0c52180f900522fc43c08883128630141a383490ed629c406d8bdf08f2336c61484891992283c60489fd140a281c4cc8bd917d2294c52b8831050e24d2191c5ad0d690b5634d880a850f2e8437586f90de2224c5da8c551796284c5f38a1717fe2fec6078c0b184230746188c2d1182113c61e8c3f14c631d40a38125189e00cc27a40f9982e0ddc60c40a58042007c5128a23170a03e4441859b110900a6602893317422f8c4f38c2f159e2f7c2438abf18521a9c52f897f173a2b2c5648adb15ae2bbc3328aeb16362c045048b17131a26d45d6899717521b3c1a3834912662e843b586eb14e2036c6148489199211e423a848709060b545da86e90dfe1be437388f9112600a405282b7087e0c8c22940a5980a2f7c5678abf13ce) (q (ReplayFast.packedGroup 6 0x49c0ca8be5822a0842403c3550a0a201a5edcb03159e27f2543c83f150d08b6116889e9407280c3ff4bd1827a0fd25e6c80313392f1609289ea976f0a2c09484f88b7716ec44a4bb3825a27aa5d7c8f917692eb666d886b19b92e7657886649657129444a84b5165624ec4c74235846a08c427c4b8d957e189456048d5912611245b946258c4a222a1e9c9d911aa0f4a5c4c4f319092e1e37386e909ed19a61c1866896db0e0c5b64b83911e0adc2884b5782d62d5a5beca05140d121627c80390909010644782b716f900fe01f8041110d2df625289d896df0adc18d4b6d80720c725aeca1913112d361d484a716992d564f3888514222f743574715903a13da08cc12502311a9e4f386a70e292d4e1378bc0969b223c2208b88966f0ef427a4b258c2a185c27b422b8ed208ac60146a78d4e146c591c59b14212a86224842e94c7021c0428800914f223c15988a711aa2762530c88f09f20ad44324a5f979225e45e54a538ffe293e5808b1687732f241dc8bca813b027427c4a3f85260d9251ec9e301360d923ffc8fd0ffd281e47e8a06941323f45044a3991fa28fa3d8c8fd0f61178647e85e08dbb23f436e4a33887e224a518c991087e10da069c883006e034a50ec893076a10c2506c8930742282e22084308dcb2ea45e181a914862fa45278bfd14ae303c0b08c2114ca113c3728a4693e3223c09583fd07a927be58286650cc62e324f5c4b104150d561aa8beb09f127a61d7889293cb219c4e6c5690e792716554860915551d36362874d12691c665e4871917951d165f587448947128c27249379122144c49b87dc937f1df437187748ff73244649894918d6287a1c4cc8d191e1fec1c449b5907e31920c0c181111126ce3be88e48d1b1a0c34688a085bf29c43be8b66852f0b7c14b499f800a13ea3a2c3551995031604b806e8187030c06283128903223c288843f0647044c4ec41c9913231920c1c07f06450606449848109120d1c4468181030607243a2848916e6224c4cf848916e6224c3d58c82933f267c41f8c82933f32ec445474591220f943a281451116221c311899f1353137c4b4499f8912224c5b98c8292d321843c985cd195215a44b4866a931b22440a183e491cb1e4c4724985844a087c44f49698e3e1d0a476c14511d924f6135867a9233220c077806e83d30e2c0f44915922a22421f4c1450b962224448846507d12456232885491fb2c941358b228d031a04478ca97153d0e266468389191d23b63d98b8291bf12d441f83608297082c0a5820c9187149427b48c18ad62f3a0b3c77d14e2059c12d89e2917f10fc156831290ab224425f8854917722543c48b6c8ec705ac3b148b991060e0c01e89ae877b01641de41b7836e06cc44f454b8a9622d244dc4f90b5a020c43fc09708d601b4055485b8f32307242bc891107e23f2427c085041520ee3cb876a90632bdc1188af886c722341b188c306c920be51e8a3915ee2be457788ed15c5202e4b18c068fe320c43f8480593e21fc23ffc9b5132d1fce5188ab68d031a0455c47f1987a298a3f2cc3d18e91f264c68b6313d62eca349c98d175d09be4c68bac84d709ac443826f0d26220a1c9c01507251ad601086b481a3220c078805901a10dee1bd88928f7b22342588ade8ecf12fc6294763815e2f6a3aac17118711ade3d686b68e8b24f4449415d82ba2d52378c98511251b561768aa08b07224425f89a8877b00342c1411f809a047a172c3bd05c90ee638b89790e3228ca1c4c41b07110c2e1dc830a8d9f237c44446bb96ba222a15ec2b905791aa6517897e8b4715a42d141a18c220682347c85d139d16ee422898e8b1321844c743b7876e0ee427a450b929e2782284c6d1112113ae42e889089ab21743fe448391261e9423ac43f0859113e61888c08763220c01980d087272bcc5e2434390c21d0a181c5bb0a110b5644887eb0d921f6a14cc3b1076613d20d0c54d0cd503a644280e9117203aa0b0c83114c1047e057816117a103964a4889081b726cc1a1889e804b121c23a80db004a221c468806d012e047c24185cd109a29c44c9820f0cda08cc1158781111a1e2401a87930ed61bac44984db09ae11240b5843113ae156c14c889f051e222422d81a1033e2244072828790ce1b445db40f981f21e6444641898f021dc203bc88501d222ec469406d80da01dc107406f910601fc350402580de0094203888b030f1e4c3b580298dce1ba422940258f2600946348c29090e11d423c806f030a305c5ef8287161a30bc5678abf030e2a0452f8acb15b6062444588530d1e0c0c5718aef160a2c6c504898d13ce029434589fb0d4e2f8c4bf8b9d15922b5c5758b01162e26d44cb8baf0d36284460489fd140a281c5d58bc305aa173453889af133e26645ec8be9072631545f38bff003e2a5c5da885b17f630446108c31118230f46398c37147a1ec45068a4314a629644188a6119b61224664802917de327450d8147081730741cfcc3f185a113a1c9c287161a30bc5678487157e061c5408a5f15962b6c23a847900de062444588530d1e0c0c5718aef160a2c6c504898d13ce029434589fb0d4e2f8c4bf8b9d15922b5c5758b01162e26d44cb8baf0d36284460489fd140a281c5d58bc3030a0b54205820f00ee22242e68a71135e267c4cc8bd9186e28f43d88a0d1486) (ReplayFast.packedGroup 6 0x188c4b44d27911e04ac4a2812907a9348e0b881db028230ea690c1e1047e0caa68ec6e1183634844428b1105ce118c36a8623121a19d434586871a46223c25382b31a3a082c0ee80ad0256031444280530f1613e407380390f260e440c48d2594e203321f6c891027a0ff41f64cf58c461ecc67a4d1984423462690cc1b1a42223c691c62319ea1ed44b44d21910a122c23b84890c46243433a868b0d0e220c15682b30daa018402381250ebd0186441805909ea257c03081110f161a8268fc96f11f530ce2318c331a3623ea68ec2ad1462346e0b884f49a3304ac4a24d17875210d249dc98f127620b268ac6890ce929165da8a4d148a2f245e5871917821c5c13785f11a272c0450443038a361a9c508830313f534463ef891f0fc133b64338cec9a1f15ac3294d0d88d613e222ec45d11252d5644189fb16a92f5e5eb8a5498b727e44418885141e316c2cd8d0b96fa198c65f4d09997e27fc68449b193622e82684c66316f906560d88194996f221c1338cb69a0f0ea42414947864a251a5bdcc6917fa303c52d816116f534162b48748922720fc48945778be2140c11a450f8a1e15da660cbdb1981340e3dd8cba98731e0461c4d01973e16ba67fc6931781256601b818e83c7078c4ac4cfd907e1d820e4c297039133ee448885d11d533e62e58b8699ef00d44a74cf5907e15523aec75d18c133ce28d896699e32f5c5fe4cef89560214107411f823e13d261ec4b7187916ae5e98bd50e32284c2d58b7c99cb1e4c4df4cd99122219c3688936999f2b3c56b898319b133166088c20997f2b3c503c81716fa2fcc5034237930a0cf4662422b845608a4601422d95ee2be411b822c8e8b32343a28c8e96f72fe466741478fca051c64288a3192a29ac5bd4c138f1232fa1dec013002a0ef251cca390f911ec63d887c897d328e45204a358f622902287c50f146929565f48a5497ff2fa45ff4bfd97d22ff23f9c7f318251a063408c1294132c745044c0d956a303266fcce51129255e135895699a7334c44546738ce6222a61fcc3f112906ce0d98886872700441c946b5803e1ad2333c021003a199a181ccdf111502be3d78302805b02bc0164b4d969a223a3aac7551111169e30f87af0b96169a162c6d305892ede0508bb698a722146248c53113d330658d8b1714123302676c5cb0591082e0ee807904150b262b582c88cb3219c2e5865899d7129c2494aed8f16039a03ac08d00e9281e5768a06999f30846058cce883310646464cbf980a32fa62bc1611842315a674cb011405331666285ac99cf30146054871913226d23ffc8710ffd339625287890935226e47f84ab1135338e1e684f6883731ec448888f18d2252420d4ce1985a260a455c9f5115515662ac8c0c97cf26645e94bd597aa2f9a66fc69b19a533763318b0098ab284428d49bd867a13e207dca2501f6288a455c44313e6143c4de8a35115615da5fac44f073e20143f28a6517e919ce34d86728c1f1f94642452980aa14a2181c60f060530d65e48bcb0e3230d247ccbe711f2315266dca25021e288a66ccbdb044e2c02083c1070f6d335e62480cc99ab2c6c5044355991a0d546474cd38c1a1a244564cd187462544603405f80be1e3a1f0cab318190f6e1f083db07a5333e2278c1d09e60e7c0a34bd397a62f9a666c07f0ed1167e2cf8b4899970ffc27c4cc5866e2612661c1db03ba13d2660c26f0ffe1b9265fcbef0dc9106620c8c8e91a30834468820e997b30b456c4cb9985a27f2658c9bd115532be50983b9142d32665d58bbc9907302c63ccbd317ce2fe263ac235000a17c25edcad917b531ce00285ae97b72b8c3ae8aeb17b5318e605840a98c32c5c3ff407580ea277262dc9f911062214507859b13fd315e2278a6509e62fd66428c9516f727d45fa44a384d2128a45bc31b116e0c6214cc88f094e04b42268299079d291e447844d0db9106e53284f316f6291a20cc419083613e2403cc8d100e323a181c5cb06051b5602680af0da9314e13b80e6805b00cc016438b84da0e2c2514c41911e129c64c46dd8dba223a61fc4b9187b127c24c49959426285a489c913111d0d161a28884931302f44ca490192021e644c44c3b824a277a1e9c3d3111d152e310854a98731e743b9454b8ad2152a5f6c26b0d162fb211acaf7046a2be261bc5c912112eb628284fa922704b45d64043805e010a385c70b12261c3a61ac71709f530c63c9877298131b443d0804f8ad6013a3fdc89118f632043fd4a27944e22aa22fc45f18052f7e3cb8188975b12d441f83ce8dcb2f7c5d686e4828f2eb40a345d7975a175a5c6cb8d13ce3022523cbad148d285e5ef8a168ba72e344f388fd0ba521c64f38b8d10e129565ef8a54918b2f7c462416d93ce05b24ffc9e7171a27fa40bc9e7171a205a480cbdf171a279c47e890092fb279c4be4aed93ce2e3457647a793ce2e343d346af93ce1aba28dc9e70a3530b65c688a48f7f2e344f387be95c32e3461b451f971a147c566cacd15c1143e5d6850e91572eb44554be797be2f9a609cb8d159530365c68ac897d32f7c5f441b384c606cc0c94c07825a129c1ec48eb8da21f7a021c04313b5126e44a849b11d6124a5bbc65d16ed2fde09089de8dbb04b425383ce8bc32e345ef89e70bc2285c5d786dc97eb2eb45168bf497e7089c5714bed910e))) (q (q (ReplayFast.packedGroup 6 0x15ac1a1871d0ee103fe4518c9081eb1e740a840f38c3226d2077c28110b103ae0b18a0a81af05e468d409385ce024a04ac0ff022e3292049c9c701de0ea409a888511060ab41168135110a06f406b8ce5174203bc15688830daa330c1d482b717de0acc19a8bdd13f62c3461484d709b61e6460284a700a6284468e8cc9012a035c0778135110a220c36a8463075223cc0a681bd00a611e44358093002601e407582fb05fe26bc48640eb86561e4c6994095892a0b2c03380e301d60a0413b80f501e21e2c2da82350a0e0fb443382bf01de0acc09a88851106014c075878b025603d407184d709b60ea423180f3027a1bc40cd815b045e055c04a8438857f31ec3c985f5138a0dec28d8a2f0d02147c0b6853515ba20bc51a8ae315de27bc66a826f1496231452b81631502327454b8b8d13fe2f6c5018d0b175226640d48bd317fa0afa165c2ad110a220c36a83a909ea024c69188c6858f05142c642bf97f2303c6058c21183a2fd204ac2fb0661024e156888511061b5466182b30752014c23184f502e2046461d8125057e054c25383a9110a014c2318d2318760b1c0a28137059e2bb43c58095050a03a42b68093124625d215fc13706561e2c15e40d781de0ab409a888511060ea411680ef0752035c1bd40f387ee0fe40ab40d7837a2c3409a8a110a3628bc340851f13f622144418bdd02da14d456e882f01de0ea425384db09ae0ab436a8cc308c623cc0a680d719ca2e8451a8d1d092a0adc5f782b3066a30a43cc8c051992058c0b88a8109ea32745c684ff00ce2b64578866519aa09bc52588c514ae0bf4442838d057e2c34508851b145e1a0456e8ad915e2199466a826f0f461e64602805306521be45c386fd005203cc1f4889118f633644338c6b0e7a05845328a6d0a1e289c4fa8c95190a13cc2278c21181e2ff40d48ba918c22f6c1658cce85fb1e8c3b542cb8c8e0b06343867a857f32346478411082e055a06bc2ad1106135c26d83a908f611e443580d7045b016411640d78752035c116c17106f5035e1d482ad11060acc36a80d704660e343d1846309ea34cc03c807512be1a842b682650e7a1b4437c8891173219841168484857b0bec17f80cc84670c1c18680cc834708cc11784f881e72214079827703460af2079c8d301e61e2c3db8bd0857b19841fa41bd81de0ea423188f30869055e4428c49113e09dc03b40ef85ce271c3cc80ef06a2055c634888f026a22140298a111a3a332415c8463110627ec5ee85b11a420af416082bf05960d342eb8463110a014c6908a110a3628bc340851f11062f744fd816d0a6a2b744178b0d0daa30145f7815719920bf4441838b110a014c231834b03ba01ac0338473068a03ac141827701ea1e2c6298c0312c606f217ec89118f60b1c4a4832b06020bf464e8be7174210d45408a35129e2e340338c2915b20d145788665050233020dec403037916c609a8a11110a220c5ee89fb1a3a332415c84630b62175e48284ee8b6304d44428a1111061b543cc8c0501de0d445f78c69111e34742eb8135110a0e3c0778d1d076a055c619806b076a220c1c585b118660c1469881dd08e5175e4488c7b129233945d085d7129e13fc372c5a71951175e64e8883071630a41c7851b145e1a0428f8bdd13f605b429a8add105e2c340ab8cc908c614e45408b8d15b22bc43328cd5147230cc21a826f0dca077403583051a62318461f8bda88e70ed461e415d83b60572077c2e701dd06f60de84728a6b34ac52483e081df271c09a888511062f744fd80ef120a284468e8cc90572118c27740d781ae1e2c66b84f502e2076c62e44ef866a1e646028b0d1852223c28d8a2f0d02147c67285cd0f26168437386f9005232746008ba10dd224d435d8a810e9e250c38e871f0d2a1a746958b8d0cd62a5c4ce8add15b20e9c5c38809105e2bc43328b250b721f1451a8cd5199e13bc1378c611556292c5d48cbf118a06a45bd42d7993a27d2116c13d07dd081e09e837882b3169c27b40ef938e04d444280ef02b20f0c1da889111061b5402c894f03ba257c2b68867014503be07781f58f0216fa077c2e7110604d44428b0d17ba27ec68e8a110a3628bc340851f08c614e45408d2b171a2b7456c882f15e2199466a8a390b9a1df45d0826f086a0cd452588830efa2e8453886d507161e646028c29161a14d4634888f00a6332423182fd061210ec3c98c9d11f605c4077805902a60aac1958bef05ae0e34462822d14ae05840fa81d10fa2126c25c891518f6202c4a482650dca26bc6308207199d07d6441853518d233245718bdb18c22ea40d48bfd181e308422784f30836175c6978c6f04ca0e7c4d78c1d18162fe45e9899916fa27f456781f51a6d03be18482fd11061df45d08a7110d61e646028c69111e34cc066832b01ea03cc07780f105ae34bc4b18355112231ec25c86d117b634d43a34d37840e124a69acc6112861b9213ac275191934ce36981530e7a13d42b68cd783ba257a198c88305fe0cc466b4d3191060c2421d8cd69a5f12ec25b896290ff01fc43f45678ace1cf2696c25b0b591fa601486ba8b3f1f9c3f4859e97cf058c5504135826a023a5bdcbe716f504d63cb876b02692c963438b250ce914e62248538871711141c54d2b8d522e6c6064d298d3614da576c8851a422bb268ecd1d0bba) (ReplayFast.packedGroup 6 0x1336326888489972234672441d92b213e216fc267109d0a9e4448ae709f204f465242958d3e1e6a108c7bb0a9e13da0d6cb2f09f1026604c859e823f047c445890511120a5c3c986190ed61bac341889102fe223c15b888d108a068429340d38f1603cc02384f900b2034a046c1b1011904ee23182e71801023609d81ac80e7023403941fb852e33d2090ca7110ed047e08f89c71106329c16f85cc823f329c446888911161864079848908ee241438d889102fe223c22083cf0242047c3c9876f0b8207ea08fc88319360e0c32689e3110a01ec08f41fb947a25aa0bfc84118c903ce079888d055611dc2fa888b01e622340fd80851106020c04380030912241410886d302fe1734538878508920c4c153803f11121f44335816311061124445838512b609ac5ac8587099a208c341845d11221a743d5885f16d61f7a108c489120a278465341fb81e6122423b8155055622320aac9e312ed03ce23b847d0916135c26d89050f7e054c0aa82a9055a07ec3df82ad111e0554445890501e6224437c41fb8b9a223c41f84490572222c3c087830efa29bc44182ff04ce0274531807f042213e42a3805d067a015c1a087d11112058c5af86bd0d7607ec14282951216227c44884cb0fde10723e8c62d0c5632a2108c34b024e109c1088cfd1299027644182670222234433683ff01391f160a287d307c91efe482888b0f7e000c22489130392241452347bf9122005c00a87a50e37241437cc8890d07116c600466584ce16b41658127128917d6447812d12a5175e63d8c7119021fec64b88aa8b771dc439087468b632224231805305f904e6446813906bd167e44680a1027213ba29aca2f11122a5c54f85348a2b2b5c57889ee89df028404c835e890b0adc1b343218d4e28bc54f83e115b21efc66e832088f701e406b4473910a2d242cf85230ced10e603c8350883f22145088bdd12f9105e2ae88b4880700343c4807d13b906fe5548aab11122e940df43f58152043465242bf912a0afa1f6cd0711250fa63c288e48727220c042826711710e464fd8883110a28445ee8cbe8697049c5f28196828f31f40a3889086431a9c5178a9f07c2259c6168ccf159e068e40b87ff17e6280a08bc6250d75029e5ab8449086d018e17380a7051a10fc0d18895022e2214588805300c617344e38a7111060c6c19083450ada21842d0879306950e3609583fd07a1045e0d18116871734641654351825a3282191c8950f760afa0d1c1a3030d0c7e19183ce85a30c7c27a415b882a0b4415284130f16056c27c431f9986016403a41a38346029c1d4896f06f5068e4d680a70752118c0d186f0858f0a1416341a38cea0d4420f84d709b6029c253806304d61a2c441831f19ca22cc0d18945042604ac666431f8d16220c20f8179014e0ea4031848719862784426831f11650d4605383a908c610fc21a43018f2e0c02053c88f014e225441f8092869b099444f434b8df21cf2198c8c514ad029e05386e08583135c1c540a78f26029c44781bd8b4e1b444f28150814f1e4c3b58771014e13440de85df074e114c335871f069906f63b58029026a2214198877100c630143cc86d50ed624cc0c48bdd14220b7c54089fb171a146c6958ba1161a28bc3408add15b22bc43328cd504de147c4178be9193a1be449a89430efe30a463e889100a631a44478675080e0b0434182850d3a31843aa88cf04ea06f4664886109121cf41c9856d00b2335c27a41a3865a0ccc0d1433191220ed409a8a110a3628bc340851f110a2c345ee86d50a722a046958add105e1dc43be8781174227ec51a8b8d0ed62b64578866519aa09bc053835111220ed423188fb02e232746148d1f18fa2c343cc8c0518d2223c031861f0f6a19d420382c10d061a746308331069632321a8c6f9126a1c7c014866b170d029e09a8a1111220ed4442877117ba1e044fd846306a21c6c38e80a7199213ba1a8c76b069b1be449a434b991e09d45e643319992304c0de839317de0ca666188ba85f712ac0428328858322441da8bdb199e0bec160432987061e241b3422b8d3608aa183c76b0d361fa2180cbcf08e108ae31086ba8347068c11542fd8502270a17dc649122a191c11642cf998633aa031c2e700c50b2e2d6887f09f10afe42e882a8233073408c415b80fe02aa049c8950c461622031c093112a056c031862d04ef1774654415b80c625bc049889502b60dec117888e82b727a40ad882a845f225441f8588845b1b4c39e41bf837e13e20f0c25d03c10426081810909f107860f083ea837706ec44f420f873e320c60e41bd975206a45e18bfd1486303c52a8a5d18ad066e0b18a0c82b720b442e885682af227c4c28265041d01de089820880c7024c44a84630c462184415898f13d220fc447815b012622544308623131e20fc44782ad022e221441589e908c6018c05680d70de1018e0318093112a2184311898f107e223c15688f30566045c442882b13d214541bd817100b21e8c44a88610c46263c41f888f096a20ac4f4819b0f0229c438e8747068615b403b89f10a1101de442878b090a01dc0ab891883370e444424063812622544308623131e20fc08b84b50b7620ac44782ad11e6221402989e908c60dec06b8b1115da0d140318d2682b7220c5a386f082af0a1449e4117912a2184311898f0f2e)) (q (ReplayFast.packedGroup 6 0x2041c186d500ae20a4171896909fe122423b8a3d02720aac1a084f482ab17344418043110e015c41489c7104e122423b8155008e020c0d7813882ab015c4418a7105a60adc44787ab1122116c15582b1045211dc2448043110e20a44e3820d11162d1c35d8b11104e1e9427a8a1d009a112c07780df058e05540d7808306c1055644389c711161a2c27c85030b4615a43c980870af6194409c84c90eae0552169c22908ee122402b8829138e278c043866a846f10fc656831b0ae61eac1388166845311dc2448043110e015c4828829138e083444587f50bbe2d1c3dd87b3070a224444784d108b60adc21f876d086229c43d28a3d008d083644588290fea177c27f87b3070a223c26882b70eda29c457e42078da60f920b3c89109f2254410340a9983e0e7a02bc0570086221c23b80a9025e2e0c2dc89690b9a29c40218887046e22142458477015204bc5c185c311120d440a5820d0b72122426b84db045204e44f1804705a60aac1bc888b0d761a7434a85cd0ef61e1c43088371072059a1bcc8830daa0d6627a84ff19510d460218887015211dc0978b830b72021c17fc66b195108de0218c1b110d02a60218887023e2184054421191060aac158805909f21e2c1a940a98422220c1c1847701522e0c0218887091211f4245888b120a08dc4a2808500ae20dc41f89e30b3e0aac02388890daa13d414b879309fe0ef42b6873d0da61b4436583e5074e23b211bc619195508464458043110e27240d58043110e24144e380a9091211dc24584d709b617345388b83042208dc0218887010e27242d18ca8846f04e404589e3041a052c15c82ef111622243fa823710421f1c225814d08b613aa11bc2d311161a2c45685cd0f0e1dec41b88390d0a1a740b3c8a10a1a227c1b6816684532e0c041859f041a0846420855482431e4c3a140d388b61422062c88f056e1202054c0c50086221c244847708fa241409080d311120474114888b052e04ac44780a9022613fc03e888906f2169c2e6821109ee29c4645422989ea0134588810c81a7048406980c50086221c24484770916222c1148883010a08dc3c982970706278c12d862310c20d0402c82ff09fe0ef4039856d09f21d0c39e85030d961d5c27b83a70b6d0d0643082970f2614040238377126a1d0c3658b6485ff220c3c5838300b20ec427a42378452220c04280d3091211dc09c422981a6010c443848908ee272411487930b8205441b080870b4508a602188871116122423b862310c222240a481af09f2140c2e6877b0f0e222c44386230d761a74342886113921a2c3c9815102aa19ac3ac8757010e15ec450808b0c02223c40485f2835f0ddc0b3c79302ab1dac3a18747099e15a41c2414988fa241414581f906e2210c42e8960821b02a408686ce8243010c443811f98362212079c7971095034e079888b01a60a5c44c40f38b9a1cb42aa40d38d961b9c40e872910ed031644580c501a61f442aa40d38e5a1732062c2ab018a20940018043110e122423b888b0b9a29c44f1808717c219d433583a6818b010c443848908ee222c15580c50d162f84441838313c5031602182ab091211dc062838315bd031644382ab0006220c02b8837115a0e140aa80870c8a22d202bc7d11115010e4828043111e110436e8057013b0adc4464057823e010c44784770916015c08f8043169a241444784410dba097407984770916271c4418d2700fe13e403c8b570086223c370812d0882099c35e888880af0d44370404385de010c4e38477013a015c2448154813b010c08d805701a61124079807d0106011c27a8035062625da02bc0c500860274079805702420ac411b888c824308dc446807d0106011c27a8449006a020c04280870b9a1e1c445862311120134573818f0d161fd435d8b11035e17b434e890b028a161c44885a50f56217c484405785720314021809d0892047c24484770916135c26d88d1024208fc17f89c7111a04e42cf82b705a60a4c02b801b04522224483816680af222c311868505260b4c27c805f00ae0d040c7889f0fea1aec0a485e90bde1a7448588910b9a1eac5b589d48243048401a803b091611dc08f88d1018a010c04e80f3091211f448289c7111a04e42cf82b1176e011c27c84f501fa13fc444816706f2116c22e834b99520a5c2d94237907e1e041ac40cb8442032a0b3c88909f22b9c07e8ca48243010c06984490ab6046a065c223046e0ce41a084f88087027407988830086047c23b848b008e01fc651404380b2010c441803d0dd61e9409080ca8087010c062c1631111010e245811f01a6220c01e84770892099c1a58043013a0e4c44680f31116016406284f9137229c40b38883013a109636a888882cf13d427f877719e9010e08f888304ce0274079848908ee122c00c801d008e018402c816b05da010a04ec09d0032034c01d801b110a059c21284270892173453885471836063a04ec09d0b990a56041859f11a102764428167084a109c0698449023e11dc2458a71085226e418a809d110a059c14a409d91060274133807f069613e2214c88502ce00f444182958f0e1dec442879d08ba222c444845b11221eac368829510ba33ec2e388a90d2e11ca0b3c83b120a1bac41140d38dc6132c2458477023e327c4418267010a044467784890eda10a40b380a101a6) (ReplayFast.packedGroup 6 0xbb45dd46b1912610fc68b469f896a129c1b142f191260bc447d46979122219c36887dc8d0707444a240f38ad6219c0794641910a15ac3cb869b0b2118065ca8bad037d17b668888908bd313dc36587148bc7272c28182dc8baf221c0b18cb68b771ea4362809a8a2311243d285108b731154230889e8b6f13d44c88bf68b671bac37185ab889200f44dc45a580c611f444345a386ee25822cfc309135d15ee42e8473124a20aa2b9cbd30b561c5c5e4454f8f4a078a2a6c89308b60ed4219454380c6221a1c2c4bf070914e61768afa8a4f136c44f451182c62f1a1c6c88f13e223cc1c6450d99d62252285c4a70d622252284c0590922220a275c7f315521a045f184df95062a044718aaa82cb222444381650bc513164488869098906b634481ac870b0e1444a43218f4e0c82268c68917d90b3e167889489971fd444544c98d06224a077c0ef1111100e0ee8402811b0234444419b88b6066a075c0eb11250e361c6888e85fb0bf4444422b8456222a261cd291109124668a888a89170efc691448997ce224a23ec2e70a7111de44a88b1092106a61a481a880e702b4039413b8276224a08cc3ad02310bce179876285bb0b7460b44738d1e2252221c01d003206fa216c03d155d10a6447812d0851105e2a18416885311344cd4427912623ec46d843487ef0fdc44a4401887e15ca1fbc881112d041e083888c87cb035c49f43bd8a0e272a1c2c4c30ece0de649c882a86c724ec44a435190ba1d1a086c6eb02190d363758a3316e50d1637588d48683222c1d38b2485ff11fc67142dd983203e451b42d382c6221a0d6c68b17da06b2163c619108220ca15dc88d0562312c1388362851f223415b87bc820f0aac4f141018f6e041c0808950851b11242ad421d86ee28da050c0a1011208720d3c8d9034d08de44a80931272309a114c83f105908364498171078610aa0f1c893087e0ea45b941af8a1613d20d4c07b03c506763c9885d03231b442e34185887e2dba0b3c08311a1056e6088a5d02c22994536850f144e27d464a8c8509e6113c090cce71845047e25a84ab10650436449844b085903f60868209022a03f436740479a1234045be40438086221c023811e80c31eac4474047808e222202bc88f09f20acc432404780ae223402385cd0e3e018407fc6d301371e4c49a406180ae223402389050086221c2e6872b0e3e1c9c244847708fa122c14b88610b420bbc373888b0c46271c44186d512d2258428085dd113a026c4488843164a09ac1fd887900c1026e44787b509be20dc3e282ba808f026c4458057111a2414021888717de2a0424484770916135c26d80470fa203fc02b888d0242054e17189688243010c443888b00ae223402386bb052e20fc00187b309ee20dc32084de81ff222c03189c71106223c156843f13b20bac4f086d318d61f4460b8be30d02147c4fd86a71a562b744178bdd176a2c346148b11051a17340c28ba1116629c45678a3512d615cc28a8ad7030630bc66a8ae3183609bc5758a11152e2c045228b8d18c223144fe8ba916fa06a45de8a1317fa2f5452c8bf902c23044610844f09e603fc135889d12d103fe508818315c630bc14d8acf17ba2ed4614806d171e056c06d889f142e0a3c19f8a1b068a216c3c98055073e32743838c6f08ba321c5d3843114d627d40ce84431552143c4808cb10bae28ac07f89f2808f015c44680471116271c44186d518fe048427a850105fd048627f81fa808f015c4468905138e220c36a848908ee122c26b84db111e10fc0908057111a271c44180470daa31fc24482d1035d04862408511024a13d402c807300f2257c2b687930242206c448412193b2223c441886508020fe41fb8039019a1a841bf834c808f0ae44458057111a24144e388830daa11f402384f50242054c0c884ff052e340a0a9c80110422582090c88d138e220c02c888f05660ae40b3803901e2048444689c71106223c159816700720ae40a981918e3a17320a9c88301e201643988d24824325ec692409b80ae22344e388830daa048404d804702a604840438057111a06443a987328323015c4468905138e220c24480150daa06420a9c07909e9048602b888d120a010c44389c711061b54244847d09160484106819111160ab40a9888f0fa220fc445876107ca05144d4420d80ae22344e388830daa31fc27a81af8a0225a20c8c01702931e4c0a441858006222c30c868705ba211435d889d09ee15340c88185025e170c0aa41858c6e18ca0aac88f055a1442090c0ad13ba21842b687530241052627a87a513c21b4c3a9893480af122423b81550daa0e0c0c28047010a06bc0c2804702aa0e0c36a8057104e122423b8905029213fc27a87a5055627844f186d30f2616ea0a4c185008e21340aa838300ae11dc23e8905045208340c281550706015c4148043110e11dc245888b0bbe0b7433a826b022226bc01c814909f108363dd87b31122223c06282b7087e08dc53082eb007203420d7c367055613d427f820c830b05541c180571052010c443848908ee122c4458081035e06140d7815501021b5402b88271052122424589050b9a1c841068089077a25a41a082ef0f261ed427a8747058e223a0c2ca3d02720adc44787b30bbe0b740c242c78da62bd2106c38300ae122423b8485111e0a5c3d941af82aa))))) (q (q (q (ReplayFast.packedGroup 6 0x170c4ff84ff0a921ddc5018417006a2d241898491057217bc4ea4a038a46221436a840893ff1b9c1a049f391ca17964ee87930ed61f044f94409881217924f9c6e71122221c1d380af170d27ae4ee889108561e4c22e88e5021b1a243b583e3021a0d1444385c313ca27ac3e08b4a93d7224436885ed0fda219c27349e5884210142f948e5911e224c0da87930312223424888e50bba10a444348e58f261c5e3b587c1170d191648988e48b53224c1db84c88ae71924321893686772e8450888851502221c5e9857317922f2c2d489ff06761c5c300463f8c8a18fc49b49e19742284428d888511ca33c45d485a90d521d724eec893076a268a4ebc45b143923564f488d48bcb10142c34529996232744f9446996c224142184365911a0adc252836482cb059429484690bc9060e44682b7094a278a050c0a10305272e258848492a3223c4a8815a9393220c01e84490b56332c18a438b894e0e2a4e1cacf12d112de25d84b7113d1ca64f483a10e5126de0428bbe836b0ea439340658042007c00c826b0d0e1a2c1658882809706d40258064936b099c09684410d7b058c35e49ad835213d229dc7850a7526a65d589989343076c08e84f88dbb110436e490391220fac48183ee933b05043c48236918329c43b9487991260534482887889e322143cb869b118104a64f487ab085613c44494077825201da0bdc17b1111266e443816308922cba401cc8d1006323a0d2cbd7034a2082142c889130e06d41428ba319490e9644784f5074a04944cd41678446059a48cc60119712396678891903491a9e19688e4899718b4265415b911e0e841e941478d4e303454b881a824331a46078a5d02c2223c63e8c0b0242056c2278c8d191e2e4c0a3839f97d60e7a4bacbef111a2fe46088a5d0e61069e0d3888892e31e4c467485f90be20da4b4cce11203294c48083d5844e0f521cfc39f0bc630724afc3e11492146a4adccb91492208a1afc08306bd2566449845b0419150e449813b0a8523ce479888a92a71e2449e494d8d0e1aec429896f134124f625f81d1093923ce1d383c487ab2b8c65c43d187aa23cc1e8492580820c7c623451b8a36303454b8cf290ef1aa465e887715011ec657087b082db14d40b6491997b22ff248acbd917fd20865ec8a548d271a4c41049138d262f0a485c26f1041241e5818a0892032c0c63048f995de2c1a275c4eb15b51a063408ada91db1a0456e451f8d02147a471cb8d1305208e5c689fc8d532e3456c46a78d4e1aa23fac6a7145d146e28d86a88eb305ec33d45e98eb222522a7c54f11250c865c385e883470c840d1411d82e204723e2c7f511291efe4118894845308a444a42c7858e22522ddc83f0f8915ee1ce85ba891315ec44a42a7854e22220e6c489112904fe0e6813e8d8b1e5c2b3400f801e1b120cdc19b112514ee371853a8f6320bc3df87b086070c0c54b84ea8607147c1818adb105e28d458645358a3628ba181cacf161a28d447183030a691fbe57186630fdd239615988b291c7147c46dcadd105d23663c580d491a713ac567851f15b620ba1a8c6d106a10b4e03182d2836f06dc4eb44038026100a467c87f08dd231e08384f49173021425581db19450ece1d98c40887300540068cc3087100de16f8267024e13e43c580369163021465140fb814a03ec4db85ae915704a44a248a9809a16322dbcb570b6d1e9e031888c826f1bac3b9411d823a04dc1e189de8ddf1e9c44a45198f0a146437748978ad61e5c39e487f8f6a1c1243cc96f085d21de47a888890e723e45e94869810a27aa432c889036e058c652449d8956122402183b50939216e5e98bd5175e284a42bc0850221213e5be84438886271463a428f911a0e0c1474829911a20a466148019112014c23288008587224416189148533223c0ee8cc3055a0a62425cc551a55210e44981630a990a9e0b18023003e006c22d82a6878b0f144454837910220aa2d4ca25144602942d483b8834f069c2c647a7876a1e9a419c2b309f11a0e093868290530e0c0834037806e0352413c8611a1d1efe28a8cd4892f1efc4484489892e241424a445791261224482813a88a3114422b889e877b0ef416e43bf911a0d2457e415d877e0572411c4a707461262410ca4314962ebc5e042f19126118c178481b8d4e259a40bc56b0f421652405c893089210c2404c7930edd2006444814318d91ffe54f83e08ff70bac4f047f58f560afa334c2ed0cd11fce3c08c308fdf2bbc58247dd81f631d2300c9c50c011f4e1558b668fa329c43b844898912224a3e2c4b5150e278a244c46305ce12223dfcb490bd91ef637388988f6f0da4158835a8f6b108c3874301910a1a6c2b5830089531a6c2b584a88f4f225425f8476827f04fc5a8479b911a11ac04180990155041e44680850956041a3bbc94f0e4f27a444a82bf0e4d10ce22e84328ec702945ca8c73037d07060e0889e8ec30e0c01e88d68eb31eec2bd47338a9225c223ac4751125176625285d9056e1fbc1ec4731980a1e646058c21183a113c1cf8805028d1cb65c387930e09109e2138b8111f51cae5a3888a8e530afc4484727967a22422b9cbd30ae62f2a38dc6eb17611c1e44384490362063a37cc43f10e513b638284ed0e191b3e4448179009a03ba362c125002e330c253875e885b10b4443416b82d6) (q (ReplayFast.packedGroup 6 0x27fc3008cbe80970ccc01d804a92e7330c4b949079066223c09589bb06b1064e135868b0325011e56789f9103632e402388828fbb2ed466a8b5313e633c45298b9f09c10f5668983d5120d12de5058bf8808f011c1ca87dc893b12dc24e44f389e629a44a48c7c81cb228c07240a9881602a407c8caf1431238e5c389708fbb2b3c5be87dd140d140e1998b6c838b22145088bdd067506ee28181468353031c0d4876a83430b740e281ba80f7068403d87618316223a0d0c7610f260684306876b0dce31da324c6470c921cf23b2c4a509091d863b2807b111e223444385a10dd61b8c3b0476591c601ec426876501032234447861916560adc1c187931126132c21f89d9063e0bbc2008cad01020d6c5dc83508ecb224447186191126116c03d888f087e132c3c989c111c618643b2889291c72824442889500f6223c44983a9111a238c4a6c43f056e1b54620878891c701ec463c28f111d140e52487fe83831b7428741bb8382140c0dd4207840e24d20b6c51b149205b242aca6909e6228c63d437598de21521b6cbb5149a26c448541bb982e306416e837506da06ea42fca1f19251f963f28a6689e713cc533485589e6321a40bcc1118451e6e6078a5a8a3f147c417475d95c220ba3acccc714d91cc66638a268e5333245364721999228b236eccc9144d0ca619488948d53117423443e587ca224a04bc85f112901b603680970f3518e64eb88928af71b7444744cb87521ca21f0c9b711190f46265888a87670ecc447435987a2223a08ec1db02390cee17288e286070e542bd42fb82f62d82172c1470d510b0e34d8816845b01e44aa41a98f46039a0b6c16d07c106964628a5880f7213403d88928243224457982c309e901ee11b807b0352224451a407b8352224451e86d5110e183403d8063024217740d2814112990696446889105ca0d6203dc22d15c62a045f18887035228f436a8bdd17420c0c5da8639008628245868a11152e146c47687ef19aa242c5a9807b0c6e1e644e389fb0d521d745d481a5177a0cec48a8a5905d6005c6648891076a327417d4637802e14b600a88c680f72ed45d08639161a08b45408be3110e2824508851b11da1fbc66a8b530606242c54b804319922b8c0d48a3d17ba30a403d81a1138e27ec354875d175206945de833b122a04841d385cd193a1b2c390897482431834296407b80f6140464e8639045a221c5d08303161a2a045f18a091422146c47687ef19aa242c5f888c5111a2ed45a98a97008633243c9863715c606a444883b5147a2f7422d8c290ed627045c3843f0f8227ec35489e10eba2ea450e8bf9024101ee4438793147a1b5427a84ff00f617740a8407b947a1b5427a888d17420c0c31c8b0d045a2a045f188871412284428d88ed0fde33544858bf1118a2ed45a98a9715c62f740d48c29078a27ec35489e10eba2ea450e8c9d00f51c86390809a8c7318dc0d489dd112118de306876485f730a46028c0f0e621e2458582ab0da60bec3a9809a80f7010c66486d5111a2fc41c1878900f62fe40c18121980a04821eec6370c721cf2116c1a91122116c1da84bf02860fc42c18a3d07ba1e4c0d488870d0e1834116875887bb02540e88281112212fc0a180a0812b0f7404a84f8845b19243238891076a116c42a822c8e6322345f78bf90e6128f611b88850f2e06a444883b5147a28be517876a947b221c4428a08835313140de81a9146f221c44a8a35876a1684517c6eb099106a636881a9141b219c2d08793139b2e1c4e6465988661c120d4ca2f111a06f4443844902c61b4426288950a0218543d784f10daa06a467688670b9633643ed845d102611a43758a35141913c63d78615110a219c2e584f10d360b5432c4a358d0a2dac3b64a2f837a221c22481630f26131444a8a2f08b60ed44e04a2f837a221c22481630f26131444a81a11952172c66c845d08d226aa0dec793037928ae38c83bc943b2ed45de89fb110a0e4c19d48c7911a0e0c3c488c6902f148c2cc881694370adc334441f93f6107a504c60d133d246648c8b7c933f1a6c35d47138e261c2a3e9c6e3176106a60d483830f4a1f4c27a413189ee0e9c0984803972a27144cf427584ea200c4504057911e129c5048056942f2ed4509ccff13e528361c9888494172eac5de88729413223c25389f09407008c0108a5e93ff0e6c1ce8c348037006400d8a5e93e733c44d882c6933f267c0df4829911a076c3c488288eaf1d5c39f4511876a144210cc8670ad2028a0d3c2190436069a4f5c85b17f1257e54f895e91cb1174231870e8cb32ddc32c44c782ca334a262c61902fd05960b282cd8c2e185465442c5858a131416684c68e2f2fc4678464597a624520b2c3e902c90f8e5ca85ae858f2ea43224165912623940b283e313d224144cc82c687c71e4c47283e30f2612442ee871687c7221c4d584c9180211741f1499990c222520e0cc1718320ef41ba836d03810596449872b02c918fe65e8ce08bdf266442d45098b9633620b2c8e502ca04a644a8841025215521f1c8910da2219c31f80a282cb224c4f583c3078227cc3c985c10ed60f8c2f7816511ca1e4c3b586e70df627744ff416591261a2402a82e309fe15243998777110a05ac50181650a1127fe24882ff85fe33622f7c3e30dd6224c22481b513d2277444888e50d12) (ReplayFast.packedGroup 6 0x236441888b0d120d0444484d50f26251c44784c70c1a289c2e988671126074437784490f261b4432480a3011a19ec32586eb05f624da046c8890502174c255889302c611243c986d1110623043828b6913ee08342068987011a0bb41a487f31612316410e84c09417174c44185a70261281e3758b870d5214224f5c5d313af0a5c44187c10bd1251e44983a90f260d344a34341910e220c2d086e70dd21f041a049b79106131a4a3c89303c60bb41d485d30da2220c66f89d7041922a61e08889129e035c45444d589aa222a0e0cb89038113564a384d51353115c444472199e231e43904947910e220c3e08277878a09da279c8850f2e289a26ac88b0ba6225430c84d5112a18642e9885d105613cc44444d589aa223a279c893110627a45a3837a881731a44478bb5142e2dfc2278b9718f2302c205837509e61ca4522850e920f221c133803d16b520864f08a0b05ad201e4898cf11352251c390c821120e201a0e0c721172226dc0e049bb911601ec44447e5858e2e5c5bf8c79089e302c3f2420f976a2e845cb8a1716fe113c63e820f14a91036449842b085e0bb44a7420f98fa22445bf844f171229a4394850f0dba278416b8c8f17262e44206820e900b27ac3abccc5089e20141cf8757102d201e0b0844f14ca2e245034529937614a4287439f96fe113c5c4839f14d2302c3948c790a1e006c38c86dd100e27821cfc39f14ab2e2464684f3140d293664c8a4b866a31e2510ca211125291e019831c948b1b744f082d7129231f45c845478f4a151a521ccf313e9040e08180aa947b08645164a358f323312516c2970f751be637c889289ab225442084d494570a5c1fb4a279106131c2614a258f26174c3688cd919f221fa510c3a908e928264fc888314a624044188a0891db2ed467f88ec9233280c4ff89b11231287e63c89b116f902a65f784b7181602a242fcc910eae217a50ecc69025a176240bcc0b102e113c3f2c80508161f943078a0688fb224c443816308fa33dc3834a1994a6110c4fa49f7912611240b18b6092d32e244f0475792d231aa1f1cbdd07c513862b587a105861d5a107c4e1041d27d631f89009363280c00d8234922b2dfc483879913e902a65f780a88ec727e454b81bb11060cec3b1863e91db2ed448a895b13622e5a439cbb5193227da172c7f502da23b44398a4905c9251e4d489ea90ef1e6443b40a9928e0e5c05444b7976a12da4a3cbef111a102c4a380a9976a02a2505c8a318f62e421cfcb8914d21ca428786dd13c20b5c6478b93073e2e42503c9e10e4207024fbc6451362216a4facbf118f119ce0bd8672936f32444fb4821980a20822e9c8891126220c1f188850f3a22444fa83b50ed61bac37384c9136e221a0d1c1a3140e2eac2e946738ce6222a0ddc7f5037622224afc8890a6a257a16bcc9705ad27de64b89f68e43325439049e1992a0b5a4e1cc711901244e5d589128e5332743944759993a1d624ddcc9d14411e6e5eb879a904320843cd499f918a1e6a4adcbd714ad24564108a5690ef208452c42e585ca2e72439ccbd1739216e42d89148ceb216c5fd41a984d619d2023c04718b5030606081a8909f26ec44a45ef8bde270a2f0c5e1112120064cf888a8d0b256c44445ef82da21da19dc16d152e25f443b833b111115d651c836c892333543d8836c86773384524833a87c722244fa889307c6224444189dd02c605ec1e2888687c70f8c4fa80431125048644886cf111216c409043e387c6220c669888b124e12443e08a0b04ed0f8e505889313ea222c44183c50bba25bc4fc87f511122a5c0dd88ed159e14545868cd50f6230a408d889108b60ed464e8c7d138e2fc450c8a81103620243c98ba10b9a1dac4e0890b0f0e1dec3738029170e28cc46289b70d761a143358c6914221a7413a857507c628945d482c7109e058453289e1192a2e24227890717f221cc2f78bbd074620045da4a199126116c1da84a188921282505c889112627d4448845b076a221c6008ca68b4b0ed42d24a0981f625f24fac11b046e222a098cb87026105b60b68888854f221c44482a7133613e22f0c8670bc1135644a87ab09a9278639489f50381270e4e188f50d5d24e644a89391055275e2638b68927324e44c7496981ca31a2483cce7102d213e602879a8fdb23441b08d2d13c5178644887ed186d0f462bb85e087472b3c5408ae31046221c4278cbe82370f441d18883111e221c096811a8ebf223c09684a70ebe241c523411b912a223c44983a9188a046a1d1c88311120f444b48793112a223c1d18893087e116c1e2876b0dd605324b4c8911106222c1e285dd113b086465443d187a2223c44589d711250f4644183d10852046a1e8c883111e2224445888712d21a2c14b8793112622743de8151087e116c177814d07a125a6445888f112625a44ebc2970f7925a644982ef111e220c4e3888d056e2244449843f18ce168e447888d096221742e0896b0106168c1ad47bd8b421ef426547238e4620721fbc21907ed0f8e4fc86af014a2b3c4fc8a81028e2b5c443896907c60e6c40143e3959e27e4540814715ae221c44186af07c625a24ddc899064526de11588f292a3223c21f89508d5f2b3c540814715ae221c19d86af14a630bc567896914a62e2c4014975803628aa339c6230ce521ce5e988731406))) (q (q (ReplayFast.packedGroup 6 0x1436089811a89a3134444145098bde2222223c4d7088d010e0e88043187d128e52584b688e7293425b41c18da21f5c14b8427109e11cc37384a282a7054c0e0449b8936143a275c1070381133e54b888900ee234a254ca97111201dc56784ea89371cc402186dc833b010c0ce41c18086070224cc0430ead125e0218804873f010c1cf440b8086102a24ac0430fc9083e021820e891b010c39044658086201a213ca2d1129100e021881687c3010c39443618ce62252195c04306510c1602186ee839b010c0e642fb80861efa167c043059d0bd6543889485e7010c24d42f1808622ea165c043115d0aee021887a84e3010c24c425b8f722252116c62d112908463d5889483f7010c24a41c98c5622520cec2fb112906065f186810a2a3024425415398f2041a021c0431125047e27a82d10459041e602879918c5039e0888d0c80c3016446c4043823e010c445862310c212a2021c88b0086174c08d806101c3221c0de40619112115c0a9404382a62224021888b00c2223408385a5112101863c98889008601842808013002e227444880c1860a1daa03ac46506c101860a9888900ee0214255888b0c46018444382f30f120a5c1c180c109fe0774056843900ea00dc447825b0f661552060c15300c2221c179888902c6010c4a782f080c3054c17388891116188c0a9880100c60184029886101ce1e8c04286d5070620a4296878907c2016427a80750562255427f8403042215b407088f30182133c39e40e79112222c31181531002018c04280610956014c23181810f161b541c1852d00b2039c4ab8b32830334841c1835b04e207e419541539116188c44480430f26072444883b50ed60d344478153033a22240e48891076a010c3c9876b08b61bac213890d1116188c49f872b12b21b541a6888f086a173453884ab010a1e240c083e106ce07ec27f81ae82a722340fd815283930674083c88b10c209cc51e8297043232ec051896109ee15b428088890b9a29c438e8107111a1b546618b36833b222402188830ba609cc2868219033a329c47982f5110d04ce29481d1110e266c2d982ca823f142444882731116150408f88250391047e284889104e614a40e8888b0a82047c28488910265047e35d88ad110e09ac08f826b092e16843c981c90b9a24cc44686eb096a2a1c538857f11fe059c4e4411f910e222429481d10086220c2d0811f138e0bbc4cd8449068a223444d85c1091a0aea2a3c8890b621b544d6425d911e01dc25381d10752046c133844104ba04b435e86648a83223c1d480430a7716841a6888880cb222c03288528a5326ec04645098a12222216bcbef176a02a430782d68a131684021888b052e1424447845b097e0ed437586e7068a24fc106888702f2254c4468871131a1b4c445879307c91436021888304e60a5c4ee888b11321caa284c3b5008613ce1a685a087cb188c32486ba860b1bac1f24181860a167a02bc3b5111e10fc02b41078302041a1abc8110d1906be1ab8753035e03fa254c88509520c02276ccd910ce0fba26ac63b0c7a1cf2239c8950f7611ca268c0f11965128e3918746859716b413386830595111e22384a2883b099c0b1895d0839131e42988ad079a114a24bcb27052e21c2248c019003e0084165447d910a28445ee816c84b7237c12d85ba88cb096c1f043ef843217242e588e286b311742154231911a020c1bb836083630b1c67889b119d1044e447811302560d6208fc53b110503f644a862d105501ee28a849080c301dc030889280ef01ec046406188c601dc44280530c46008c00f886100c2118c03b888500a6021408f84ab01fa047402184ab110e099c09382df02c6082c24782f080c3220c2e9811b0e5601843e280430462221c23e81b1089207740d68c5e84632c4406f4115822a251207ec623162203f406f896f0351047e4308623127220ac44789e90256311203bc077023e046c44988830d36188c430872b0f8a01840218231022e077423e423189a219e208fc07b0c46021434d849710c201dc03083ef182a221c09382090462209a030c4b100c2047a1f7c2210412049c400888680ef174c03d8085112204f4232869b0c46218424b88970da60fbc1fe8077111e12ac49c43ef92060fbc4f4882a892f09ac456444399aa2ed45a987dd19e21fdc31f43d5959e344c22183d4885b221c0b1888704ce00f4224842d189a151c0c742d794d226545ae82d68873129c21c4113822622aa12ecb4d04ba15ea16bc9c305ae217c294407b80f6222a1a0c2190ba50bee1d4850c85eb174c368811b11aa27dc5128496850b278451a8540811b023410ec88d026f220c0fa408d8682174c0b2808d112624141a081370851059644a848913d21eac21441378682224c4448163011a24142248793145e135444188931116334c0b287c1026e1aa465341378ba61b44284872c811b27ac1a088931112058c224808d09aa174c44582fb098a0874447408d9116220c3e08341112622240b1844909aa174c42189b7043a223c50384d50f260d04445808d11061f04444860d136e13cc449844902c6087444784ab0ba6219c36888c10e0a2da427689f71026083420682ed026e0d2403e87f30f0e1dec62c89e30cb60ac417a86b7050a026c50583770e0e13e217dc9b7111508763c985d30da2224c1d4834d0cb1) (ReplayFast.packedGroup 6 0x145403d8cd50266059c63e8a110d5e2e5c0d28a1302c230141cf41279336221c2eb812709f201fc01e8267138e1e4c4bb8771135e083a142c88b00522c345678a8117c61a040a3851519aa2ed43578a130efe1de435d869d0d2a2a5c13a83a314ca12dc142811e86cf02141c181dd03b61e9447486d519861e2415581af06cd1046255885686af1e643e141a5858e069219fcc05067d042e3cc81a481e303c408586408577223c15b8383010a12ac1d9878905a224943b2420f858619020cac887024e06520cec88f0316046a081c11b136a223a032c0670432224c294888f0752271c25381d10a1a10fc09b89770b9a1df465485a10a0217743758065111e10fc02c82ad117e26244b5406589a2040c25381d100c9040e419896a80cf302444240438a52074409b88910da2105444886d10f3204dc2088c050a5207443c989bf05822e840218c29161a0d5c2538d190a9e0aec0ce834d10ce10e403c84bd09820d2403387f30b8e081c107875317de27ec0818cd5066231ec4488c050a522ed46048215110a284435a8bdd0d5e297c24a435791221b443c9888b111e2c9c3248935043213541f3874b0e9e0e9c33d881306ad1056443899b04ce1d7c0b1835907cd104608c8171111e2694215845d01a7034c1f3c4ed11210ef65bf844f072502864828099077a221c0c780a0877b116c0b6c163094102865868529159e271c4fd87f50d02220c4828099036e2f74508816d0a2a335403d84bf04ba050c0e882810142089c0d68ce517421e643c98c691852301449a88ed0ea205841dc840b12861732099c88b0b4e04ca12ec6d30da226320dbc88502461c6c0db84c9111106de0b38886835b271c4fd8a81110e220c5868529159e294c0e2818f8246059e4458bb10dd206b204cc8910132221c36887930c92135435d413391161e4c2e686d10ed632a4014866b0e3e063a04cc88b11220264444825d02c61b443c98905094211743b585730fd102660b388830f26135c26d89770ed600f444480990266127c0db428d8c921354203416798f6224429481d1161a24146148acf176a20244e38ba1111a2fc44448a97095212ac602821904ee221c5418559133610a40b3828d11ea01ec28a894913f2335440d89f5142e0c541f38891111a221c21489490892219c3688c7b185232a43d7847f077a28743ed43e7921a23fc52f82dd092909de4458276877b2ed45a98bf1142e2e5c18a854102c2006c38c83bd073d0a36294888d010a1e4c25581d109ae136c01e88d101960a344d5439398f622444478c69129214b2169cb7f0932113c63c87f11406006c1cf82d318d10e2e2278c7914ca13aa1afc44f0fe20cba19fc95b0f361e6438b433d98d621cc19f879b06790cfe5da88731932245219ec161089e0cbe635888f112231f4451852c862b2fc4602899e861b2a0444381471036126a16fc8b908722de201bc88d11721e2401b84f485b713bc10442d383a20e2a030c06111090b0e08285790191055e50d8788820710441c481570446040a107c077159e2a045f1868105461452103c077159e2a045f18681054601ea0cccc69111e1e4c6728799180a22445f78c2900ee2b3c5408be30d0205840cc84bf15c61d34151851516ea33541078a1914a6206c67985f113f60b0c508419980ee2b3c449889108b610ac0b18a8117c61a04586888d05be145466a888b111a224c1698163150205ec5868077159e066440d8cf313f6284434582db18710666449888d0f322fbc602888f18d2058410789f5155211b40cc820685bf224c448845b0856058c15142db91161a6c014867a85472a040a38291938e27ea0d6c4531001063e4338d04821f221c483857a813302641be837f111a1b8204cc7930132043c04c8793138e202444680850ba61b444d5888d010a174c041890508521124445816313720c543548ae7065e0cfc1a0818f0e1e169c5c3410f9106099c03c808500fe2234672810f0b661daa087c44902c62b9c2f381970f4a049c4de83148133112408789c71012026444684ab03b6077424387a502720a4c18a4099911601dc08789c7111a12ac151844902c6234404c8291035a049c383885305be17742e9889c85471edc4464099911a12ac01280988523202427c833d062a329a087c2d905b6222c26b84db110619b40878c490c8103ae0b18441025a06cc2558981055e253c17583931616266c11c8809015a03ac20a82a506be13e2075c94f05220e042dc80ea852311040b18447063616e414d8527146102b61be8a3f0635011e0b180770956077403e88d1008e0ea4220812d15a60adc1f38138808f01dc25581dd039a21ac03e88d109fe222c5f88acf15062f8c340875d02c623d4614888f18d22524056888313f2051c09c844913360a543688515008e1b442248381052229c43b682a300e621ac0b186eb170e1aa42e58936808f1fb41df8ae305622dd457384f9046a344c0c785071472269c18684e1161a2e845088a5312162a0c54b82a7008e31ec23243e7976e301a056c077070600da039c45b07ce12ec432403783ba01cc056807d095601d401b454197e21232296ca6512d2047a0dbc88704ce058c01e8449036d126e5ba8a1887c3004431b411f89360f843ac408d80b2047a023c08d008d107620e8886898f131c4454295852a2232288c15d0a21)) (q (ReplayFast.packedGroup 6 0x21400d801500220bb40198a1b063a1f4c1448060802b224c020805909b6223c29483a9188a049415b843f07a6129c062811b07060b04042801b0f121d9414580ab002a077404680e7110a030c01c8bdf02020322055c11b0706021444788930752311409287890eca010415b814880b3223c44983a9188a049408d8383010a01644478893001a0f241f640598f120b3c3b2801505d606ba02bcacf0c020f42020c88f02360a3c294811b010a006c4478041090e2f14426805680830d241a3888f11260ea402081db19860f242414041911e046c294808500362f1402b821311260ea4253843f051e0e0c02082b706921e241ad83e90f4a00cc5db83ff0639015e449811b111e10fc0ab828e8037046c1338887003618944008885111207bc449888f094e055436a8cc280572b3c322891910b5006e08d888b1126015c173801b017a02fc294888f0752129c286843f04ce221c01580590056015c08d888b1126099c447888708f20a3c1864059839a00943b4831d056e2234186402b8236224c02b82e7003602f405f888f087e0ea4132826d094e09c4015811b00ae042a015c88d07c2311415b8041024a0c7414f832b08be00ac21b40578236006c05e80bf111e224c02b88910156030c02c8893087e0bac15689b30625016602c850111222272061c067112102ae447843f0752046c44683e1051e311415b8349024a1b4427a87a500b200ac334831d110a1aa4371871280af1e4c4478893087e1dac375890d02f618e4444401b911e224c21f83a9094e006c17582ad00ae09c405583db0d6102ae08d889300360bac44782ad087e0ea4294805707c2036c67280c314462e845da8799002e00441788bef094e09c44358c0502aa07dc286826715022f8c56786810a3e221c58688bd18d630a44488c7b138e010c0c08961014627ec5088b5519aa15d43a887530ada051c3578443066202ac5cb835702c2297c1c4838a81b7046c44788930752129c00d83e100ae10fc15683d304e20a7c175826504da3394459845f0d61015e447811b112610fc1d4801b055a0f4c25383e105d6099413684db00ae07343fd829f07be08e40548c03021102a626d80990589015e08d852900360f843cc834717de301444984db111e129c0aa81f715ee10fc1d482ad07a62b3c1338a8117c61a04586826504da31ac614805705b20fe42da8c7b138e27ec0a385150f6233546728ba112160cc40b08a65023e27845c4844f06ae06b416340578236223c449843f00360bac15683e107520f4c02b829b0211015e26d826503d2006c08d8893111e10fc1d482ad07a60f84175810919ca0c4c144811b112614a444784a70752143401c802509f1006e447811b11260ea4253843f117a099413680a900ae010c08d852900ae271c63d888f11260ea4253850d110a036c3c5801a815322341478383188a0adc0208349024a0d6c27a87a5054a0f24019831d05260a6c44f84db1441010e6048890803727ec08d888517ba14a41338b0d14221abc5408c7b111e224c1d48acf02a6222436a801b060615dc5be882315c60264021401b823633945d08c6b185230143cc8b0d0a522b3c1338a8117c61a044fd81470a2a33543d8869311da05845da8cff111e224c21f83a9117a21cc1ab844f00360aec0548198803730a400d835305ad054e08d810b84ce222c44988870619036e08d8b0d0a522b3c1338a8117c61a044fd81470a2a33543d8888517ba28443578693111e224c06d82e719ca069206dc88f112610fc1d482b307a60a2408d80db0213339445940db976a33fc4478893087e008400e841914060ea408d8c6b18520bb415d8bef067e285c672816106ae2e84532815280af223c44983a9087e036c02b83f90082223408488930e7209aa084c9c7023614a444788930752129c286843f01b6015c1fc88a7170a01045f7888d02b622143c58233057a2f2206dc4db09760bea02bc39f00ae046c1bf888f112610fc1d488bd094e22341478c45056e0d24092835b074a1e941498a4680af042c08d839f06fe14a444788930752129c286843f117a036c5f78667188a042409289c707620d4c3c4805706d61212085c8930e71036e08d888f04da099406d839f06ea04041bf8cdb112610fc1d48267110e271c4fd80cd121a05ec43c86f105f21c6c08543758236336c294888f11260ea4253850d087e056c453810904d60dd21cfc11b0a52099413680db111e224c1d484a70a1a10fc22886610082056c453888d17de2e1413588850f160dd64e382338236099c4458893110e27ec119810b061b018c444410b98d630a408d8b0d0a522b3c1338a8117c61a04508851b0a2a33543d886af0d262e84163810b02c22ed45cb8c79020f28d4083426b911e222c44983a9087e09ac34d879d0baa224c0bd89c083832a5c4af888715060702154c529159e0c3214ccacf0d0a14245cb8a1f08e5083e4fd81ba8383222454b88f51485054e5cb844f02a5069621f86a681fb03f410c842681fb1f5c3c980fd0381041e2278107033331ac447837510aa208408f4103911e0ea408182990ebd049e198819880070f0400185431115000e154888b024e0ab4447801505d60044001813302ce224444285a900ee2b3c5408be30d022f74156888f161a2ed41558bef18d2000c3cc89c719ca30a44fd8ba1028e) (ReplayFast.packedGroup 6 0x1965298b9f1411011e44982ed112622240b185d308921aa4368801508ae18e41f3402d805a221444988890daa006c0234057801e224c44486d5006d00b644288931112118c02381790059011e007888d010a12ac4458889002a011c1c182b106b60dc40fc828b01361b44448899d1205011e007888d010a12ac01dc38300e900d6007888d0692224c4448047110d00ae007888d11260f842a3400f801e22140218893076a06dc007cca70076221c01a889311122c340018057001e0284103808b00c9003e445803519ca2e845da8137161a14a456784a900760a8c28a8cd516a601ec5718a81110e2f743c9800318d22a5c00a8c2900ca31f4053888b0076221c03282e30bba31f4445803519ca2e845da8137161a14a456784a900760a8c28a8cd516a601ec571888717ba1e4c0018c69152e00546148ca90c3e271c0078771031e101c5cb87790efe023434a869d005609d4055816114ca047c4f08b8906ae113a053cca90a9618842b488b513f6206c1548b97005602ac0b0876b0ee2063c3978a1117de0a12045c88912b2222c44983b5110e00d44448b0d0f32000c54b8c05014e224c09b88890daa022a053cbef024d022e1b382f080cb005409940578076221c00a8891026500ee449888902c600d4224863911221aa400a86d107cd00d644588891126018c018c457110d003e4438b0d0a52063c50886af0521000e4458015001e221c00185d30379000e0188003111a224c1d48889087e0adc1c183e10f260efc06b801b138100c6001888d0a52021401888930752129c21f82b710520b9c1c181830a0601943c440319112224c0bc803107520dea018c03111260bb4444817908b61be2018c89305da10fc00a888902f2224436886a909d9006e444801508ba116c069400f80ae00d400780570006224c220852911120ea444684a700360d1c3c48cc3023a22c444182b70076301c27c828900620d3c65383e9116d00c6001889307521104294888d094e006c1a38cc30f120adc603800f1112047402b803b09f2104c145840f069204b45d9814b06b609a41be82f7113e16e426d80a68037003c02b8003112611041d4888d11120adc01d8c070062000c147888311260ea4220888d056e301c445800f025a22240b1862503ba076c66187a5161608e45738193115a1a6c442801b01d500c6018800311260ea4220888d056e301c25381fb053e0b2c02b800f0076334444482eb161608e409d80a8806300c417b83bf06ca13d414589a08063000c44983a90882223415b8c07094e07ec14f82cb09ae0a3c441812d1112058c40480ad0682202c13b81b30b71006e1a08276801f015c0018893088204b44448163075222342538083056e00d4007826904c600c402b801b006a14a40968003111a224c1d485d308821764444816306920d1c0128cc30b6e14440a283590d2d00c60c1813906fa0bdc1b985b90861003e001888d0a52020c253800f0f120b6a00dc003111a14a40418057025a129c13388b9006208243c4801a80af14a409684a70b7e29c402b8993017a14a42df8057132629c409680031126223425387850116116429c834712e502f644182671886032202bc0570b7e29c4001889308820ea444682b5180e0a2414585eb1856220a02bc5bf14e2000c4498441025a22240b183a9111a2b9c0cb82671106174c3c282b70622235c1df86eb0f4a1e4c368811d12f223944e0401b85be13ba001c1371112062c2d084a90a522b3c5868a97017a28444af88891116224c031807b176a0ea428a8cd5110a2f7400a80e518521bac37186e70dd22e845a980bf112231f422d8c050f32271c4fd84c9011a1abc5408003172e23b41e3858315c60e8c181802b0806015c33a40039112222c449806314660ea429484a70dc61b9c374834d017e224400d80bd110a122c63e86d509ae2e8437584a9159e2c3454b8a1112be01ec5da8bdd002a039400188bd04ca030c5f78383056e06143c489cb06ce0f6414d82930939000e44485291126122c05e88850daa0ea45868acf09522a5c508895f0a2a2f74253820b09ea30140018799138e0f644fd83fd018a224c05e8885111214a41b38868818b0cec5f787dd0d5e12a42948acf152e257c03d8bb50a2a335400a8c29172e23b424b82d30745015e4ca8a0300ad030e5408529159e12a454b8a1112be145466a8b53002a30a46028799138e0cc44fd86af172e27cc24a849713fe18041c840bf802a08640ac40bd8f3a22243b586e702ce062a030cc0500c102ae43b8314806f14a444683e1070600da046c41f110501961ad8125128a2edc1ec4061922a25d45bf4059889205740b187a50c7101064438ae70839006e15983fb07b100562948015110e223c44983a9023610e408740158082302400a888d023601044498889111633945d08063176a2c343cc8c0517de006c6358529159e30a44428a1117ba1b5429a81030d022a040c0851b19aa01ec5a9833102c2016400a888d00820194445405995c62dd44e389fb16aa208c14c81b1020d010600a888d11122244449888b00c6116c1da8793137e2e844e389fb02da14a456787f50d022c345da888d0f3230145f78c6b18522a040a3851500f633541988b5302c20cbc2278b7f058e33c44d881ac802b223c44983a9188a049415b843f07a6129c062811b0706)))) (q (q (q (ReplayFast.packedGroup 6 0x257c5ba8ae303a200ac0e681a7110e2a040254015800a222c3c984c30dfe1daa002c7930092000c007888d1116224c54b88890a522b3c0028885141e130c34d895f16ea2b8c0e880150692302444885d3076a0c1425f838304ba00941468123098e24842164015801e2234449852900062b3c54b8005141e257c5ba8ae303a222142b584ab039a24f443580a3112100160018a970a522b3c01d8005001e223444988890a52074400a8349068e006c06b802911220ed418281430b06009404a4015801e223444588930a5207442558015039a24f443582151122026436882f313d21784023807d13a200d409c88d11502012c50884e11105011e007888d09560bcc44981d1039a086c4448281003622a201dcae316ea15640dd895f008d00a610c8cb5001e2234604803b1422224c2948219068e22241a480d700360a040018015159e1e2401484fd0daa01345a589f901be178407d833a8097000c54b8529159e33cc3b140498c9a0fa401dca11110a000c2948acf110627ec5ee833a8037224c02c88888007222c00a8003003606f2014c00f111a00a444940379126222422d800f111a0bf4014c6cf12a5006e00d88910ba6003c29488931112116c001888d095600ec36a8829009605ec014813d07ea04546524029912622441da80030ba6003c29483e1003600ec025817b1112116c21584db006e2b3c2548a97000a06fc02b8a8117c61ffc28a8d13161a294c3d88693111a30141f182c10706021463e8bf1002a30a427c878b007201240778ae300c2222c2e9804b0bba32a42e685a1005215f4335406193f603441a9881b02821d5465c8ca501ba2df40d08a1112260cc40d189f309461262025c00f0a52224c44486d5105222341c18085000a24341e289af082221d201dc01b0ba6003c294888d07060214001800511162214320869b022e00ec4458003110a023a01dc90d082213e408280648037000c44885d3001e14a41f0889311121e4c00d86d50076004c02580250181012e44885d3001e14a41f0801b1126222422d86d5007605c40a08ca510520b044468383010a12ac09c806d04620dac132849d053a240c07f403b801e22343c482d080372214445813480070014007888d1116224c444888702c6012c4438893089214a4007888d1112133c56784a90ab2145401b8d131472058c5418bf1000631a46148067161a294c349807301f23014198816100760d2401284570036103201dc00f111a14a404180a5152e015c4fc881b161a1b44433889308921e4c444816311ea12ac5f88acf18520a5409c81d103ba076c1bb8ae30f4a1cfc65c856b16fa284448981a313e601842278639007501ce443805711261124444899b02c6001400a84f9054e047401a87a506821aa466c85cb1951012e2e9808504ce0e0c02b803d032a190416185cc80832224018403b80060e4a01bc0051126222411a899b111614a40028235008203c4007888d010a00dc26784a9044e2b8c47c803b147230bc0df801517161d144188b9f0bc615dc57b8bf1000631a454b8889159e30a4039889118fa3014586838307c200e402588931112005435c87110dc6146406481eb03ee0c2c06884cc80972e84485833102c2299408f89e11712113c5bf82c70fba24040258a81055233cc023c9fb008e2842039c219002a222c2d380050aee01cc17087ad0d660c82039c88b074e222c00282350082003c44680f1010a0e0c032cc8910a50166231801a80831e4c4498889000a08d44cd85d30aee1b244338af907ba1cf431a86ba806f00dc44188931112001411a899b0896010423182e710f20f12020cb0d099e12a4294822715c623e401d8a39002a224c4448005046a00dc4cd880d1742242c44189f910622e7c2f189b1001e2fc40018c69152e30a43ee8059008e0c5407d8a1102c225f42848064806f222c449844b099e12a41138ae311f200ec51c8831173e178c0028235136230bc007888d17e2000c6348a9711120054614808501e201044068ba1070600e4485894b176a2d4c678831502c22c340398529161a000c6348c29001e133c254822715c623e401d8a39121626c45f88bb516a633c418a816110622e7c2f18893152e22245678059008e1b5401b8a111502257c6798a1900c901ce4fd866d05520196602840a80b32214023c22b04ed00ee254822715c623e466a8b0c800b2c34007888d008e0214255803b000a011c007888d010a30241c1889311220ed4007888d068e22241a480d709560ac44ee835b08f207e45b84047800a30242e9402d9116174c1a080150b4e230c505811a800b00b400280151116174c0704005805a220c00283e9174100162948acf09522a5c508895f0f62145466a8889005a224c22488851106174c22b836d176a011c0b189f90046007416e801500420d545018005001e2fc40018c6918522d4c03a800318d230a40078529159e12a454b895f0f62145466a888908ae0db45018bf1176a2d4c678831502c2223415885d30956224c1758cc300b20d2403e83bf039a04e41be83810542301403983bc80b314a456784a9152e257c28a8cd51112115c5da8b530f620db447a8015004200741aa8a03001e2fc4449800318d230a44a780590f4a31ec09f848d15c62e5c5ba806480eb1aa431c8cd918f6172424685af172e0cec4be8a190381) (ReplayFast.packedGroup 6 0x54e05b80b909e905363c4888d17bd052e0298888828f22240ba81468273220c4fd81388293093c464824680db21740364039887e00e20a3c4630b19050e0a289de80d31da418b4039969e00e403441418706313a09fc4e309f504f64428677122e026a09dc80f05ce10ba09cc091018623da056c965152e22244438a8311ea02b458c40db92ca036a05ecb63017903764b280dc826b2594056407592ca01d2064c96507760322012c3bb12ca0092067c3bb12ca033c58940c592ca0eec06240c392ca0eec061409192ca0eec048413380ee280201dc27b0075049e0b7817309e902a621888e1086901c644380a9123601c2091c5630e8102ae12c80aa82432d243d58908823f05d413c824e823b09ec058824c823709e412840e7955223d4303888680ef2594073811d152a292408d8076823b037403b411b815a01d200ac007002a1d1a007c88509f6148c0074045910a165c2af8590805f00bc02289da822f159445a410f82ea09f402440e584f2043a048c0e50a42024208ac1d303aa13d2078c65d01e1038e442827d01c5043e0ba82468217170c2f941098c1217ca083c89308b603fa082c65f0ac6194a081c5491169040644285970ac2164207dc0fb112503fe449817511f503ee0ba846311f503e644185970aa200c2079c88f0892221c2e1880f13a503c62e4865481df0ebc58a888881db1acc360881c81af09e412940d38abe197c32b891f0ca5034625984a5131d02f605e8846818b03145624025804a2a6a067c0c901ae2bfa064c0c901a62ba2064c0c901a22b52064c0c5019e2b1a062c0c501922ac2062c025018a2a72012c0c3004a2a22072c52f01c902462978a1501221c92061c52f018612b204acb1f012903ae590809480ef01dc55e40e780ee2aea072ca15018501d603a8aa481bb01d4551407780ea01dc55340ad815a2a2a03ac0dd00ea15c206ec0ad151d036e0568a8c812b2cd404a40c19662030205fcb2d017d02f659480bc81af2b94069cad101a32b0c067caad01932a64062c0251509030e5148090804b23bc2ff802514ed02562ce86bf012a2d12060c6f70d5602545a140bf8de6181404a8b40817b1b7c2e88095167d02b62e7802514f50246299802514f1019627f809100c90276420888f1092211404e83d680db01b444a403b84b200ea055c24911ba0932054c5fd110d029e3f18890814b033c44140a18e6a223204dc5931109026628e84e880d3088c11084f9056601a418d409596762ce4047c27f0d4a2212046c1e703ca13d2045c169049101ee2e4865d0ca101de03b83cb004a29fa03bca93152214c429f8a510d5a1b6403ac02514f901ce44787cb12561f32038c5f7110d003e442858f001e25b2034c21f0442089427c833700d2227a036c83f0f5620d2034c43b06720c6a032c1cf00e1018e05980b509e90186446873512561cda007c8850b1e003c2c5405789620d72025c88504fa03b2024c24b11ce091a023c88908c62062020c27d04a100ee0e58250806f205440c40358e1224bc38640318b0a220a015c78d0f2a2282014c8870bf6243c2fc402594e629d400dc1771111002e436800a800f1b6c00340158dae001a007c56f000d002629e8006800b0e64004400180d20002001c88b1112000c015888e8007224c002800f11260054265802b087e0074159889107a6000c0148056800b0bbc0028037002a009400d8046800b003c6148005006e005403b850b1126132c015818b087e2b3c448845b03361be44f88a810e5601045c28b0d17c627ec5088b5508fa0714357868105ca1ec41ea8693152e0e8c489803b180a00d460b8c1901f20b743ad83b900620cf201dc91310e627cc0318bf0806b2dfc1af831500c623b2002c005002900c6007843f1336018c199803516da2232002c005111e00dc01d4005801e062c0188893074200143c9825d0091001600788930062116c002886b0ece12d40128793070a27a4447819d071a10fc025800f00ee00c43b384b5070a223c449843f033a21ac01289e908b60bbc0a681a9042e1242025c4f900720bbc3e889c1029a1cac0d48933169e22fc23d83fe8063224401888910006003c447869f112610fc44682b70706132c18f8c2b07a60bbc025805988022132025c04b005b2ee44b04005801e224c02c889308b6050c00e8031001e0e141f8800513d20e0c016888c80b322440148031111e10fc15980031856132c14583d28053003c1c180031119001600783f103c227a40168005096a00a41ad828b03f20faa00ec021003a223c159895080af0a2c6154035801e0adc3d3818a801f174c14b811b001e168437380348007000c07e404b80061f5a024c00307ca2252023c0031455010600183608077000c49c40378006266201ac003012d00c600187c4805b000c114402b800608da014c00305e90096001882a8037000c12d401580061712007c0030421001641680038006003c4468893152e14a45678005002a006c1a48025000a1e4c4458041060d0096508895f16ea2b8c014812080372224002801500a6000c54b8529159e006c50880250da2219c0018a970a522b3c01a8015000a222401580f3005a00c201acae316ea15640dd89fb0d8a09da012c891006e0104571822b04ee083c5ba401b9112001400a80531126118c0018529001e22342558a97159e)) (q (ReplayFast.packedGroup 6 0x223a07bc62f0c6222d202ec05d0f1608fc1ad40a5910603dc05241078f261b2c39e40c58d861acc38a407191260b9c0c54009801201c2022c20908ed00063c98001111a0554000888d0372221434d856b0f2e2f3c3d488cd048a011412088911112268c4494001820e047411e8245008a092c0c3823b11260984442869b0ad60b244448001039a1e5c1034001825a22440c3811d047a0914022824b04c2221416487d50002031444742618002223c448812d1126091411e8045049606e4120823b04c21f540a587d911121e4c21582650f261ebc4e6426596d21c3c211846e8297052c0e6412d848a01141208359047a0914022824b025a2244475412d847a0914022824b0002223c44881b904822224449842b08ba1b4466c85cb08c61e4c22e873d09ce15a45c38b690f69047611e8245008a092c0dc8107060202c44418001111e061c02282450482224436887930b42222439e812d023a190c130c35919b1047637383450ad2047433f4107808a09142d086eb020e22220e8c56b0f2e134a0dcc245008a00044478241112610ac22e888908b622442e48cd8818b1ebc3c986d10ace2d2c5c380c4825b1a2c44383450ed501ae0dc8603110d011611d82410002223c4f4812d04c2224c1da83c10786018c44188850f2e224434d856b10ce130c02281d1179e01ac5a483f284c300044478236825b224c4f480b9016e253c1db8895112204b415f81aa8133119c04c41a1865a0982096c8950c560afa035c05508ba163202bc7cf123a2752013c4630275000601380b300d6000405b8883110a1e5c5ef877114e2015a013c265025a09943cb883b0c9a1dc43758a71004e224a096c88501722644449402787560eb44c881a1004e313c446409f910e04b404f426584ca329a133c43f08c610da132c245048211d2131c463085d098615883188117137404541ad8b7a06b2008c0b500660042043c0871169097613084e4849721ac4308476849332742a6841a84730ad4295835a846b22140478536838b07640e2411584b2045412841cd828a051a0e2c48f105504761d3888680770474470803a8247158c3a8886102460d0a0dfc89303f5057e01f8586805f00bc27a40dd81ba2aa403a813509bd055e0af81c4802300440ab40138026224a011c1cd1119007e011801f037d08ce3d5868e80af223415b80568463223c258888f055e17d2115c39b0135071e15c89e28137221462884fb0ac2026a014c4f915ce071c01440f78cfa03dc2ca4209897a0822114c9e90855045e3148116844b13d44378157824e055a0fcc0db11122a5c54f81f8844713744c742218c2e22d210fc455085d086e4f483a90ff907be3cb81ee842f07f40f9816e823b09640e5811c841f1e444a041eb8b7a07aa0f0c69b03c1005e34d8623041d004e0098017078630ca10ac8950c32211449d420f8d1619fa036c06d112907ee0fd889508c6188c430882b131e27a441f888f02ea1bc20fdc9c703f6221444181f683f307e452481b08417193c4938650841312e44b141fb83f61e5c1da8891050d081e02a80530cf907ee17384dd01f507e60ad8b9b033107de26e80b102ea09f40b340c1960203020cac26f032907be2b58742811b02340f4c0b103d1073e1bf8984839b154c0e6408b82d2022c46581ce83d718345bb8632838b075c12b81530389048e496812283d3097c0af81c483cb02444b34195978233c2064c15f039d02f656780c9032a2fcc05e41a182a6018c4428bdf1105025604a87c881d703ac520419b812a290206ec0dd033501d603a819a81832c740604199956a06620b6c16d1129029e2a481a0806300c4441407d814e2242032c07d00c905de448864b014d033e0af8176817b033c05e41e18c1a19fa0eec5571105076e5a487de83a322142b5889110ce01142c88bcf1692029c3ef85c90d9231420e7c25703ae093a0e6c75112f506760ce8982815b02b40cc41c584fa094a0e0c8910fd61b1c3ef41bb807e16020dbc523027906be4448a9711ea06ba04fc887007a027a0d9cb1b018106c65598198835f259c0ce403b816200ea0d6c65d0bb506a60ce8ad8834f06744fe40bf962e02fa091c751024506960e5811e8347011400741a18c22045a0cbc7970ee503264f381970191033e4f38197019d02464f38090833b065c4524133832e04ca03bc19700ee2b320cdc197159506660cb8ac8818b1e842928704804b065c4f38025114a2924062409f889a063202ec09f00ba1e3a018c0311222161a050c88d0f0202820cbcabf03b22b0209cc39b072a2d243fc888f087e04e20caca05017904e625282b707522762061c9e7018604e20c5c89309ba062a061c0c301222c8a0c9c9910151063e2b58748831705a4550418382ea035a053c7e11262029a045c25703ae022a0c0ca4f017f23f405f40bd91fa02f2060c8fd018103ae47e80ea812b23f404a417990c2184c41540e589ba03920bbc25701ad039608f88c901c905ce30d861d09ed01d603a88f081af072c06b417184b2018c124416f8492232c127416d907e05720b3c25903ae094a005c7c7001627520aec895105a24a44e7411b82ea046a05fc0bf132d037606e8ab680eb01d455c412182422242079c43f01e502a6054889281cf039c555415b81b625fa0acc89509ba124a0abc05113b5055605881891105) (ReplayFast.packedGroup 6 0x1c7403a8971086605d2040c08d111e224c21f88910742116c04e400f801e023442680811122003c30c889308b60234447843f099602763c989c102ea224a025c43f0139003e046888f111a224c06880db087e286c007889509ba2254446888f075210fc15b8c4119bd003e3cb8895075218340ba869b09ba0dec215804b08ea117444886eb0da21c2c43f80d3001e04fc0c740db8fa603464428895011a223c44983a9111a253404688c68183292408e407380e6030203ac68700e902b626c80ac802305ec114400d801a0042046c893046e0234067c891018f05d44ee84dc818305ac4e9408d898a06f451b86d1141a06f4443844902c6131444a84f10daa172c66c845d08d20bac26e84c5112a0232004c517001102be441878103b9026625e8098815b10f4257838704b902964a7842a80ef15742a2822080eb0c9c1ce81ea8097224c022c17513b9005654f8116801f219c078400587d222440028689015e225430c867f079a225430c87c1064500160fa889309ba02bc44980050c1a05d43318ae317e222346148ba1112230143c986d110ce1f04078810502a22a5c03b8a3b002a13ec0078421080a148c555810b1422021c54f811700ea1fbc075804511260014448860d015e219c0788105111a05d43e08151002a13ec210840502161b443c985dd170e029444881510bba00143e083a7112602bc30681750f26219c0788105111a005427d8421080a042c5c3804b111e1adc460845d16c208341df87a4814b21fc06d8262808b221c54181e503522bac060890b118a029444784c5199202b40638c6917e22e8402a845d01a2303c52e8161008a09f406f85e2818f115c43f40ad8df61b9c17f40a5875202941a6843310fd012e1d480a50866065a00ac3cd1122219c09c8015110e1124025888f1696070416a86fb08fe02b2025c89110ce1b443c983a9014a0d3421988ce802b0f3444888670da21e4c2ee81a7170e233c00a845d04520c82022c44902f62e840688044800b000444984dd111a054400285dd019e221a022cb7f03350016338827909ba077c0ba800104a622443c9868900aa1dac37586fb170e078c2a48103082e1ccc447856d02fe012c071814f018e00142048b4902ee27a402280ee82a31e4c0ce86150c2e05420cec6890cfe02be05782cc832b197c2b1820a815f0fa4057416b80ae12d40e340d18dea1c0c0ca40af81a205ac44980af09b905ae44a88410b1102be4498175015d04a60d4819c815f03440578128821b22442e381da815f224c08683c3078206b40b580d10f261dac4ee8891170e19bc057416b9126015427f87330eee22140b58152835b03442f2410d93ba2244215879308ba0434068c89302ea224c447843f035e06d444887930312223415b80d1035a06c644984dc81a3225443082ef0ee21f441b180d106a210044b5809d063e2ee44c98458835f223c44981b50f2610fc22d89c0835b223c44981b509e5069e44987030e02118c11485ec832b2f2c5da819483370924614844e8333089c0c041978d9a21fa052c3a90149063612888e10499062e21f81850ab629c40dd415b82d2095c12941338f0a065a097cb4909f6180c0d640cb825e170c44784a5170500e606580388187030c0cc8a9702a904b6444805304fa037a08bc1b11492024207bc88904fa063206ecae3034d036e37582e70f2621fa048c09103322a5c0f2401b8266006a05fcb03017d035e06e8ada80ef037403b407580ea2b72061c0c302b5031606180da812302440ad40ad818a13da053c1b9112902961738266813f08e4446409584662252049c27d04690046174801080ff27a40e2402588b602a200dc82f0316025200bc017150604d403a801b01d6024c00b88870036066c075803d004a224c0b48449025a01fa049cacf15b602b428a407f950604d403a8887111202b40f48241141e02440d740259126221c12f8b0f0486027c44784dd046d006e00b8a83026a01d40568208802f005c54b80dc802f01dc00b8acf03e2066c0758b0f014a1e4c56781f103362c3c44980eb111209e406b801b110a08f4120868700fe09e406b801b110a2f7450885dd0bbe262c54b80250f8227ea03fc0d7012602c444a860d04b212d44208845111e223421f82b707060214103809d06b60c7c430882b0516255403f86470cfd0296571823d03e5005e56d882f033603ac28a8b0f002e224c11f823b141d005e11f88951422005c4fd80c303f1005e3ce80170bba177c4c581170afa1dc2043c09101b5006e306868704b21a6c3ce81e100021f442ee85df1316159404380f7014e0d8c052889100aa006a06bc17504b2137400080d684832b7456c8b9c83e32b3c10481f1047a224c01d8a0f047f02440fc423d83f218343438091018628444fd869b0cfe1e742ee85df014e262a11dc1f71111082603b88da840f01dc56e882f01d6145456786230e4d07ce56e8aef13dd07c65718077147620bc3318acf15b501a621f848100d10266141838f013101fe25a881f06b60ddc3a140198042006412c85ad00fe072c10940d38c1a1a6c069401b803621620c7c867031d0736173817504cd06e6430883680cb02dc032410b889610fc224888f110e1a44085418d9112014c0a3418b8a2a06ca0c3c86316d505560618966825b07c40f9818c823b2a7c0d8405780ae))) (q (q (ReplayFast.packedGroup 6 0x27a43d58a2d10ba0bbc622888f0a921dc409487d10316313c102812b04061164025805b005900160028007824e275a002c0050012049c0038893111205d41d4843f0866219c1a682b703ae1e4c3688971009e1724442827d0092011449b40098012049c4338793032100264448893008a223c00281750f26049c44188670f8200241398297021613dc22e8501002100264418893008a075c3c981270da2008c0fe802907820f0c00480268053049c4338893008a12ac0eb817508560564027845d06920d1c442893701de050c0a94027824e219c44989e907820f0c2f0808309f607444424023824e224c0ba816f00cd00462e5842b02420f04004c0830201001644981271106001426e889509121f0451640059112008c449888902ea001c3c981270da2220c00483a9087e0d342198705008a0012004c889110e004444480070f26220c4498887024e223c0228005012605d436887c10212169c004872d02622e1c4f48b270d6e03b42f088c1077e13ec01b894e802301dc4418893111e011400281270022220a011c893024e225426286190271002600388830f82049c44385a7170e1a443c986d111260014098803516d21eb4076842b0bc213ec0bd80088023219c2d38563020e04c2003c12f1112115c37088931112118c097802309ba05d4173800704fa043c060800b8172253c07f4007911a224c4448463025e13740ba8103111e221c09d85c311061a4409382e7110a1e5c00385050aa2038c018859701f20314047815f14e21e1c3bd80550342037c02380290ed200442f582b900ae002c3f380c6800f22143cb888311262224231812f09ba05d4081888f110e04ec2e18691024e0b9c07d842f13d2001c31880f3022e2d22003c889025e224c26e82e701f627a4442879708c605d4081888f110e04ec4418691024e03745a48057000e04bc44980231112040c0ba84dd05ce004c07d8883110a221c0eb811f03fe09e402289e90f2e118c447813b0b861dac3e88073029a01440a381450dfa01f2003c89305ce22240ba812f09ba118c2178103024e03ec4f4888f169203cc31788670ad601ec27d86c9000e1cfa011c02f1106009c2a88505025e224c173888d0ea21e0405780a10046018401f84b505721bb444783a900d100be449812f09ba0004013839b0a0a0c941cb8883025e224c17381271112118c0df801301f601140ba83c1000a10bc066804d01ee04b40a28053112611140ba812f0956060c12a81ff00ca0264112802f00e9014e4338194809b220c44287970135009e013812f1351009e097889309ba224c013888d03f62222013c14f025e221c44980cb111203c409f888f112604bc1da89e91112014c44388830d12049c4338175004e09f40a5804705aa013203ac309061e01d427c414f825e0424444413f91260b9c07d4109910a1e5c4498109008904be44a812f111e049c3d58488825f04bc44440c591060e5c062412f9126118c1738127087e04fc24440db8f061732040c8670601003e4448081025e224c0a7889108b6003c4428175111e1be4375883a801f020444a861302a20204058827d112605d400786d5087e036c4f48161029f02040a741619122116c05482eb02290546092888e829f086414b85e8825f225430981248217049c1a5404d809a04ba084c883000a130a026c8870a2e042201bc8830a2e224c09382ed009a2d8401b86090215045e44289e5022d04a6093889510ba263c09485a0827f27a405440498092085c12780b7017208044c883ce82531ba4373817281bb220c28b85990b0d02fe094819901ba02fa062c325045503060f380b7048d021e06280c1111100564448087002903460688884824f2224448889308b6049c1da813f1126049c26e413f885605d2032c34900c904f644a883910a2273a03ac07506b504e6393817505de11d44474127824e22442d088930dd628cc1d080a90e71049e44a8861111e24e431386291951049644a80d390c20de406941178b3204f2080c117110900c64418551006103be13e8127048d038e4428797020100964418889004a271c44688951126137444782b7112a224c0f1843f07520bb417583b3065100960128889111e029e44983a108b610fc44982ef0151020e0a9810e804b224c041888f075227a4012883b052e1b9c0534083804a1e74441818918ce220c448888f111a224c21f82b705de168a012c883138e03bc444888f0106168414b88930dd628cc3de80248107220c077888f111a0adc2588c671122224c21f829701c621743c982ef0f7a25843e8831f07a62ee4656808306b503be44189c71112224c447843f0b421bac09288851112224c44680ef0b421b9c37484dd07ed0496448845b074202a2077c893021e02dc0ba888f021e02e44c880ee822f16640db402f90de00ba086c86103dd040e26e8102820b1374087410387520732078c89305ce078a077cc45024a120a075c7ab021900c62cb803081c7202417785c10801036e0bc889481a722542c440d18f3a068a066c8930876087a037c0cd00de21d2061c0b10081030606080c2818f1a6435188a081030204604809d9126033a046c893018d020644981f7110901d61b4836f113d003e0078081042a01d4046876080eb003c046888f112610fc04083a909ba1b443c9893503f6219c1a687750e3e) (ReplayFast.packedGroup 6 0x22240058885008e1e743b586eb0dd21b9c0148053001e223c4f4843f0152116c021400b801612d44498047002a223c006889302ea2222006c013002200040ea800c8027004c0ec821b1126011c0ec81d30446120a009c0110002003601388888017224c00b80050016004c4488015009a003401040178022002c4498015111e005c4c8842480270074449801313d20e84018888e8027002c4498001071a004a00bc011000a09640ea8016803b0074447801e803b223400e801f9126005200ec011000a002c12c80850256224c0888047006a311200bc0790221002e4498011001602c400e801f004a10fc000888902ea09f4013811505d60ab400b88b305121e2c0088259138e036c0274025911e0052009c889002202c40ba827d0025007e672800a803b222436a8010803700a40294017808e00ac01a83d28017224c0058015802202c412c80010056063413e888880170044005888d010a02c412c8015002222341c1888f096202144498047003a027c4f640158f1621f43504013802209640158250801722240088ba1002e00045878ae3000a2b3c0098b75152e035c47c81b3121630a44468383010a224c5f880b1008e05d413e86d5004e04540ec802b006a0aac1758033111e311420084b5030a10fc61581ed05ba301402e8cad06ee022457b8331007203a40c087a3058e00dc5bf800a80270044000888d0706224c058804700262a540ba827d0daa009c08a81d9005600d415582eb0066223c11884b5087e30ac5408cad06ee024401c8a108027004444680b104b2007c08e8013002222341588383010a224c12c801f023a005409a8a8102d200f422485ab01aa19a417580490229004e09a878b150200f4028400180022222006c01b00a900060008013001a32a2000c001111e011c0294001814e2244020889100020044447869f112610fc44682b70706132c18f8c2b07a60bbc02c8057005900460938297004a00442d086e70089000600080fc80af00043eb400980020022011c001004501560008a2a80a7000449c4039800200e2023c001133101160008096806f000401b404180021f1201ac001006900ce000898e806300040b64029800200c200dc00104b5004e000822c80230004108400f800220aa006c1c9000300340298001001e06f2000c127110e019c00688931112075c26e800100a900364448053001a004444982e70051003610e801f161e011c54b8889000a2b3c02d83351126137423182e7001a220c4fc80870a2a006c0d9807101f602340098a810782020c0aa8885141e02fc2cd8693017a04dc4428c7b008a220c02b8c6918522fc40208ba10dc604ca006c05b112622240ba84dd03ae07dc0068149110a00cc435889703de1cec380809280b7014c0084057912613741d4853a80ab09f40ad4053804a003c449888903ee019a028c0850706035201fc893039601b407288888017113c3f88c6b111e224463e88a314ca25a400540299126075c014402183ae0082005c00b007e1d62027c06f1105013608980248033001400c404b85d622fa024ca1101b2283a005c00b0a1d011e54b8005159e035a022c12712920092005c73100161b72011c023112901060058806807f002c3944039821a225201bc351112900d603f88948067002c584403191022252005c893001622142b5886101462224067400b91121374018846305ce00cc08280b7001500ce11d8127004a03844448457006322240fb8011004900be0e78038803f007c444402b83ae22540ec80d2803f007c4494021912a0764612401f8f261dac015802111ea221c4e28aab155201ac37586e3003e223c01784dd03ee01140188081112100be44a803513d2008401586eb0dc6007c447817511ea221c4e28aab155201ac44a813d10c208dc019815d00fe009c0a4883d110a023c0178470806b00d422e845b112221843c986d101d500d6010802b0dd61b8c00f888f02ea10ac019c4dd112a04943138629170d007e4468383000a09645558aa90386007c0a084b1015a10fc15b8185006630ac02f829308d60dcc0ea85b9032500ae0158c09024d00ae653802511ea049c5548aab110e182c073803509ba225404a883d107200ac3b58025024e22543d582970dce025a01ac885004a049c44180e70f261b443b586e90dce00d402285cd002203dc07d86fd028a27a4289818700f900d60128127112a1eac04b40218dc22aa447a8887006a225401b80210246200a01bc8f5110e0c0c3004035806a07dc44283b5008500d601881f7110a13740ba80011762059c375819f11f500c60eb84dd02ea0524055819f016a02cc052402390c2008a017caab15521e7c107402988c605d426e801311f60f040b8402784b2030a011c881131d00460938867112622240ba86d109ba008c093821911261374444801107820f0c0418157110e1b92011c35907de011466c401180ce003e444809c801305f44468895107e00240e98259002214040074011910a02c40208888801f2254430898f0c5203d2004c88d112a140411781aa800b003c00240078396046a002c21d000a049c0b281b1000e22240028893024e220c12b81d700120324045811f011e22142b58867124617240e880d08013075c00288930002056c13e8108800b220c4438691000a1e4c4498127110613743b78489112a)) (q (ReplayFast.packedGroup 2 0x4c37588890016004400281cb04b2001c0d2846108aa018c26c803f111e012c01780bb0425003600580110dd6011c37186e90dce003401180290706223c25a800f003228cc4f48cac80271ba43738013001a223a009c00b0022000444986eb04b228cc05483ad0756018c0038888801b011c00d400b9126) (ReplayFast.packedGroup 1 0x644980110016000401d88851076224c009800511221ce2002c9770016004400680050012223c08c8888800b1b8c000800d111a))))))
private def done : ReplayFast.Store4 × Nat := ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem outputs_ok : [ReplayFast.get4 done.1 1, ReplayFast.get4 done.1 0] = [0x400040008848000008040000400000000000000044020000420000000000000, 0x400040008848000008040000400000000000000044020000820000000000000] := by rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem collect (f : Nat → Bool) (c : Claims f s0) : ∀ m ∈ [0x400040008848000008040000400000000000000044020000420000000000000, 0x400040008848000008040000400000000000000044020000820000000000000], Replay.Sat f m := by
  have hs := ReplayFast.good4_fromStore2 (Replay.init c)
  have hg : ReplayFast.Good4 f done.1 := (ReplayFast.runProg_sound (st := (s0_4, ReplayFast.get4 s0_4 0)) 6 13 hs (hs 0) pr).1
  intro m hm
  rw [← outputs_ok] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact hg 1
  · exact hg 0
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch1 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ False) → False := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400040008848000008040000400000000000000044020000420000000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x400040008848000008040000400000000000000044020000420000000000000 (by simp)
  refine peel_all [53, 58, 77, 86, 90, 154, 174, 183, 207, 210, 215, 219, 234, 250] 0x400040008848000008040000400000000000000044020000420000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 77 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 105 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 117 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j1.mp hpred)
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
    exact (j10.mp hpred)

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch2 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ True) → False := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400040008848000008040000400000000000000044020000820000000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x400040008848000008040000400000000000000044020000820000000000000 (by simp)
  refine peel_all [53, 59, 77, 86, 90, 154, 174, 183, 207, 210, 215, 219, 234, 250] 0x400040008848000008040000400000000000000044020000820000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 77 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 105 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 117 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j1.mp hpred)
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
    exact (j10.mp hpred)

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12
  by_cases e0 : ∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1
  · exact collectiveBranch2 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 (by simp only [e0, iff_true, iff_false])
  · exact collectiveBranch1 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 (by simp only [e0, iff_true, iff_false])
