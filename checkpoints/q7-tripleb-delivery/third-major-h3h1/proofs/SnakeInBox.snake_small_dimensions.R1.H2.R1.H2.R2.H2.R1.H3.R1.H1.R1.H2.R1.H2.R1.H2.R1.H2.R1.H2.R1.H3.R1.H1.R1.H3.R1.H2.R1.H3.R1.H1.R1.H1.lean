import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17a2ec5583b)) (.fork (leaf 0x1b61742d81b) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x2023846f8a1)) (.fork (leaf 0x1b22644a889) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1c2344678c9)) (.fork (leaf 0x10c175) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x640a813024043084)) (.fork (leaf 0x1da2b45588d) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1c631461883)) (.fork (leaf 0x1c61cc35863) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x2023c4778d1)) (.fork (leaf 0x1c22844f89d) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1c23646a899)) (.fork (leaf 0x19e2444788b) (leaf 0x10d613424))) (.fork (.fork (leaf 0xe615429813) (leaf 0x17a2b44e88d)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xbe16c2b81f) (leaf 0xcf597242))) (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1422744681d) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x18628c41803) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x15a29416825)) (.fork (leaf 0x1de2bc5582f) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1b232462889)) (.fork (leaf 0xde1ac3382f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x2023f47d8bd)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x16a2744a893) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x1ba36c6a8d3)) (leaf 0x1ee2e45b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xfa1742d81d) (leaf 0xc758730c))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1b62744d81b) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1b635c69893)) (.fork (leaf 0x104a07) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xbe13c0f80f)) (.fork (leaf 0x17e2c4578ab) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ce324638c3)) (.fork (leaf 0xd618c2582b) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1c22844e821) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x16224446889) (leaf 0x13583a))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x1da394568a5)) (leaf 0x1ea2e45a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xe619c32863) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1da3945686d)) (.fork (leaf 0x14227c4781f) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ee35c69897)) (.fork (leaf 0x1962ac45883) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xda1ac2684b)) (.fork (leaf 0x1622bc56891) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1de33c658c7)) (.fork (leaf 0xea1cc31833) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xa212423809) (leaf 0x4e01c)) (.fork (leaf 0x1722c454889) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x11b806)) (leaf 0x1722dc5a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 103 [101, 99, 119] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1f62ec598ab)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1ce394718a3)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xee1cc2b837) (leaf 0x12e82c))) (.fork (.fork (leaf 0xa213425845) (leaf 0x1322240c809)) (.fork (leaf 0x1da2b44682d) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ca354628c3)) (.fork (leaf 0x1d21a433865) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1822844f821) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1101d9)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x110619268))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1be35c4f897)) (.fork (leaf 0x1722d4598a5) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1be17c2b81f) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1d239c72869)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1be3646b857)) (.fork (leaf 0x13623445883) (leaf 0x105603262))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3943a86d0cc1963084504a)) (.fork (leaf 0x10116f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x2023e478881)) (.fork (leaf 0x1ce2bc53827) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1aa2d44a815) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xb355f2bc)) (leaf 0x1ee2dc4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 93 [89, 85, 125] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 101 [102, 97, 109, 117, 69, 37] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 0 7 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1822f45d8ad)) (.fork (leaf 0xfa1742a81d) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1aa34c62855)) (.fork (leaf 0x2022043e861) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x17e2c45782f) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ce33c63847)) (.fork (leaf 0xda1ac2682d) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xc611421803) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1b634c6585b)) (.fork (leaf 0x1a625c49883) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1722dc5a8b3)) (leaf 0x17e2e45b8a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x118a2f)) (.fork (leaf 0xe61ac33863) (leaf 0x12581a))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1e23bc678af)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x20238440861)) (.fork (leaf 0x1e22c457891) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1be33c4784f)) (.fork (leaf 0x1ea1d439865) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x6d05a)) (.fork (leaf 0x1762b4558a3) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x114197) (leaf 0x13a844))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xbc5712e0)) (leaf 0x1722d454839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 3 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x17e2ec5983b)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x11e88c))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2023846c8a1)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1c234467851)) (.fork (leaf 0xfe1dc39857) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x12620c09803)) (.fork (leaf 0x1da2c45688d) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1c632c61883)) (.fork (leaf 0x1ca19431845) (leaf 0x12689c))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x14227c4c821) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f23646a899)) (.fork (leaf 0x15e27c4788b) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x17a2d44e895)) (.fork (leaf 0x1762d459893) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x17a2d45683d)) (.fork (leaf 0xfe17c2b84f) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ba2744681d) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x15226444809) (leaf 0x103e00260))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x7e0ec1782b)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xde1ac2782f) (leaf 0x129822))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1aa2744c895) (leaf 0x1378be))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xb155b2b4)) (leaf 0x1ee2dc59837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(prev h 0 3 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xc21742681d) (leaf 0x120890))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ba354698c5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xbe15c0f817)) (.fork (leaf 0x17e2c4578a7) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ae33c638c3)) (.fork (leaf 0xda1ac3284d) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1ee39c5b877)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1be36c6585b)) (.fork (leaf 0x1a22c448889) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1ee39c5b8a7)) (leaf 0x3d05e0b816a2c84a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xd619431823) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1131ed)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ee35c4b857)) (.fork (leaf 0x15a2744688b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xba16c2a853)) (.fork (leaf 0x1e22c4578a9) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x19e32c4784f)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xb212422809) (leaf 0x5b036)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xb956b236)) (leaf 0x1822e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1f62ec5983b)) (.fork (leaf 0xba16c2a81d) (leaf 0x11f88e))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1762744d88b) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1b6354698c3)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xba1342580d) (leaf 0xba1340e80d)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x388350660c818a30842044)) (.fork (leaf 0xda1ac3184b) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ea3945a875)) (.fork (leaf 0x1822844e891) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1f63746d8cb)) (.fork (leaf 0x14224447889) (leaf 0x11161b268))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1ea2d459895) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x10aa13) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1d239464869)) (.fork (leaf 0x14227c4d897) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ee3646b857)) (.fork (leaf 0x15623c45883) (leaf 0x106e06262))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xba15426845)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1181cb)) (.fork (leaf 0x1021c437831) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x101147) (leaf 0x5)) (.fork (leaf 0x1d22a453889) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1fa3746a89d)) (.fork (leaf 0x16e27c4c897) (leaf 0x11de34270))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xb5563234)) (leaf 0x3d85f0b816e2c853036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(bitC h 36 1 5 (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 1 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xc217c2b84f) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ce31c53867)) (.fork (leaf 0x1422744d895) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1b235462855)) (.fork (leaf 0x12622c41803) (leaf 0x1308b0))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xbe16c0f81b)) (.fork (leaf 0x15e2ac5388f) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1a232463889)) (.fork (leaf 0x1da1b42682d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x10ea1b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1f636c6585b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1be35c678c7)) (leaf 0x1722dc53897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xe619c31843) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1de39c6786f)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b235c64859)) (.fork (leaf 0x11518d) (leaf 0x10c611266))) (.fork (.fork (leaf 0xb615429843) (leaf 0x2023c440871)) (.fork (leaf 0x1822c456891) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x102175) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xd613425843) (leaf 0x79072)) (.fork (leaf 0x1762bc5588b) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1722644b889) (leaf 0x125643484))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0x11d80a)) (leaf 0x1f62fc5e8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1f62f45d83b)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x2023846e8a1)) (.fork (leaf 0x1b22844c889) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1a233c64851)) (.fork (leaf 0xf21dc39837) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1622b45288d) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1a631c61883)) (.fork (leaf 0x101163) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023c4768d1)) (.fork (leaf 0x1822844f899) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1f23646a8c9)) (.fork (leaf 0x19e27c4888f) (leaf 0x10de14426))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1be33c4f88f)) (.fork (leaf 0x16e2d459833) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1822f45a89d)) (.fork (leaf 0xbe16c2781f) (leaf 0x122894))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1ba2744a88d) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x15224444809) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x620bc1682b)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b234464889)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x103145) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1aa2d44a893) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x1d239c728e3)) (leaf 0x1ee2dc59897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 93 [94, 125, 29] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(bitC h 48 0 0 (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xc21742a84d) (leaf 0xc8589310))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1b627c4d893) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x1021f43a83d) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x13a2540e815)) (.fork (leaf 0x1de2c4578ab) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ce33c648c7)) (.fork (leaf 0xe21b43584d) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1662ac51883) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1be36c6985b)) (.fork (leaf 0x16228448889) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x17e2dc578a7)) (leaf 0x3d05e0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xe61ac32863) (leaf 0x124898))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x10e1ed)) (.fork (leaf 0x1be2844f81f) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1be35c63897)) (.fork (leaf 0x13a2444688b) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1a233c2884f)) (.fork (leaf 0x1622bc56831) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x19e32c6384f)) (.fork (leaf 0xee1cc31833) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xd212423809) (leaf 0x5602c)) (.fork (leaf 0x1d22e454889) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xb8569236)) (leaf 0x1f22e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1f62ec5989b)) (.fork (leaf 0xba16c2a84d) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1da394718c5)) (.fork (leaf 0x1762744d893) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ae35469893)) (.fork (leaf 0xee19c2b837) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x19222424809)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1ca354648c5)) (.fork (leaf 0x1d21a433829) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1c22844e899) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1be3746d85b)) (.fork (leaf 0x19e2bc4780f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x14227c4e89b)) (.fork (leaf 0x1ea2e45a8b3) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1822fc5d89f)) (.fork (leaf 0x2bc3783f0600be1682701e) (leaf 0x123896))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1d239c64869)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1b235c63857)) (.fork (leaf 0x19623445883) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1722dc1c837)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x10d1cb)) (.fork (leaf 0x108a0f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x2023c460881)) (.fork (leaf 0x1622a453889) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1fa3746d89d)) (.fork (leaf 0x16e2644b893) (leaf 0x138840))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xb4561234)) (leaf 0x3d85f0b816e2984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 90 [89, 92, 122] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(low h 47 [48, 45, 39, 63, 15, 111] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(bitC h 36 1 0 (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 1 2 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xc217c2d857) (leaf 0x121812))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1d239c638a7)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1aa34c4a855)) (.fork (leaf 0x2022043c841) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1622bc4782f) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1101c7)) (.fork (leaf 0xda1942682d) (leaf 0x1288a0))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1f636c6985b)) (.fork (leaf 0x1a626c49883) (leaf 0x115623444))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x17e2ec5b8b3)) (leaf 0x1ee2fc5c8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x2023045e8a1)) (.fork (leaf 0xd619c31823) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x10313d) (leaf 0x1fe3bc738af)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1b235c6a859)) (.fork (leaf 0x10e18d) (leaf 0x133836))) (.fork (.fork (leaf 0xae15429813) (leaf 0xea1cc32863)) (.fork (leaf 0x1e22c457831) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1ea1d432855) (leaf 0x12c828))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x73066)) (.fork (leaf 0x1762b45582b) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1be35c6789f)) (.fork (leaf 0x13225c4a889) (leaf 0x124e42274))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xbd5732e4)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(bitC h 29 0 1 (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 3 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x13e2744d88b) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1e234467851)) (.fork (leaf 0xee1cc33857) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x18620c21803)) (.fork (leaf 0x1da2c45682d) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1ce19c31827) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1c22844f891) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1b23544c859)) (.fork (leaf 0x13e23c4580f) (leaf 0x1348b8))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1ea3545a895)) (.fork (leaf 0x1762dc598a3) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x17a2d44e83d)) (.fork (leaf 0x1be17c2b84f) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1d239c728c9)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1922a444809) (leaf 0x131832))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1622b41882d)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1b633c6588b)) (.fork (leaf 0xfe1bc2782f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x2023fc60881)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1c23746d89d)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xb255d2b8)) (leaf 0x1ee2fc5b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(prev h 0 5 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xba1542681d) (leaf 0xca58d240))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x17627c4d81b) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1ba35469855)) (.fork (leaf 0x1021fc3783f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xee15c1b817)) (.fork (leaf 0x1622bc5382f) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1ce35c638c3)) (.fork (leaf 0xfa1b43584d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1161f7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1f637c6d85b)) (.fork (leaf 0x12e25449883) (leaf 0x114621440))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x17a2ec568ab)) (leaf 0x2f05c0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xe619431843) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1e23bc738cf)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1c23646b8d5)) (.fork (leaf 0x15a2744680d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0xee1cc2b853)) (.fork (leaf 0x1822c457891) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x19e31c4784f)) (.fork (leaf 0xfa1d439855) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x6704e)) (.fork (leaf 0x15e2b45588b) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x10d197) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xba56d236)) (leaf 0x1822e45a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 2 7 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1f62ec5583b)) (.fork (leaf 0xba16c2681d) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1da394628a5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1b635469853)) (.fork (leaf 0x1021e43a839) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xda1341680d)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x19e324638c3)) (.fork (leaf 0xde1ac3184b) (leaf 0x12781e))) (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0x1f23dc738d7)) (.fork (leaf 0x14227448821) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f63746d89b)) (.fork (leaf 0x1a224447889) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1021842e851) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1e23b4728ad)) (.fork (leaf 0x14227c4b81f) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ae34c63897)) (.fork (leaf 0x15626c45883) (leaf 0x10760740c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xa213c2684b)) (.fork (leaf 0x1622bc568a9) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1a233c6388f)) (.fork (leaf 0xee1d439863) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x109147) (leaf 0x7)) (.fork (leaf 0x1722a452889) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xb6565234)) (leaf 0x3d85f0b816e2c853096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 1 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x17a2ec5689d)) (.fork (leaf 0xbe16c2b84f) (leaf 0xce595242))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1422744a88d) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ba35462855)) (.fork (leaf 0x18622c41803) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1422741081d)) (.fork (leaf 0x1de2bc5588f) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1d232463889)) (.fork (leaf 0xe21bc3582f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1ca2d452825) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1f636c4d85b)) (.fork (leaf 0x16a2644a893) (leaf 0x11762726c))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x1ee39c6b8c7)) (leaf 0x1ee2e45b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x19631461883)) (.fork (leaf 0xe61ac31843) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x114a27)) (.fork (leaf 0x14227c4e891) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1b235c4c859)) (.fork (leaf 0x13e2444788b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xb615429813) (leaf 0x2023f44087d)) (.fork (leaf 0x1622b448831) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x108175) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x610a212422843084)) (.fork (leaf 0x3543a85d0ac1562884502a) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1101df)) (.fork (leaf 0x1422644a889) (leaf 0x126645274))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xbf57723a)) (leaf 0x17a2ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 85 [86, 81, 93, 69, 117, 21] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 4 3 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1f62f45d89b)) (.fork (leaf 0x1b616c2581b) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x2023846e8d1)) (.fork (leaf 0x1722844c889) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1e2344678c9)) (.fork (leaf 0xf21dc39857) (leaf 0x12d82a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x15a2ac4682d) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x19631c61883)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x2023c4768e9)) (.fork (leaf 0x14227c4e821) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1c23646a859)) (.fork (leaf 0x15e27c4888f) (leaf 0x10de14266))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x16e2d459893) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1822f45a8ad)) (.fork (leaf 0xfe17c2d84f) (leaf 0x122814))) (.fork (.fork (leaf 0x104139) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x13224444809) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x7e0dc17827)) (.fork (leaf 0x17e2bc5388f) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1d232462889)) (.fork (leaf 0x1de1bc35867) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x102145) (leaf 0x2023f4768dd)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1aa2744a893) (leaf 0x11862926c))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x1be36c6b8d3)) (leaf 0x1ee2fc5b8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 93 [94, 77, 125] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1ba1742d81d) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x17627c4d893) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1b2354698c5)) (.fork (leaf 0x1021f43a85d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xba1540e815)) (.fork (leaf 0x1622bc5588f) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ae33c648c7)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x16629c51883) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1be36c6989b)) (.fork (leaf 0x1a224446889) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1ea3945a8a5)) (leaf 0x3d05e0b816a2904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x17e2ec5783f)) (.fork (leaf 0xce19431823) (leaf 0x124818))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3d83f0780ed1d43305606c)) (.fork (leaf 0x17e2844f81f) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ee35c69857)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xde1ac2784b)) (.fork (leaf 0x1e22c4578ad) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x19e32c6388f)) (.fork (leaf 0xee1cc31853) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xb212423809) (leaf 0x4f01e)) (.fork (leaf 0x1d22c454889) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x139842))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xb7d68236)) (leaf 0x1722dc5a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 118 [117, 120, 126, 102, 86, 54] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 2 2 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1762cc5583b)) (.fork (leaf 0xc21742d84d) (leaf 0xc4581300))) (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1ce39471863)) (.fork (leaf 0x13e2744d81b) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ae354698c3)) (.fork (leaf 0xfe1dc2b837) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xba1442684b) (leaf 0x15222414809)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x1ca31461845)) (.fork (leaf 0x1d21a433849) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1822844e899) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1f637c6e8db)) (.fork (leaf 0x15e27c4780f) (leaf 0x110619430))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1722d459895) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1822fc5d8af)) (.fork (leaf 0xfe17c2781f) (leaf 0x123816))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1f23a4738a9)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1b235c63897)) (.fork (leaf 0x15623445883) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xee1cc1b833)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3943a8670cc1963084504a)) (.fork (leaf 0x10416f) (leaf 0xeadce252))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x2023e460881)) (.fork (leaf 0x15229c52889) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x13e2644b893) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x11a804)) (leaf 0x3d85f0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 90 [89, 92, 74] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 101 [102, 103, 97, 117, 69, 37] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1822f45d89d)) (.fork (leaf 0xfa1742681d) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1ea35469895)) (.fork (leaf 0x2022043e841) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xba16c0e81b)) (.fork (leaf 0x1de2c45788f) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0x1da1b43584d) (leaf 0x128820))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1f636c6989b)) (.fork (leaf 0x16626c49883) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x17a2ec5a8b3)) (leaf 0x17e2e45b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x2023045f8b9)) (.fork (leaf 0xd619c31843) (leaf 0x12589a))) (.fork (.fork (leaf 0x2782f03e04007a0e81a01c) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1b235c6a899)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xda1ac32863)) (.fork (leaf 0x1622bc48831) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1ea1d439855) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x72064)) (.fork (leaf 0x1762b45588b) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x115197) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xbcd722e2)) (leaf 0x1f22e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 26, 14, 62, 94] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x17e2ec5583b)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x202384688a1)) (.fork (leaf 0x13e2744d893) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1e234467891)) (.fork (leaf 0xfe1dc39837) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x14620c11803)) (.fork (leaf 0x1622b44682d) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1c634c61883)) (.fork (leaf 0x1ce1dc33863) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1822844f891) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f23646a859)) (.fork (leaf 0x19e27c4788b) (leaf 0x134838))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1ba3544e895)) (.fork (leaf 0x1762d459833) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xbe15c2781f) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x19226444809) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xde1ac1782b)) (.fork (leaf 0x1de2fc5782f) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1b633c658c3)) (.fork (leaf 0x1de1bc3584f) (leaf 0x1298a2))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xb1d5c2b6)) (leaf 0x17e2dc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(prev h 0 4 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xfa1742a84d) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x1021fc3785f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xde14427847) (leaf 0x13e25c0f817)) (.fork (leaf 0x1622bc5388f) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1da1b435865) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x3ec3f87c0f71e43585b076)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f637c6d89b)) (.fork (leaf 0x340580a012223846010) (leaf 0x11462126a))) (.fork (.fork (leaf 0xea15422815) (leaf 0x1622bc568ab)) (leaf 0x3d05e0b816a2c852034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1c61ac32863) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1161ed)) (.fork (leaf 0x1be27c4b81f) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x15a2744888d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xbe16c2b853)) (.fork (leaf 0x1622bc54831) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1be33c6388f)) (.fork (leaf 0xf21d439855) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xb214424809) (leaf 0x5d03a)) (.fork (leaf 0x1762bc568ab) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1be36c6b89f)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xb9d6c236)) (leaf 0x1822e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(low h 123 [124, 121, 127, 107, 91, 59] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 2 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1762ac4d83b)) (.fork (leaf 0xfa1742d84d) (leaf 0xc658523e))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1d2394628a5)) (.fork (leaf 0x1b62744d88b) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b635469893)) (.fork (leaf 0x1021e43a859) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xda14426845) (leaf 0x13a2340e80d)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x10f1c5)) (.fork (leaf 0xda1ac3182b) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ea3545a875)) (.fork (leaf 0x1c22844e891) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ba36c6585b)) (.fork (leaf 0x16224447889) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1be36c4f89b)) (.fork (leaf 0x17a2e45a895) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1021842f851) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1d239454869)) (.fork (leaf 0x1be2844f897) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1b235c4b857)) (.fork (leaf 0x19623c45883) (leaf 0x107607262))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xbe15c27847)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1a233c658c7)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x107147) (leaf 0x85)) (.fork (leaf 0x1622a452889) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xb5d64234)) (leaf 0x2f85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 103 [104, 101, 99] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 1 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xc217c2b81f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x17a2744d81d) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1ba35462895)) (.fork (leaf 0x14622c41803) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x15e2ac5382f) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b232463889)) (.fork (leaf 0xe21bc3584f) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xca15426845) (leaf 0x110a1f)) (.fork (leaf 0x16a2b452825) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1b632c4d85b)) (.fork (leaf 0x13a2644a893) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1de39c678c7)) (leaf 0x1722dc53837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x18e31461883)) (.fork (leaf 0xe619c31823) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1de39c5786f)) (.fork (leaf 0x14227c4e899) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f23646b859)) (.fork (leaf 0x11718d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x2023e440879)) (.fork (leaf 0x1e22c456891) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x103175) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x2102202402803004)) (.fork (leaf 0x1762bc5582b) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x1b22644b889) (leaf 0x125e44274))) (.fork (.fork (leaf 0x104159) (leaf 0x11d88a)) (leaf 0x17a2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(bitC h 57 0 1 (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(bitC h 43 0 1 (by decide)),(pinD h 4 1 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x11e80c))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x2023846c8d1)) (.fork (leaf 0x1b22e44c889) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1c234467891)) (.fork (leaf 0xf21dc2b837) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x11620c05803)) (.fork (leaf 0x1622b45282d) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1a632c61883)) (.fork (leaf 0xca18c22825) (leaf 0x12681c))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2023c4768b1)) (.fork (leaf 0x1c22844f899) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1b235464859)) (.fork (leaf 0x19e2bc4888f) (leaf 0x10e615266))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1de33c5788f)) (.fork (leaf 0x1762d4598a3) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x17a2d45689d)) (.fork (leaf 0x1be17c2d84f) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ba2744a81d) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x19224444809) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x7a0ec1682b)) (.fork (leaf 0x15e29c4782f) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1d234464889)) (.fork (leaf 0xfe1bc3582f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x107145) (leaf 0x2023fc7d8df)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x16a2744c895) (leaf 0x13783e))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xb0d5a2b2)) (leaf 0x16e2cc4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 93 [95, 89, 125] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(prev h 0 2 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xc21742a81d) (leaf 0x120810))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x17627c4d88b) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1b235469855)) (.fork (leaf 0x1021f42e83d) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1622bc5582f) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ce35c648c7)) (.fork (leaf 0xe21b43582d) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ee39c6b877)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x1a228448889) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1de39c578a7)) (leaf 0x3d05c0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x17e2dc5789f)) (.fork (leaf 0xd619431843) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x10f1ed)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ae31c4b857)) (.fork (leaf 0x15a2444688b) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xb215c2a853)) (.fork (leaf 0x1822c4578a9) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1de33c6588f)) (.fork (leaf 0xe618c29833) (leaf 0x12b826))) (.fork (.fork (leaf 0xa212422809) (leaf 0x5a034)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x16e27c4b817) (leaf 0x12163b272))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xb8d6a236)) (leaf 0x1722dc5a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1762cc4d83b)) (.fork (leaf 0xfa1742d855) (leaf 0x11f80e))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x1da394718a5)) (.fork (leaf 0x1b62744d893) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ae35469853)) (.fork (leaf 0x1ee1dc33857) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xba13425845) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1ca35462845)) (.fork (leaf 0xde1b435863) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1422744c821) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1f63746d8d3)) (.fork (leaf 0x12223c46889) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x16a2cc52895) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1822fc5789f)) (.fork (leaf 0x10415f) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1d239c54869)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ee3646b897)) (.fork (leaf 0x13623c45883) (leaf 0x106605262))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x20230440841)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x10f1cb)) (.fork (leaf 0x1021c437851) (leaf 0x12a824))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x20238460881)) (.fork (leaf 0x1722a453889) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1c23746a89d)) (.fork (leaf 0x1ae2644b893) (leaf 0x1388c0))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xb4d62234)) (leaf 0x3d85f0b816e2c84b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(bitC h 46 0 1 (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(bitC h 36 1 1 (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 1 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xc217c2d84f) (leaf 0x121892))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x11519b) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1b235462895)) (.fork (leaf 0x20220430841) (leaf 0x130830))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1de2c45782f) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x19231c62889)) (.fork (leaf 0xfa1b42682d) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1a62cc49883) (leaf 0x13683c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1ea3946a8c5)) (leaf 0x17e2e45b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x202304588a1)) (.fork (leaf 0x1c61ac33863) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x10813d) (leaf 0x1de39c678af)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1c23646b859)) (.fork (leaf 0x10f18d) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xde1ac33863)) (.fork (leaf 0x1622b454831) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xb613425843) (leaf 0x7506a)) (.fork (leaf 0x1762bc558a3) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1422644b889) (leaf 0x125643274))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xbdd742e6)) (leaf 0x1f22e45a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 3 7 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1f62fc5d83b)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ce394718c3)) (.fork (leaf 0x17627c4e89b) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1a233c48851)) (.fork (leaf 0xee1cc33837) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x12222408809)) (.fork (leaf 0x1da2b45288d) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ca324628c3)) (.fork (leaf 0x1ce19c23827) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x14227c48821) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x19e2bc4788b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1762dc59893) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1fa2f45689d)) (.fork (leaf 0xfe17c2b81f) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1d239c728a9)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x11e23445883) (leaf 0x1318b2))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1622bc1882f)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b633c6584b)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x2023f460881)) (.fork (leaf 0x16e2bc53827) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x16a2744a815) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xb2d5e2ba)) (leaf 0x16e29c4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 0 6 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1ba1742a84d) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1b627c4d81b) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1aa34c62895)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x4207c0e81b)) (.fork (leaf 0x1de2fc588af) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ce35c678c7)) (.fork (leaf 0xfa1b43582d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x10210418821) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1f636c698cb)) (.fork (leaf 0x16625c49883) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x17e2ec578ab)) (leaf 0x3d05e0b816a2c852094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x17e2bc4f83f)) (.fork (leaf 0xe619431823) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1e23bc738af)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3183305609c1202344200c) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x109151) (leaf 0x1b23542c855)) (.fork (leaf 0x1822c457831) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1de37c6788f)) (.fork (leaf 0xea1cc32855) (leaf 0xf15db256))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x6a054)) (.fork (leaf 0x15e2b45582b) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1be36c6789f)) (.fork (leaf 0x110197) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xbbd702de)) (leaf 0x1f22e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 70 [72, 66, 78, 86, 102, 6] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 3 3 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x1ba1742d84d) (leaf 0xc758723e))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1762744d81b) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x7e0840f81b) (leaf 0x1b635c698c3)) (.fork (leaf 0x102a03) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1622bc558a7) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ae324638c3)) (.fork (leaf 0xde1ac3182b) (leaf 0x12789e))) (.fork (.fork (leaf 0x10413f) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1822844e821) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1f63746d85b)) (.fork (leaf 0x14224446889) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x17a2d4568a5)) (leaf 0x1722d452895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x17e2ec5789f)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1be2844f88f) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ae34c63857)) (.fork (leaf 0x19626c45883) (leaf 0x132834))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xba16c2684b)) (.fork (leaf 0x1822c4578ad) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1de3446788f)) (.fork (leaf 0xea1cc31853) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x87)) (.fork (leaf 0x1d22a452889) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1181dd)) (.fork (leaf 0x16e27c4b893) (leaf 0x11f637270))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xb6d66234)) (leaf 0x1822e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 31] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(bitC h 45 1 5 (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 1 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xfe17c2d857) (leaf 0xced96242))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ba2844e88d) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1aa3144a855)) (.fork (leaf 0x18624c41803) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x14227c1081f)) (.fork (leaf 0x15e2ac4782f) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1a232462889)) (.fork (leaf 0xde1ac3384f) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1aa2644a893) (leaf 0x11762744c))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x1be36c678cb)) (leaf 0x1722dc4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1a631461883)) (.fork (leaf 0xe61ac31823) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x2023c4778ed)) (.fork (leaf 0x1822844f89d) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1c23646a8c9)) (.fork (leaf 0x15e2444788b) (leaf 0x10d613266))) (.fork (.fork (leaf 0xe615429843) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x10a175) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x2402803004003004)) (.fork (leaf 0x1161ab) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x116a2b)) (.fork (leaf 0x1722644a889) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xbfd782ee)) (leaf 0x1f62f45d8ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(bitC h 20 1 4 (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(prev h 4 4 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6ee0f881bb8376303a149c1f118150a4656f88b2851b2b7c2f5428795b615c2141cadb0add0a0656c82c083072b740c1416f95b205ba13ec41f04fb274c5784277857e09de44b8af284eb10542034273897e09ce265827395ea09c6361875684cf2bb4133c4bf04cf0b441a5424d8eba0936359871a8493001c124c84304931fb443c42438d16090e3468b04848305dc120c5c50483246c2dc423b9c0208ee701822f85a62bb2112cde3044b00046f2421b99ae086e35d8cd883cb022c04241dd95ca077638d81dd97021c620e6cc43039b31140e5c5cf15cd02be2f380af815e2ba20deccc9037b05ec66541b999ce06e667481818d9e0606368818195d206060c08af48347335c0d1cb4119b1064e68181939a0a06460d181918dde2b920c7ccf5031f05fc67b40cb996a032e65980cb990e032e59e8c888017002c065ccaf1939002e10d800b8196002e0f0800b98de002e0ef800b98c2002e0ee800b98a2002e0e7800b9882002e0c9800b8322002e0dc800b837a002e0e5800b831e002e00581cd9f3607367cc8bd08017002c5ef418f831e2fb20e5c1cb17ed06f60de8c04837306e460a4191832230920c9c1cd1865032e0f080cb83be032e0e480cb839e032e0e880cb9906032e64280cb98e6032e63680cb98ba032e62f80cb98aa032e62680cb9876032e61680cb83ca032e0dd80cb8326032e60680cb981e032e60480cb97fa032e0658bfa83cb30740f2cc1903c9086e0f0821b83be086e0e4821b9932086e64d821b990e086e644821b8432086e63f821b98da086e62f821b9896086e621821b964a311210ccc890433321c10ccc7104332cd463941f183e208665fc821982ea2fea0f8c19317f907963338ae283c3318c0f0c17d18c9077e0e481df83ba313a0e4c1df039307840e4c1c903cb06ec0f2c19303cb307c0f2cc2103cb30640f2cc0d03cb303c0f2cc0903cb2ff40f2c0c917f507860e88c2e83bf073c61e41dd83ba077e0e881df839a30c20eec1cf187d074661381d1800630a20e7cc35039f05dc61b41cd832207360e48c22832306e40c8c191182506e60de81b98372300a0dec1cb037b06f45fa41cb839607360e681cf9f32073e7cb8bce839b002c5ee41cb831e2faa0e4c191039306ec6084191837206460c88c00837306f40dcc1b917e506f60de81c98392072e7cb81cb9f2a2f320e4c00b17b506f60c78be8837706440ddc19317fd06460dc819183222fc20dcc1b9037706ec0decf95037b3e4c5e541bb80162f620dcc18f17cd064e0c8819397de064e0c981b9837206ee7c881bb9f1e2f1a0dcc00b17a9064e0c78be2832306440c9c19303733e4c0dccf911791064e0058bd683232f940c7cadd17c1002e56c8bd280130024005cb7f00150636004818d96fa002a0c5c00903172dec0054189801206265bc800a830f00240c3cb710015001e004800796ae002a002c005000f2c54003417f800a05fe589800682fb00140becb11000d000e0028003961e001a000c00100072c34001417b800205ee585800282ef00040bbcb09000505d60008175960e000a0b5cadf02d72b6c580416995ba05a656c8afe82bb2b6c0aecadf15f9056e56c815b95ba2bea0acc00b02b32b5c00441578016055e56a800882ab002c0aacad30011054e0058153959a00220a8cac70015053e561800a829b2afc005414b955e002a0a4ca870015051e542800a828b2a0c00541439412002a0a0ca01001504fe4618006827b2304003413b917a001a09cc8bb000d04de45b8006826b222400141339106000a098c87d000504be43d8002825b1b8c003412b8dc2001a094c6dd000d049e36a8006824b1a9400141238c0e001a090c605000d047e3018006823b180400341158bfe001a086c5fd000d042e2fd8006821317e400341078bee001a082c5f5000d040e2d980028203169400340ff8b42001a077c59f000d03a62cd800681cf166400340e58b2e001a071c561000503862ae800281bf156c00140cf8aaa000a066c5530005032e2a880028193153c00140c7800e031e2a68004818b001c062c54b0009030e00380c38a920012060c0070183151c00240bf800e02fe2a28004817b001c05ec543000902ee00180bb8a7e000205cc003017314f400040b7800602de29d8000816b000c05ac539000102ce00480b38a6e002a058c009016314d400540ad801202b6299800a815714b400440a78a560022052c5230011028628e8008813f146c004409b89ae0022046c45d0011022622d800881070bac002408185d2001203fc2e7000901f6171800480f70b7c0024079856a000203bc2b1000101d6157800880e70ab40044071854a0022037c2a3001101b60c9800480d706440024069831e0012033c18d000901960c5800480c70624002406182d6000202fc0c30009016e05e800480b302ec0024055816e0012029c0b50009013605980048097020c000404981020002018c07d000100be03a8004805b01bc002402b805a0002014c02b0001009e0148000804b009c0004023804a0002010c0050043008c003401f800a007e0108006803b001400ec01f000d006e002801b803a001a00cc0050033006c0034017800a005e00c8006802b000400ac0150005004e00080138026000a008c00100230044001400f8002003e0078002801b0004006c00d0005) (ReplayFast.packedGroup 6 0xa9662f82a5854a14ae639852b996a14ae62a852b8cb22b8a152cc6d054b316c152cc6b054b3204152cc95054b327465541cd839a0a9663d82a5854a14ae0658c9085330a9414cc0cb05330a64295cc950a5732b4295c00b198d149e0c98d0e8347348c0d1cd210347149c0d1cd110347068c6894527839e149e6708527856a149e16382ad832634320e7c2ad039f149c0e7c29d039f32b40e7c1cf0a570a6464b45279986149e14e8527994e327214ec1cf053b324c14ecc91053b08640e8c1bb18ed073e0dd81cf839a31f20ddc29d0377149c0ddc52b0377073c0ddc1d1037714940dd452b834e3122293c4f918b114965718525983214962c98c168a473754291c0071bad1476707851d800a384228dce1d0a370c2c70f45159db214561d98eda8a271454289c5130a372bcc28dcf330a37298479a451595ca1456799851589723cd2289cf330a2710a479a450795f2141e7ae850789423d6a151cf7d054706347bf429f9f0a0a7e0048f868533073414ccc8105330a8c14cc4f90533077c62e41cd853e07360e68299834e0a620e6c4f918b5069e62181a795ce069e62281a7839a069e0488ae08327340c0c9c1a70327340c0c9c1930a0f2bac283c6f51a09069e57281a79a0a069e0d38af68447088c57444fd8d721e9227dcae909f71b3427dc8590fb113e662984f9815e3152279ccb309e732d4279c69d09e71a5c0b544f18ad21932277c56b0e3913a6361875489c7171c3d744218f562b9a20fcae1083f107c210c4150843108419844db8c1a136e2b4856289b3060426cc0af09b31f3c11144d795e6135e51284d7976e289a26ac94115dd13463d18ae683ff07fc58141278e9e049e0938752846f2ba411bc22b046f088c11bc0a3046f05a411bc23709a308c458144c3814605a2260cd8b09833634260c7f715cd12ae75384ab9d5212ae1ef84ab93162bba116c22d15d1128627884a188f62bca24ac4e915f1124e57184938c56124642f866c80fb0f3c03ec07d07a9123e572848f8342123e25881c2891b1c5c57241918322123637a8aea89032474240c39315e111ee54c8ae688f32b8c23cc67108f3041c237c67d02d511b6252846d895a2c0a234c65315c1119e0218ae488c70344231c0d502b5118623f846188fa056a22fc4a708bf12bc581430b95ee0c2e1858aec88bb2bbc22ec94708bb2edc4a4410795c6041e3388107820e19b222dc2d90641114e4a18aee88a32884579444f938a2bc2226c699089b1a6c582444b949e112e525844b9492112e526844b82d6112e349844b8d2a2c12223cf19088f294478d4445930e11164c6816a88832bc4220c9c708832e744e4443b8eda2c12214c4ab15ed08fe6c5823f847e3632213cf63084f14647b244258eae10965c18754884725f4211c97902d510862e48aee869b0d34576440d9a7a354a204caeb08131bac415440788e22bda201c94b15dd0ffe12a8aea87fb1abc35343fb95ee0fee5b984a284e7132413943f9820a0fe6086867287eb3d1c1fac1891e910fce5a8825487cb2bac1f2c28506c90f7e75383df87ca3aa21e8cf1907a33c6c1e8ca5507a3295c0b543cd86e613a2057c0af15c50f2e73c8e8e830f3b940c3c1871dcd0f067b383c087932bc41e4c38508090f1e3ed8ae886fb0df47b843c186fa3dba1dfca4b077f292458243b3889a2bb21d8c6110c9d0eae43383ab90be0eae43783ab86ca2ba21d4ca4115e90e661cc8672874b2b841d2c83d074b183c3274399970619d2108cae9042308441cccae707331f843ed43978c1616e21c4c6b502d50e1e2038af087071e1c3534379954a0de20c2c4d503090dfe3af837f8ec62c121becf6b06fb062c7b6436f86de2b8a1bcc6cd0fa50dbe336836f972a19ba1b6cae306db217c1b6c60f0cd90d1e1a38ae086d72b841b5c83d06d7183c326436796d6101a1b2caeb06cb08141294353823e0d4e094816a86a31d3c1a8cbab0ea10d262028af0868f19341a3cb950c950d162048af0868304840b5433f95ca0cfe38a833f97561c4a11acd8b046b08d46c6433b84ae2baa18ac31515dd094e1298aea866f217c41242ef85ea0bbe177815a8123024419bc5d115dd0be618082f8866b0f8c19ac3df02d10cc63288ae0865b2adc18c431392de0c4a18cc9cf0633272c5824317871e0c5e1c8815a862b04f418ac947062725cc0b543118caa2b82187c30d061f11c457a42f985f2056a186c759061b2e9c3a9430788e20c1e57a830788ca0c1e240830795e60c1e54b82ea85ff2ba417fc51105ff02a411142eb912a0bae5268a2285d3244c174c91502b90b9e1c682e78716056a172c41d15c104f6577813d928604f609e894685c713cc3d242e186fa0b861bc815a85bf2b8416fc42d05bf022c08942dd95e20b7617d827485b70e0416dc37f02b50b661ab82d986ba05a216bcf8d1f3908961128dee85ab08946f642d3844a37aa167c2251bd10b2e1128de6831f063c68042c7831e33fa161c18f19f90b060c78cfa857f063c67c41b9837233ca15ac1b919e10ace0dc8cee856306e467642af837233aa0dec1bd19a90ab60de8cd2855706f466842a9837a333a153c1bd19990a960058cc485470784636429f83c231aa14ec1e118d10a6e0f08c668533072462541cf839e30ea14ac1cf187107460e88c2c83e3074461541bb983a)) (q (ReplayFast.packedGroup 6 0x8ee28e823b9bea08ee11d8e048a3b1474709451b8a363882112cdc504490aa66e182a88537370414d45239b7a0a52165c60d05970b2c291c5230a7336ec29cc5391b95148e2918dd88c1b3694305cd8f0c1335e4303cd630c0b3544292cd3b057f349c157c1931a290a9e65c81f08327144c0c9c193054f0afc153c2af054f336c153ccb7054d064e0c98d068a27328416bcc751915069e60481a68547301c0d3429f85ae0a7e14f82a385463e0a14fc29f1f150b5e16b85138a2614961518f808a270a7c7c443f587ea144e7a285138a263cea1fac3f51e9d13e627c85259e8614962898f3889f30fd47a642d585aa13e67a084f98a263cda16ac3f51e950b4e16982d58a2a3b8a169c1871ddd0b3e16782d38a2a3b82167c1871dd90b0e16182cf859e0b4e11d8e0c859f147470d42c38a3638a2160c2c105870b0c167c23b1c150b0e28e8e188583146c71342b385660b0616082c384763822160c51d1c2d0ace28d8e2485630ac4159c2b3058308ec70342b38a3a3852158c51b1c45089611282b185620ace29c8dd28563148c6f042a985aa0aa615482b18a723742154c5231bbd0a6e169829b85360aa629c8dce8537148c6ee4295859e0a5614a829b8a72373214ac5231bb50a4e149829585860a560e8829599be0aca149c1931a1507c60f8829385820a4e1588293855233720f8c1931a11069e14d81a789f2069e0d381f1852a07c60f88293852614922b6c6bd15cd11de2b68477808a2b82235c47708d72bd4235c46b0c0b284c57946039e7a180e2658f3e8c033b3c300cecd0c031804301cecd0c0710bc767460184fa2bba21dc971087725b421dc43b062514d675385359d5214d625585348bff2bac2ffc1a106c513a63ae84e889df2b94277c76109dd17f62328af889b705d426d43fd82f60ff2226c177089b02a4042444b9492112e525844b889a112a1cbc177072d08461028210849b093457245fb8ed617ee0fa85fb996a17ee65985fb8d1217ee34185fb8a7a17ee0b08ae0848318c4120c789048117e657085f98c9e17e65c5831084b32bac12cc3ff04b32d2412c45f795ce17de3d685f7971a1eaa2fac5cb0beb05f42fac7f30beb262430443f987f22b8a2f9c7d915d117c63d48ae68bdb1e9c57345eb8fae2ba22f4c7d515d1001e00388788bcf1c7457245d7800222320c4c189151117565118af28ba328f457a45cf948a2bd22dfca3f15e916ee0c58ab28b73001446445b794762bd2294ca4315e906360c68528822f045c570440f881e2bc22dac64d15c116ce3278ae08b63209c57545af90462baa2d6c17d0c1116ae4a28aee830706040c1428d815e0a322d4c94715dd169e00185aa8b4b270457843b5876a2bba1dbc3b715dd0eee1dd8aee87730ee457745a382fe1b9a2d0c177010904460888ae08227044c570411982322b82019c1750065167e4e38af085db001417641c383862b920dfc1bf15c907160e28ae4838f071c57244a389462bda2cec17b0d4d089e1138ae8845308a4574422b84562ba22cdc9bf15e116665128af28b2f289c57945958e262b922c8c71b15c9163e38a8ae48b1728a45794587831a2b121a5c34b15d900260048aca8b0b20a457545818f4a2b9a2bfca1f15e515d612c8aea84b7096c575425784ae2baa2b9c67315c515c60bb85b88adf19dc57145658cda2b8a2b1c67515c515863378ae28abf20ac575455d8ce22b8a297c82515d50aae4108aea853b002429741d18556074614e81d1997a074665f81d1819607460e8855d853a157665e855d9966157665a855d8d062b8a0e8cae103a32b8c0e8cc9d03a3328c0e8cc8d03a307442adcc710ab731cc06ec62f01bb0374578429d853a3272211cea70847108c754455995d615664118559975e209a0e0c1c115c9155e18185578612056a2aacae10aab20dc2aac5cd0661154e69b85538eca34e2138c75d04e115461868551824e15463b0816a8a9f26042a7c989160914962928c1a853b0a7465345078a0e3d822a6c5071ebd069e0d38c4689f313e462b454b8082152e01783208a932b9c2a4c5cb0a8f2b9c2a3c7e30f51151672a854586be395a2a1cd8b0a871f9c6c645419d4e15064ba8ea88a7f0c7c29fc07f064114f63b9853d83fa14f60b5853b800a05a229ccdc90a730a2c6e345379b3214de6cd85379b1614de6c685379afe14de5aa8d768a6b260c58245338fa62ba2202caf1080b1014299cb33081d14c642f88208a5b20d441144cb89962bb2295c3270a572c64191452795de149e19a852795de149e1b88527882a0eea205c40b0a4f2d7c20243f792e20fde4b68b048517218c145caeb05170a2c1fbcae907ef21ac571436395d60d8e13183fe84ab2bac12ac26304ab09541a7c20f069f08340ad42a58bca19b214cc6cd0e9d08661fb821992ea2bba0f0c34f15d9077e2328af2839b05d42b141b995ee06e625181b9805606e20e4cae703931eb40e4cba30f5106f635887a4837301840dcc07902b5068e48d81a3923205720c7c3e1031f0f7458140f19caa03c61b18e568017068c005c5270017063c005c1b90017073c005cce5001706f4005c29900170734005c00b01e30724078c1df01e30784078ccc501e3331c078c21901e30a94078cc7301e331c4078ccb501e332cc078cc4301e33114078c0f10a5718e457042a59896) (ReplayFast.packedGroup 6 0x5aa0f8c0af044506ee74d8eae819706ec065c0cb03e11d0613187418e822b9a3cbc2a30f2f01140d3477b9cbe1dde7198e488ecb3c643b2ca5b1e3507ce69b81f383e634e23adcea70eb70fc475447558d861d562948755825a1d5a3a5ceff1e1d1c6614c87198d9a1c623a3cd370e8f1dcc69c44459ac235a2082c105078d042e753810b888a3aa2082c10b020b04142d442038246080e08a85a8823b100c08ec11d08a5080610082038406056a3a2cd370e8b1dac69c47439b161d0e3f88d8c8e3303a43ab46358cc618d631a87198cca1c6676287198cce1c6616787188d9f2ba4367c7e10d9d1d0635c8ae48e7717140ae4731996a1cc6659873182c21cc60b181688e4f3a2c391ce9f1d65021e04385a08e4337c4390c2bd1be51c7e0d782528e3b03bc38ec0e50ac11c6e2c7871b81fe164238cc66b0e333bdc38cc7130e2f3c0c38acf111e3d086610c81688e2719bc389c4f90e270df4389c61f0e270ab4389c3c1058d1c3e35c85948e131f8c0b547078fc616b2374c6e90e0f1bb40ae47059ad235fa381c5cb129915d6575857584a615d65a385748dff15bc37fcb910ab91bf657186fd8cf61bf62ed85728deb17842b846ef95c21bbe2e686ef908e16d2373c5830dcf1d4c373c1010ab90986575826184c21b9e13c85748dcb2ba4372c6cd0dcb1794372caa50a651b1e41e86c688f72a6c23dc47b15dd1b8e2c086e3822a1082370cae10dc319ec370c5c706611a6e579869b89621a6e572869b8d721a6e5308596883f1a6c57442e585ca107e20e841f8cf6107a36fc83508111b762888ae88db7034c36dc0d702b50af613b82bd857a2bba36cc9cd0db327541df46d795e61b5e2cb86d78d321b5e07786d78202165236ac4b10dab010c18f46d3844e1b4e5a182288da30574368c6bd03991b3e36285f28d9320d4363c6eb1059059e26584a282cb059c0b2c16516050aae37d82ab83420aaa35fca9715cd1af637c86bd8dee05720cec19d02b51abe57086af88961abe34c86af8ad617e2356caf30d5b2c14356c3bf0d5b29742cc46ab8de61aae378815c87fb1bc41fe46a995c21aa62e486a98cf60cc2353c62b0d4f2b84353c9d10d4f1724353c67b0d4f20f419846a58d6e05aa351c5970d4704fc22846a18d6e17b234fca0f0d3f28440ae469d835e1a760cc869d95ca1a7641a869d8322157a34dc5d90d371f8c2f5c3c70bd72ea42f54699949a1a66527816a8397072c570469595d21a561158695965a08b233bc2fb0cef035c33b427f84fe1a5614b8b028d2720ec349c8370d272b84349c0d305bd1a462d78691905a1a46102869190b62ba2346c20b0d1b08240ad41ef84c607be13785b083d707ac0f7c1ef02d11a2e15d868b896a0c7a27ac28509eb098c27ac19504b911ee23d84f589ea2bca33ccae90cf305e433cc239044d19de01c8677836200ca33ac6230ae119ce4e98673885e2bba338c9d30ce32744338cae10ce312c4338c043064104d60998135826a16da31aceb30c6b3ad431ac3df0c6b3a6c31ace7d1d0d1836575860d8dd6183641a85848c172bac305c6f90c1718cc15546099d063a72303ce831d2d181672d8e708bdf38bc72245239c5e392a28dc5230a3515ee6c88da68af336446d645399aca35ea28ecd651b010abe1578d528327064c69742cb9a2e34ba158c1931a510a5668b8d28847708ec14ac5391cb908ee11d82958a3a391a11dc23b052b0a54158c2b105970b2c6fc423b847638c214ac53d052b0a542bcc60d1b7d14f6292853d8c1636a2292c2db0a4b18246c942db857e0b6e3038d7c857f0afc16dc6051acd0afe15782bf8a4a3552157c2a7055f0afc69f42a783260a9e1578d2a83cb05dc0f2c01303cb0b6c0f24193854e064e0c98d188a5b06bc296caeb0a5b0664296c1b30a5b14b45724521876627ea042c177010b0344042c08b010b080c0424455876611521c1c76b070707d429e417b8dee05ee508817b82f60e0e36483838d620e0a28fc8710af5144e4ff85788a0f2aec4fe44d39576264222ccabb11690a8655d85ee81330a8404c409788b2025a22bc52109a50b5e290845682e3147c0b841bb837618d20f8c1bb03e3328c0f8c1f105af144c65d42a783760a9e15382d785ae32921fac3f50a0d145628a85068c530fd4314466f8a2a18a2336cf171e4519ae78a8f228cd33be478446679df23c1a332cec905a5198e7528eb88cc33a8c75c465d9d4a3ada32ccea31d6d195673c8e908ca739ec74746519ca2399a327ce531ccd19367298e688c970b0c71d42259b660892324cdb50449191e6c48d9c8c8b361c6ce46439b12367a31dcd5b1ae118e66ae8d728017002c6a546378016352231acca3054d06ee31a81bb837631e231acc75191d0a7e7ba829e858f3dcc14f42b59eea3de2156cf731ef1073e0e78d328527073c698400b839e002e0058d3483a30a4c68d41cf8c6a073e15681cf858e073e15a81cf83a2073e0e78ce28c6b0a4c68f462f8526347214fcf77053d0df67b4837c8a0f3d6428346299eae141a2a6cf550a99187e7a9854c87eb3cc41fa45159e5e0fd227ccf2b09f10b5679482d485a73b5c16942cf9daa0b3a0c3ced3030f061c28ac5151dbd061e0c38eea8a73390c28ec23b1c590b0e6ff82c2858337f416042b39bf60aca28dcdf7056108ee165823b8a36))) (q (q (ReplayFast.packedGroup 6 0x9a635c826990e609a22b8c5c50ae118be317866690ff0a9c43fc7fd10ff103443fc1f31a491fe625887f98afa07ea0c3ceaf030f1fe40c3cec1030d1b4e3698ae890fb2b8443ec33110fb2e0423447998ec21e6243dc78f10f71e340ae412d825a05aa43cc01f10f3007443cc73110f32b8443cc7d715c50da672a836986d2395a43bc69f10ef223c2eb4875923a21d61b98aee8b5f2bac2d7c52f0b5f16bc43ac28b10eb2ed4114447b88f62b9a36ec5d90db9037606e88758c4221d663988758196327206ecae101bb037443acc730e25066e0cd8875833e056a08bc11715c121ce5d884d08107020c0b4487195d221c66ba88718a861c5e6bf8d9487db185438b423f87da2bba11ac23f046b08d4581437986f22ba2437c91f10df24840ae4571924215c62f1857090d706dc435c00d10d70c04435c03910b914de6cd85378a6e21ae6ba8d7e90d3096c434cb3104a5218e34c852883c32bb40f0c1e110c72d6c1a6439987322b8a42ec15b10bb118c01946ed8dda136a427cd8b109f1f946c646bb95ca1aee13181c283f70c8c0fdcb59064107de0fb81fb83f62c0a0b6c16d0d771aec572454b8a7e152e2a581689087185478148418ce6116a41dcb59076d20ce2e4816a905718cc415c63102b90f4e1ea83d396b60f4a1ddcaef07770eec415cb230769209e4138af290532bd4414c5cf10532e9c2df41cb906e072e2e685b4812302440e5482395ca208e25888228c17182c57548278baa209e5d0858a904b000c412c3eb02d1208e02181c0807f00fc22dc2f308b520864c3816a9037020440dc0830a55205e45685d68f0b10b436a43378dd60cda306c60d15d51bd637585908c172164305460d90b218322b6c8350adb20ec0e1416d82da15b62b68af281bb037457146258c4a1bd2103c785040f081c57441f59a6e07d669c81f583ea205e0fe816888df19ec237480d8382203603481c28ac72b8c2b1c55d0ac72e3c2b1480395ca200e254880395e6200e35c880394c2163a3d5ca610f570bcc251479d95c21e7630983308f2f00ec3cbc19f03811c4e0658c9c8c070c74301cb6106490cde31583368c0305fc0b542b195de0ac63d585aa855f183c2af421b84360abe69282af95c20abe3cb82af99120abe15882af881a0abe3a082ae85470a8c300c6010c07180c389ce650e2739dc389ce5f0f3918d615186358c0218d630186348ccb0a8c389451585461452317c6010cc90b5615182d4830f18040c34525843618ba28dc7210a350ace39082b2834f086c0d3c1a70a4b14946d642c18e420b02325c7210c950a4e10d829283a3086c0e84193834e064e10d8192839f086c0e742db84360b6e0d382da8477069c11dc21b04771c8411dc23b1ce120060d3880184360ac229ec21b0a7b069c29e47ff834e1ffe10d87ff8a4a369a3fec21b0ffb069c15742a784360a9e0d382a68197086c065c1a701950afe10d82bf834e0afe15f8d808c77002c31d4639801618e2337c2a30cdd0fd615183f48c530a8c31444f9854613e2334c6030cd1199e3018666859f180416742d38c020b4e76582d28ff3180c77a46158c063bda0d6c615035b18640ae402d838200b601681c6835306a40d6c1ad02b514c62988aea836b06d43fcc1b702b51fde29b87f39abe35a23f8cae30fe303043f8c58308f11236572848d89de12362b5848d8ec212323f2c7f50fcb1fc40b541c995ce07263bf81c98fc607223edc0df05311f6657287d984c61f660d081c0822f046408bcb17022d1ec657287b18bce12365d0848c87db27443d843e787ce0fb61f68b0285fb0d7417ec03f064902460488ae685ef0bdc17ec2fd02b5102e2058af08faf32d43ebc6831965156e638855b98e6156e2ad87d78c262b823eacaeb0fab06bc3eac28504b51f4e57287d38ad21f4e423858e8fa3069c3e8c21b0fa30a9c3e8c55308191f3e25887cf83421f3e5bb84a28afb0d642bec35b1605159e2be85678ace07323e5caed0f97151473145e98bd21f2e5d885328f0b1e14573436795e20d9e17d8367883a0d9e1b383448c6f2244228400b8436002e31b800b8f9e002e692800b8f9a002e3e5800a8f9f0a4c00547cd83e63442301caf70c0711ac778421b99ae086e301821b99ae086e66c821b8f9a086e10d8ae68f9b05b4572460395e6180e2b68cd88547180c57b41a78f9a069e0d382a388ee0a8a3e6cae50f9b0a8c3e6c047034d1f2e0e881ce8f8f18943e3c5df0ae11d062a98d1284d309a43a0c7410b011f160cf87bc8f872bbc3e1c5cb00a3263426a403580a200d601a8032886b10d420847c187661f064f583d8827704ec29447bd806e00ca3ddc0e90f7704042b047b98ae61ee607385648f6f2e242d947b58cfe1ed63408b048f672b8c3d9c67b0f6717642b7427795de09de13b87b18b9a114a3d5cb8b08051a863d586a197121a823d6cae30f5b19ec3d6c5d90ae50e5e2ef83968d432b9c350c7e10d411eae57387ab8fc21eae35b8420885310a457947a9833e2b92094c581025304a42f8442f885e1ea64ed8aee8f4f00ec019468795c61a1e2f2836e810f0274043413b827616da342c6870d0b1a1458247a595d61e9613187a583420cea3d1caf10f470c143cfc43d08091e7673a86359d1a18d674f86348f3717943ee436186c205a238fcaeb0e3f0a1438f47998eba) (ReplayFast.packedGroup 6 0x35344a3c2071a9d1fde57487f79aee1fde6c187f691f32be447cc38511f3144447c49459caa25161af8e56839b15740e6c63f039923fe57788ff880a23fe20788ff95c223fe13e88fe91f323e457c4943865e0c9a4a0c04112830d740fd493f8082116a49ec8431e2124de2328af8926b24b418f493195e624c6526858a833b06940ce457b8af6146a496c477125b011c572437581520dd61ba808492571d8c3da492982b624a6231892985ce1132492c0470b69248e5798923949a209a490c3d712432cb41ec491d8ab624762a9891d95ca24760fa891d90f221fa48bcd8b122f08e46c64915847a24566af89159b1a24566b48716846f0d6411b490f8966128a486c46515ed242e0ae890b90de175a484caed12131324484c2f30695241e2ad890795c6241e64e89078fae0a9a389c7130ab7156c57149059ad624166bf86de8f1704dc3c5c13f1051081e103878b8f162baa481c511079924064268e4c91ff173426a48fd9b4623f640c8da091f702a41e748f996ea125247bc78711ef1e240ae48f595de23d626a88f5978216aa479c8eb15ed23c62328af691df2124477c43d06e123b62328af691d70684474c4b10945239e18988e7929e239e4ab87b8917b0ea445ecbbd0a511b9657486e590ce1b92300c3eb0c03261c300461595d6185641b85588a8f0a6c2a3cd951b550aa64e882a88253151c09442a98b9a253214dc6150535089630a82258c8608966c28225844a0aa66cc82a98c960aa66d782a98ca20aa615488bd879622f642688bd8cb222f672688bd8c5e22f673188bd8cd622f673b88bd917a199228dc6150a35239630a82a88c93185432448e38c2a089211dc6150475238635b846e8c0318040b441fd80ca07f603181c6807b00f40fec1fd0d750636276818c91bf2ba446fc86711bf1b3446fc5d90bd10dde1bb88df923a2bba46ec3b311bb1f0446ec0550105012601880498092088a329c0310ca7012c1e7405587b2015602a83ce86e310541b8c37108210fee26483fa87db38cc1f6ce4f07db236c1f6c64d07db39dc1f6c65307db3a2c1f6c65907db3a7c1f6c62f07db3acc1f6c66b07db225c1f6c3ed0cc9236e72787ca91ab2b9446ac0430fb1234630788d1906e20b2467c5411d2511166cc84458a6e11162a184448fcb11ac57b47dd8fca2b9a3eac8530ea51c7e575871f8faa1c7e598871e8efb34dc3bec77d1a711b7e6cb86df9abe14e22bfc4b30aff12a42bf412d8e3604b609685908ba32bd42e8c5b70ba32f142e8460d8efe1836575860d90b2183630686df973a1b7a1b0c86706c31b343ee40f19caa03c672b80f181e20d8241fc47115ed05b60b68ae6906320c441fc83f1609233633986d4906720cc57748cb84de232e145825a906720cc18a48af95de22be4b788ae919305fc16c46b38d6623263f088c98eba168a334cae10cd319a4464cb810d51231e13188c795ca231e54b82688c2b36e430ac26f1b6d073e30a81cf839e231e4628d2c839f073c6a248c59a6e231669c88c5969e3492461ce6d118739ac461c37711872be4461c48115dd23062bf88bf978a1142344c689117f1a3c0b54103820622fe092815c8f171e2c57346238c4622fe313815c917b3a2c45ecf1f117b3a7c45ecf11117b3acc45ec897108522ee57888bb86e222ee21e88aa83e7344c0f9c2cb03e72b940f9cd4103e7350c0f9c1f31177349414a43f395d60fce1f9833a91732bbc45cc27d0b5122ae57888ab85e222aa45bcaa3001115262a48129825205aa45acaa9116b14342db48b390b622ce307857291632b94458c75d11631ad42c845938b262b8a457c895056116362c6834a9157105420746698cd22b82454c86705311c8606c83668cd31724334c67b08d1191e54685ba8c87191c321c6430cd3362c334cd8d0cd3360c334cd770cd32d546ba410d8b66043608685b48ccf2b8c333cc9d0ccf156c06542d395e60b4e1df82d3960a0b4e54685d485870b4c16142b385a6199a14dc29b05650a4e1498d448c2b073c6a342c38c2a19a2160c2c105871c84161c2c31c79222e1608e38909b0b0471b42cf9d8e0b3a424c0eb11151dc61ef877195de1dc608587718ee221263b685348c27184c571426f909209be573826f909a09be1378ae090932b94424c84915cd18b63168ae2910f02fc4434877914221da3aac75515e9200e2588802855f2bac157c85f055d1fc605f87f08f9f1f3c57b46a18d422b9a3d4c8370f532bac3d4c84d0f53211c3d4c7a90675229621e8aec8d3712a434d48698dbe2baa33ac7890ceb171433a42eb85d62bca0f2c00d03c913de23d84f68ddb16243764625924218923e2c86915d5174e06a87c48b7b1e242dec5d30b7b16f433a44a189421252140c2bd0501024e048809395b2024a44cc2bd11332b6c44c42cb8a4a0b2a451caf111472744451c611089d15c63c18570913b0efc44ec44b113b211419845e98bd22ba2310c09b160511ce239862188ea056a06dcaf101b7167c06dc44101b70cec06dc62101b7036c57048979d8a0b3a443c88715e5224e02e8032911b12dc0c6488b81da056a444c477063d221e34c88878d6e17522cec6b10b39221657a8885949a221645385be910704ec0b54881952a161a3acc1010eb3039c3ac411982322206598811090e72b9c439c8730b0109a657382699092)) (q (ReplayFast.packedGroup 6 0x27d66c589f59b1a27d642789f5847a27d611c853a93e7362c4f9cd8d13e708f44f9c23905b107b60f689f481b310f406cc2f101b127763078ae284bf097c12e49c9840a240a279c78113e5109e64384279a26109e2798427881a109e00284268c0b38ac302caed0c0b3904302c5450c091e0e3a3840c82532b9c094c7830253185c094c129133727742da484595c221162e688458cfe2116422899a808f2b84023c9c9008f011c1a3436395d60d8e231836287df392451c43e99d4e0fa675483e987d20fbe1f78b028bf710342fdc55b0bf717ec69b4a439b5e2392520c77f148320dc2d8460187e21802041c895129900be02a802f805e020a51fcd4112f50c7618e831e89e7321c279cae109e7344c279cae509e71034279c55b09e71d142794a3d81da28a251dc3831a7123ee1c688fa8f8f17143e34a399cbe25fa194c0430d750c76194831c9467090c34c4a31852a1032516c053145b017c1e94a2b95e228ae1c2879e94530bd44c44a27909a289e14d83ec8f3f1e7c57844839ad618e203cc07909051f1e3c187c683ef3a9c0fbcea903ef27140fbc3ef03ef0fa40fb42ed86ae0bb2512c6c5144b293c512c6b7144b1f842d14a23881a35aa510cae314433274510c7d7057d287e2068538943b0cd42614a19887a2bb250bcea7142f3aa450bc75b0c01153632a82a2878315341e04a139c6a3922300c98d0c01283629c857a9417397c505c97f1d0d28262c18750940f1a641d44a059a6e281669c8a0583ea28160be876a8c73344c31cc1d10c73073c31cc97d0c731c4c31cc1f30c7325ec31ccd6f0c73253c31ccdaf0c73239431cc84d0c73393431cc639140b190c502c8e3140b192c502c651140b0f2c502ce93140b2b94502c225140b0a8c502c75b140b0fac502ce49140b07d4502ce33140b0afc2a34a039d26280e6c18a03888a280e6d78a0391ca280e4268a039afe280e6ca8a038c9e280e7268a039b56280e7318a038536280e4bc8a039c66280e32a8a039c920a8a3cbc79715c9130e1ec84c387aa130e16484c29403151c71949ff9b560a6a1f3c40d07cf35ac6bf43d780820f5e1ae8322813b0f9c04ec09d07ad27f617889fd931227f601d89fd88020c7a4fdc77b12fd27e619389f9963a0c9229ec53d0a351c56335871590861c5638a866493ef1ae42cb49f584d6070a4f9c6cb0b3903661c280d9883a036606c841093df18ac57149ed952a27b65478b0490c303240ae467582ba17862f086748a63217c298c53110c32ecc29741058fc60412302c5ef0c0904fe09f8861826e0ea22f8c895145513f657384fd952e13f2129cd8b04a717c46c6406f84a601be03783fe8013218400449c993a627265b589c893d315ac4f4c67d0bf1279e19583d88aa309c42a8c16b0aa3160c2a849e388de17e24f0cae713c32a5c4efc6b910e515263088ae2811b2b9c046c5cd011b266c046c5b5011b03bc2a44047808e02323a0cd250e812776077833093b717340deca9703791dee720877b95da1dee715877b8a8a1dea4e9c42f13a727441c349cf93a216d23a0c8010e81272e3078ae2939310bc4e4c9d10689271e2f8816881ef03ec07b49c58eb627160b483eb9d4e0fae1f58ea88e8310343a0c7410ab5270e4fb800881ef03dc0e048259d4e209675488258eb62096412810a92632bcc498c895126127064b689bf915e20ca028c5c900a126f62c1816a8ed71dac4dec77302d526ee23789bb8fe226ee2c189b3972215ba4d8c6c502d526ae6c58d94934711bc198499d912223da4cdc5f9133724b44b0c9610661080e09e8203840605aa4a1c943081d2646575899184be264613c825a872f1e0c1cb498b912208fa4c4c03b131300cc4c4c33306452606072898181fe1d42310c0fd0da9187e30f83c0811b0c7c046c323011b0234310494793a2251e488859e923b0d1c48ec92d0645230e262857c8b3f18442cfc9eb0b3d228e48888a393d6228a43fc3850f45109e4a3891c87db230c1f6c42707d9156e4a3855b8ab621fa112c8c3044b109c11242a391860a8e21382a28437156c10dc94704351f464a387d18ab61f4231ac4270c69199621386648c0b230c30241a78ab6069e4a381a68cab230c32a43cb91860f2a0c9c55b03250b6e2ad82db928e0b6a400c55b100114f62ad853d928e14f23ffc55b0fff251c3ff47fd8ab61ff64a387fc854f156c15340cb8ab6032a206c94708190afe4a382bf8ab60afa31dc9470c75002e4a3800b801626066ad8d7286fb109c1be43c1884e0f024bfc8c31ce925f64a38d5892f7251c6ab4979918639da492c925064d25de2e68977906e25de4b1897781de16d24b1c83712c715544b1c9630bf125d609e8352924b10bc492496d95ea25b6361896d949e22f2384c7e10e1125962e68965906e2596307896588de259618889658aaa258e4968961885e0c7a452c13d114b22944b0c42f12c32744207495f883a1b5211dc9470477230c11dc55b0477390411d495d91ee21a24a9c2bd0a5515e629c84498af20a6a14ec449053912d625a831c884f109c4a9c95312bb2bd44aecf6312bb2aa47b24427884e2ba24a9cf6312a7145c7b24639928e18e66ac8638929f361429b494b8d7a252e42f882c8fcf183c57145f18fce17c611e8ae886a716041a9c3530be125265778949922225264e885a8928f) (q (ReplayFast.packedGroup 6 0x4a6310812984aa04a63d281298c9204a6145888280672904019cebb00672124019ca1900670dc4019c23f006704f4019c89100671f6c019c175006700ec019c03302530574094c593025304a43d4c7a905311f6e57587db88fa1f6e23087db869e1f6e0bb87db8aea1f6e0ae87db85161f6a520caf51483344c520c1d114833494520cd2d1483368c520c1cf1483002c520c54314831914520c37d1483111c520c46514833bec520cf0b14831c4c520c29514831464520cd6f1483280c46b41bd88fe06f623e81bd95d606f642481bd8b9a06f624f81bd952e06f625881bd833e06f647781bd88c206f61a781bd847e06f60bb81bd87fe06f644881bd82ba06f613781bd8f0206f20b9c0ab02e705cc520c457099d1ea614587a89407357c6b448d795da235e72088d78a8a280a415caf510572954571472795ea1c9e42c87278d9a1c9e552872785321c9e09a872781be1c9e41585708b6f2bac2dbc77f0b6f21642af44598796116642684598cb2116672684598c5e116673184598e4e1c52081caf50207132c081c4c902071b34081c5b7020704d4081c13b0207040c22cc45911af235c520c84b1483037c520c0e3053128f65718a3d95ea28f64b68a3d93d628f63068a3d937628f637e869893572b8c4d5c9eb14d91b7e36f89aa8ed332d43b4c68919651d9e3b387698ed22c124edcae713b71e1c4edc83713b528ee41b82ae9453032c14a4a119cc625ea506c77f11a126ce57389b39abe26ce2a18a0c922b09ac48ac80d122b07dc0e1457195ea15c655285718ae2245609a815c8f073a8475941f99a6e07e60fc8d388dbf35dc36fcae90dbf1e0c36fc9150dbd20ce0618833817a20ca4bcca3b1a6d095e0cd825690ef34dc43bc76b1a710f2657883c9887a0f222d1c6b70b4521ae2c187528d97118c365cae30d971b2c57047218e422bc205dc0b9017702ec43b464980221926007886a8583192416048e391c60b02325c6490c950df6471864a856b0df415a42ad86fa0ab232ac9790ca925f64bc8e8c92f725e47454293852625f20e7c1cf12f923966d888e48a33350c4bd45178a2e146657a85199552146628c8ae8825304a45704105820a2ba2494c9b315e123be17888ee8403080449448dd93d623724f4c46115f11a461038690928f29c4578479f8f3e2bc2481ca4115d501e63f2807891d727a457045318a622baa2cfc59f15e1234e2328af8917b240c57c48b391d62bda01ec03d15c9228e2388af6910f22cc57148818186221a425c30b11a51f1e42588808f1f246c3e344f3942213ca1cbc5c1072d1e364a38af08d97228c578460d917a2bd21fec60d15d50a463c6829194220a4636583fc82df05b40b74103845e0a42070c0e10205067e0cf8a3c8bc7067c514451b94b6146a1bccae906f31e3c1bcc5e306f321641bc4a279aee289e3fb8a27920a289e6d78a279b56289e4728a268e63160c2ae4521996a148665985218a421cc20dec1bd15cd276657a89d9917a27662e789d9954e13623ffc7ff0a3524964928ae0910327644404a7d9b4227fa2f4cae90bd32a942f4c8590bd129e63bf882c80132a84004496584fa259620a8964924b24941914a779b2a1122280c5011209274e13e89d3863e274e01d89d3862e274a539c31314e71a64539c5c9129925965708965839625962aa896581de25924d9c2f11365295e1898a578d32295e52b816a92cb2a5c4e0429b95c20a6e4b6829b853625924ddcae3137703044dd4a7186f609d214dca97115d069e0d3829a8397072c5704a6d95c629b62f28a6d95ea29b65528a6d8f5a29b62b98a6d8f7229b634c8a6d917a29b62e78a6d8d8a29b6453846e93670dec4d9c415128516b62ed85ac88f32b8c23cc46f08f326cc23c4a698cb229a674f8a698c5e29a67598a69912e1c56785871595ea1c5657987159df61c56223871494cf103428e4a6584fa2996216845c85532a5c1544a5b9abe1ffa44ec89d15c122ae1bd88aa8e9f16243a74a598c0a182252bc8a714af22542dc4a5595d229565528a558bca295643385e98d9a17a2393c9790e4f1c9c44b41bb83760b3a529c4d90e9d291e057857283e707cc4bd497f9cc225fa3cfc2f10f3d14064e38d9481330264280402f805e0f6248ac40d122b001448ac91503e929165768a459d2629164a282a28bf710342fdc5fb1a711dee4e8877b8b9a1dee54b877b91221dee11f877b929a1dee1b9877a9107164c14c46cf95ea1b3e367888293f3107c4fcc6cf02d515364bc854c81cf0404073c0e70ea1271e2a18d768bf7344c2fdc5fb15c91dee5b783d88e872a5c5794521800a1a22283c5070a411a9657586a58f8a1a9612b86a581aa0d3a11ccd8b0473363411cc239138d18d6643863595c218d6689863595ca18d65718635993a18d63eb855a86731a9426b404195f2010628880419ea20106749804195da010672080418a8a010672680418ca20106731804192f2010632a80418c6a01064bf80418ef6010614d80419b5601066ca80419b1601066c680418e8601064f980418472010641280418cb2010631780418cd6010633280419e3e010678880419086010644b80419d66010674f80419d16010673e804186e601064818041874e01061d18041863a01064fc804180820ce619c84c28f0735dc3c1cd950f071b7c3c1c783109d) (ReplayFast.packedGroup 6 0x11e44080478736011e1ca804786262482017cae7005f00cc017cae9005f1dfc017cf51005f2bdc017cb77005f2bd4017c447005f2a5c017c30b005f3c9c017cd13005f2b94017c17b005f2164017c6cd005f00bc023cae9008f2bdc023cb77008f2bd4023c6cd008f2164023cae7008f1dfc023c49f008f11fc023c47d008f1f94023ca97008f0c2c023cae5008f12c4023c4cb008f1734023c837008f1874023c9d1008f011c055c61d01572ba4055caf501571b34055c859015705ec055c77f0157132c055c5e901572a94055c57101571774055caed01571b3c055c6f90157132438c4047808e02ae02180ab8daa02ae3c280ab8c4202ae11f80ab827a02ae08280ab912202ae0558103821e040e2af81038386040e35e810383a6040e3b5810382ee040e3a8810382061182017cae1005f1e14017c8cd005f1c4c017c105005f0b2c017c02f026b2ba409acaf5026b1b3409ac4cb026b0de409acaa5026b04d40decaed037b1af40dec4c90e4d00be01781bd9b4206f60de84d3852a134e69284d389922bb20decd75037b344c0dec1d1037b073c0dec00b037b2ba40dec543037b19140dece2b037b0df40dec30b037b2b940dec95f037b3aec0dec465037b3bec0decb77037b3c2c0dec519037b35bc0dec8d70317357c6b4402f861600be572802f896200be295802f808600be5bb802f95ea00be366802f90b200be24f802f88fe00be23e802f8fca00be265802f84c600be231802f91aa00be35d802f901a00be0b6802f860e00be055802f826600be576802f916a00be197802f865600be4c4802f85ce00ba081c5930f7902ae35d80ab83a602ae3b580ab8eae02ae3a880ab8d7a02ae2c980ab82ee2172023c9d1008f1874023cae7008f20dc023c5cd008f2bdc023cb77008f2164023c7e5008f0c2c023cae5008f12c4023c1cb008f25dc023c925008f24b4023c0cf008f0a1c023c51f008f2364023caf5008f2bb4023c84b008f040c023c32f008f0cac023caa90ef500ce57b8033861600ce2f180339b4600ce57580339ea200ce57b803396ee00ce57a8033888e00ce24f803388ca00ce23f803388fa00ce3f2803395ce00ce54b8033861600ce793803395ca00ce25880339c5600ce26580339a2600ce0e88033839e00ce0058033825200ce5708033990e00ce2e680338066011e3898047840a011e2a480478596011e48380478a32011e6b780479406011e32180479b0a011e29b804786fa011e5218047909a011e0418047837a011e7a8804795ee011e185804788fa011e5bb804788fe011e2328047893e011e094804795c2011e01980478996011e57280478962011e5738047952e011e3f280478b9a011e5758047840a011e2a480478106011e288804795c6011e4c8804793a2011e1c280479352011e4248047892a011e1f9804786ca011e1d5804784de011e13280478156011e3f880478662011e2da80478d52011e023818b8d02062e496818b819e062e143818b8316134e27584d3813e134e2bb84d3827a134e269845c837b3aec0dec1bd0d4b35dc352cae50d4b2bdc352c47d0d4b2bac352cf510d4b0c2c352cb770d4b11fc352c4650d4b127c352c1290d4b2b84352c0330d4b0814352cae30d4b1524352c9910d4b2744352cae70d4b1734352caf50d4b1f94352ca970d4b12c4352c4cb0d4b1b34352c8670d4b1444352c6a50f4b0e143d2c9a90f4b21243d2c4950f4b1eb43d2c7f10f4b0fcc3d2c3650f4b1a643d2c26f0f4b09943d2c0ab0f4b14a43d2c3310f4b011c3d2c7c90f4b13ac4ba46a59ea21a9657b86a586161a9623e86a596ee1a9623f86a588ca1a9624f86a582521a9657086a580661a9626586a58a921a9657a86a58d9a1a963f286a595ca1a9657586a5840a1a9657186a590ce1a9651e86a59c561a966d186a59a261a960e886a5839e1a9664386a58e261a9616586a5920e1a9628c86a59ade1a9650186a59b0a1a9629b86a594861a9642686a580161a9632186a586fa1a9631a86a5888e1a9677d86a59e161a9657386a59e4e1a9625886a59d761a966af86a58a3a01022f1c47f0bc711f42f1caeb0bc72bc42f1c84909e70f2457641bd9afe06f2269c4d3131d06f623281bd9df606f65bb81bd9e1606f6258804081072b8c041cae101072744041c96d010727ac041c083037b0a2c0dec25b037b09bc0dec331037b16d40dec67d037b24b40dec9c1037b0c7c0dec3a71179020e37e80839376020e1898083810605aa0b9caed02e739040b9c5450c7104a6575812995ca04a62588129899604a602181298a5604a6131812988c604a646a812984aa04a635d8129813604a63528129901a04a60b781298bc604a60e9817280672bdc019c03302531324576403395ce00ce572803395ee00ce265803396ee00ce24f8033905600ce6ba803395d200ce7938033806604a60718129825206f60de8aec82533aec094caf7025338ac094cf2702532b9c094cb7702531194094cefb025320ac094cd250253344c094c1d1025334b4094cda3025335d4094c1cf0253002c094cae90253150c094c64502530df4094caf50253111c094cf0b02531c4c094c29502531464094cd6f0253280c46b403393a200ce2e6803395d600ce57a803388fe00ce23e8033952e00ce18580339c5600ce572803389e600ce019812995d6))))) (q (q (q (ReplayFast.packedGroup 6 0x11e0bd8047808e01be03780838fca020e57080838c3a020e4b280838f1a2b8a037c51100df1dec037c8fb00df1184037c17500df27f4037c15d00df0a1c037c44100df1694037c24100df15dc037c14100df2adc037c65b0a0d011e57b804795da011e572804795c2011e57380478b9a011e24e80478082011e30e80478962011e41b8047924a011e19780478656011e4e880478396011e4968047863e011e4bb804792c6011e54b804796ee011e57a80478fca011e265804795d2011e3bf80478d9a011e023806f811a01be4ba806f827601be1b9806f873601be55483d8808f2bd4023c0ab0c19010657b80418082011e572804795d6011e0d0804788fa011e5bb804788fe011e24e804788ca04a2020cae700832b84020c5cd00832b94020caf700832bac020c1a1008312c4020caed00830bcc020c47d008311fc020c04700832bdc020caed00832b94020cae700832b84020c5cd00832a5c020c9d100831524020c06f00833d44020cae500832bdc020cae700832b84020cd1300831c4c020c2cb00832bb4020c4c900833494020c29500831464020c1d10083073c020cd6f00832bac020ca030083368c020ce2b0083002c020c64300830df4020c54900833614020c5370083290c020c84d008312fc020caf50083111c020c8f100833bec020c7e500833c2c020c2f300831734020ca9700830684020cf27008312c4020c4cb00833aec020c0df00830814020cc9d0083109c020c08300830104081cd5f0a39037e57a80df888e037e78580df9b46037e57480df9aea037e41580df8a86235a023caf1008f067c023c0cf008f0c5c023c34f008f274c023c349008f0ffc023c26f008d0276366813a80df2bac037c47f00df11f4037c7e500df1314037c4bf00df0bcc037c4bb00df2b84037c1a100df12c4037c4cb00df067c037c0cf00df0c5c037c46100df0d3c037c06f013b0ffc04ec26f013b099404ec331013b249404ec5b5013b0cbc04ec32b013b03bc04ec411013b105404ec8b9013b04f404ec9c1013b048404ec09d01bf23240b540cf81d6033e0768460808f0cbc023c91d15c500ce15682c6805f344c017c30b005f2bdc017cae5005f00bc019caf10067257c019cc8700671c4c019c2cb00672b9c019cae100671734019cebd006700cc023cf51008f2ddc023caf5008f111c023c465008f3bec023cf0b008f11fc023c47d008f1f94023ca97008f3c9c023c4b1008f38ac023c4cb008f2bb4023c4c9008f24a4023cd25008f39f4023c295008f1464023cae3008f3274023c635008f0a6c023c7d7008f183c023cd6b008f258c023c385008f0f24023c67d008f250c023c849008f09f4023cda1008f04f4023c84f02e500be689802f808e00be644802f8e2600be165802f95ee00be185802f95ca00be570802f8f0a00be73e802f92be00be75d802f896200be295802f8daa00be021802f805e033e7a880cf96ee033e57a80cf888e033e23280cf9df6033e78580cf893e033e23f80cf88fa033e79380cf9c56033e57680cf9c82033e26480cf8a8a033e4f980cf865e033e19980cf8656033e69280cf852a033e28c80cf819e037e68980df808e037e38980df8596037e57b80df95da037e26480df9a4a037e14a80df8a32037e5bb80df95ea037e57380df8066037e0bd80df8616037e01780df95ca037e57080df93de037e72080df8f0a037e4af80df919a037e36a80df9ea2037e3f280df952e037e79380df8996037e4b680df81be040e57a81038d9a040e39381038df215c206fcd7701bf037c081c4cb02071f94081cb77020725b4081c5410207344c081c1d10207073c081c00b020735bc081c64302072b94081c4b1020714ac081c35f02070ccc081c54502071e14081ce7d0207257c081cebb02072bd4081c46502073bec081c47f020711f4081ce2b02070244081c5cb0207062c081ca5702073614081c53702071d1c081c64b02071034081c65102070f2c081c90502072394081c84d02073934081ce63020725ec081c65d020718bc081c7150207225c081ceb302073a84081ce87020728e4081ce49020738cc081c9ff02073684081c6490401037e53280df88a6037e44880df92b2037e4aa80df92a2037e4ad80df8b9e037e22780df8482037e52480df956e037e55a80df82ba037e35e80df87ee037e21d80df81be1f52067c511019f23ec067c461019f2174067c7bd019f3684067c0f5019f2b8c067cc9d019f32cc067c5fb0905011e019804795ee011e24f804795ce011e54b80478616011e57280478962011e2e6804793a2011e02380cf8086033e36a80cf8f0a033e29580cf8c42033e08780cf847e033e09e80cf8386033e40680cf9122033e57680cf96ee033e57a80cf893e033e18580cf8962033e26580cf8992033e4c480cf95c6033e16c80cf88c2033e42f80cf82fa033e0bd80cf82ee033e3b580cf82ba033e35e8102808f2744023c033008f1874023cae7008f20dc023c5cd008f00bc023caf7008f2ddc023caf5008f1194023c7e5008f0c2c023cae5008f12c4023c1cb008f25dc023c925008f24b4023c0cf008f0a1c023c31f008f147c023c8d9008d040e06f875281572a5c055ca4f01571a64055ca730157286c055c11f09c5011e54b804795da011e4258047865e011e19580479122011e2298047929a) (ReplayFast.packedGroup 6 0xa7e488829f95d60a7e0d0829f840e0a7e57a829f9e160a7e223829f95da0a7e2a2829f91e20a7e23e829f88fe0a7e77d829f86c60a7e31a829f920a0a7e720829f93fe0a7e328829f91160a7e726829f8f960a7e32a829f9c820a7e570829f95ee0a7e575829f83420a7e6d1829f9e4e0a7e573829f853e0fbe2e683ef9c6a0fbe2da83ef9c920fbe13783ef948a0fbe1ff83ef819e3aea1cdc46515e50de61cd837995e20de61f7837995d20de60de837986f2109e42c84279432109e57c84278902109e57b842785f6109e2058427880a109e3168427872a109e57084278abe109e41b8ae687df3c9c1f7caf707df0e6c1f7cebd07df2bc41f7cae907df0de41f7c2c707df2bd41f7cf0b07df06f41f7cd1307df07441f7cd2507df34b41f7cd7507df073c1f7c00b07df1be41f7c6f707df0ba41f7caf907df3d441f7ce9307df12041f7c2fb07df11941f7caf307df3bec1f7c44707df32741f7c0cb07df0a541f7c51907df35bc1f7cd8307df190c1f7c44507df2bb41f7c8bb07df1e7c1f7c3c907df15141f7ce7d07df18d41f7c39507df24141f7cda107df23941f7c9ff07df0b041f7c88b07df193c1f7c3cb07df39041f7ce4d07df0a8c1f7ce4907df0a7c71a43c782da1e5a1cdc2c707372bd41cdca7b07370de41cdc1bd07372b9c1cdcae907372bd41cdcaf9073723c41cdcaf3073705ec1cdc1a30737040c571437986f22bda1cac0cf15e10de6574837986f20e564338ae286f32bac1bccaf906f30de41cacaf1072b0bec1cac0cf09e50de6573837995d60de657c8379837a0de6163837995ea0de653d837995d20de6366837997820de61ca8379934a0de64db83798fca0de6232837988fa0de623f837995e60de654b837995c60de620f837995da0de606c837991de0de657083798b9a0de63f883798d420de634c837982d60de61d48379826e0de21cac1bd072b3c9c1cac911072b3d441cacae9072b2b9c1cac543072b35d41cacd13072b07441cac1cf072b357c1cacd6d072b360c1cacd99072b002c1cac645072b368c1caca43072b0b041cacaf9072b0b1c1cacaf5072b3c2c1cacd25072b34b41cacebb072b32741cac0cb072b0a541cac519072b35a41cac8f1072b2bcc1cacefb072b111c1cace2b11ad0de609c84d4859f3934167ce49059d0c5e5ce8584859f236c2a642c796ee2bda15acd6910e10ab657682ad9c820ab62a283ee837b2bdc0dec1bd15f10a7e6ba829f93662ba214dc5d9078d0a1e5718287993a17ea120c2b5053d0806017820188ca2bca0fbcaeb03ef20dc0fbc61d0b6d06f601781bd88ca2bca0cfc449033f271c0d3418b817e26ea0b9ceaf059d0506575814190920f9209dc85f0e9d04d651a87508253222c72641219d620b3a087c26d031904164b9870282072164081c6f90207162414c40f9956e03e64f888b681eb1b3407ac71901eb1d5c07ac76702d5037e4be80df8caa29a2043c97b14d100be57b802f893a00ba023c5cd008f20dc43940418a3a1402017cae5005f2bdc017c047005f01bc017c041005f00bc043caf1010f2334043c4b1010f14ac043c785010f39f4043c6d5010f10cc043cae7010f3aec043c043010f3c9c043ce2b010f344c043c1d1010f073c043c00b010f2bb4043ce41010f12fc043c4c9010f1314043c545010f0cac043c333010f2bd4043cf0b010f3494043c447010f34b4043c08701bf2b9406fcaf701bf011c06fc06f01bf2bc406fc04101bf00bc06fc8cd01bf110406fc9eb15c5021e749808788ca021e24f80879df6021e57180879ea2021e04380df8cce037e4c480df8ba6037e14a80df993a037e07c80df8c42037e07a80df9b42037e28c80df901a037e0e180df9912037e65980df9ade037e0fb80df8bf6037e32180df9ad6037e1be80df8c72037e2a18a26810f2b94043c06f010f3d44043c465010f3bec043c47f010f11f4043ce93010f344c043c1d1010f3494043cd2d010f3c2c043c4b1010f14ac043c357010f0f5c043c545010f1104043c785010f39f4043cebb010f010c043ce2b010f073c043c00b010f1184043c2e7010f037c043c47f010f0b9c043c461010f2b94043c4b1010f0f5c043c52b010f1b54043c06f010f2bc4043c043010f043c043c621010f2034043c2d9010f2374043c4e5010d037e64480df8e26037e14a80df8a32037e6b780df8c86037e64e80df8bf6037e6b580df9b0a037e29b80df8c96037e32880df8796037e6af80df8a3a037e28080df91ca037e42680df9c9a037e15180df9c92037e71980df93fe037e6d080df869e037e23180df84c6037e04380ab901a05a2046c891102d01be17d895e808f2b94023caf7008f0104023c04700df2b9c037c06f15d9020e3bf80838e121eba037cae100df20dc037c5cd00df2a5c037caf100df0bec037c4b100df132c037c4bf00df24a4037caf500df1f94037cae300df183c037c29b00df258c037c92500df19f4037c67b00df0cac037c32f00df0e14037c8a500df05ac037c69900df05fc037c6c300df0b64037c52900df145c02a404795ca011e570804795ce011e2e6804795ee011e24e80478082011e30e80478962011e41b8047924a011e4e880478396011e4968047863e011e4bb804792c6011e5bb804795ea011e24f8047805e011e265804795da011e1958047865e)) (q (ReplayFast.packedGroup 6 0x17ee22885fb8d4617ee44885fb825a17ee2ed85fb8dc617ee2e585fb900e17ee40a85fb91ee17ee26885fb819217e608f856e8bef173427e438995e60e2634c83898b2e0e2649883888b5f1f4c0ae446d8afa11b623683268aff032c64e456795c2159e41e89e281df03bc57c43bf8aba0efe08384e286330c641df40ef85e603ba283cae90a0f1444283c0a90a0f0bfc283c5af0a0f05e40eaca2d02d1066645f857e828b08c42be40ef95c603be03b80ef88ca03be57980ef899203be57380ef952e03be3f280ef857a03be35c80ef88a203be3d580ef835603be0cc80ef835e03be23f80ef836203be17380ef832203be52f80ef88e203be57a80ef904e03be0a280ef9e4e03be49180ef910203be2fc80ef81de07562f681d595d2075628881d58416075605481d583aa141e3c385079ea2141e24a8507875a141e6bb850795ea141e57985078c56141e6d085079c56141e6af85078c76141e688850783a2141e0e785079ada141e321850786fa141e2a2850795ce141e35c8507952e141e75d8507906a141e64e85078196141e26585079ad2141e3fb85079afe141e5218507909a141e32785078bee141e48885079782141e2b385079d26141e1e985078a5e141e3e1850790aa141e43285078d32141e27185078a6a141e65a85068bef39f42fbce2b0bef357c2fbc63b0bef07442fbc1cf0bef35b42fbc6430bef0df42fbc5450bef193c2fbc3cb0bef32742fbc0cb0bef132c2fbcae70bef2bcc2fbca970bef08fc2fbcc890bef39042fbce4d0bef0ca42fbce330bef27fc2fbc0410bef36542fbc7d10bef213c2fbccb50bef1a3c65941d595ce075607781d588ca075657981d58992075654b81d58fca075615e81d58d72075622881d58f5607562f681d595d2075628881d580ee07560d581d58416075605481d58da607560c881d5906a075618b81d58bee075614581d58cf2075611e81d58446075616c81d583aa07820eccae903b3082c0ecc1d503b3076417f434d8a8a0d36720834d869a17ee72685fb93e617ee50083299cc60ca64bd83299c820ca677d8329855a0ca672483299d0e0ca675083298cc60ca631783288acf24442b3cbc10acf26bc2b3c1a30acf0f4c2b3c5670bf71f0c0b54317835e0c5e18b869c8bf303bc2fccae70bf320d42fcc2bd0bf313242fcc3850bf310f42fcc7e50bf301dc2fcc4710bf311942fcc47f0bf32bd42fccaf30bf32a5c2fcc6b90bf3209c2fcc4510bf31eac2fcc1990bf306442fcc4f30bf32b842fcc5cd0bf327742fcc9d10bf304042fcc3310bf313442fcc11f0d3113ce36d84f3883a1042077cae701df20d4077c2bd01df2bc4077c38501df10f4077ca2b01df0f24077c40f01df2b84077c62d01df10bc077c5cd01df1554077c5b501df03bc279c7e509e711c4279c46509e72bd4279caf309e72b8c279ca9709e70b9427945ed8c5617b63bf85ed90b61a722f5c2e90ce917a63bf85e990b6157a0d5c1b10355178e26585e38f9a28fa2eecf2709f1169641e85a5952e169635c85a5860e16962e68082821b2744086caf3021b068c086c569021b04342d2c5b50b4b1a642d2c933104d04062b581018bf2040608087b08b0f1abc2c3c44b0b0f172443e4577952e09da2b8caf30ae31ad42b8ca4f0b31158e2f285638626158e4538563954a25aa2a6c5930ac5152623d84508a131424581451f8b260782283ce410a0f35dc283cd110a0f0744283c1cf0a0f3bec283c0cb0a0f132c283cd6f0a0f1fdc283ca430a0f2134283ce4d0a0f398c283c6550a0f1964283c62f0a0f1c54283c8970a0f3acc283ce9f0a0f25f4283c2ad0a0f38cc283c9ff0a0f2414283c7d10a0f13bc64444f38d32209a271ca4909c7292c519429d8a120a7226ac19911d1134e6b484d38e2e27fa265c2cb0997154c51f448390b60a921dfca49077f292c1dfcaf1077f18ac1dfc44f077f27941dfc9f1077f0efc241c8310905015e02b84cb86ba078224fcae1093f187424fc83d093f1a9c24fc8eb0d3106ae0d5815a8907297c2c3443b887a1042020cd5f008335a4020c04115cd011e0238ae6884f365447243ef8b9e0fbe5d483a881e33934078c64d01e30f2c078ce3301e30fb4078ce4901e31d6c078c0f105450e6e05f839b8d6e020a1cac5eb15d10de62658af686532bd4194caf30653111c194cefb06533c2c194c2a306531c54194ce930653225c194c5411d650b1e64482c79966156a14fce630ca906f62bd81bd8a862b9a092c709024b172c2f640cd95ee0336066812589922bb2070c32915c903361bc80cd95d2033606680e18efe2b9a066c125019b2ba4066c0cd01c3219c57140cd837a033606680e186f2038616380e195ea038653d80e195d2038614c80e181c20a7e0d1829f8f022b9a092caf9024b2bc4092caeb024b2bdc092caed024b2d8c092c3c9024b03b4092c0eb13d103862c48ae2819b2bdc066caeb019b0de4066c1bd019b0b1c066c0cd01c32be4070caed01c32d8c070c3950791033657b80cd95f203361cd80cd9a2603360e880cd9a4a033669680cd95ca033657b80cd9782033648c80cd81c2033657c80cd824a03360d180cd819a0a7e64e829f81960a7e14a829f8a320a7e574829f9aea0a7e0e7829f9ade0a7e6c1829f888a0a7e005829f8c860a7e6d1829f94860a7e160829f9ea2) (q (ReplayFast.packedGroup 6 0x11441f6c34d07db22441f6c56707db15a447b43a395e60e8e44a8922865311bc43e424987961962121c5c310f904b6252812d86b614aa095c43d02570e14279410d8db60e1a02fc2f300bf04ac02fcaf100bf2be402fc46500bf2bcc02fc47100bf2bd402fc7e500bf2e7402fcab700bf2ad402fcae700bf20d402fca9700bf14dc02fcd5f00bf18ec02fc4c900bf04ac02fcaf100bf2be402fc47100bf2bd402fcae700bf119402fcaf300bf135402fcd1100bf074402fc1cf00bf35b402fc64300bf38ac02fc6b900bf0c1c02fc10d00bf35dc02fcae900bf111c02fcefb00bf3c2c02fc47f00bf11f402fc7e500bf3c9c02fcf5100bf2e7402fcab700bf2ad402fcebb00bf03bc02fc51100bf2b8c02fcc9d00bf017c096c10d025b2ba4096cae3025b2b9c096c12b025b2bc4096c911025b1784096caf9025b1444096cd5f025b18ec096c4c9025b11c4096c465025b2bcc096c4d5025b3444096c1d1025b073c096cd6d025b190c096c545025b38ac096cd77025b11fc096c47d025b1f94096cebb025b03bc096cc9d025b1004096c0cb025b12cc096c7ab025b132c096c52b025b06c4096c1af025b06ac096c7f7025b35a4096c35b025b0d64096c9f3025b0b9c096cda1025b082c096c0a9025b192c096cd7f025b1254096ca43025b1b4c096cd95025b0284096c84d025b27fc096c64f025b38cc096c8db025b393c096c655025b04b4121c4ed048709fc121c29d046504b62a2812d9e4e04b67a8812d9cfa0ca202fc0cb00bf3a4c02fc4cb00bf1fdc02fcd6900bf192c02fcd7f00bf04b402fc4b300bf297402fc7ab00bf14ac02fc1b100bf06bc02fc1ab00bf27cc02fc2e700bf368402fc20b00bf02a402fcd9500bf125402fca4300bf0f4c02fc6d300bf27fc02fc84d00bf0e8c02fc05f048739f4121c2d904870fb4121c17f048712ac121c10b048714d4121c24304932154124c779049104b6579812d95ce04b654b812d8d7204b641a812d89ae04b6228812d912204b6096854d95ce153641a854d9022153626d86aa825b163c096c12d0a9b1b8c2a6c5cb0a9b201c2a6c8f70a9b13442a6c0c90a9b04242fc453795c214de4e885378b9a14de0e585378b0e14de27e85378ad214de4ce882689b7171427e423385fe08ce581823382f208ce11982d888032bcc200cae708032a5c200c6b908031144200c4010a6d11de41a84778d7216421a6caf3069b1ad41a6ca4f09ad0436179810d82560436578810d95f20436232810d95e60436264810d821a0d363d5834d95ce0d362f68ae2821b2be4086c465021b2bcc086c7e5021b1324086cae7021b20d4086c6b9021b2a5c086c9e1021b1144086c5c5021b2244086c4d5021b1aac1a641019236040648c81018d5604060d1810197820406579810195c2040641e8101820204362b4810d821a11de49785b488032244355436b8b96020a046ca0f01190d36579834d95ce0d364f0834d8d720d3654b834d8b960d3626b834d8d4604b2095caf902570e14095c46502572bcc095c47102572bd4095c47d02571f94095c34d0257267c095cb9d02572adc095cab502570c14095c0ef02571324095c12b06d711fc1b5c47d06d70c141b5c43d09e504ae570812b907a04ae2c3812b89aa04ae2c6812b896604ae5d0812b8f5604ae52e812b832204ae0d5812b887a04ae0bb812b95c204ae41e812b973a04ae579812b820204ae4dc812b95ea04ae4da812b933e04ae4d6812b956e04ae55a812b95c604ae334812b82560dae571836b8cd20dae570836b95ea0dae579836b907a0dae2c3836b85220dae26d836b82ba0dae448836b8bae0dae413836b845e0dae545836b86960dae3da854c82572ba4095c511025702a4095c20b02571284095c6d302570bac095c16b025705fc095c36b025719a4095cae1025720f4095c1010257161c095c12b08031054200c57f15cd0dae516836b85b20dae193836b86460dae200836b88ee0dae1b585a08b1b11942c6caf30b1b1f942c6c4d70b1b1ae4573436b81220daa26dcae109b72bcc26dcaf509b715a426dc4db0b1b0e942c6c58d0b4b1ed42d2c22f0b4b2a7c2d2ca8b0b4b16fc2d2c2eb136115fe570857f908a15fe54b857f8b9a15fe1fb88b882572b84095c83d02572224095c32702570e94095c7b102570d7c095c67f02571ed4095ca5702570fdc095ca8b02572a74095c12b0b7514de571853795e614de5738537906a14de35c85fa869b2b8c1a6cebd069b0c141a6c4c9069b3d441a6c471069b11941a6c47d069b11fc1a6caf3069b10f41a6c385069b1e8c1a6c3c9069b15fc1a6cae1069b321c1a6c62d069b21241a6cc9d069b14941a6c7d7069b36841a6c193069b073c1a6c5e3069b002c1a6cd6f069b190c1a6c621069b1eac1a6ce2b069b3c9c1a6c4d5069b06ac1a6c545069b22ec1a6c37d069b34441a6ce7d069b1f441a6cd6b069b36141a6c537069b290c1a6c84d069b193c1a6c3cb069b0d342d2cae10b4b20f42d2c8eb0b4b11942d2caf30b4b1694573434d95d20d366bb834d83b20d366bf834c8c430e14310c7a30c432b84310c3050c4311c4310caf50c4320f4310c3c90c4318b4310c8eb0c431194310caf30c4310f4310c40f0c4310bc310c6690c431f94310c3890c432a5c57345fb8b1e17ee57385fb95e617ee54b85fb89ae) (ReplayFast.packedGroup 6 0x15e225ec4bd098f131c58141c995ce07262e381c887932bc41e4c305079114fe258853f808614fa0e6c58903990ac62d582b18562198e04881128acf3a1c2b3cea10acf198c2b3c62f0acf19ac2b3c5670cc903f664480fd81fa321a1e3c461078f0f1c2ea46cb93b6068a2e8c5170ba314342e8458f95ca163e355858e8d8f2bdc363c4d50d8f011c572461395de184e57086138c3a184e4e88613906e184e2e686138c261552284c92d0621140e28185088d6b1444261452d8e2614b22adc7d10ab7156c572431f91720c7e15e831e8d632b94358c03b10191abe06286af81861abe3b48ae28d4b2b8c352c6110d4b27ac1cc46a182ba1a862c486d08d3b0bcc49a44b984de12e641b83fe85270a4c25ccd370973073c25cc1d10973344c25ccd1109732d3469c428395ca0a0e25c8a62808b2b84022c0450505137627084dc88db0bcc236419f833e2b9a095c2f10255069e0d481a6857f258457041a98ffa0afa008c0110351141e3fe85068737031c1cd45f98bf207ca348c47f15ed04b6179812c80bf183c02f448389062b8a33cca3b15d5135626a8af6886312c457b405780ae2bb2087c431021d03e643280f8801329d4004467591562bc232dc85b1419191606288328c73212436544cf86f2133a10cc2191d4d132e26581f28c4f2bac313c2051321005e00d8017802e043200ec021003b007408645bd8b7a0572310c6990c4305ac310c8a71051184e4cd89748bf720f42d245f98a4a17e657b85f9899617e629b85f99a2217e669685f99a4a178e26484d48bc32b842f0c83d1335175e0bf84228a5b1d0429645c58f7205aa2e1cae50b8712c42e1c0430b8710b42e1c45b0b870bcc2e1c80d0b871e142e1c2b70339086675482198eb60862248cae309231624248c627092116fe25881fa8b770f8c1db40e195ca038625880e08b6b2b942dac83d0b6b1bac24645a595ca169637588b08b1b011c57644dd95ce137623d84dd89ba1636268858d8fea08a22c3c47f15ed15fe1798aec89f33a8427cc66309f318bc27cc66b09f319bc27cc24109f3187c27cc4f90acf3c7c2b3cf110acf210c2b3c8970acf0f7c759442994c210a22a6caeb0a9b183c30a4537947e14de2a981f28a5f0684297c6fb15d514b6692852d95ca14b6688852d8aa628c2280c50115cd141e15f89fe8683266c1a044db8a56249200cc4b10033005c00cc019127d129e2eb86bc893f020424fc07b0f81045e045811684af2bac12bc46304af15d412bc20f04ad0bbe0ad82ef85de06a60d48892876b2bbc1dac83b076911166b484458fee11166c2844484af2bac12bc26304ad11460c084518d9a088a200cae70803211c4ef433195c20cc62e6833193a20cc21a4c34908031014200c61315c10afe38982bf8a4a0afe69682bf947e0afe6b582bf857e10062808ae683db07b457240df9df6037a1f6cae307db1ed44434319894e128a11ec6b10e7507d625e84a2833f0b6c0cf41d99aee1ffa086c1f5021b154c5724101866a0eea077c10d15e1011e1798047808e2be202fc85f0d8d011e232804795c6011e579804795ce011e54b80478d72011e41a80478992011e3f28047808e017e0c8805f8de6017e378805f8f56017e228805f9122017e47b805f89b60572023cae7008f2bcc023ca97008f2be4023c471008f2bd4023c47f008f11f4023c7e5008f011c02fcaf100bf18ac02fc6b900bf20d402fc05f01df1324077c69101df0fb4077cae901df1444077c1d901df2be4077c05f01df2b9c077c83501df011c077caf101df18ac077c3ed01df2ba4077c51101df1a44077caf301df11c4077caf501df11f4077c7e501df1324077c48101df2444077c0ef020312cc080c7ab02031354080c1af020314b4080c1ab020314bc080c787020302a4080c28b0203040411ec3d3047b015c11ec81b0a0d03be02380ef95e203be48c80ef922203be57c80ef890203be02f80ef95ce03be41a80ef8c5603be1f680ef95d203be28880ef8d2203be57980ef952e03be23880ef95ea03be35c80ef860e03be3f280ef81de08f6228823d89ae08f6497823d893e08f627e823d89a208f647b823d82ea08f6230823d815208f6369823d8cf208f6516823d8fba08f616c823d8e3608f6258852a83b310040ecc7ab03b306c40ecc1af03b306ac0ecc1d9047b0b9c11ec52f047b02a411ec28b047b0c6411ec6d3047b088c11ec827047b015c11ec1e1047b05e411ec357047b0b6411ec507047b08f429bc9eb0a6f134429bc93b089d10065738401906a100657884018c5610061f6840195d2100628884018d221006238840195ea100657984018d721006183840188fe100623e84018fca100654b840188a2100626b84019122100624f8401863210062978401905a1006231840191ee100627a840182ea100620085378e3614de23085378b9614de054853789a214de3ee86d287db216c53c431994960c66524831995e20c6642a831990ca0c62023caf9008f2bcc023cae7008f2a5c023c6b9008f20d4023c4c9008f1f94023c471008f11f4023c47f008f0c1c023caf5008f04ac023cae1008f011c1f6c5cd07db183c1f6cae907db13f41f6c4d107db23ac1f6c51107db081c1f6c3ed0a6f1f7429bc7ab0a6f1b4c29bc0a90355100638d838887db183c1f6caf307db2a5c1f6c6b907db)))) (q (q (ReplayFast.packedGroup 6 0x1260c0804981b601260b580498ce601264e6804993aa01264538049905201264ec80498a2e012654e8049892201262b9804988a2012602480538456014e47b80538cfe014e230805380a6073644781cd8d5a152a098c0bb02631dfc098cf5102632be4098c7fb0263204c098c80902632064098c7e5026314ec098cefb02632bcc098c251026318b4098cae502633444098c1d10263073c098c00b02632bdc098c471026311fc098c47d02632bd4098cf0b02632124098c463026318e4098c44702632bc4098cebb02632b8c098cc9d02632b84098cc8702632bbc098ce7f02630374098c7d7026327ac098c4cb0263156c098c6fd026335bc098c52b0263190c098c7f702632394098c2c102633c9c098c4f902632bc4098c9eb02632bcc098cae502631ae4098c78702630734098c8f7026321bc098c59b02632bb4098c13108f3038c23c44f99a4a13e62a984f98e8213e644584f995da13e672084f99c5613e62a284f99c9a13e671984f98ca213e673184f9855a13e223cc59908f31c6c34c41cd95ca073635c81cd8fa6073657680e389921eaa05dc0bb01c72b84071c0d501c70344071caf701c7118457c40bb8fca02ee29d80bb84a202ee12780bb849602ee31680bb906e02ee2d980bb8dfe02ee39d80bb95ee02ee57c80bb88e202ee57180bb8e4e02ee05d80e3903a038e07181cd923e252a071cae301c71c9c071c6f701c72074071cae301c727ac071c59b01c7038c0e6c80b039b1bf40e6caf5039b2bdc0e6c837039b2bcc0e6c15d039b22b40e6c131039b073423ccae308f327ac23cc6fd08f32bd423cc37908f326ac23ccae908f3062c23cca3d08f31a6423cc73908f327642b241cd8946073645981cd8966073657281cd8d7207362b881cd8b32073652681cd8d32073623c81cd8ad60736074859481771bfc05dcaf701772be405dcae301771c9c05dc471017716cc05dc83701771f9405dc53b01772bcc05dc251017718b405dc59d01772bdc05dc53b01772bcc05dc47101772bd405dc17b01771bfc05dc74f01772bdc05dcae301771c9c05dc9eb017711c405dc73b017716cc05dc837017714ec05dcaf30177094405dc62d017702ec0e6c85f15c502ee46880bb932e02ee4cc80bb8ef202ee57180bb93d602ee37e80bb95ea02ee3f280bb86f202ee0c580bb92da02ee0b580bb95c602ee57880bb8c2202ee4f580bb8b3e02ee05d81cd839a05723bcc4a30ef322cc3bcc4b30ef3200c3bccae50ef318fc3bcc6b90ef315743bcc72b0b2116762ce87798f021de640787798ef21e361bc8a3c8ef32b8c3bcc9eb0ef31bf43bccaf50ef32bdc3bccaf30ef3128c3bcc4b30ef31de43c6c15d0f1b22cc3c6c8030f1b2b943c6c56b0f1b1ae43c6c6990f1b16643c6c88f0f1b09340b5478190be23423bccaf70ef3128c3bcc8b30ef3200c3bcc56915c91d3e37f874f95ee1d3e571874f8e4e1d3e238874f95ea1d3e39d874f8e9e1de657b877988e21de657a87798a761de60bd8af28e9f2e9c06dcaf701b7060406dc47f01b711f406dc46301b720dc06dc62d01b72b8c06dc6e101b711c406dcaf501b71f9406dc53b01b72bcc06dc0db0e9f2b8c3a7caf50e9f22b43a7c8a70e9f05743a7c85f0e9f25b43bc40db81b61d3e3bd869881b72b8c06dc9eb01b711c406dcaf501b71f9406dc53b01b72bcc06dc25101b7093c06dc24b01b718b406dc24701b70fbc06dc5cf01b72ba406dc51701b72a8406dca9d01b7276406dc22301b7012406dc22b01b7118406dc05301b705d406dc02301b721bc06dc15d01b7113c06dc0db0e9f203c3a7cab50e9f04c43a7caed0e9f15cc3a7c67f0e9f1a043a7c96d0e9f11bc3a7c0050e9f1ab43a7cae50e9f123c3a7c4b10e9f01b43a7c7970e9f05a43a7c16d0e9f16ec3a7477b90be062a3bcc58908f11d3e1838aee8d5b2bcc356c6b90d591d066af819e8e7703b439dc0eb0e772be439dc46115ed1bfe57886ff81da1bfe07586ff95ee1bfe2308af88d171bfc571465b95e6196e54b865b9262196e47084d68b672bdc2d9c2f315d914ee57c853b88ca2bda295cae70a572414295c65b1aed13e64be84f99d0e13e61e584f8864f245c193c53b109d05860b08327811e0442191c42d0647010c345404b864e012e217804a857f142415f404b8646012e496804b8a5616ca016c02d00970704025c3350097008c025c15b0097012c39dc03107a51c9e2e086248b5b19ec2d6c9730b59112621e8aec834f156c0d3cd5f034f14e40d3c713034f132c0d3c041034f2b9c0d3c449034f069c393c2530e4f213c393c00502191c2621e840e8e0734e4381cd370e07362c381cd8d0e07094c381c7f5070516ee25885bb85e62502233caef08cf023c2dd409d813a2bd2089cae1022709bc089c8350227119c08946f38992128a1fdc2f307f51b9612986e48d630ae4192454b95ca152e01d854b8d62152e2a581c28de311c457a45f3834a17ce18087a68a6717cc299c1090a6510a62328af6833310a40cc46e58a861b9642786e595d21b9600186e5922e05a236ac5830dab1d8418646d1840e1b4610286e48d9f0354367c0390021199657186658bca19964f5866590b61996315857287df0fbc57a4663840a0ad657382b59abe0ad219dc28b0677216419d457995ce15e66af84c795d2131e6ba84c78a86) (ReplayFast.packedGroup 6 0x11ec05ac17b016b209c05ac12f016b04dc05ac899016b05ac05ac89b016b02d4146c2a1051b0574146c28d09210b8e2b282e389ae2bba151caf305471ae4573405f8046017e57c805f88e2017e57a805f879a017e51b805f8a2e017e793805f88fe017e23e805f88c6017e570805f95c6017e643805f9092017e75d805f95e2017e29d805f95e6017e223805f9e16017e004805f9d26017e77d805f849e017e123805f9c56017e02f82a395ca0a8e68982a38c6a0a8e25882a395da0a8e2a282a389aa0a8e69282a382060a8e72082a385460b8e45082e395ce0b8e43d82e3906e0b8e0bd82e382ba0b8e0bb82e38f1e0b8e1cb82e38b820b8e23082e395de0b8e1bb82e38f2e0b8e171849485473274151c0cb05471494151c1cf0547002c151cae305471f5c151c193054714dc151cd6f0547190c151cd6b0547253c151c64b05473d44151c87705472884151c50105472394151c84d0547193c151ce4d0547398c151c65505470a8c1f6ce4907db38cc1f6cd5f033d0b8e0b682e280bf2bb402fc02300bf2be402fc47100bf2bd402fc47f00bf11f402fc84900bf2bc402fc46300bf2b8402fc3cd00bf2a7c02fca3700bf2a8c02fc53b00bf2bcc02fc29100bf017c1f6c25107db0bcc1f6c6f307db1bac1f6caf907db11c41f6caf507db11f41f6c47f07db118c1f6cae107db18b41f6cae307db217c1f6c7f107db14ec1f6caf307db1a641f6c7e507db008c1f6c25107db12cc1f6c4b107db08ac1f6c13707db16641f6c6b915cd017e375805f8d9a017e571805f90be017e081805f8eae017e2a8805f8ec6017e450805f90f6017e0ae805f80be0fb62ef83ed956a0fb21e6caf9079b11c41e6caf5079b1b341e6c47d079b11fc1e6c463079b2b841e6c62d079b2b8c1e6c85f079b1fc41e6c53b079b2bcc1e6c699079b1f941e6c023079b09441e6c529079b2bb41e6c379079b0bcc1e6c229079b128c1e6cae5079b12cc1e6c6eb079b08ac1e6c137079b16641e6c6b915cd02d605a83cd95ce0f3641b83cd91ee0f362e083cd8d6e16021b6cae306db217c1b6ca5306d908ae572822b82d608ae3cc822b84560f3613987aa875310e41d4c3dd124108de2308af68047008c11bcaf5046f2be411bc47115ed008e011823795ee08de06a823781a208de2308af8804738ac011c62d0047092c011c24f004714ec011c00900473a4c011c7e500472bcc011caf700472b84011caf9004711c4011c47d004711fc011c84900472b8c011c85f00471fc4011cf270047019c011c69900473904011caed00471f5c011cc8700473274011c3cd00470de4011c49700471274011c4c9004712ec011c4c5004715cc011c3a900473494011c52d00470604011c6c300471364011c2ff004705ac011c72b00471184011cd390047008c11bc0cb046f149411bc1cf046f002c11bcc87046f2b8411bc7d7046f064c11bc537046f35bc11bc643046f1fdc11bc64b046f251411bc651046f35dc11bc905046f239411bc84d046f393411bce63046f195411bc005046f20a411bc517046f3aec11bcf0b046f2bcc11bc447046f3bec11bcf51046f0a8c11bce49046f38cc11bc741046f344411bcd13046f0fe411bcae9046f22f411bc4ed046f250411bc23703f50fe657783f987460fe654b8ae6879b2b841e6cae3079b18b41e6c24b079b093c1e6c251079b14ec1e6c7e5079b2bcc1e6caf7079b2be41e6c471079b217c1e6c7f1079b019c1e6c699079b0fe41e6c829079b145c1e6caed079b0bcc1e6c4a3079b12cc1e6cae7079b1a6c1e6c65b079b11ec1e6c3cd15dd0fe641483f98a2e0fe657183f995c20fe642f83f987320fe62ae83f9815e0fe622883f987520fe61bc83f98e660fe639e83f995da0fe657b83f995e60fe617983f991e60fe625183f995ca0fe625983f983ba0fe635c8ae68453167457b406795da019e570806795c6019e42f8067849e019e12580678c5a019e0be80678cf6019e3d6806787f2019e1cc80678b16019e05780678dba019e114806780ce10be573842f906e10be3ce842f8a1210be217851f85e6147e28f859f892e116a26ac4d515ed07f603581fd83fa1a522cec2f311e5135626484d585e613522cdc2f31165162e574858b8a22162e1118a468ae71eb42b8c69907dd15965798565917a1596573856588f627da1dfc3bf15c50bb619a82ed85720bb228fc17d0a3f041c28fc2d90a3d136636684d995d2136608384d98aca136634c84d989b215c628b88288a9711c457c44e395de138e57384e395c2138e3658612838f2b8c0e3c699038f138c398406d857a0afa035c06b00db01b40e3452b95c614ae2f2852b90b614aa0e4c837039114ae332852b93d614ae08f85c489f318fc27cc63d08b911e6447816a86af216c3cd422b8bf62b920e6c4b303b904c623786a481b72b8c06dc85b14d902ee2e485ac80a70d5c358400995ce00260048af68093162c024cba30b31002631680098176002640c8009901200263c380098f12002657c800988fe002623e800990920026231800995c200261258009849e00263f280098efe0026574800988e20026578800995c600264f580098dfa002657a80098a76002657980098316002634c800995da00260048049826201261288049848e0126258804985e60126479804986f20126306804992da)) (q (ReplayFast.packedGroup 6 0x1561408ae6803f349400fc295003f103400fc287003f34dc00fcd39003f005c00fc01d003f322400fc055003f2b8c00fc60f003f217c00fc01f00f3020403cc38300f32bb403cc6fd00f30a8c03cc49f080901565028055821a0156576805595d601560ba805595ea0156272805589ce01563f28055840e01561518055880a015657b805588ca01565798055949a015602a8079840e01e6453807995ce01e60bd80798e4e242a02ac05500f308bc03cc07902e32ba40b8cae702e30fbc0b8c7250cf105be4498aec81ef2bcc07bcaf501ef1d1c07bc10d01ef1a6407bc05501ef012407bc22f01ef12cc07bc3ef01ef0de40dc407989ca01e62738079943a01e6261807995ce01e6577807987e201e60bd807983460aa2015c34f0057085453e402595ca0096012802b805601e607b8079838201e64068079890e01e60b7807982e201e624280798be601e2040c07b010302041ec42b1872e129a151c30915ed0a0643882819abe35a210ac68d056903de24c8af68113022407bc0cb1939029e6968a3e81372ba404dcd7701370854176408983e6022615280898c6a02260f980899abe0226030808980ee022657380899ad20226158808985460226273808995ca022607b808995ee0226238808988ca0226110808995ea0226579808982f60226577808982b602260ba8089834602260ce808995de02260ad80898766022617c80898962022625180898112026e13e809b883a1102044c0a7011312c4044c037011314fc044c32101130a04044c09b01130224162c32f058b0b1416bc2d705c7115c171c4cf05c7079c171c67708a90886578822185ee03f620e80ee81ef03f407bc22101ef2bdc07bcae501ef01dc07bc1f301ef0a9407bc43101ef2b9c07bc48901ef018407bcd5f01ef35a407bc2b101ef056c07bc4e101ef139c07bc7e501ef067407bc2f901ed0886579822188ca2bda07ecaf501fb11c457b40f795ee03de57280f79a2603de25180f785c603de3de80f7857203de07b80fd852a03f669280fd89922bb207bcae501ef103407bc28701ef281407bc10d01ef322407bc0fd01ef03dc110c467044305b4110c6bf05d5085e1108217842e0cde6bb82ed9b161c5a171c34315d901260248af28563083c158c20b056321c453e42a595ce0a966af82a580820a964ff82a5898e0a961028da085472bac151cda3054727fc151c663054707cc151c0cb1939090e570824393a2090e30b824285432be4150c37b09290a363f2828d88e220a213cc33715d5099e57782678806099e13e82b08497022c2d042478042091e00d82ec82130424123c11f073108f64e78ae084572b84115c46f076107f613c81fd85122c0a0f8c8c115e505de5798177941e18da09cc379116504de575813790be1022097c89f025f223c48540f18ec2169a06fcd831b3102d636086b280cf2b8c033c8670549017e011805f8012017e57a805f80be019e2868af880bf0ecc02fcaf500bf2bb402fc2d100bf194c02fcaf7004f2bb4013c475004f11cc013c557004f009c133402d83e215ba011caf700472be4011c47f004711f4011c4630047019c011caf9004711f4011c47f0047118c011cae1004718b4011cae30047217c011c7f10047008c016c16b005b05fc016c877005b3274016c0cb005b1494016c1cf005b002c016c7d7005b321c016c193005b14dc016cd6f005b190c016c05f005b1fdc016cd77005b02d4016c635005b2414016c8e5005b0b04016cd13005b2b94016c009005b11c4016caf5005b14ec016caf3005b3c9c016c849005b3aec016c447005b3c2c016cf51005b3a4c016cefb005b2bb4016ce41005b1514016c4d5005b1944016cd25005b00b406fc74101bf0f7c06fc88b01bf39f406fce2b01e100b6576802d8a8a00b6720802d9a2600b6572802d9e4e00b6570802d8fae00b6643802d9ea200b6576802d89aa00b6692802d8e8200b6445802d9c9a00b6731802d93f6037a011caf9004711fc011c47d0047118c011cae100472b8c011c05f004702d4011cae500472ba4011c47100472bd4011c62d0047217c011c7f1004714ec011caf300471a64011c84900471f94011c023005b093c016c247005b2284016c137005b12c4016c02d025f1af4097c12f027305dc1e3402d95f200b623f802d88fa00b6231802d95c200b6571802d80be00b605a802d804600b6238802d95ea00b6576802d826e00b6450802d827200b6572802d801200b6574802d8a2200b6316802d90be00b63f8802d8a7600b6579802d8d3200b6424802d95e200b63f2802d84a200b6127802d849600b6123802d896200b626a802d845200b60fe802d86f200b61b6802d8b1200b6097802d8baa00b60b6802d805a08ae577822b91ea08ae11e8ae6825f04dc097c139025f2be4097c511025f2b84097caf1025f2bcc097c47b025f1254097c8bd025f0ddc097caef025f0aa457340b5801202d657c80b580be02d657480b588fe02d623e80b588c602d657080b595c602d623880b595ea02d631680b590be02d63f880b58a7602d657980b58d3202d642480b58fca02d601180b584a202d612780b5854602d617180b5816a04be573812f95e204be570812f93a204be375812f8dde04be183812f8e2204be1158aec816b2ba405acaf3016b1a6405acaef016b22f405acae7016b) (q (ReplayFast.packedGroup 6 0x36e75d80db9e4e036e7a880db888e036e78580db9df6036e74980db859e036e7158e3280f73bec03d409b8fae1d02044c85f01133444044cd1301131c34044c71101131bac044c30d0113197c1d24087810e022626a8ae4810f3d44043caf9010f009c043c53b010f3bec043c009010f3a4c043c545010f2bdc043cf27010f021c044caf701130bcc044c1cf01130a4c044c1d101133494044c5e31a21021e26a808788fa021e23f8087808e021e17980878016021e68880879092021e231808795de021e73f808795e2021e75d808795c2021e643808795c6021e64e808787be021e06e80878fae021e2fc80878ab6021e72080879ade021e6b580878082021e3218087929e021e47280878582021e32880879c56116203fc51100fd0206266829c80ff0dcc50e407b95de01ee73f807b87be021a02fc90f15ed009e02f80278012009e16880278046009e1d980278916009e3298027804e2bda03cc87f15e10186456890a80bb175c10c405595ca01562b487b0809f0994027c4b7031900de32680379c823932015c7130529008641b80218b9a008654b839a8037187448140118fe60892002c00500232bd4008c47115ed0016573800595ca00160088005993a0016065800583e6001615280058c6a001601b800580560016012800582ea00160068005800a006e270801b89ce006e030801b95ee006e232801b834a006e579801b82f6006e027801b95e6006e0bd801b8c6a006e00d80218346008601080558402015617c84a2809f0c04027c4b1009f128c027cd13009f2b94027c02f009f2bbc027c3bb009f043c027c3e3009f0f84027c3dd009f0434027c40d009f0a54027cd25009f07b425e402f834600ba010c4b115c9006e010801b8036013e0808aee805700ac027c005009f2bdc027caf1009f2b94027c06f0c6900ae152802b83e600ae0658c9c803f1b7c4ff40118e2600460f980118056004623e8af6800b01dc002c079000b0014008c0cb1939001600f8005857a00160f98005854a00160128005800a00466d0801193fe0046027801195ca004631a8011806e00460088055857a0156002805583e6015657b8055834a01560ba805588ca0156579805588e2015657a805586160156272805589ce01563f280559a260156103805595ce01566af805582f601566b48055842e015602a805d95ee0176572805d834a0176006805d9a260176258805d837201761bc805d83ce0176692805d852a0176206805d803a01763a2805d8e0601766ca805d9afe01766bb805d95da017619e805d86860176571805d993a01761e7805d8c560176290805d843601764f580da80ab1ef402ac62d00ab2b8c02acc9d00ab217c02ac4b100ab128c02ac37900ab017402ac1c300ab074c02acd2500ab0a5402ac40d00ab0a1c02ac05500f71d1c03dc70300f7322403dc15d00f7365403dc61500f704cc03dcd7f00f7269c03dc5731aed013e0278ae680f300ac03cc1f300f3032c64e405d9a260176572805d81f6017607982c680ab2b8c02acae500ab103402ac28700ab1c0c02acc8900ab365402ac61500ab35fc02ac9af00ab0e5c6bb404f90e2013e6af8d68802301dc008c4e700230034008c0610023088431a40058c6a001657b800595ca00160d28005861600166898005806e00162e9800595ee0016232800595e60016238800595ea00165738005849e0016102800595d20016122800586760016006800586160016272800589ce00163f28005840e001657180058da2001620f800595da001600880059a4a001614a8005881a00163a3800590ee001634c8005800a013e024804f81ee013e259804f868606e2012caeb004b368c012c66313fd007e00f802588e22bda00fc089003f01dc00fc2bd003f139400fc4e7003f018400fc7e5003f344c00fcae5003f081c00fcaf5003f2b8c00fcc9d003f032c00fc1f3003f0a9400fc635003f00ac00fc00d003f00dc00fc01f004b0814012c19b004b1b44012c263004b118c012cae7004b2ba4012c3ab004b0204012c41f004b0094027c5d3009f2bdc027c465009f05bc027cd25009f0a54027c0f70819007e03b801f993a007e065801f83e6007e015801f854a007e31a801f9a26007e571801f8112007e15e801f89ca007e273801f95ca007e575801f9b42007e4ff801f803e013e027805580f6015603f805595da0156151805580ba01561aa805589922bda027cc9d009f032c027c1f3009f0154027cd5f009f35a4027c217009f2b9c027cae5009f065c027c04f00f32b9c03ccae500f3065c03ccaeb00f318d403cc03700f32b8c03ccaf500f3139403cc4e700f3018403cc7e500f3081c03cc21f00f3087403cc07901372bb404dc5e501372a9404dc2a30137224c04dc3610137101404dc62d01371f8404dc9eb0137120c04dc52b01371d3404e407995ca01e60cb807995c601e664e807982ea01e600680798c6a01e66898079879e01e61ea8079845e01e603c809b95d6026e03b809b857a026e3f2809b90f2026e1f1809b8ab6026e577809b9912026e33c809b8dee026e158809b8346088203cc1eb00f32bdc03cc07901371324576407983d201e602e8aec809f35dc027c09b009f35fc027cd95009f362c027c253009f245c027c213009f07ac027c169009f013c03cc1e900f32bdc03cc4c915d9) (ReplayFast.packedGroup 6 0x17ba0cdc29701010566219815984da22320abcae302af1d540abc6e702d5019e571806793d6019a01dc15b007700ec17741558cce07ca0a9c15902a7055c0a9c15502a7054c0cdc75f033720c40034197801210ea0b8cae102e318740e54135945e04d20b7c7b708d104ce10381338cf22b9a093caf7024f0bec3e7410189660406254810189620406579810195ca0406423870e81f7031c3ee40f79d4e03de4c18ea881e73904079caed01e7151432840db90be036e55b80db9542036a06ec4bb0631036e53a89c281ab2bbc06ac20101ab0af4229408795da021e1668086813706841f94089833a128a043c303069501fe692807f8aa6029a03dc4451485010657080418c3a08f2013c57115e9008e296853880132be4004c04100130024011c023004f0de4013caf9004f2bdc013c47d004f11fc013c849004f2bc4013cae3004f118c013c7e5004f009c03dcaf500f714ec03dcaf300f7094403dc2f300f722cc03dc05f00f72b9403dc5b500f71a9c03dc38900f72a5c573404195c2010606a804181a201062308af68013021c004cd2500130a4c004c00b00132be4004caf7001311f4004c47f0013118c004cc8700131c4c004c52500133274004cae300131f5c004c193001314dc004cd6f0013190c004c52d001335ac004c94f00132124004ce4100133aec004cf2700133d44004c02700130024020ce93008314ec020c04100f7239403dc2c101b5008e04380239a4a008e14980238016008e57c802395ee008e23e802388fe008e2318023990e008e38980238a4a008e64e802395c6008e3eb80238326008e29b80239ade008e32180238a5a008e6b58023929e008e011807b909201ee578807b9c8201ee42f807b9d7601ee793807b9ea201ee3f2807b804e01ee004807b9d2601ee29d807b8c5a01ee03f807b903a01ee402807b956a01ee4c9807b934201ee03d80898046022657c808995ee022623e808988fe0226424808995e2022603f80899326022655a8089900a022640e8089810e02262318089993a022657180898fca0226013808995ea022629d80898c5a022604d808995ce02264f2808993e202263eb8089990e0226692808995e602262e68089866202264cd8089913a022632f80898cb602264548089811203766bb81a681372be404dcaf7013711f404dc47f0137212404dc0870137349404dc2930137002c04dc4630137321c04dc7130137149404dcc9d01372b8c04dc7d70137064c04dc537013735bc04dc643013714b404dcd6b0137253c04dce4101373aec04dcf2701373d4404dc0270137002404dce93013714ec04dc0410137239404dc2c101b501ee03d809b93ca026e4f8809b95ea026e579809b8d52026e573809b8b9a026e198809b9336026e44e809b8cbe026e32d809b861a026e093809b8292026e0b5809b8f6a026e44a809b930a0aa203dce7f00f7010403dc8e500f70b0403dc88b00f700dc03dce4d00f70f2c03dc7cb00f501fe043807f9a4a01fe149807f801601fe57c807f95ee01fe23e807f88fe01fe231807f990e01fe389807f8a4a01fe64e807f95c601fe3eb807f832601fe29b807f9ade01fe321807f8a5a01fe6b5807f929e01fe011807f909201fe578807f9c8201fe4f2807f93e201fe75d807f9e4e01fe7a8807f8fca01fe013807f8a7601fe004807f9d2601fe316807f808201fe472807f858201fe03f809b8136036e73f80db9c56036e2a280db909a036e32880db9c9a036e1e580db9cc601ea04dcaf501372bcc04dc9d101372b9c04dc83701371f1c04dc5cd01370cc404dc89d0cb501fe57b807f810e01fe692807f852601fe57c807f88fa01fe23f807f88c601fe643807f8e2601fe292807f993a01fe571807f8fae01fe0c9807f8a6e01fe6b7807f8a5a01fe6b5807f929e01fe020807f91ca01fe720807f8a8a01fe03f809b9cc6026e726809b9c56213203fc02300ff2be403fcaf700ff11f403fc47f00ff212403fcaf100ff2b8c03fce4100ff151403fc08700ff349403fc29300ff002c03fc46300ff321c03fc71300ff149403fcc9d00ff1f5c03fc19300ff14dc03fcd6f00ff190c03fc52d00ff35ac03fc94f00ff002403fc53b00ff009c03fcaf500ff010403fc8e500ff0b0403fc65100ff036c03fcebb00ff3c9c03fcf5100ff3a4c03fc65500ff01ec03fc9d100ff022403fc09b00ff2be403fcaf700ff11f403fc47f00ff212403fc53b00ff002403fce9300ff009c03fcf5100ff3c9c03fcebb00ff021c03fc46300ff321c03fcc9d00ff2b8c03fc7d700ff14b403fc02300ff3bec03fc3b300ff005c03fc01d00ff271403fc65900ff18bc03fc71500ff225c03fceb300ff3a7c03fc97b00ff39f403fc07f0af1036e04380db9a4a036e14980db8016036e57c80db95ee036e23e80db88fe036e23180db990e036e38980db8a4a036e64e80db95c6036e3eb80db8326036e29b80db9ade036e32180db8a5a036e6b580db929e036e02080db91ca036e16080db9116036e01b80db8a8a036e57c80db95ee036e23e80db88fe036e42480db95c6036e72080db810e036e69280db8526036e23180db990e036e38980db8a4a036e64e80db8fae036e0c980db8a6e036e6b780db8a5a036e6b580db929e036e00480db8a76036e57980db804e036e57a80db8082036e47280db9116)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbc4119405780ae020626a8aec80af020402bcaf900af116402bcaf500af2b9402bc74900af1dfc02bc90d00af2bcc02bc29100af2bdc02bc1df00af20dc02bc11700af0bec02bc41500af0dec02bc61d00af164c02bcaed00af132402bc23300af1a4402bc0e300af128c02bc43900af1f9402bc47d00af10cc02bcae300af1a6402bc19700af078402bc05708a30124228c59708a3240c228c31b08a311ec228c9b508a3149c228c39708a305fc228c47908a110ce57184338b8e10ce3d68433887a10ce33d8433932a10ce208843389e61e72119c43315ed0206574808195f2020622c80818e92020641b80818b260206576808185e20206234808195e6020657b808189aa0206264808195ca020636380818d720206577808183c20206040823288d3243457c445995f2116657b845988b211a65768469899211a617986c683632bcc0d8c6e30361119e21884678a86109a22ccaf108b31d2422cc83708b31164233c46708d32bb4234caf708d30bcc234c4c908d32bbc234caf108d31d24234c83708d3164c234c1e108d31354234cae508d3077c234c0810465119e57484678efe119e39f81ec8467017c22b41b18d321a6a040c35b01030d64040c5110103045c040c1b10103081c040c77f01031184040c8bd010302a4040c4eb010313b4040c6d3010309fc040c0810465116641b845995da116657b8459899211661148459835e1166179845980be1166572845983be115e57284578e6a1bd2218ca230861115651c82ec886335dc218cd7f086310c416b40178a8e005e00b836c885f35dc217c42f15d10bbe71982ee87f3288c1fc44539446299a228cae508a31aac2d744418392009a21cc0e9087303942ca443389921b1a177c2e305dd10be6af842f8e0a10ba218cd5f143d10be1b6842f802e151a215caef085739fc2b3440d86ea0ec2204c47115ed0f062328af68083010c020c92d00810b561e082d59e4e0b520d6cda3035b00246d040b98c3202e641e80b98ad2195a05bc0b7017302e40d6440588ca10162388405940e2bca201c7f708071114201c3fd1ac110062a28a1087f7154c1fdca2307f7154c1fdcda107f72b9c1fdc3fd07f735dc1fccd7f06d90fce2a083f39d263a6a1f8caeb07e318ac29842db9c660b6a0e4c1c915cd0fbe1fe8d7687db2bcc1f6ca0f0ba90f862bd83e1802e146a1eace350a45071657881c585f6071620e80ee80cb01940e2c063038906460c883d58a5e2b921e6c54515d90f1e15a83c780fe344a181cd2506050bbe17783c79c8239221d8c28702b50eae2328af8874b0ccc324439b86f2128a1c1c85f07071bac2a8437784de0dde41a83fe836f06dc01a41df8d72077a15ac2b506ef28fc1bbc51906ef2314015436d9abe0db6573836d8a8e0db6168836d8a860db66bb8a1e86c30bec57b435588f612521a7c517069f143c2e7434b8a0a0d2e285857c868b05ac1a2c6990be10d0e5718343993a0d0e3eb880081c328fc070c7cd019501a6070806980d2208a19bcaef066f2a5c2d5413b8df204ea0d6c1ad066f20f4278432788ee2b9218cc2cd0fed0c5e57583178df214c2091c02b143d045608a8123824623d2185cae706171734185ca970801032e065830b947e0c2e28c830b918a28a2181c221060734b4181c519060701fc181cd1314510bde16282f794460bde2a98d1280f718ec03d424f8596093e166824f8c86093e3fb824e85eb15cc57a41938442064a177ce6512f50bb6732897c85d7399432a4037911600da171c88b1c9d0b86426803685b7213472742d79b2e2392168cd9713fd0a4e1498d6c859f0a4c6b7400b8526002a0e7c1cf1ad90b360e78d6e8597073c00542c98ab61472163c55b0a710b162ad8d6a856b1c4c16541b38e261492065c0cb059504be097815c835306a43a0419983322bca08bc1b3062d02260448af6802b005408b42b192ba2baa152c6230d41067e0d4819e854717dc5734215842a2baa06ec0dd15ed06e60dc8af082670814099429d88ca2bda14bc59b15ed006e00d8aea822720dc089429587f62bda143c2f50d9d033e0678af682330464570428195f20a06288828184160a061c6849484eb0a2c13ac0af0add05be0b78ae0809f10ac02742478592091a046c913011903ee05f80fa84db38ac10e42519a5a094600b8a3e80f7190c03d409b84c6026a127ca4311c501ee03d88e28443032c292421d844208760e8821d839e087664e821d81960876265821d843a093e6b7824f8c96093e6af8444848b2ba4122cd75048b150c06f401784a6005e00b82458efa0c9a112c5e5044b2a941b042219a26088638982218a4a08860e7822180160886110822595da089626a8d10844301fc110cd6f0443190c110c64b0443357c222421f815e087e34186a4843b002c10ecd6f0c8506f616d81bc811312c4044421b8f62086e072830c82a7214c0a941d995e2076620e81d985f60d120dec1bd03b1085e57582178d7a19e2055cae501570ae4055c4b101550856315813684272bcc109ca9702ed07ce2388af883db16140f6cb9d0abd045e57081178db6045a0f5cae303d716240f5c85f0d1507a657381e98b9627820f3cae903cf1dfc0f3c85b083d074e4318af4838721d457c41b9802606e600681b985c209d2007c00f0373004c0dcc46115f106964bf81a59c82) (ReplayFast.packedGroup 6 0x51675d81459cfe051679381458a8605167a881459aea05166bf8145884e0516170814587960516182814585de051653b81459abe0b1a041cae101071874041caf301071ae4041c83501072a5c041c3a301072744041c5cd01071784041412d95da04b626a8ae481df2bc4077c40b0891015e00483c88023015c008405380a603be2048af880a72be4029c1dd00a72bdc029c3bb00a72bbc029c37300a710b4029c0ef00a70774029c3bb00a72bbc029caf900a70dcc029c36700a71444029c37100a70e54029caf300a71ae4029caf500a72bdc029c3bd00a7081c029c77f00a70d54029c49500a711f4029c47f00a713b4029c4eb00a7014c096c367025b0eec096caef025b0774096c3bd025b02a4096caed025b1dfc096c207025b2be4096c511025b1b4c096c373025b1254096c4eb025b13b4096c42d025b2bdc096c2f3025b066c096c3d3025b0f74096c39d025b0bf4096c46d025b08c414d405388c2014e17c80538356014e01c805395da014e216805386e6014e288805395e6014e0cd80538146014e071805380a604b60f8812d857a04b6096814585fa0516301814582d205161ac8145828a09fe0bc827f84fe1a52077caf101df003c077c47d01dd0ef657183bd86e20ef641a821487770dc41ddcaf70777011c576436795f20d9e0ee836795ee0d9e1b383bb95d20eee1fe837086cf2bc41b3c3670777035c1ddc0d308c10e5657c839588ca2bda087c4af021d0dc6576837189aa2b9207ec43301f90ce621980fc83bb077419cc33906e303a4576433995de0ce645d8aec85ff2bcc17fca9705ff24c417fc699067107760ee82ff95ee0bfe57a82ff88e22be20eec1dd15d902de15180b7816e23da0eecae103bb18740eec83703bb2bdc0eec4c903bb2be40eec37103bb1bac0eec3fd03bb011c0eecae903bb2bbc0eec51103bb0dcc0eec1df03bb0e540eecab703bb11940eec4d503bb2bcc0eecae303bb04cc0eec4a103bb11f40eec7e503bb077417fc7ab05ff075c17fc1db05fd077657981dd95c207760ee83bb8d460eee2cb83bb8ebe0eee3cc83bb8db21b821cac27915c50dc626a8ae485ff0bfc0d54145828a0b6219ac43d066b0bc41b8432389560c8e07b83238ece1dc2051c0a306470f8c1e941e19afe078616281e183c2288a156ce350559082610481a881f7363407dc0fb1b1508263be81a68023004457c41c59c560bba07ecaf9002303f4008c011038b2bb40e2cae3038b2bdc0e2c209038b11f40e2c4e7038b08140e2c207038b2b840e2c4d5038b0714191cae5064720d410a43059df60c16749830587be29a207ecaf701fb004407ecae101fb0c8c07ecaf101fb2bb407ec30501fb1a4407ec4e701fb11f407e432395c60c8e574832395ee0c8e2f6832395da0c8e264832385e60c8e26a832380be0c8e5728323906a0c8e35c845686372bdc18dc20f08c10b762c485ea85a70af4169429b86e60a6e19a83d285231f8c14d416182c22b82008c011052303a45764233944a05aa074caf701d30bcc11940e58746213a008c01101cb03a4072c0e505230a4416ec4d515d90a465728291906a0a4639f87b080232bdc008caef00230044148caf105230dec148cae10523164c148c67705230b74148c0d308c1078600e8520810f0dd4043c64913d1004622880118646004657b8011836600466888011856a00461668011888e004673f801195de004671580118596004657080118b26004657680119c8200462a280118992004617980118b0e004621480119df600463f2801188e2004623e80119e160046008808795c6021e22880879ea2021e191808795ca021e41a80878d72021e57b808795da021e264808785e6021e21480879df6021e73f808795c2021e13680879c82021e2a280878ca2021e1e580878b0e021e79380878366021e6888087856a021e1668087888e021e5778087885a021e71580878b26021e148808783e6021e785808786e6021e2888087810e07860f0831b86aa0c6e75d831b93e60c6e6af831b8fca0c6e23e831b888a0c6e6b4831b881a0c6e6d0831b94860c6e480831b94220c6e215831b93f60c6e2a3831b9afe0c6e6bb831b8efe0c6e2f6831b8362128a008ce9300230dcc008c1e1002304ac008cebb00232b8c008c31b00231034008c9f300233684008431b95d20c6e57b831b95da0c6e264831b85e60c6e0f0831b83ce0c6e2f6831b8d320c6e251831b8d360c6e18d839588f60e561aa839587760e561e18395877a2422008c3df00233c9c008cf5100210a4657b829189920a4657282918d720a4641a829195d20a460f382918efe0a4642d8291954a0a462f2829185220e562f683958d320e564fc8395872a11663d584598fca11663518459809211663d08459911e1166312845990c2163a191c4d515d90aee02182bb885a0aee15d8323864611665ae84b488a3102457a436181d20d8607287b0810f2bb4043c305010f10f4043c43b010f003c043c0870db5001e417800790a2001e3ef800681df0d84077443380ae10ce2388af688331064219c6db08670c1421d43f994ce0db20cbc1a51d0d038669680e080af116402bcaf700af0bec02bc057032f2bbc0cbc23315d9045e6bb83f881032bcc040ca9701032244413405780ae020645d8aec80af015c040caef01031164040caed0103)) (q (ReplayFast.packedGroup 6 0x34e2091cae502473444091c553024507a61568e8680ab01540ae41e38fae08ea0eecaf103bb0bec4a341db83660f1a0cac0430ff1063e16787f681a311f4068c47f01a30344575400d80220036575800d801a063e572818f832a063e57b818f83c6063e23e818f88fe0d8a068c46304a90036008800d95ee00360ee800d95d20036575800d835e0036107800d95c60036390800d849600363e2800d85160036147800d84f60036576800d801a034623280d18992034617980d189aa034623080d195e6034602f80d1894603460fa80d18fca0346068818f871a063e35c818f895a063e12c818f86ee063e0c781db952e076e1a681db918e076e0f481db868a076e04881db8dae076e21c81db8b42076e13a81db815e076e5cd81da831f2bbc0c7c42d031f063c126c08b049b0ee4126c3b7049b0af42a441f595ee07d625281f484970044125caeb04972bb4125c00d063508c64f582319222158a111c0830a8d083e57a820f88e22bda106c4ed092906de0db82b483db35dc0f6c31903db094406f41e395d6078e10781e3841a078e57b81e3835e078e17c81e391e6078e02181e388fa078e42e81e383c6095a0eecaeb03bb081438f41db8f76076e38e859483af285c391401195f2004600881d795e6075e2328af6836f1f3405341b1826e00ca0d5ce9b03570f3450540538196014e3e6805283273bfc0c9419b9c560b820ccc8430cd9064e4218f1282f33a8475a41719d3e19820b4ce9f1d69059e16586428017002c321415b9ea219ba0a2cf510c5104de7a8861e825b06c457340fd8fca1012030c06102b900ee05e803a81df12a40cc40a185222ba200ac42f15cd004e0098014813307b45754085861206da041c05705910036006828680b306440b34057856a0b12008c01115ed014e0c98a3e808f0f2c32e40118022011e5768047808e014e26a8ae480232be4008c47d00230044029c47f00a72bbc029c37b00a71064576403b818a0daa008caf700232be4008c0110077102457a4011802200ee2038af880232bb4008c4d5002300b4008caf100232be4008cae3002327ac008c01100770ce401d40118022014e576805395d2014e016805395e2014e571805393d6014e5728053808e014e5778053906a014e17980538992014e57c805380a6015e571805790be015e016805795e2015e06d805795ca015e37580578c56015e4f580578d72015e41a805795f2015e55a80578672015e02f8057852a015e1df8057820e015e3f28057849a015e2c880578e36015e024805782d6015e39b80578e5a04fa029c27900a70ce4029c58700a711f4029c49300a70ec4029c0af00a70e040424011835e0046571801195e200462f6801195d20046016801195f2004657280118c5600464f58011906a0046008805383b6014e2498053826e014e0eb8053815e014e10380538a22088a01dcae3007718ac241403595c200d64e88170805b2bdc016c02d006b11c457c402d80a600b657b802d95f200b623e802d88fe00b6016803588c600d6041803595d200d6102803589ea00d65728035806a00ee029803b805a00ee57b803b95f200ee041803b95d200ee23e803b88fe00ee2068aec806b2bbc01ac04715d900b657c802d80a600b657b802d80ae00b657b802d807600b602c802d80a600b601a802d95c600b657c802d807600b6029802d95ea00b6041802d95d200b6102802d917a00b6570802d8c3a00b60168aec80b32bbc2c6405780ae2bb201ac00915d900b657b802d88ca00b6579802d80a600b6574802d840a00b6288802d86e600b61aa802d8d7200b641b802d850a00b60d7802d81fa00b623e802d88fe00b63f2802d85e600b6071802d814600b6351802d8b2e00b6527802d94a200b6237802d848e00b601a802d95d200b6142802d82f200b642f802c806b05a401ac003006b00d402cc69900b3056c02cc5c700b302a426e403b95ca00ee57c803b810600ee029803b95ee00ee232803b88fa00ee23f803b95da00ee57c803b95d200ee288803b840a00ee142803b835e00ee004803b8076016612e8059871a01660548059889a0166140805984ca0166369805987a6016602c8099814202661d0809989ee026604c80928107014c041caf701072be4041c47f010711f4041c08301df2bc4077c84901df0e14077408395f2020e096808395ea020e57180838c56020e42d808381060516576814580a6051657b814588fa051623f814588c60516232814595e6051635c8145906a05160d7814581fa05163f28145808e0516071814589aa05161d8814595de05161ba8145871a0516107814584960516045814583ce051605781458ade051636b814588f605160a283548107020c5764145878a0ed2041caf901071f94041caf501072bdc041c465010704b4041c083028b2bbc0a2c373028b2b840a2cae3028b216c0a2c62b028b2bcc0a2c6b9028b20d40a2c77f028b014c0a2c1af028b03f40a2c0e3028b13540a2c7b3028b05140cdc205033714440cdc355033710840cdc6d703371efc2b74145990e05160d9814585960516096814595c6051657b814595f2051626a81459a22051615a8145859a0516321814595ea0516029814588ca05163f2814581060516715814595c205163eb8145993a05161628145929e05163258145801205165778145866a) (q (ReplayFast.packedGroup 6 0x2b8c090cc9d02430b1c090c44702431f5c090c2c502430b8c090ce2b02430f54090c45502430bac090c27d02432bdc090cae5024308a4090c4c502430684090c2f302430374090c47102433c2c090cd7702432ba4090cd1302433a4c090c0cf024323bc090c43b024339f4090c4130243106c090c197024308d4090c3e902433a6c090c78302430484203427d9d7609f60c1827d877209f618c8e7c83630cbc4f3418395c2060e3eb818395e6060e19c8183888e060e77d81838366060e6af8183839e060e0ed8183888a060e521818380f6060e69281839c561032032c065030506b657b81ad95da06b645d81ad95de06b657881ad836206b613e81ad879206b60d682e59cfa0b9617d82e5870a0b9621e82e586920b9675e82e583660b9619c82e595c20b9657382e59abe0b962e682e5839e0b9620582e595d60b9601682e5906e0b9669282e583b60b964cd82e5888a0b9603d82e594860b963f282e588e20b9623282e59e160b9657982e59df60b9657182e5993a0b9622382e58fae0b96172831b8d320c6e715831b881a0c6e27e831b81020c6e18d88f6881b357c206ce93081b321c206cd13081b00ac206c291081b00dc206c2ef081b0e54206c62f081b19ac206c15b081b00cc206c137081b0e84206c93d081b225c206c723081b05a4206c75b081b0fac206ce9b081b0434206c1bd032d102e578840b95ee102e1e4840b81d6102e0768460828b18bc0a2c8970289002e00581b7836e0b3a070c0e1059d101e1618145927a05160cc81448327064c203c74b080f0e84203cf1d080f0ec4203c2d500650c4633e831087ef1ddc1b6c45306d90cd60048334849b3a4c126c3df049b0fdc126c54507010486749812182e604861268120880b1fbc323408d811a17aa19bc33715dd06c657881b1870a06c218acaef062b2a5c18ac96d06290fe630d831a87ef38fc1fbc37707ef38ac3bb43c39c7e0f0e50983c287eb357c22943e39a260f8e57083e395c60f8e3eb83e3993a0f8e6d183e3990e0f8e6af81bc87bb357c1eec4d30eed0bc620a82f086d72bcc1b5c6b906d72b841b5c84706d70ce41b5c59706d71b5c1b5c69906d715ac0b742f185e2222212acae304ab19ec12a419787aa065a194cae10653184419442eb86d60bae46782ea849b1d6c126c3eb049b0934303434195c20d064e8834185fa0d0638886ee84872b84121c9d10487185c121c34104850f2e57083cb827a268a1e3ce410eed06c60d88af084e313a4138cb8304e106c6178870882132b9c084c5c7021304242684145874205160a281b0876b225c1dac3b500650c16145830590be15d2153c1b3054f014c153c2cd054f1fdc153cd77054f0a9c182c305078f10c41e3c703084d0f1657083c5908e23aa1e1ce2b03490ef657883bd927a0ef647c8efa87770f7c1b543b9912e0ee616183b98cd60ee60ad83b9876a00ca11ec23d15c10ede17883b78cd20ede21e83b784fa103a028caef00a305ac028c89500a10ed649e83b5874204da0abc81f02ad03c62b580f084630304118c0c7046106de0d981b7836e076a070c30301c3088407041459e3e05121d8cf1f07e90e8678f85dc85c738d4171415b9e4e056a14fcf270a2905c614f817085d70bac0b84395879605c21c0c29f0cb10dde175865886e30a7c32e436b85d6197202bc057129d0bb6511894e834b069417642f794723a22111c2f704450b2655282c884f712fc13d420d841a2be20f6c1ed15d10bde02982f686cf290c1b3c07b03350d5e57283578dd60d5e4ea8357939a0d5e582835786fe0d5e52e8326869b0eb4100431b86362b821a2caef068b2b841a2c9d1068b24441a2c61d068b266c4df434395de0d0e54b83439232262a148cd5f0523344c148c2b5052335a4148cae505230a44573405195de01464e8805191ea0146028882086732bd419ccaf9067311c457b433791220cda0ffcd3703ff34e40ffc1f903fd06e657881b981d606e218fc31f0b5503c62c180f0863715a4377405380a6076a050c0a1063709440b542b995c20ae64f982b984720ae64fa82b985720c6e33e804a8597176416543199d260c661ef872282af2b8c0abc85f02af20740ab42c7990e0b1e57082c795c60b1e64e82c78fae0b1a0d3c1a706331d1c0d440f18cfa03c61af80f0847b173411e4291990e0a461488ae0861328441e6429184460a4614883f8851f35dc147cc87051f0ad4147cae1051f3274147c907051f015c147430580ae35fa17ec61115c50be63088ae28597171c165c67b0e0d0b263bf82c98fc20b263628356852b2bbc14ac3f7052908de076823781d608da162c57b058b1c0c28d422387f2088e2a982238e06088e6898222855b357c22241bb9d2606ee1ef81ba852b27b42d44291996a0a46659829190f20a4634b8978851f35fc00f418d9606063622f818c850f13ac143c5050929097e0fe825f84be2c0a0c6c417031b09940c6401b95d6006e42c801a850b0f7c3c1405180a22bba07cca7501f109fe571827f93d61bf213dc37912d909d63f2838884b32b8412cc60f04b320f44754257839e059a12ac5db073109463b98a08849b04340f1424b9aea083a091cd250245083e643820f841e2b820f1cc8703c72b840f1cae303c732740f1423b990e08ee1a18ae0841f2b8c107cc9d041f1f5c01141f58646) (ReplayFast.packedGroup 6 0x2560d980959abe02560e7809583b6025622280959a4a025612b80959d26025664e8095854e02560d380958582025601b8095849202561dc8095838a1c8a049cda10127007c049c5fd01272bcc049cefb0127111c049ce9301270f7c049cc870127076c049c1b30127357c049c1cf012701ec049c4450127290c049c03701270924049cae101271f5c049c5450127344c049cae501273494049cae701273274049c2c701270b14049c2e301272844049c31901270acc049c66b0127056c049c033012704dc049c3a1012724f4049c1bb012738ac0cb406b95ee01ae032806b8a8a01ae02d806b95de01ae1ef806b9cfe01ae6af806b990e01ae0ed806b9aee01ae382806b9a4a01ae689806b805601ae572806b836601ae0e7806b888a01ae573806b9d2601ae19c806b95c201ae575806b9b4601ae238806b926e01ae03d806b948601ae00f806b9e1601ae579806b9df601ae01b806b888e01ae124806b95c601ae64e806b858e01ae3eb806b858a01ae171806b88fa01ae23f806b942201ae477806b863201ae75d806b856601ae44b806b8cd601ae49e806b874201ae14f806b806601ae16a806b9e3a01ae3a5806b830e01ae74d806b9c56065a032c05b00cb2bbc032c3df00cb39fc032cd5f00cb321c032c1db00cb35dc032c70500cb3494032cd1300cb00ac032cae500cb06cc032c1cf00cb1114032cae700cb3a4c032caf700cb0ce4032cae100cb0194035cda100d7290c035c01f00d70d9c035c5fd00d70714035c24900d72bcc035cefb00d70c64035c44700d70acc035c47100d73c2c035c66b00d7056c035c03300d704dc035c3a100d724f4035c1bb00d707a4035cae300d73274035c2c700d71f5c162406580ca01ae57b806b88e201ae785806b9d7601ae19c806b80b601ae577806b926e01ae579806b888e01ae77d806b95ce01ae570806b87be01ae73f806b9aee01ae689806b95ca01ae643806b836601ae6af806b839e01ae0ed806b888a01ae692806b84ae01ae749806b95c601ae64e806b8fae01ae153806b834e01ae160806b833601ae0e2806b849201ae18c83b880cb2ba4032c20500cb2b9c032c51100cb016c032caef00cb0dcc032caf700cb24dc032caf300cb0ce4032c44700cb3bec032cae500cb013c032c1a100cb2b84032ce3f00cb39fc032cd7700cb344c032cc8700cb06cc032cd5f00cb073c032c1db00cb1114032cd2500cb095c032c2fb00cb049c032cae300cb033c032c41500cb3c2c032c7d700cb1044032c43500cb3274032c1a700cb10fc032c2a700cb04a4032c1c500cb0b04032c19b00cb0934032c31900cb0acc032c66b00cb0a84032c15b00cb13ac032c03300cb097c032c13700cb0da4032c3a100cb24f4032c1bb00cb282c032ce2b0eed016e573805b835a016e570805b93a2016e576805b80b601961c68065871601961b98065890201aa02dcae100b72b9c02dc5cd00b706b402dc12100b72b9402dc83700b7010402dcaf700b72bb402dc2f300b72ba402dc51100b712c402dc05b00cb081c032c20b00cb11f4032c46500cb1184032c08900cb2bcc032c17500cb276c032ca9700cb138c032c02f00cb2d64032c39f00cb06c4190405b95c2016e573805b835a016e090805b95ca016e4e8805b8c3a016e0e5805b95ee016e576805b95d2016e288805b8962016e24a805b80b601961d68065874e1a7202dc05b00cb3684032cae500cb2ba4032caf700cb2bb4032c46500cb0484032ce7d00cb024c032cae100cb2b9c032caf700cb1194032caf300cb276c032cae300cb10f4032caf300cb2a5c032cae100cb06b4032c9d100cb1874032c5cd00cb20dc032c99b00cb072c032c55500cb2bdc032c2f300cb12c4032c065012b068c04ac9b5062d019627c806584ee01961e5806587ae01960bf806481273aec049cae3012706cc049cd5f0127073c049c1db01271114049ca43012701ec049caf301270ce4049c44701273bec049c83f01273c2c049cae101273494049c7d7012738ac049c40d193901ae57b806b95ca01ae179806b95c201ae2e6806b811201ae14e806b8e860352032c6010d69016e090805b95c2016e57b805b835a016e573805b95ca016e574805b8a22016e576805b8b9a016e41b805b8082016e258805b8452016e02d8065892a01961d68065874e0c7202dcae500b72bb402dc22900b72bdc02dc1a100b7048402dc00900b72b9c02dc1ad00b72ba402dc51100b7119402dcaf300b72a5c02dcae100b7276c02dc47f00b720fc02dc5cd00b720dc02dc04100b7274402dc4b100b7035402dc1a300b7125402dc17500b7118402dc0a900b7168402dc3d300b7016c032c09f00cb024c032c09500cb025c032c18500cb13fc032c06500d713dc035c22700d70994035c0a500d701ac22d412195da0486570812195ce04862e68121835a04864e8812195ca048657b812195d60486090823586e608d6240823591e208d65798235952e08d606a82288243321c090c1db02433494090cd13024300ac090cae502432b9c090cd5f024335dc090c7050243368c090c01f024306cc090c1cf02431114090ca43024301ec090c03702432bb4090caf702432bac090c47102433c2c090cae102432ba4090c1a10243189c090c54502430ce4090c47d024311fc090c46502432bcc090cefb0243)))) (q (q (ReplayFast.packedGroup 6 0x1b611e806d874e222201ac4d1006b2b8401acae3006b184401acae7006b2bdc01ac03500db047c036c69b00db01b42ea406b95c201ae2b5831080b72bdc02dc46500b7009c02dcae700b72bbc02dcae300b72b8402dc84700b706b402dc9d100b7184402dc33100b71a0402dc67f00b7173402dc3c500b70d1c02dc6a900b72bdc02dca9700b71ae402dc4d100b70ce402dc7e500b70c1c02dc38900b70ca402dca5f00b7297402dc70100b71fbc02dc05b16090196570806595de01964e8806588ba019609e80658406019612180658dd2123202dca7504e1014657080518c2201461e28051908e01464e880518d52014619c8051868209d201acae7006b2b8401ac5c7006b134401ac7eb006b0ce401acae3006b184401ac6e1006b042401ac9f10db1009e5738027835a009e57b80278672009e570802795ca009e258802780b6009e366802795da009e1798027804e00d628b80358a2200d6286803580a200d630e803590b200d63bf803589f600d629980358fbe00d60328035867200d602d80358d9a00d601380358a2200d628b803595ce00d60d680358a1a00d657b803595da00d6179803595ca00d609c803591e200d657980358fca00d62e880358a5200d604e803480cb006c032c1f700cb2ad4032cab700cb0a74032c05900cb1f94032caf300cb14a4032c1d300cb112c032c6d900cb26040b74051804e014628680518a22014628b805195ee0146576805185e6014619c805180b60146366805195ce01465728051835a0146575805182720146478805195e601463f280518ba201462948051813a00d619c8035949e00d6570803595c600d6308803590ce00d646f803588de00d60b580358fe200d62c1803593e200d609a803581fe00d63b680358db205ba013caf7004f009c01ac46515e5009e57b802795da009e179802780b6009e570802795ce009e689802795ca009e0d68027804e00d641f8035806a01461b9805180ca01460d6805195ca014602d805195ee0146576805185e601460138051806a01461b98051907e01466898051866a014647880519d76014677d805187be0146785805195c201460e48051867201465738051888e01462a280518a8601466438051836601466af8051839e01460ed8051888a014612b80519d2601465718051993a01463eb8051810601467208051884e0146160805181e60146028806b825201ae126806b877201ae391806b88aa01ae715877680cb3684032c01b00cb07dc032caf700cb0bcc032c03500cb17f4032cefb00cb12c4032c7e500cb0164032cc8700cb06cc032cd5f00cb073c032c1db00cb1114032ca4300cb01ec032cf0b00cb2b84032c1c900cb2164032cae700cb1874032c33900cb111c032c54500cb150c032cd2500cb2b8c032cc9d00cb0144032c7d700cb3904032c0f300cb04a4032c24d00cb0194035cae700d71dfc035cae100d720dc035c61d00d70ce4035c9d100d71734035ca9700d71554035c78f00d7266c035c35300d71af4035c8a10881019673f8065838a019618c806585660196335806582b601960198065826e01961d08065927a019644b80658376019675d8065941601964da8065935a01965098065872e01963f8806585ea01960de80658d7a0196450887680a3321c028cae100a32b8c028c7d700a33274028c08300a33494028ca7700a3067c028c20f00a325e4028c0a31ae900d657380358efe00d642c8035867200d6570803595de00d654b8035806a014627180518192014637c805183ee014609c8298804f009c028caf700a32b9c028c05b00a32bac028caed00a311f4028c47f00a323bc028cebb00a323c4028cefb00a30f7c028c47100a33c2c028c1b300a3357c028c1cf00a3076c028c44500a3368c028ca4300a301ec028c33900a3111c028c54500a3150c028cd2500a3344c028c02b00a33a4c028cc9d00a30a44028ce4100a303cc028c12900a30934028c3b900a31c8c028c40100a31154028ce7f00a3284c028c05100cb15ec032c20504950146570805195d6014657b805185e601465728051916601461b980519c820146571805188fa014623f805191de014675d805191e2014677d805187be014623880519e16014619c8051888e01462a280519a4a01467498051892a01461dc8051869a01461d680518e4601464938051819a014622a8051859601460518051942601464bc83e2804f2bbc013cae1004f06b4013c9d1004f2b9c013ca97004f2bdc013c5cd004f2bac013caed004f0bcc013c05b004f2b94013c8b3004f0354013c481004f0684013c7e5004f23c4013ce7d004f11c4013cf0b004f368c013c339004f04e4013c6cd004f2b8c013cc9d004f1844013c867004f060c013cebb004f033c013c43d004f2694013c7ad004f1fc4013c02700a308bc028c3d900a30f3c028c05100cb02bc032c6b700cb0844032c4b910e5016e571805b80ca016e572805b907e016e785805b95ce016e02d806b95de01ae57b806b9cfe01ae6af806b83b601ae6bb806b8e0a01ae692806b9a2601ae015806b867201ae049806b867201ae573806b80d60256032809595ee02561d5809595e60256223809595ca025602d809595de025619a80959d76025677d809595c202563eb8095907e0256785809587be025673f80959aee02566898095990e) (ReplayFast.packedGroup 6 0x2766d1809d990e02760d9809d9abe02760e7809d9a22027615a809d888a0276521809d993a02763eb809d810602762a1809d8a8e02760e2809d8632027603d809d806e0276749809d87be0276124809d888e027677d809d88fa027623f809c812f35d404bc2c7012f15ec04bc1e9012f06ec04bc93d012f0e8404bc3b1012f04dc019401595c2005604a80159a2200566438015920e0056571801595ee0056013801595ce0056016801595d600560d78015835a005617c80159b4600560d980159abe00560e78015856a005622280159486005603d8015812600561ef801586e6005602d801595e6005635c80158672005622380159df6005642380159d26005657480159aee005600a80978a22025e1f280978fca025e1638097806e025e1aa80978812025e7858097812e027e071809f846e027e351809f8b2e027e75d809f94a2027e527809f848e027e237809f8dca027e198809f8af6027e715809f9cfe027e0cb809f85de027e124809f9d36027e142809f8376027e317809f830e027e0cc8192812f009c04bcae7012f00b404bc093012f0dcc04bcae9012f144404bc355012f368c04bcc87012f06cc04bcd5f012f073c04bc095012f344404bc2b5012f111404bca43012f2b8404bc907012f016c04bc015012f35dc04bc2c7012f1f9404bcae3012f06b404bc2f9012f025c04fc319013f2b9c04fc027013f00b404fcda3013f321c04fc1b3013f357c04fc1cf013f025404fcd11013f0ad404fc07b013f111404fca43013f2b8404fc907013f016c04fc015013f00dc04fc093013f38fc04fc129013f093404fcaf7013f2bac04fc1af013f102404fcf0b013f2ba404fc339013f2bcc04fc447013f3bec04fc47d013f11fc04ec141013b3aec1dc40979c7e025e094809795c2025e42380978672025e0e280978786025e73f80978af6025e47580e4812b009c04ac4d515d9024e02d809395ce024e57980938d72024e5708093908e024e0138093805a024e5758093835a024e577809393a2024e2e68093952e024e268809385f2024e43e80939336024e08f809395da01b619c806d95e601b657b806d835e01b6071827480b7009c02dcae500b7135457640358e460ee2013caf7004f009c01ac46515e5009e01a8027804e016e570805b8616016e577805b95ce016e57b805b88ca016e0d6805b87fa016e576805b8a96016e23e805b88fe016e785805b91de016e75d805b8a8a016e573805b95c2016e77d805b8616016e577805b87be016e73f805b8672016e223805b8aa6016e0d9805b9abe016e0e7805b83b6016e222805b9a4a016e12b805b9d26016e11d805b88a6016e233805b9c82016e160805b8ca2016e124805b8772016e391805b9422016e7158900806b2bdc01ac093006b016c01ac027006b2bac01ac6eb006b2b8401acae9006b00d4036c13315c500d65748035835a00d6013803580b600d6575803580d600d61b980358a2200d6576803595ee00d617980358bfa00d66bb803583e600d61aa80358fca00d678580359df600d6575803580d600d61ef803595ce00d619c8035888e00d60d980359abe00d60e7803583b600d622280359b4200d6521803580f600d6375803595c200d630e8035908e00d669280359d2600d65718035847600d61078035842a00d6298803590be00d61fd8035956a00d655b80358daa00d601b8035806a01b62e6806d8f2601b673f806d9b1a01b6124806d8af601b6715806d832e01b6177806c81271194579406d850a01b60dd8406806b2b8c01acae7006b1ae401acae1006b211c01acaf7006b0ce401ac4d1006b00d4036c69900db1a6c036c5d500db165c036c2bd00db2974036c2bf00db1ed4036c14b00db1fbc036c78b08dd01ae573806b95c201ae423806b95de01ae1a1806b93a201ae2e680b680b72bdc02dc09500b72bdc02dcaed00b70bcc02dcae900b7016c035c93700d73bec035c20500d72b9c035c51100d70dcc035c35500d70ce4035c7e500d70f7c035c02700d7111c035cd5f00d7321c035c1db00d735dc035c70500d7154c035c1b300d7073c035c44500d73494035c25700d706b4035ce9300d72b84035cae300d73274035c23b00d7083c035c7d700d710c4035c2c100d701ac036c5cd00db171c036ce7f00db07cc036c47d00db11fc036cf0b00db23bc036cebb00db024c036cae100db1844036caf700db0bcc036c3df00db211c036ce9300db000c036c56b00db1d84036c10100db38ac036c2b900d9024e34c80938d36024e715809385c2024a04ac46515e501b6170806d94ee01b6124806d85de01b618c83b880d7321c035c1b300d7357c035c1cf00d7076c035c44500d7095c035c02700d7154c035cd2500d708ec035c43100d70b04035cae100d706b4035cae300d71844035c7d700d735dc035c20f00d73274035caf700d72bb4035c2f300d72ba4035c05b00d724dc035cefb00d70814035cae700d71444035c37300d70d54035c33900d71f94035c3df00d71ae4035c44700d71c14035c84700d73a4c035c06b00db00d4036c69900db1a6c036c5d500db38ac036c8a300db0af4036c2e100db3c2c036c47d00db11fc036c8ef00db3aec036c9c900db01b404ace7f01270924049c3b901271c8c049c2ef012729dc049c209012727d4049c9411a2101b6570806d908e)) (q (ReplayFast.packedGroup 6 0xe3828003841e000e16b80038582000e0298003802a000e571800395ee000e579800395c2000e5748003840a000e17e80038342000e258800388e2000e785800385e6000e19c8003888e000e77d800380a2000e73f800380be000e5738003800602960c580a58516029642f80a5860a029671580a59b46029612d80a5819e029617080a585a2029613780a59d76029617780a585b6029615c80a58af602960cb80a587aa029614280a587760ee204ec423013b1a6404ec16b013b229c04ec34f013b0274052caf7014b0a5c052c4c5014b0bcc052c1a1014b0374052c415014b0dec052c0cf014b0a84052c411014b13ac052c4370319027675d809d8a8a0276028809d9cfe027602f809d95ce027657b809d9c5602762dd809d85c202764fa809d94ee0276177809d808e02761dc809d8f060276505809d8eee3902036ca4f01690196142806587760ee2029c05f00a72bdc029c1dd00a72bc4029c0ed00a703ac230405195f201466438051836601466af8051839e014664e805195c2014657180518fae01460298051888a014612b805195ce014605280519c560146325805180ca01463088051878a014619c805193a20146334805187a201464238051802a0146488805195ee01464f580518a8201462e68051813a014657980519df6014654b80518616014627e805195d201466bb805183e60146785805180a201b6052806d95c201b602f806d80ca01b657b806d93a201b6571806d813a01b6579806d8c2201b6573806d878a01b619c806d8cd201b634c806d952e01b6377806d95da01b63f2806d8d3602b2028cebb00a3113c028c8fd00a3290c028c2e100a32bb4028c54500a301b4028c05101633494058c12301633444058c1a701630f84058c2db01630f54058c1a501630dc4058c3b901631e0c058c2f70c0902b641380ad857a0bc2052cae1014b0054052c065014b2444052caf7014b2744052cae3014b1844052cae7014b1734052c339014b2b94052c1a1014b0274052caf3014b2bb4052c471014b08a4052c379014b0804052c7e5014b0af4052c6d1014b25b4052c2a9014b25bc052c313014b11bc052c18b014b266c052c555119502762328af680cb2be4032c05f00cb2bdc032caf100cb0bec032c1b900cb251c032c0ed08c1017e57c805f95ee017e032805f835e017e571805f95de017e573805f802a017e570805f813a017e4e8805f9222017e308805f8afe017e576805f8992017e232805f95e6017e54b805f8c8a017e26a805f80be029657280a58fca0daa04ec09d15e101ae577806b802a01ae570806b88de01aa04ecaf7013b019404ec1af013b2b8c04ecaef013b2b9c04ec015013b0ce404eca55013b2bb404ec237013b03a41f2406595f2019657b806580ca02762328af280d7142404e406595f2019600a806595de01962a0806595c2019657380659c5601966438065836601966af8065839e019657180658fae019664e806580a60196222806584ae01963258065814a01965728065861601966928065847601962a980658862019617080659cfa01966888065833e01961778065808e01962e68065908e019654b80658d72019626880659aee01960588065922201961a1806580ca01ae03580ad81f602b66d180ad8a7a02b60f180ad832e02b630480ad8f0602b60b980ad858602b645180ac8163102c57640ad867202b622380ad9e1602b633580ad82b602b601980ad826e02b61d080ad927a02b64768efa814b2be4052caed014b2bdc052c297014b2bbc052cae7014b2a5c052c015014b2b8c052cae1014b1734052c8f1014b0294056c9d1015b2444056c05101a902962058aec813f25cc18f409d86260c7a00ac01515f1025e75380979d52025e255809781ee025e29a8097931a025e4c3809794de03d204acc87012b327404ac2c707c1024e570809393a20fe203dce9300f7240403dca1100f70e5403dc62f00f719ac03dc15b00f7090403dc13700f70e8403dc93d00f7225c03dc72300f705a403dc75b00f70fac03dce9b00f7043403dc3f71415016e508805b9c562402016cebb0289009e05680278166009e05880278c4e009e004825e802b2bdc00ac465002b2b9c00ac027002b00b400acaeb002b005402dc20500b72ba402dc54300b7368c02dcd7500b7025402dcd1100b7357c02dc2c700b715ec02dcae100b7016c03dcaf300f7211c03dc20700f70a8c03dce7f00f73a4c03dc09300f70f7c03dc1b300f7073c03dc2b500f701ec04bc445012f290c04bc025012f00dc04bc249012f0ce404bc447012f3bec04bc1c5012f07a404bc319012f06ec04bc2b3012f066404bc409012f3c2c04bc93d012f0e8404bc3b1012f04dc019401595ce00560138015805a00566d18015990e00560d980159abe00560e78015812a00566888015856a005603d8015888a00565218015993a0056570801595c600563eb80158106005600a80978a86025e2a38097806e025e74980978126025e1ef809795e6025e02d80978616025e73f80978492025e19c8097888e025e77d8097838a025e18c80978566025e20480979e16025e3358097812e027657b809d95ce0276013809d805a0276575809d86720276579809d81260276570809d802a02760d7809d95c6027602d809d812a0276204809d9e160276185809d9cfe) (q (ReplayFast.packedGroup 6 0x11fc02dc46300b73bec02dce2b00b7087402dcda300b73aec02dcaf100b7349402dc06700b7026c02dcd1100b7074402dc07f00b70b3c02dc0bf00b7150402dce4100b7194402dcae300b7327402dc5e500b71da402dca2900b70bb402dca4300b7016c05ac047016b025405ac783016b02d450540bf801a02fe69280bf95f202fe23e80bf88fe02fe23180bf80ce02fe04d80bf9a2202fe0e880bf80fe02fe16780bf95da02fe2a280bf88e202fe57a80bf95de02fe3f280bf88ca02fe57980bf952e02fe1d180bf80da02fe2a980bf9cfa02fe77d80bf9c5602fe10e80bf9b4602fe75d80bf95e202fe74980bf95c602fe43380bf8f1e02fe3b480bf993a02fe72080bf945202fe32880bf85da02fe52180bf80b602fe1ca80bf812a02fe39180bf815a02fe08580bf8a0e02fe36a80bf991202fe1a186e8816f2b9405bc263016f010c05bc4b1016f068405bc0d1016f0d8c05bc823016f0cec05bc6bb016f0c0405bc649016f081c05bc16d016f04e405bc593016f0c1c05bc751016f1dcc05bc1250ed502d63bb80b58a0e02d60988c8880cf2be4033c47100cf2bd4033c067016b295457140679aea019e57680678a8a019e57c806788e2019e57a806795de019e3f2806788ca019e5798067952e019e1d18067801a019e03680678a86019e73e806788fa019e23f806788c6019e77d80679c56019e10e80679b46019e75d80679a4a019e749806780ce02d668880b583a202d603f80b5859e02d612280b5948602d617080b59c8202d648080b5942202d61ca80b5812a02d605680b58a8e02d66af870481670034059cd1101670744059c07f0167154c059cd250167045c059ca29193902c615e80ee80cf2ba4033c00d00cf1b34033c2f300cf098c033c1a100cf019c058c13901630cec058c16b01632b8c058c58306a102b673e80ad85de02b63bb80ad9cfa02b60b481aa803f014400f401d85da007602b801d803a02b63a28520814b1abc4bc405180a202963a283e6813b357c382409595ea02567858095888e0ee2032c54700c9009618180259b4600962a38025804a02562ff805e80cf2ba4033c1a100cf098c033c5ff00cf0cec033c20700cf107c571402785c2009a032c777006b0ddc01ac4550069017e181805f9a4a017e572805f9a22017e2a9805f94520f9a006c00d15f1014e3c1805387e605e2028cc9d00a3032c028c1e115c5000e0018af880971ddc720400395ee000e232800380a6000e57380038006012e57b804b88e2012e3f2804b95e6012e570804b95c6012e308804b802a012e4f5804b8672012e552804b8d9a012e033804b90ce012e12a804b947a012e442804b8b06012e3998232804f0924013c2ef0069000e64380038366000e6af8003839e000e00180279a22009e15a8027888a009e12b80279aee009e3828027858e009e16b80278582009e570802780a6009e57180278c22009e3eb8027993a009e02f802795ce009e57b802795ca009e0ef8027908e009e574802788fe009e23e802795da009e17980279df6009e579802780a2009e73f8027802a009e19c80278aa6009e715802785c2009e013804b835e012e0c8804b8936012e692804b8412012e177804b85b6012e025806591de017a025cebb0097012c032c09500cb14f4032cda300cb362c032cd8d00cb27cc032c4c100cb036c032c7ed00cb07ec032c35700cb24b4032c33f00cb179c032c16f00cb297c495404b8672012e223804b95ee012e238804b9e16012e028804b9cfe012e715804b8096017a013caf3004f0ce4013c02700cb2b84032c01500cb014c032cae300cb1844032c9eb00cb0954032c69900cb000c032cae700cb017c032caf700cb2b94032c1df00cb2ba4032c7e500cb2bb4032c065013b349404ec0e3013b165c04ec47b13910196576806595ee0196238806580060196572806580be0196013806595c2019600a806595c601966af80659aee019664380659a22019615a80658e0a01960d98065839e01962228065858e019616b806584ae0196160806595e60196715806585c2019619c80658aa601963eb8065993a019678580658a8a019622380659df6019602880659cfe0196104806585de019616d806580ca027657b809d88fe027623e809d95da0276477805e80cb3aec032c04b00cb14f4032c0fb00cb108c032c04700cb0ee4032c78300cb282c032c7771c81012e0cb804b87aa0192013c003004f2b84013c053004f2b8c013c611004f2b9c013caf7004f2b94013c1df004f211c013c7e5004f2bb4013c0bf004f0304013c56b004f08ac013c9d5004f2734013cae3004f2b84013c67d004f2b94013c56b004f211c013caf7004f0bcc013caf3004f0054013c339004f1d84013c0f1004f0cfc013c18b004f0404013c04b004f2974013c86d004f215c16940039abe000e6bb800395da000e26a800383b6000e38280038366000e0e78003888a000e5748003840a000e57b80038342000e179800381ba000e14b8003898a000e01380038fca000e5798003802a000e13d800386f2000e570800380a6000e17e800388e2000e78580038672000e22380039df6000e02f800384ae000e5718003841e000e4f5800385ae000e12a80038582000e04e80038366000e6af8003839e000e576800389aa000e0ed8003888a000e12b80039aee) (ReplayFast.packedGroup 6 0x3a4c01dc54500771ae401dc6eb0077154c01dce7d007709b401dcebb00772bc401dcd250077390401dc6510077026c01dc6b9007720d401dc00d00771bac01dca9700772be401dcaf70077216401dc03b014301b4050c71901430c1c0b5409b860e026e571809b90be026e138809b8072026e2a8809b8ed2026e085809b8b96026e124809b812a026e391809b9422026e480809b993a026e181809b81c2026e3fb809b8862026e400809b9912026e1a1809b93a2026e237809b8172026e0d185bc81231ae4048c83501231bac048ca9701232bdc048c859012300ec048c06d01230c1c048c16b01231e6410d408395f2020e2388af680cb2be4032caf700cb1194579400795f2001e57b800788e2001e57a8007800e019652a8ae2800f2ba4003c543000f35d4003c00d000f3494003c065000f2b94003cd11000f0744003c07f000f0b3c003c0df000f2bc4003caf9000f0094003c083000f2bdc003caf5000f0284003c427000f20d4003caef000f2a5c003c6b9000f00ec003c06d000f0f34003c26d000f3904003c651000f1bac003c859000f1dfc003ce7d000f3aec003ce93000f0244003cefb000f026c003ce2b000f1b24003c901000f2ad4003cab7000f2844003c0a5000f1b34003c859000f025c003c10b000f0c8c003c759000d02961ca80a58e460252050cae5014301b4050c83501432bbc050ca9701431ae4050c03b01431bac050c8590143017c050cc9f01431b54050c30702d5026e572809b952e026e41a809b8dd6026e319809b8c62026e34f809b8746026e0b5809b8f32026e1b0830e81232be4048c46515ed020e579808395f2020e2328af680cb2bdc032c06501072be4041caef010701f4041c47115e901f6578807d95d201f6571807d8f1e01f654b807d95f201f6006807d804a01f642c807d8efe01f6576807d8d9a01f60bd807d883e01f6179807d91e201f609c807d8fca01f6081807d82ba01f6448807d910201f603e80838dd6020e1d1855080fb12c403ec04300fb098c03ec00d00fb1f6403ec48f00fb05b403ec3070141019657c806588ca2bca012c02515ed016e10f811a804f3274013cd5f004f009c2a340398ec221aa00bcd77002f2ba400bcd25002f2b9400bcd11002f017c00bca29002d009e1b68027814a020a012caf9004b11f4012c47f004b009c012c02500732ba401cc4630073026c01ccae50073077c01ccaed00730bcc01ccaf9007311f401cc47f0073118c01cc09b00732b9401cc2050073098401cc42d007311c401ccaf500730dd401cc9c90073118401cc1b5007311ec01cc4ed007313ac01cc03900b70d9402dc28900b715f402dc32500b702c40fd40358a8a00d610e803585c200d616d80359d2600d61ef8035806a016e3bb8e40804b2bb4012c2f3004b009c012caf9004b01f4012caed004b1514012caf9004b11c4012caf5004b0034012c543004b009c012c465004b2bcc012c447004b3c2c012c47d004b11fc012c463004b3bec012ce2b004b0874012cda3004b3aec012caf1004b3494012c553004b3904012c651004b009402dc09b00b7344402dc1d100b701fc02dc2cf00b72b8c02dcc9d00b728a402dc2ed00b7290c02dc90100b7019402dc9eb00b72be402dc47d00b711fc02dcae300b7179402dc46500b72bcc02dc47100b72bd402dc6cd00b71f9402dcaa500b7221402dc86700b7081402dc06d00b710b402dc46300b70dcc02dc37500b7144402dc08700b70d5402dc46100b706d402dc59300b700e402dc3ff00b71a1c02dc56100b709a402dc68900b50196749806587be01961fa8064804b38ac012c21d004b2bb4012c545004b0034012caf9004b11f4012c47f004b11c4012c465004b2bcc012c027004b3904012c651004b150c012caf5004b111c012cf0b004b118c012cefb004b368c012cebb004b3494012cd75004b2b8c012cc9d004b2954012c0e1004b0094048ce9301230914048c77701230f7c048ca430123240401a407d95ca01f6021807d834201f6068807d845201f61d285be80b7024408c402795da009e2a280279c56009e10e80279b46009e02d8027801a009e692802795f2009e23e802788fe009e231802795d2009e04d80279a22009e0e8802795ca009e2a98027814e009e16780278fee009e521802785c2009e238802795de009e232802795e6009e73e80279df6009e75d8027804e01f62a0807d816601f6177807d808e01f604a807d8f0601f6505807d8eee3902013caf9004f016c013cae9004f3a4c013ce2b004f0874013cda3004f0034013cd25004f11f4013c47f004f118c013c09b004f3444013c1d1004f2b94013c553004f029c013c2cf004f1fdc013ca43004f0b84013c471004f2bd4013caef004f1f94013c465004f2bcc013ca97004f0e8c013cd77004f39f4013c447004f3c2c013cefb004f3aec013cc9d004f28a4013c117004f0bbc013c02700fb0e5403ec3eb00fb025403ec6e500fb05a403ece9b00fb065c03ec57b00fb357c50f406780fa075202dcaf900b7119402dcaf300b72bbc02dca9700b711c402dcaf500b711f402dc47f00b7118c02dc00d00b71b3402dc0b700b72bb402dc54500b72be402dc47100b72bd402dcaef00b71f9402dc46500b72bcc02dca9700b70e8c02dc00d00b701b402dc55300b739f402dc47d00b7))))) (q (q (q (ReplayFast.packedGroup 6 0xd6045803583ca00d602d82de805f2be4017c087005f164c017c493005f041c017c969005f259c017c699051900a600680299a4a00a664e802981c200a6181802995c600a601280298dd600a657a802990be00a636a802995f200a6003802995ee00a60ef8029906a00a62a98029807a00a6102802995da00a61798029807200a62238029801200a678580299d7600a61b98029805e00a62888029939200a61ba80298fca00a60438029855a00a677d8029841a00a61aa802993d200a66af802989d600a62c98029810a00a6014803593ea00d602f80359a2200d6514803588a600d623380359c5600d601a806594ee019650f80659aee01963bf806591520196096839a80bf0dcc02fc20500bf2bdc02fc2f300bf098c02fc22900bf037402fc25d00bf0cf402fc3a903f900f6006803d800e00f6571803d95ea00f657b803d95da00f601c803d8a8a00f6136803d9d7600f6692803d95d200f66ba803d94aa00f62a1803d9d2600f61ef803d805e00f677d803d807a017e012805f800e017e006805f95c6017e57a805f94aa017e017805f9df6017e1ef805f9d26017e574805f8d9a017e2a1805f83ce017e6ba805f95ee017e576805f85e6017e01c805f8a8a017e57c805f90be017e136805f9d76017e692805f8dd6017e0ef805f8daa017e036805f8d32017e0b5805f9c82017e328805f993a017e070805f848a017e3f2805f860e017e73f805f8492017e04a805f8632017e508805f80be019609c8065884a019609f80658e1a012202fc05f00cb109c032ce2b120100f6572803d993a00f603e803d860600f6070803d9cfe00f6122803d813a00f6213803d9c8200f6079803d849200f604a803d863200f6508803d9c56240201ccaf3005f2be4017c46515ed001e57c800795ee001e23880078072001e5728007800e00be1bc802f84522bb2003caf5000f0034003c025000f2bdc003caf9000f00e4003cae5000f2b8c003c85f000f2bc4003c62b000f12c4003c043000f0684003c263000f0704003c16d000f2bbc003c065000f2a5c003c7e5000f1194003c47d000f11fc003c307000f118c003caed000f08a4003c007005f2444017c9eb005f036c017c96d005f0804017c2bd005f07c4017c5d5005f099c017c973005f239c017c1c7005f055c017c14f089d001e006800795e2001e012800795ee001e03280078072001e57280078086001e25880078342001e131800780d2001e2478007800e00be57c802f95c600be57a802f8fca00be232802f95de00be0e0802f82da00be183802f95da00be01d802f845200be179802f82f600be42f802f8c5600be54b802f840a00be288802f807a00be006802f95e200be57c802f804a00be577802f80ca00be57b802f807200be572802f808600be131802f891e00be258802f834200be0e0802f82da00be57a802f860e00be576802f8a8a00be136802f95c600be114802f9c8200be328802f9d2600be034802f8fca00be232802f807600be77d802f82f600be64e802f9a2600be54b802f9cfa00be75d802f8df200be0d1802f805e019e15e8067847e019e44080679912019e41280678a42019e1248067854e019e04a80678e46019e50880679c56240201ec091007b05f401ec5cb007b0b6401ec671007b035401ec1c3007b068c01ec175007b04ec01ec589007b118401ec181007b0c3401ec107007b02a401ec227007b00f4033c3b300cd02463b580918ea6024613989bc807705ec01dc85f00772bbc01dca9700771b3401dc78f0077040c01dc2510077068c01dc15d0077224401dc881007705ac01dc17d0077210408e403995f200e657b803988e200e600680399a4a00e657c803995da00e601c803b86f200ee114803b9a2200ee0e8803b80fe00ee167803b95ee00ee214803b9df600ee577803b807602462a080918a8a0246012809180ca024635c80918aa6024673e809184da024675d809195e2024657a80918122026e715809b9c82026e3fb809b8ca2026e3f2809b860e026e571809b993a026e315809b90be026e514809b8862026e480809b9422026e023809b812a026e3c1809b9416026e3bb809b8106026e357809b84fe026e64481a881071bac041c85f01071b54041c17b01071a64041c79901070204041c2dd061900e657b803995f200e62388039804a00e601c808390be2b8a01cc00d0073019401cc03b00731f9401cc96d00732bdc01ccaf900732bbc01cc6b900730c1c01cc02500732bd401cc17b00732bc401cc91100731bac01ccae3007318ac01cc9eb007300e4041c55101070c4c041c5cb0107041c041c33705b900ee576803b8a8a00ee012803b95ee00ee179803b80ca00ee35c803b906a00ee006803b8dd600ee577803b952e00ee57c803b9cfa00ee136803b9d7600ee692803b9d2600ee1d5803b9df600ee041803b95ea00ee715803b8076026e09c809b9c82026e688809b8ca2026e0e8809b80fe026e167809b8122026e6bb809b8fee026e3f2809b860e026e571809b90be026e36a809b909e026e64e809b80be026e213809b9202026e508809b872a026e04a809b8e46026e085809b942e026e2d2809b9102026e1ae809b8966254a01dcaf70077009401dcaed00770eac01dcaef0077020c01dcaf5007738ac01dc0650077003401dc17b00773bec01dcaf90077) (ReplayFast.packedGroup 6 0x9e2df802786b2009e15d802795e6009e22380278f0a009e15b80279df6009e08780278962009e2a280279cfe009e13680279c56009e6d08027807a009e75d8027804e016e37d805b8946016e262805b9c82016e328805b87be016e156805b9abe016e521805b9202016e508805b808e016e317805b8cd6016e0ad805b8066016e09b805b8742016e49e805b912e016e3c1805b9416016e3bb805b800a016e1b6805b801a07fa013caef004f2bb4013c039004f2b94013c2f3004f010c013c5bf004f1e14013c2b7004f001c013caeb004f0044013cae3004f217c013c42d004f00d4013caf9004f3274013c303004f3494013c0e1004f344c013ca29004f11fc013c03d004f3aec013c02f004f2ad4013c83f004f3c2c013c0db004f27ac013c62b004f0aec013caf3004f111c013c53f004f12c4013c009004f3bec013c10f004f1514013ce7f004f09b4013ce2b004f3684013c099004f19e4013c26f004f3224013c01d004f290c013c2e1004f00fc013c08b004f082c013c2df004f0444013c00d004f00c4013ce41004f2404013ca11004f012c013c50b004f1254013cd5f004f0e74013cea7004f011c013c62f004f19ac013c15b004f00cc013c137004f0e84013c93d004f225c013c783004f282c013c777004f088c013c879004d013e508804f9416013e1dd804f850a0512009c00700272bac009cae3002718ac009c35b002710b4009c9b9002726d4009c4f30027205c009c0610027110c009c32f00270a94009c1eb00270224009c16500271904009404b95ca012e179804b8086012e2df804b86b6012e258804b885a012e0b2804b832a012e332804b82be012e03a804b80e6012e038804b88b6012e0df804b80c608b201fc26f007f001c01fcaeb007f004401fcae3007f217c01fcae5007f0bcc01fc043007f16fc01fc35f007f1e1401fc2b7007f0af401fc2bb007f2bcc01fc4b1007f10b401fc19d007f022401fc5c3007f15b401fc379007f05f401fc161007f024401fc1c7007f0e6401fc8a7007f16e401fc957051900f6258803d808600f6179803d800e00f6575803d89e600f6197803d811200f6251803d8d2600f60c88098805f001c017caeb005f2bbc017c42d005f2bb4017c2f3005f00d4017caf9005f00e4017cae5005f2b8c017c011005f3274017c303005f3494017cd13005f28a4017c47f005f1f94017c83f005f036c017c9eb005f18ac017c043005f16fc017c359005f0aec017caf3005f111c017c785005f0adc017cefb005f043c017c019005f12c4017c545005f39fc017c26d005f38ac017cda1005f0fc4017c6fb005f0164017c4a3005f1314017c32f005f13cc017ce41005f3aec017c651005f00f4017c207005f1dfc017c00d005f063c017c8c3005f07fc017ca43005f09ac017c117005f2034017c2ef005f1ddc017c219005f011c017c62f005d00f6003803d95d600f637d803d95c600f642f803d95ca00f6021803d885a00f62a6803d8ab200f60f7803d907200f6055803d82fa00f60b0803d838e00f6345803d8e72183201cc00700732bac01cc01100730ff401ccd7700732bbc01cc42d00732bb401cc2f3007300d401ccaf9007320d401cc6eb0073151401cce7f007309b401cce2b0073349401ccda10073234c01ccaf300733bec01cc447007305ec01cc039007b010c01ec019007b1e1401ec53f007b043c01ec5bf007b08e401ec2bd007b0adc01ec7e5007b11fc01ec471007b3c2c01ecae3007b327401ec85f007b085401ec221007b0c0c01ec0e1007b1b5401ec207007b07b401ec05d007b003401eca43007b390401ec2e1007b240401eca11007b011c01ec03d007f001c01fcaeb007f20d401fcae3007f085401fc789007f1bac01fc3f1007f18ac01fc35b007f10b401fc9b9007f13cc01fc061007f110c01fc32f007f1bb401fc1eb007f022401fc165002500f675d803d8c5e00f6335803d82b600f6019803d826e00f61d0803d927a00f644b803d8f0600f61ee8a0a8073001c01ccaeb007300d401cc01100732bbc01ccaed0073234c01ccaf30073111c01ccefb00730ff401ccaf90073151401cce7f007309b401cce2b0073349401ccda10073344401cc1d1007301fc01cc2cf0073100c01cca4300730b8401cc47100733c2c01ccc9d0073005c01cc2ef007300e401ec47f007b11f409540399d7600e61ef8039808e00e631780398cd600e60ad8039806600e609b8039874200e649e8039912e00e63c180398096282a01acaf5006b11c457c402f95f200be73f802f95de00be238802f9e1600be1e6802f8cd600be505802f82b600be14283b48053284c014c5451415001e5768007800e00a606c8af8804b2bcc012cae5004b030c012c0c7004b1f94041400d850e2be2004c9170013094c004c03f0471001e57b8007800e00262388af8800f2be4003caf7000f2b8c003c00700130094004caf100132bb4004c009001b00f4006c205001b00d4006c03d001b2bd4006c025001b0034014caf10053001c014cae300532bdc014c0390053217c014c62b00531bac014c6d5005300a4017c9eb005d00d65728035809e00d60d08035806a016e4e4805b810e016e275805e806b002401acaf7006b10b401ac263006b010c01ac229006b00d402dc04300b70bcc02dc64900b70ccc2df403588c2)) (q (ReplayFast.packedGroup 6 0xd63288e40804b007c012c009004b001c012caeb004b2bcc012caf9004b2a5c012c911004b2bb4012c2f3004b0034012c011004b1ae4012cae3004b009401ac043006b12c401ac7e5006b0c1c01ac083006b172c04f402595d60096375802595c6009642f80258daa00964f5802595e6009635c802595f200960bd8025922200960128035862600d63f28035860e00d604180358b9600d62ed8035866e00d624885ea806307dc644402d81c200b6749802d9cfa00b602b802d948600b6170802d920200b6184802d872a00b6317802d8cd600b60ad802d806600b609b802d874200b649e802d912e00b600c802d8e4600b60fa8506804f357c03d401f95ee007e57a801f88e22be200cce930159003657b800d95da0036004800d85e60036013800d8f0a00361d6800d95f200360068019840e00662888494801b2be4006c007001b2bac006cae3001b18ac006c85f001b0024006caed001b0bcc006c027001b1e14006c3ad001b21a4006c035001b0264006c26f001b00e4006c027001b010c006cae3001b001c006caeb001b00d4006c679001b10b4006c009001b2bb4006c2f3001b1e14006c3af001b217c006c099001b09bc006c111001b044c006c3ad001b007c006c2bb001b0064006c5bf001b2be4006c02d001b2adc006cab5001b18ac006c869001b043c006c9eb001b00fc006c20b001b00c4006c00d00971254025c50b009500e62888039850200e605185c2806b2bb401ac027006b0bcc01ac785006b002401ac01f006b0aec01ac42d006b006401ac043006b16fc01acaf9006b00b401ac007006b2bac01acae3006b217c01ac2bd006b2bcc01aca97006b1f9401ac881006b2adc01acab5006b18ac01ac39f006b05ec01ac35f006b12c401ac6fb006b1be401ac059006b128c01ac1a3006b0cac01ac32f006b248401ac9eb006b17ac01ac08d006b22b401ac999006b041401aca57006b071c01ac7b9006b0d3c01ac0af07b500b6003802d95d600b6571802d8c5600b642f802d90d200b6087802d95e600b60bd802d952e00b61d7802d857a00b6258802d808600b6216802d862e00b62d8802d83de00b6155802d8c2a00b641c802d8ada00b6088802d901a00b60e0802d815600b6026802d80ea00b60b6802d82fa00b61a5802d853600b606d802d93d600b62f5802d838e0fb2013c01f004f2bb4013c545004f0024013c007004f2bac013c26d004f38ac013c011004f3494013cda1004f2b94013cd11004f0ff4013c553004f1bac013c1d1004f35dc013c0a7004f0b3c013c403004f290c013c2e1004f2be4013c1df004f2b8c013cc9d004f217c013c6d5004f005c013ca29004f0b6c013c8d3004f07cc013caf3004f3bec013cf0b004f111c013c3df004f357c013c47d004f11fc013c307004f287c013c12b004f213c013c57b004f3aec013c3d5004f0694013c2eb004f18bc013c66b004f056c013c033004f04dc013c3a1004f24f4013c897004f1e0c013c2f70c09007e57a801f88e22be2004c00915ed004e6bb801e80132bb4004caef001322ec004c03500132bb4004c2f300132bbc004c42d001339fc004c00700132bac004c26d001338ac004c01100133494004cda10013004c004ce9300130f7c004c02700130aec004c785001314fc004caf300133bec004c2b70013111c004caf900131444004cd5f0013028c004c29300130434004cc9d00130c0c004c4450013290c004c2e100130924004c039001338ac004c00700132bac004c26d00133684004c01100133494004caef0013357c004c29300132bb4004c02700130bcc004c78500133274004c30300131114004ca4300130b84004caf9001300d4004c2bb00132bcc004c44700130adc004c42d001314fc004c4b100130024016cefb005b1514016ce7f005b0ff4016cd77005b20fc016c705005b11fc016cf0b005b151c016c12b005b0b6c016cebb005900e66898039945200e61b6803985de00e618c8039856600be57c802f907e00be785802f8cd600be0ad802f806600be09b802f874200be49e802f912e00be75d802f801e04aa016c3c7009d009e57780278026009e1ef80279d26009e01a802795da009e73f8027800e009e575802784da009e71580278022009e69280279b42009e57280279a22009e2a9802787fa009e0e88027814e009e0c780279486009e17080278492009e57c8027993a009e00b802785de009e469802783e6009e23e802788fe009e18c802795e6009e77d80279e16009e0958027888e00b2009c00700272bac009c01100273494009c03900273274009c30300272bb4009cae500270bcc009caef0027010c009c5bf002700d4009c2bb00272bcc009c17b0027111c009c78500270adc009c2bd002710b4009c53f002712c4009c00900273bec009caf90027043c009c545002739fc009c26d002738ac009cda1002720fc009cf0b00271f94009c47f002700bc009c0270027081c009c77f00271e24009c00d002735dc009c18f0027290c009ce4100270b84009c9010027004c02dcebb00b7013c02dc77700b7151c02dcd5f0e09009e003802795d6009e577802795da009e1798027806a009e57c80278072009e572802795c6009e0088027993a009e18180279a4a009e07080279a26009e514802788fe009e41f80279e16009e42f80278086) (q (ReplayFast.packedGroup 6 0x6e1fe801b95ca006e021801b8b76006e2df801b8f0a006e1ac801b86b6006a01dc03d00772b8c01dcaeb00771dfc01dc60b00771e3c01dc69f007718ac01dc859007716c401dc3fd00772b9401dcaf7007712c401dc2ab007715b401dc3f100770bcc01dc05900770a7401dc307007500f614e8af2806338ac018c00700632bac018c26d00633684018c00900630044018cd2500633274018c0e100630914018ca4300630b84018c01f00632b8c018ca5500633a4c018cae900630ff4018caed00632bdc018c2f300632b94018c04300631514018c85900631dfc018caef006339fc018c2bb006316fc018c78500630f7c018c24900632bcc018cefb00630adc018c447006320fc018cf0b0063009c018c03d00633aec018c62f006319ac018c15b006300cc018c13700630e84018c93d0063225c018c31900632844018c9011c81009e23f8af68037001c00dcaeb00370ff400dcae50037043c00dc42d003712c400dc0430037216400dc77f0037006c013c2ab004f07bc013c80d004f02ac013c08f004f0444013c15f004f0134013c503053500965728025922a0fa200fcaf9003f20fc57a40178cd6003e49e800d82b600fa004caf700132be4004c009001b2bc4006c2fb001b1074006c387001b034c006c0d708c1002657b8009801200362328af880130024006c00d001f007c007caed001f0094007cae3001f3274007caf9001f005c007c4b1001f001c007caeb001f0044007cd25001f0384007c303001f2bcc007c447001f05ec007ca97001f3bec007ce93001f0bcc007c545001f39f4007c26d001f38ac007cda1001f20fc007cf0b001f009c007cab5001f2adc007c00f00633aec018c031008b1bec022c6f9008b1bac022c4a3008b068c022cd13008b11f4022c201008b28a4022c2bd008b08fc022cc89008b0074022ca43008b0b84022ce41008b2404022c02d008b2844022c171008b32d4022ccb3008b18bc022c163008b1a3c022c1d7005d00c6003803195d600c60138031956a00c65768031801200c60068031803e00c6012803195c600c664e8031802e00c63158031802200c642f803195e600c60bd80318062011648c8045923601160d18045934201164d780458b1201161528045820e011618680458aba0116385804581fe01163208045808a012e3f2804b8a26012e17f804b94d6012e0a482828063003c018cebb0063001c018caeb0063009c018cab700632ad4018caed00630024018c00d0063007c018c02500632b8c018cc9d00632be4018c01700630bcc018c83f00633c2c018c4b10063010c018c01100633494018c0e100630c0c018c62b0063217c018caf30063111c018ca9700633bec018ce9300631514018ce7d006309b4018ce2b00633684018c03100972be4025caeb0097217c025caf300973684025c3fd00971b54025c6b90097100c025cd7700970c1c025ca430097213c025c2e100970064025c5470097357c38240319a2600c623e80318062012e521804b85c2012e02d804b8096017e2db805f9c82017e417805f9202017e04b805f9422017e0b8805f8e46017e317802e80b72be402dc83f00b73c2c02dc2e10031012e003804b95d6012e008804b9a4a012e64e804b9a26012e514804b956e012e55a804b8606012e6d0804b822e012e009804b9a6e012e69c804b9912012e3b7804b8eea012e2e6804b93a2012e18f804b827a012e2a788768063001c018caeb00630044018cd2500633274018ca2900630384018c30300632b8c018c18f006300c400e400f801a003e00f800f95da003e012800f993a003e00b800f85e6003e037800f887a003e007804b80ee13ca013caed004f0024013c00d004f007c013c025004f2b8c013cc9d004f2be4013c017004f0bcc013c83f004f3c2c013c4b1004f001c013caeb004f0044013cd25004f0384013c303004f18ac013caf3004f111c013c17b004f2a5c013cefb004f1514013ce7d004f09b4013ce2b004f3684013c3f1004f0c5c013c6fb004f1bac013c1a3004f128c013cd13004f11f4013c47f004f0804013ca29004f04ac013c2bd004f3aec013c23f004f3224013c01d004f290c013c2e1004f3904013401795f2005e003801795d6005e00880179a4a005e07080178606005e13680179c56005e6d0801795ca005e1fe80178806005e00b804b88fa012e23f804b88e2012e521804b8256012e785804b85c2012e75d801995e6006622380199df6006674980199cfa00661778019872a006631780198cd600660ad80198066006609b80198742006649e8019912e00667208018807f0e8401fc13700650096012803f88ca2be2012c025007f344c01fc01f007f002401fc007007f2bac01fcaf3007f2be401fc447007f004401fca97007f3bec01fc541007f2bb401fc545007f003401fce7d007f09b401fce2b007f349401fcda1007f327401fc303007f28a401fc035007f390401fc47d007f11fc01fc12b007f3aec01fc039007f063c01fca43007f240401fca11007f011c01fc62f007f00bc01fc783007f282c01fc777007f045c01fc013007f1d1401fc747007f322401fc5cd007f0c4c4a4403995c600e63158039846200e63bf8039859200e629582248027001c009caeb00270044009cd250027344c009cc9d002728a4009c30300272b94009cda10025) (ReplayFast.packedGroup 6 0x22b402a401d95c20076575801d95ca0076375801d8fa60076423801d8b4a0076193801d89de007600a801d8672007634c801d8fca00760b5801d80920076447801d85620076397801d8e52183200dcebb009d006657b801988ca2bca00bc015002f188419c401395e6004e77d80138eca005a008cae30023217c008c49100231624008c9690023259c008c3bf051900261428008801f3494007cda1001f06f4007c57b001f344c007c3ef00450026304800585660012003ca9d0809000657c8001853a0006000800786e6001e577800795e6001e54b80079df6001e009800795ee001e1c680078716001e0ce80079cfa001e1c280079d76001e003800995d6002600880098012003e576800f801e00661fe80199a2600660e1801989620066021801985e600662a2801984da006671580199a4a00666d08019907e0066044801981ba006657a801989be0066262801984020066223801982aa00665718019993a006601c801982b2006615e8019859e006651480199d2600667208019804a006611f80198ca2006664480198492006600e80198c5e006652180199202006650880198e4600ba009c00700270024009caf700272bb4009cae500270ff403c4009853a0026000800986e60026577800995e6002654b80099df60026004801395ee004e1c680138716004e0ce80139cfa004e1c280139d76004e5768013801e004e0e1801395c6004e25880138086004e17980138a8a004e003801395d6004e13680139c56004e00880139a4a004e6d08013907e004e01380138112004e06e801395ea004e17380138fca004e26f801386f2004e2628013888e004e0ba8013993a004e0ac80138606004e0c780139486004e170801380260066577801995e6006654b801995d60066315801990be006637580198d7200661d18019856200661f8801982ee00661c18019912200660408019956a006655b801994ba006608a8019823a006652580198d0a00660a9832c80270804009c02500270af4009c23f00273224009c01300330bbc00cc047003318bc00cc02f0033014c00cca0b078d003e57b800f85e6003e013800f8962003e021800f95e2003e20e800f8722003e1c7800f8db6003e190800f8112003e19781d880132bdc004c01b00132bdc004c46500130004004c3730013001c004caeb00132b94004c01100130e14004caf100133aec004ce2b001309b4004cda100133494004cd1100130744004c5530013029c004c18f0013290c004c2e100132bb4004c01f00130024007cf0b001f003c00cc019005b0fec015401f8de22bda00dc46515e5003e223800f9df6003e577800f95ca003e003800f95d6003e008800f9cfa003e715800f84da003e6d0800f9a4a003e688800f83a2003e2a9800f814e003e0c7800f9486003e170800f8a8a003e2a0800f8056003e08b800f85de003e023800f8c5e003e335800f82b6003e019800f826e003e1d0800f927a003e44b800f8f06003e505800f8eee3902004c47115ed0016335800582e6003a000c001000b1e7c576400195f2000657b800180760006002800195da0006003800195d60006008800180120006574800187fa000657280018036000641f80019e16000657b800185e600060138001956a00065718001806200063c7800190b2000600f800194aa000607c800183ce000664e80018d9a000625880019a26000613680019c56000669280019b4200062238001952e00067208001807a000635e800188d6000602c8001853a0006000802d868600b6448802d910200b677d802d825600b6644802d9d7600b6016803f996a00fe3b4803f81ce00fe45080fc807b001401ece7d007b38ac01ec007007b2bac01ec26d007b368401ec009007b004401ecd25007b327401ec0e1007b091401eca43007b0b8401ec01f007b2b8c01eca55007b3a4c01ecaed007b151401ecae9007b00c401ece41007b240401eca11007b0e5401ec447007b0ff401ec01b007b20fc01ecf0b007b2bdc01ecab5007b216401ecd13007b28a401ec303007b03e401ec77f007b150c01ecd75007b07dc01ec099007b322401ec82f007b014401ec097007b151c01ec723007b1ddc01eca0b007b3a6c01ec173007b0b0c01ec66b007b056c01ec033007b04dc01ec3a1007b24f401ec4651df500ee2328af2800b2bb4002c007000b2bac002c011000b0024002cae9000b0ff4002cae5000b20fc002cf0b000b2bdc002c2f3000b009c002c01f000b00c4002ce2b000b09b4002cda1000b3494002cc9d000b0384002c245000b290c002c2e1000b2b8c002ca55000b3a4c002cd13000b28a4002c303000b010c002c545000b150c002cd75000b0aec002c5bf000b1e14002c10f000b0eb4002c3df000b2bcc002cefb000b0d64002c35b000b0adc002c447000b04ac002ce41000b3aec002c901000b0e04002c62f000b19ac002c15b000b00cc002c137000b0e84002c93d000b225c002c319000b1154002c777000b001401dc5470077125401dc3e7007707e4281401b95c6006e004801b95d2006e018801b800e006e575801b8022006e42c801b87fa006e572801b95ee006e576801b803e006e52a801b8c56006e258801b8086006e3bf801b8556006e0f7801b901a006e411801b82da006e01d801b95da006e179801b800e006e004801b95d2)))) (q (q (ReplayFast.packedGroup 6 0x463eb80119aee00463a28011802a004606380118672004677d80118c5e00460098011912e00460298011832e004628d80118fca00460418d12801f0054007cae1001f2b8c007c60f0ef500260028009800e00265788009887a008a003caef000f2a5c003c015000f2b84003c01d000f2be4003c003000f2bac003c837000f20fc003c5cd000f2bdc003c4b1000f0bcc003c339000f2e74003c9d1000f2444003c331000f2524003cab5000f2adc003c345000f15dc003c99b000f08fc003c44b000f050c003c971000f1b0c003c4db000f1d9c003c35f000f168c003c7e9000f0a54003ca6f000f0c54003ca150311001645d8005804a001600e800595f2001619c8005802a0016571800593d6001657080058c22001641f800595ee00161798005906e001655a8005956e001642f8005803200160c58005838e00162328005800a001e570800795c6001e30880078672001e00e800795f2001e00a800793d6001e55a8007956e001e42f8007838e001e0c58007907e001e57b80078962001e17980078322001e40e80079022001e3f2800780b2001e25180078e4e001e10b800784f6001e51e8007915a001e0b58007802e001e39c8007911e001e54e80078926001e34580078092001e4ab8007803e1ed2002c005000f1734003c041000f0cc4003ca97000f1f94003c5bf000f0d7c003ca57000f25b4003c881000f29bc003c939000f001c3da40058006001600e800595f2001626a80058672001600a800595c6001657080059cfe00163eb8005993a001664380059a4a00160db8005800a0026689800980ae002657b800988ca002677d800985e6002600c8009888e0026308800990be00260c58009906e002641f80099e1600260ed8009896200260d980099b4200262f48009849e00265218009851e00266bb8009806e0026715800992820026177800980ba00260238009801e00263a280099c82002628d8009805200263028008801f0074007cae1001f20dc007cae3001f1844007c5e9001f2be4007c4d5001f0014007cd13001f1f5c007cda1001f0a3c007cc9d001f321c007cd25001f06dc007c057001f290c007caf7001f0ce4007c015001f0064007c679001f1e24007ce2b001f0b6c007c1db001f06cc007c24f001f00dc007ce7f001f1f94007c011001f1194007cefb001f05ec007c447001f217c007c18b001f2adc007cab5001f20fc007cf0b001f1514007c16b001f005c007ca9d001f003c00dc12f0037390400dc9b900350046001801195f2004619c8011802a0046571801194aa004657080118266004657b801188ca004600c80118c2200464f58011956a004655b801190be00460e380118316004633c80118fca00460248011804e004635b801182d600464478011802223da013caf9004f2bdc013c339004f0054013ca55004f1194013c597004f11ec45e402580062baa00fc1470b71006e3bb801a801f2b8c007c85f001f0054007c339001f2b84007c1eb001f1624007c7b5001f0524186400595ee001657c8005803a001619c8005802a0016571800588ca001600c800582f600160ef8005800a003e73f800f8682003e049800f842617aa002c003000b1514002cc87000b0074002caf9000b1354002cd25000b06dc002c23b000b076c002c553000b0bb4002c00b000b2bdc002c2f3000b0ce4002c015000b2b8c002ca55000b0064002ce2b000b192c002c85f000b3904002c651000b2b84002c611000b062c002c4b1000b2504002c9f5000b0174002cefb000b111c002c7d7000b3274002c83f000b3c2c002cda1000b0fec002ca43000b0bbc002c777000b011c002ca0b000b357c002c285000b003c002ca590009007600a801d803e0076577801d804a00764b9801d803a009e57280278006009e57580278dd6009e57080278b9a009e5788027908e009e57c802795ee009e179802795c6009e3078027855e009e37080278cf6009e2ed80278176009e12a8027876e009e0a6802793ae009e28480278bea009e3c880278f2a009e0a880278726009e1bf8027839a0c7a012c015004b0ce4012c025004f29545714025803a009600f802595de009673e802580060032011caef00472a5c011caf100472be4011caf700470bcc011c01500472b84011c16b00470c4c011c8af00472254011c39311fd0036575800d95c20036571800d8c1e003600a800d8a8200366d0800d990e00360d9800d9a22003615a800d859a0036011800d9a4a0036015800d95ca00362a9800d85da0036521800d82ce0036160800d95c20036423800d9c560036170800d95d60036375800d8b6e003608b800d85de0036023800d9aee003675e800d95f2003619c800d95c6003664e800d8fae003612c800d8266003628d800d87a200360cb800d80a6003644b800d85860036451800d9e1600361de800d8cd60032011c0e90047000c575401f91760076001801d95d6007655b801d956a00765ce801d95ee0076572801d95d60076375801d95c2007657c801d95c600760f9801d8672007600c801d802a00764f5801d84aa007642f801d838e0076423801d842a00763c4801d82f600760ef801d89de00763f2801d88ca007600e801f94ba007e00f8023953a008e3da802392d21a9200fcae5003f005400fc339003f2b8400fc017003f20a400fc75d003f) (ReplayFast.packedGroup 4 0x4e579801384f6004e02c8013907e004e5718013802a004e4f5801395c2004e5d780138c3a004e0078013947a004e00b80138e72004e4b4836e8017000c005c00500172b84005c61d001714c4571400995c20026571800995ca002641b8009800a00260018278800b0014004c00315d5001657080059396001657c800595ee00160098005800a002657c8009803a0026004800b80160066577801995ee0066179801995c2006641b80198b8e006625880198672006654b801982f60042009c46515e500465778011818a004605e80118186004600a801195c2004657180118cf60046035801183d60ba2005c01500172b84005c7e7001719d4005c3b304a900260028009973a001e00a800795c2001e571800790be09fa002caf9000b2bdc002c005000f11945794005800600165758005801e00160028007803a001e57c800789aa001e00180079b42001e0ed80079a4a001e570800795de001e57580078012001e0108007831e001e52180078e8a001e00a8007800e002e75e800b80160046715801186fa004641f80118a8a004601a80119e1600462a080119cfa004657b801195c6004664e80118476004608b801185de0046023801188ca00466d08011990e00460ed80119a4a0046570801195d600460108011831e0046521801185de)) (q (ReplayFast.packedGroup 3 0x14005c4b100210016570800580060016002800b9396002e572800b8dd6002e2988ae2800f2bdc003caf9000f000c003c007001712c4005c83f00170024005caef00172a5c005c339001705ec005cae100171734005caf7001720dc005c00500170bcc005c01500172b8c005c00f001714c4005c31700171f94005c05900170ba4005c96d001722bc035400795c2001e41b80078012001e5778007800e002e001800b800a002e2ac800b8efe002e574800b9cfa0032004c8bb000f0024003cae1000f187400340098016002600a800995ee002617980098012004e25880138322004e25180138fca004e57c80138782) (q (ReplayFast.packedGroup 1 0x1657b8005800a001e2328af2800b2b84002caf7000b0bcc002c009000b0ce4002c17b000b272c002caef000b2a5c002c5cd000b20dc002c007000b) (ReplayFast.packedGroup 0 0x2b9c000c00100072bb4001c0050007000c575400595f2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4040000005000000080000000000004000008008020000010000040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4040000005000000080000000000004000008008020000010000040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4040000005000000080000000000004000008008020000010000040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 52, 77, 87, 99, 122, 175, 204, 206, 234, 242] 0x4040000005000000080000000000004000008008020000010000040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j9.mp hpred)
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 49 ≠ false
    have hv : Q7.OrbitH7.ext p d 49 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
    exact (j3.mp hpred)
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
    exact (j10.mp hpred)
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
  · change Q7.OrbitH7.ext p d 121 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j5.mp hpred)
