import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1722dc54839)) (.fork (leaf 0xc21742681d) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1d2394718a5)) (.fork (leaf 0x1a224447889) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x19e32c4784f)) (.fork (leaf 0xde1ac2782f) (leaf 0x129822))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1f636c5d87b)) (.fork (leaf 0x14e29451883) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ca354628c3)) (.fork (leaf 0x1ce1dc33827) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1762744d81b) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1c23646b899)) (.fork (leaf 0x1021e434859) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x14227c1081f)) (.fork (leaf 0x1101b1) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x17a2ec5689d)) (.fork (leaf 0xe61ac31843) (leaf 0x11e88c))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1ce38c53867)) (.fork (leaf 0x1ae27c4c897) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1b235462895)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xd212422809) (leaf 0x610a212422843084)) (.fork (leaf 0x1d22e454889) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x19e334658c3)) (.fork (leaf 0xde1ac3182b) (leaf 0x12689c))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ea3cc72875)) (.fork (leaf 0x17e27c4781f) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x10f1dd)) (.fork (leaf 0x13623c45883) (leaf 0x134838))) (.fork (.fork (leaf 0x109151) (leaf 0xf61cc35863)) (.fork (leaf 0x1722dc59897) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(bitC h 23 1 1 (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(bitC h 45 1 1 (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 91 [92, 89, 75] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x17a2ec5983b)) (.fork (leaf 0xd619c32863) (leaf 0xb956b236))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x16a2744a893) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1a233c66851)) (.fork (leaf 0xea1cc31853) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x103145) (leaf 0x5)) (.fork (leaf 0x1ca2b452825) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1ce33c638c3)) (.fork (leaf 0xf21a433849) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x2023c4748b1)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x12622c41803) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xee1cc1b833)) (.fork (leaf 0x1e62dc59893) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x120890))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1d239c72869)) (.fork (leaf 0x1722644a889) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1be3646b8c7)) (.fork (leaf 0xea1942a835) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xda1341680d)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1a23344684d)) (.fork (leaf 0xfa1b43584d) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x14227c4c821) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x2023846e8a1)) (.fork (leaf 0x10e18d) (leaf 0x11462126a))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1f636c5d89b)) (leaf 0x3d85f0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1f22e45a899)) (.fork (leaf 0x2bc3783f0600be1682b04e) (leaf 0xb5563234))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x12e25449883) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1021c436851) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1111c5)) (.fork (leaf 0xe21a433865) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x10d1ef)) (.fork (leaf 0x1b627c4d81b) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1b235464859)) (.fork (leaf 0x102a03) (leaf 0x106605262))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1ca1b432825) (leaf 0x11f88e))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1aa3144a855)) (.fork (leaf 0xfa1d439835) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xd613425843) (leaf 0x18620c21803)) (.fork (leaf 0x1622b45588d) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x19a32c6288d)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1be36c6b85f)) (.fork (leaf 0x15a2744888d) (leaf 0x11161b434))) (.fork (.fork (leaf 0xb215429815) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1ee2dc59837) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(low h 47 [48, 45, 43, 39, 63, 111] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(bitC h 33 1 2 (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 91 [89, 123, 27] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1f62ec5583b)) (.fork (leaf 0xe619431843) (leaf 0x11d80a))) (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x1d239c63867)) (.fork (leaf 0x1aa2d44a815) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1a233c48851)) (.fork (leaf 0xe618c29833) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x101147) (leaf 0x5b036)) (.fork (leaf 0x15229c52889) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1d232463889)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f63cc718b3)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x19224444809) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xc214426811) (leaf 0xde1ac2784b)) (.fork (leaf 0x1ea2d459835) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x202304588a1)) (.fork (leaf 0xee1bc33863) (leaf 0xcd593242))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1e23a472869)) (.fork (leaf 0x17627c4e89b) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1ee1dc39837) (leaf 0x130830))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1e22c4568a9) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1a233c6588f)) (.fork (leaf 0xe21bc35867) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1422744c821) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ce39471863)) (.fork (leaf 0x19e27c4780f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1ea3946a8c5)) (leaf 0x1722dc5a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 30] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(filled h 26 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1822e45a8a9)) (.fork (leaf 0xfa1742a81d) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x2602c0380400620b014010) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x16228448889) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1de33c4784f)) (.fork (leaf 0x108a0f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1c629c51883) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ca354668c5)) (.fork (leaf 0x398370680ce18823026) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1e23bc738cf)) (.fork (leaf 0x17627c4d88b) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1f23646b899)) (.fork (leaf 0xfe1ec3983b) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x7e0dc17827)) (.fork (leaf 0x16e2d459893) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1822f45a89d)) (.fork (leaf 0xea19431845) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1ce31c53867)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b23544a855)) (.fork (leaf 0xf21d439855) (leaf 0x12e82c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762b45582b) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1b63346588b)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1c237c6789f)) (.fork (leaf 0x13a2444688b) (leaf 0x110619430))) (.fork (.fork (leaf 0x101153) (leaf 0x2023fc4087f)) (.fork (leaf 0x1722dc53897) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(low h 24 [22, 20, 32, 8, 56, 88] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x17e2ec5583b)) (.fork (leaf 0xe61ac32863) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1aa2744c895) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1c234467891)) (.fork (leaf 0xee1cc31853) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x4e01c)) (.fork (leaf 0x1ce2dc53827) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ce35c63847)) (.fork (leaf 0x1d21a433829) (leaf 0x12581a))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1f63d4798e3)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x18624c41803) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xc214427811) (leaf 0xba15426845)) (.fork (leaf 0x1722d459835) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x2023045f8b1)) (.fork (leaf 0xee1a433847) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1f23a473869)) (.fork (leaf 0x1b22e44c889) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xf21dc39837) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x7a0d40e815)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ba3344684d)) (.fork (leaf 0xfa1b43282d) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1822844f821) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x13e2444788b) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x17a2ec568ab)) (leaf 0x3d85f0b816e2c853036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 90 [89, 92, 26] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1101b9)) (.fork (leaf 0x1021842e859) (leaf 0x11b806))) (.fork (.fork (leaf 0x760d419813) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1a233c668c9)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x2023f470881)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1d21a433865) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x2023c4778d1)) (.fork (leaf 0x1422744d895) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f63746d8cb)) (.fork (leaf 0x1021fc3b85f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1762dc59893) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xc758730c))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1422644b889) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xea1cc2a835) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xa213425845) (leaf 0x19222424809)) (.fork (leaf 0x1622b45288d) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1da374688cd)) (.fork (leaf 0xe21b43584d) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1c22844f89d) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x15a2744680d) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1be35c4f897)) (leaf 0x1ee2fc5b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(bitC h 27 1 1 (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1822f45d8ad)) (.fork (leaf 0xd619c31823) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1de39c71867)) (.fork (leaf 0x13e2644b893) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xb212423809) (leaf 0x73066)) (.fork (leaf 0x1622a452889) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b234464889)) (.fork (leaf 0xde1b435863) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x11e23445883) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xd219c32863)) (.fork (leaf 0x16a2944a835) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1c632c61883)) (.fork (leaf 0x1ce19c31827) (leaf 0xcf597242))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1d239454869)) (.fork (leaf 0x1b62744d893) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1021e43b869) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1e22c456891) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x19e32c6388f)) (.fork (leaf 0xde1ac3382f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1822844e821) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1e639c718c3)) (.fork (leaf 0x11218f) (leaf 0x11862926c))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1be36c678cb)) (leaf 0x1822e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1722dc4c839)) (.fork (leaf 0xba1542681d) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1da394718c5)) (.fork (leaf 0x16224446889) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x19e31c4784f)) (.fork (leaf 0xde19c2782f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x110a1f)) (.fork (leaf 0x15629c51883) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ca334648c5)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1da3946686d)) (.fork (leaf 0x17627c4d893) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1f23646b8c9)) (.fork (leaf 0xfa1ec3986b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x15a29416825)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1c61cc35863) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1ee3bc73867)) (.fork (leaf 0x16e27c4b893) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ea3646a895)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xd214424809) (leaf 0x640a813024043084)) (.fork (leaf 0x1762b4558a3) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x19e3346588b)) (.fork (leaf 0xd618c2582b) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x19623c45883) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xe615429813) (leaf 0x2023e440879)) (.fork (leaf 0x17e2e45b897) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0xce19431843) (leaf 0xba56d236))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1aa2d44a893) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1e2344678c9)) (.fork (leaf 0x1e61d439863) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x7)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1d21e434867) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ba2744681d) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1c23746d8cd)) (.fork (leaf 0x18622c41803) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1722dc1c837)) (.fork (leaf 0x3642e85b0b416628849032) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1161bf)) (.fork (leaf 0xee1a433863) (leaf 0xca58d240))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1e23a473869)) (.fork (leaf 0x1722844c889) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ee3646b897)) (.fork (leaf 0x1ea1d432835) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x19a3144684d)) (.fork (leaf 0x1da1b43584d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1c22844f891) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x2023846c8a1)) (.fork (leaf 0x11218d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1ea3945a8a5)) (leaf 0x3d85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 89 [90, 91, 93, 81, 73, 25] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(bitC h 30 1 4 (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1f22e45a839)) (.fork (leaf 0x10aa13) (leaf 0xb6565234))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1d239462865)) (.fork (leaf 0x13625c49883) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1021c434851) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xca15424845) (leaf 0x2023fc70881)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ae324638c3)) (.fork (leaf 0xd219c32849) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x114a27)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1b23544c859)) (.fork (leaf 0x1021f43685d) (leaf 0x107607262))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1e62d459893) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1ca19422825) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x115197) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xea1cc32835) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1322240c809)) (.fork (leaf 0x15a2ac4682d) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1ba344668c5)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12781e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f23dc738d7)) (.fork (leaf 0x14227c4e891) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1be35c6789f)) (.fork (leaf 0x19a2b44888d) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1ba3544e895)) (leaf 0x1ee2fc5b8a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xe61ac33863) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x10f195) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x10e1d1)) (.fork (leaf 0x1e61cc31833) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x6a054)) (.fork (leaf 0x1722a453889) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b232462889)) (.fork (leaf 0x105169) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x14227c4b81f) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1fa3746d89d)) (.fork (leaf 0x19226444809) (leaf 0x10d613266))) (.fork (.fork (leaf 0xe214426811) (leaf 0xea1cc2a853)) (.fork (leaf 0x1722d44a835) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x19631461883)) (.fork (leaf 0xee19c31847) (leaf 0xce595242))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1f23a472869)) (.fork (leaf 0x13e2744d81b) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1ee1dc33837) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x4207c0e81b)) (.fork (leaf 0x1822c456891) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1de3446788f)) (.fork (leaf 0xfe1bc35867) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1c22844e891) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e6394718a3)) (.fork (leaf 0x10d18f) (leaf 0x11762744c))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1de39c678c7)) (leaf 0x1f22e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(bitC h 51 0 2 (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xc217c2781f) (leaf 0xb4561234))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1da3a472865)) (.fork (leaf 0x1a22c448889) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1021c437831) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x2023f47a8dd)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x388350660c818a30842044)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x123896))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1de39c6786f)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1b235c4c859)) (.fork (leaf 0x1f61ec3983b) (leaf 0x105e04262))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xee19c1b827)) (.fork (leaf 0x1762d4598a3) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x17a2d45689d)) (.fork (leaf 0x1ca1d436865) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ae27c4b817) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ba35462855)) (.fork (leaf 0xfa1d439865) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x12620c09803)) (.fork (leaf 0x10f1ab) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1b633c6588b)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x15a2744688b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1ee2dc59897) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 91 [89, 75, 123] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1f62ec598ab)) (.fork (leaf 0xd619431823) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1aa2d44e895) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1e234467891)) (.fork (leaf 0x1e61dc39853) (leaf 0x12c828))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x5602c)) (.fork (leaf 0x1101a7) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1a232463889)) (.fork (leaf 0x1d21a432849) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1f63dc79873)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x13224444809) (leaf 0x1338b6))) (.fork (.fork (leaf 0xe214426849) (leaf 0xea1942a845)) (.fork (leaf 0x16a2cc52835) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x2023045e8b1)) (.fork (leaf 0x1ce1dc34867) (leaf 0x121812))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1d239c54869)) (.fork (leaf 0x13e2744d893) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xfe1dc39837) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x13a2540e815)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfa1b42682d) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1822844e899) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ce394718c3)) (.fork (leaf 0x19e27c4888f) (leaf 0x13683c))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x17e2ec5b8b3)) (leaf 0x3d85f0b816e2c853096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 93 [89, 85, 125] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(filled h 21 (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x17e2f45d83b)) (.fork (leaf 0x10218428821) (leaf 0xb8569236))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x16a2644a893) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e2344678cd)) (.fork (leaf 0xee1d439863) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x2023e470881)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1ce35c648c7)) (.fork (leaf 0xe21a433829) (leaf 0x124898))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x2023c4768b1)) (.fork (leaf 0x1422744681d) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x2022043f879) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1762dc59833) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x390360680ca18822024) (leaf 0xc8589310))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1d239c728c9)) (.fork (leaf 0x1b22644b889) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfa1d432855) (leaf 0x12f82e))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xba1340e80d)) (.fork (leaf 0x1da2c45682d) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ba3446684d)) (.fork (leaf 0xda1ac3282d) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1822844f899) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x2023846e8d9)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x14227c4e89b)) (leaf 0x1ee2fc5b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xe619c31843) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1ae2644b893) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ba3646a895)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xa212422809) (leaf 0x79072)) (.fork (leaf 0x1722c454889) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1d236464889)) (.fork (leaf 0xf61b43582b) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x13e25c4781f) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ba3544e85d)) (.fork (leaf 0x15623445883) (leaf 0x10e615266))) (.fork (.fork (leaf 0x106151) (leaf 0xde1ac33863)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ca324628c3)) (.fork (leaf 0xee19c23827) (leaf 0x122894))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1b62744d88b) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021e43b839) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1e22c456831) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1de33c6588f)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x340380600a113826048020) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x3c43c8750e61c630851062)) (.fork (leaf 0x14224447889) (leaf 0x13783e))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1ea3cc728e3)) (leaf 0x1822e45b839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(bitC h 39 0 2 (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 113 [115, 117, 121, 97, 81, 49] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1f22e45b899)) (.fork (leaf 0xfa1742a84d) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x14224446889) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1de33c6388f)) (.fork (leaf 0x1de1bc3582f) (leaf 0x1298a2))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x10ea1b)) (.fork (leaf 0x16629451883) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ca31461845)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1da394668ad)) (.fork (leaf 0x1b62744d81b) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1c23646b859)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x103e00260))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x7a0d416825)) (.fork (leaf 0x1161b1) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xe61ac31823) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1b235462855)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2402803004003004)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1b633c668cb)) (.fork (leaf 0xde1ac2582b) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1141dd)) (.fork (leaf 0x15623c45883) (leaf 0x1348b8))) (.fork (.fork (leaf 0xe615429843) (leaf 0x2023c440871)) (.fork (leaf 0x1ee2e45b8b3) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(bitC h 23 1 4 (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(bitC h 45 1 3 (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 91 [92, 89, 123] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1f62f45d83b)) (.fork (leaf 0xe619c32863) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1aa2744a893) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1c2344678c9)) (.fork (leaf 0xea1cc31833) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x107145) (leaf 0x85)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1ce35c638c3)) (.fork (leaf 0xf21a433829) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x2023c4688b1)) (.fork (leaf 0x1ba2744a88d) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1c23746d8d5)) (.fork (leaf 0x14622c41803) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1722d41c835)) (.fork (leaf 0x1e62ec598a3) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1b22644a889) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1ea1d432855) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xda14426845) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1ba3346288d)) (.fork (leaf 0xda1ac2682d) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1822844f891) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x2023846c8d1)) (.fork (leaf 0x10f18d) (leaf 0x114621440))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1da394568a5)) (leaf 0x3d85f0b816e2984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1722d44c839)) (.fork (leaf 0x10815f) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1d2394628a5)) (.fork (leaf 0x16625449883) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1021c436831) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xca13424845) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x19e324638c3)) (.fork (leaf 0xf21a433865) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1121ef)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f23646a899)) (.fork (leaf 0x104a07) (leaf 0x106e06262))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xda1ac1682b)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1ca1d432845) (leaf 0xc658523e))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x10d197) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ea3544a855)) (.fork (leaf 0xea1cc32855) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x12222408809)) (.fork (leaf 0x1da2c4568ab) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x19a32c4684d)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1f23dc798b7)) (.fork (leaf 0x14227c4e899) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1be36c6789f)) (.fork (leaf 0x19a2744888d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x17a2d44e895)) (.fork (leaf 0x17e2dc53897) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(bitC h 46 0 3 (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xe619431823) (leaf 0x11d88a))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1d239c53867)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0x1e61cc31853) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x104147) (leaf 0x5d03a)) (.fork (leaf 0x1622a453889) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1a232462889)) (.fork (leaf 0x102169) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1f63cc59873)) (.fork (leaf 0x14227c4d897) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1ba36c6689d)) (.fork (leaf 0x15226444809) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ea2e45a895) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1ce1bc33863) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1b627c4e89b) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfe1dc33837) (leaf 0x1308b0))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x13e25c0f817)) (.fork (leaf 0x1622b454831) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1a233c6584f)) (.fork (leaf 0xe21bc3582f) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x10210418821) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1822844e891) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1e6394718c3)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1be35c678c7)) (leaf 0x1722dc5a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(filled h 28 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1822e45a899)) (.fork (leaf 0xfa1742681d) (leaf 0x11a804))) (.fork (.fork (leaf 0x107131) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1a228448889) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1021c437851) (leaf 0xeadce252))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1c62cc51883) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ca35462845)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x123816))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1f23646b859)) (.fork (leaf 0xf61cc3583b) (leaf 0x105603262))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xde19c17827)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1822f45689d)) (.fork (leaf 0x1ca1d434865) (leaf 0xc4581300))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ba35462895)) (.fork (leaf 0xf21d439835) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x11620c05803)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1b633c658c3)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x15a2444688b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x108153) (leaf 0x17a2b44e88d)) (.fork (leaf 0x16e2cc53897) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(bitC h 23 0 3 (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xd619431843) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1de3a473867)) (.fork (leaf 0x1aa2d44c895) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1c234467851)) (.fork (leaf 0x1e61dc39863) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x4f01e)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x19231c62889)) (.fork (leaf 0x1d21c434865) (leaf 0x12589a))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1f63d479873)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x18628c41803) (leaf 0x133836))) (.fork (.fork (leaf 0xc214426849) (leaf 0xda19426845)) (.fork (leaf 0x17a2d459835) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x2023045f8a1)) (.fork (leaf 0xee1a433827) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1d239c64869)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xfe1dc39867) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xba1540e815)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1da3344684d)) (.fork (leaf 0xda1942682d) (leaf 0x128820))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x112a23)) (.fork (leaf 0x1c22844f821) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1e639c728e3)) (.fork (leaf 0x19e2444788b) (leaf 0x115623444))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1722dc5a8b3)) (leaf 0x2f85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 90 [89, 94, 26] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1f62fc5e8bb)) (.fork (leaf 0x1021842c851) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x13a2644a893) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1c2344678cd)) (.fork (leaf 0xf61dc3a873) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x2023e478881)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ce33c648c7)) (.fork (leaf 0xe21a433849) (leaf 0x124818))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x2023c4778b1)) (.fork (leaf 0x1ba2844e88d) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1f63746d89b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x10960b264))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1622b41882d)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1722644b889) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1ea1d439835) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xba13425845) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1da2c45688d) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ba3446688d)) (.fork (leaf 0xda1ac3284d) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x14227c4e821) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x116a2b)) (.fork (leaf 0x19a2744680d) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1ee35c5b897)) (leaf 0x17e2dc4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 93 [94, 95, 125] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1822f45d89d)) (.fork (leaf 0x1c61ac33863) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1ee39c71867)) (.fork (leaf 0x16e2644b893) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12d82a))) (.fork (.fork (leaf 0xd212423809) (leaf 0x7506a)) (.fork (leaf 0x1d22a452889) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1d234464889)) (.fork (leaf 0xda1ac3182b) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x17e27c4b88f) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ba3546689d)) (.fork (leaf 0x13623445883) (leaf 0x10de14426))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0xda1ac32863)) (.fork (leaf 0x1ea2d44a835) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xee1bc33847) (leaf 0x122814))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1762744d88b) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021e43b859) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1622b448831) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x19e32c6384f)) (.fork (leaf 0x1de1bc35867) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1c22844e821) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1e639c718a3)) (.fork (leaf 0x12223c46889) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1d239c728e3)) (leaf 0x1822e45b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1f22e45b839)) (.fork (leaf 0x1ba1742a84d) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1da39471865)) (.fork (leaf 0x1a224446889) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1be33c4784f)) (.fork (leaf 0xfe1bc2782f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x2023f47d8f5)) (.fork (leaf 0x16629c51883) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ca354648c5)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1da3945686d)) (.fork (leaf 0x1b627c4d893) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1b235c64859)) (.fork (leaf 0xfe1ec3986b) (leaf 0x131832))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xea1941a825)) (.fork (leaf 0x16e2d4598a3) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1822f45a8ad)) (.fork (leaf 0xd219431825) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1de39c53867)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ea3646a855)) (.fork (leaf 0xf21d439865) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1762b45588b) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1b6334658c3)) (.fork (leaf 0xf61ac2582b) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1c237c6b89f)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x110619268))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0x2023f44087d)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0xce19431823) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1de3a4738c7)) (.fork (leaf 0x16a2744c895) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1a233c64851)) (.fork (leaf 0xf61dc39853) (leaf 0xf15db256))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x87)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ae33c63847)) (.fork (leaf 0x1d21a433849) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1c23746d89d)) (.fork (leaf 0x14624c41803) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x20230440841)) (.fork (leaf 0x1161b3) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x2023045f8b9)) (.fork (leaf 0xee1bc34867) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1b22844c889) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xf21dc39867) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xde13c1780f)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1da3746684d)) (.fork (leaf 0xfa1b43284d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1ee39c6b877)) (.fork (leaf 0x14227c48821) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x202384688a1)) (.fork (leaf 0x11318d) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1ee39c5b8a7)) (leaf 0x3d85f0b816e2c84b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(bitC h 24 1 4 (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3703e0600b916c2a04c038)) (.fork (leaf 0x1021842f851) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x760d419823) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x16625c49883) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1021c428831) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xca15426845) (leaf 0x2023fc60881)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ce324638c3)) (.fork (leaf 0xd219c32829) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x2023c4778ed)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1f637c6e8db)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1328b4))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xde1ac1782b)) (.fork (leaf 0x1762dc598a3) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xc758723e))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x13225c4a889) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1ea1d439865) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x15222414809)) (.fork (leaf 0x1da2b45582d) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1a23346284d)) (.fork (leaf 0xe21b435865) (leaf 0x12789e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1822844f89d) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1be35c6785f)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13583a))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x17e2dc4f897)) (leaf 0x17e2dc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1822f45d8b5)) (.fork (leaf 0xd619c31843) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1de39c718a7)) (.fork (leaf 0x115195) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1101d1)) (.fork (leaf 0x1e61cc29833) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xa212423809) (leaf 0x72064)) (.fork (leaf 0x1d22a453889) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1d232462889)) (.fork (leaf 0x10a169) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x17e2844f88f) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1922a444809) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x20238440861)) (.fork (leaf 0x1ea2e45a835) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x19631c61883)) (.fork (leaf 0x1ce1dc33863) (leaf 0xced96242))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1d239464869)) (.fork (leaf 0x1762744d893) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x106a0b) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1822c456831) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1de3446784f)) (.fork (leaf 0xde1ac3384f) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x14227448821) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1e639471863)) (.fork (leaf 0x11018f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1ee39c6b8c7)) (leaf 0x1722dc5a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(bitC h 39 1 1 (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(bitC h 51 0 4 (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1722d454839)) (.fork (leaf 0xfe17c2781f) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x340580a012223846010) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1021c436869) (leaf 0x12a824))) (.fork (.fork (leaf 0xca13422843) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x15a2a4528a3) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x10e1c5)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x3dc3f8780ef1d43985706e)) (.fork (leaf 0x17627c4d81b) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1c23646a899)) (.fork (leaf 0x1f61ec3583b) (leaf 0x105e04406))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x620bc1682b)) (.fork (leaf 0x1762d459893) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1ca1b432845) (leaf 0x11f80e))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ea3746a855)) (.fork (leaf 0xfa1d439855) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x14620c11803)) (.fork (leaf 0x1622b4558a5) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x1b633c6584b)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1be36c6b89f)) (.fork (leaf 0x19a2b44688b) (leaf 0x11161b268))) (.fork (.fork (leaf 0xb215429845) (leaf 0x1da3345688d)) (.fork (leaf 0x16e2cc4b837) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(low h 119 [120, 117, 115, 127, 87, 55] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1f62ec5983b)) (.fork (leaf 0x1c61ac32863) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ee3a473867)) (.fork (leaf 0x1aa2744a815) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e234467851)) (.fork (leaf 0x1e61ec39853) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x5702e)) (.fork (leaf 0x1111a7) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b232463889)) (.fork (leaf 0x1d21a432829) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ee3cc71873)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x15224444809) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xda1ac2684b)) (.fork (leaf 0x16a2cc4a835) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x2023045c8a1)) (.fork (leaf 0x1ce1a433827) (leaf 0x121892))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1e23a4728a9)) (.fork (leaf 0x13e2744d88b) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xee1cc33837) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xda17426845) (leaf 0xea1541a815)) (.fork (leaf 0x1822c4568a9) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1de344678cb)) (.fork (leaf 0x1da1b42682d) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1c22844e899) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ce394718a3)) (.fork (leaf 0x19e27c4788b) (leaf 0x1368bc))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1f63cc5d8b3)) (leaf 0x1822e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(filled h 22 (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1f62f45d8b3)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1aa2644a893) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1a233c66891)) (.fork (leaf 0xf61d439833) (leaf 0x12b826))) (.fork (.fork (leaf 0x102145) (leaf 0x2023c470881)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1d21c434867) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x2023c4748d1)) (.fork (leaf 0x1ba2f45089d) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1f636c6589b)) (.fork (leaf 0x20220430841) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xea1cc1a833)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x120810))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1d239c728a9)) (.fork (leaf 0x1422644a889) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfa1d42a835) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x13a2340e80d)) (.fork (leaf 0x1da2b44682d) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1da3446684d)) (.fork (leaf 0x1da1b435865) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1c22844f899) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x2023846e8d1)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x17e2ec4f89b)) (leaf 0x16e29c4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 93 [94, 89, 125] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xe619c31823) (leaf 0x11e80c))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1ce38c63867)) (.fork (leaf 0x16e27c4c897) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ba3646a855)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2102202402803004)) (.fork (leaf 0x1d22c454889) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xde1ac3184b) (leaf 0x12681c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x19623445883) (leaf 0x10e615428))) (.fork (.fork (leaf 0x107151) (leaf 0xee1cc33863)) (.fork (leaf 0x1722dc598a7) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ca334628c3)) (.fork (leaf 0x1ce1dc33847) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1021e43a869) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1422741081d)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1de33c6584f)) (.fork (leaf 0xfe1bc3582f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x1101a1) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1111e3)) (.fork (leaf 0x16224447889) (leaf 0x1378be))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xb0d5a2b2)) (leaf 0x1f22e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 91 [92, 89, 83] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(bitC h 48 1 2 (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 0 2 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14262178d0a8a0f10bc6844503885e341a262c42f1a0913060058cfc897f10fc65244bb887e328a25cc43f194112de21f8c9e896b10c46414437886e31ca252c43718e110e621c8c64888710e4631442d98aa110c2168c46893f110c6214485964e194223dcb270be511e659185de88ef2c8c2ee432f964a0cba196cb2506590c76590831c86370c6c4458b3688eb2ce456e88a5149511ce1a684d288e31b8c3728b4888cb221452e88be88c7104c3128618821f043c59544499c32000470d444783c22cba220c08500f510ee596876b0ed223ac1be85d900822ca221acb2d0ed22f2c3b3443398f631f4049c62f01262cd2217cd01082a340a0b8cd1f1a4205be597816f02e22cc43948b388857343c5c28d10885334ec69e819f833e2cba213cd2d083234ba065c68101962cca07ecced19d632fc5bf8cc081f3335407c8cd68017002c6738cd519ae1094005843d087e339c07e8c95194a32dc005843f0862339c07e8ce9199a333c65f8cc11966328c2238c92884b32a45be8caa81fb335c66a8c8b16e63232005c44901fa10fc653843d193210ec644843718f210a4213842b085e10cc212800b1fa23f3c604400b8016305a212c425184910ce2198c2e885f10bc61e442b88563132213c42718b910a621a8c6a81fb10fc21e8431086e10e465d8cbd195232ac6528c95192e322c6468c8518e6319407e842d085231146238c41186a07dc61940fd98aa313c62880fd0881112621f843d086233446698cbf1982111465b8ca5192e111e6418c7b16da31f2222ccc1197e32a45bc8caa8887110c61884111865110e2148c3488831ae4595443f9936105c64e443d886210ec6434431887a10fc218842d0852315c62c8c51188a311c6208c3503be30ca21fc43918cd10f621b8c74887710ec21c843518d110ee21b8c768873317c0018c60886f31b42098c6e886b109c2188c5a884f10ac2138c4a885710bc2158c3a885f10cc2178c2c886710cc21a8fcf1f9a301a21ac00b182910ce2128c228863109c2168c48884f10ac2138c38885710bc2158c2a885f10bc2188fcd1f963012218c00b182510be2128c20885b109c2148c36884f10ac2138c28885710ac2168fcb1f92300a216c00b182110ae2128c1e8853109c613842908563f1c7e28bfe8857002c6064429884a306a213c42708523f247e38c008853002c6074427983a10965928c1880172c84605400980122f24005442380122f1c005442180122f14005441d80122f0c005441b80122edc005400780122e9c0054005800a2d640034419800a2d5c0034417800a2d540034003800a2d4c003400180022d44001441580022d3c001441380022d34001441180022d2c00143f9964e2c8c5a243f5964a2c845a143ef96462c9c5a043df96422c9459f43db80162c7c00443d780162c7400443d39626002a1e8cb0900150f3e576800a879b2a8c00543cb9542002a1e0ca9900150efe4f2800a877b278c00543bb93be002a1dac8bd000d0ec645d8006875b22e400343ab916e001a1cdc8b5000d0e664598006872f22bc00343959156001a1c8c87900050e3e43b8002871b21d4001437590e2002a1b6c86f00150dae436800a86d321a4005436790ce002a1b2c741000d0d7e39f800686b31cf400343498e76001a1a3c739000d0d1639b800686871cd400343418e66001a19fc731000d0cf6385800286771c2400143398e0e000a19bc70500050cd63808002864b19a400343238cce001a183c665000d0c1633180068607198400343018cbe001a17fc65d000d0bf632d800685f7196400342f98cae001a17bc61700050bd630a800285e7184c00142f18c22000a177c60d000d0bb6305800685d7182400342e98c0e001a171c605000d0a66301800684d3180400342658bfe001a130c5fd000d08962fd80068417171400142098b86000a103c5c1000508162df800283ef16ec00141df8b72000a0ebc0070b6e00120e9c0070b6a00120e8c0070b6600120e7c0070b6200120e2c0070b5e00120dcc0070b5a00120d7c0030b5600020c7c0030b5200020c0c0030b4e00020bfc0030b4a00020bec0030b4600020bdc0030b4200020bcc0090b3e002a0bbc599001105d62c0800882e715fc00441618af600220afc5790011057628a8008828f143c00441458a1a00220a1c41d0011050620d8008827f0d1c002413d868a001208bc3410009040619f800481ff0cf400240e586760012071c3390009038619a800481bb0c0c00040cf86020002066c2ff000102d617d800081670bdc00040b185e60022057c2f1001102b6177800881570bb400440a983020012053c17f000902960be8004814705ec00240a182f2001204fc1770009022e0ba8004810305cc00240798282000203bc13d000101d605a800480e702c40024071815e0012037c0ad000901b6055800480d302a40024067814e0012032c0a50009018e03c800080c301d4000405f80e6000202ec0710001016e037800080b301a4002404780ce0012016c063000900ae03080048053017c0024027805a0002012c02b0001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x32e466680f919c510ce2198cb3098203f466444b5898203f425a8ccd19ca002c67f4871832a351a215cd5b1ab221c46a4842b1a9521c621b8d190a22146c284c1951a8910de28488710972339421b84b5199d21c667d84b919be335466b8cf919da2e0467544b9886e332c6648445087310b46574437885a10cc65a442d897221c443a8437087221bc216487588523202438c869192121be4378b2b189e17c4628486f989e015c628486d9c16001c70647499c8a001472345639ca6233c72a455b9e16274478444ef89de156c59b8f6b150e3db2277cb2d1ed613bc7b6455b9ed6137c7b645578aae3e5c2ad8f948aaf2cdc2b18f970aae3e522b1c563167912fe7d984231f6912ee7dd80091f7912d62198cb9097e21a421e8c94886712ec2198429096910ce4348c92885331ec2198b29012231f20cacd3b032a34ec2148b330e9234f20cacb2d1a7a065459d486b9c6e229c71c426784ce2cc214bcdc1052e370a434cc8b013a3232433cceb19da1bdc37883f883cb3a0c74b8e991d123a2c73e8bb31ce907862e686a681032cbc0f0808103c921961fc8863882e0fd242fc9b9136e2d2242ac7f30fe21692424c92d1691211648589150bda0ec41fc892516910ec649183b09077189c3de44ab9e9e12ac7a843b192520fe21cccb3707620e6450d466f8cde17342e3483782de02743ef826690432cdc50e8bf1143d206659582ff06461b1a405c81110161812408c80d1022169240bc3b9075e0fd2138c271166111ce59d84f708e5155e2ab88158ab62cda401cb2d0322138c0df47658eca2cb20cfc19f0e922cca2adcac10ab62cf23ffcb2b0d921e943fdc6d507f10846107821107bd1fae26c84e1168d1f2e45289708d5b1ab459447bf96de096a3ddcb2d03122cb40a981ed03851ee613b815304b91ece108807a80af015c59747af892a125c1fa47ab8182030c1ef47a7966a25645f8895a8f4b2cac36482fb0d891e0e29483808eeb255459a475f94322cda300c9710c02259a3aec27704dd022e133826d01161bd613c83f48de7023c07446ef8de61bd45a446ed94be296c52c8a5d07f21bb43778b488eb33d3c5308f508eaf26444ca83f88eab2f844d043bf86ea0efc5a4475384ae2da412d44df89be2cea246cb3b09a22ec42654487891a2e2c24342879b820a1c6e146fb9d5e24fc75846f98df21bec5a4474f8c461a9a3a0c7790eea2d2239fc7770efa2d2239ec8c707dd19863308a548ac73e547cb8563158a2cd239dc7ff0ff22d2239cc98d130e0fe239bcb8903cd1cd619e83ee8e6735dc6c647319b8209f46e1472d92e22f644b5411382262caa394c7150ca22cda390cb3b09ee1b0a385c95d16691c2659d870789f21b0a382c97117b625ba153c2a716651c0e59781eb171616ba380ca4f17ea294a303c3370c0d045659582db02291bae3a286e58e2a1c32371cb3b09911b0e2648b3a8d733dfc20e8f808cd726cc335460185fe180235bc8c313411ad67a78f5114d629b41fc46af96560b7c08a46ab822a2caa352c9cf0b6d19365f78ab4813b02743268b2a8d3f3aac760469b9e2a106c78b46679f42199a340cbb50a8119b63f58b308cd719cc46189a08cd32bf4599462f8c5e3eaa333c62f1f51199652d8a591691198e33986a88cc32b6c5688b488cbf150c5cf85388cbb294459c42a996660aa45ce82a48cb72cb43b283470ec5195e32b8b2c8c37186c596463595ba18d232cc66d0c31195e1af83490ec1195638d83f88a7f1564109853e8ca32cf42b785fc8c9f2cbc28085ae8c6f3d3c24c8f508ac73e542b18f968c6b22944b3463393122d22317cfa508423e9a309c6131655186e19f83410ec1185e5f788348c2b2cc42e28ae10b921f9c1a183f88c271b145ee86c68c231e843cf83ee8c1f2ca442086710d4d183633c86a68c17272c4b746099666089c1524607866a1d8a0f5c1eb165d181648d891d16910cb619688a91671180e19183f88bfb2cf410985fc8c030ed41fc42819b820a046e145df965221042ef45ff85522cca2c0c581166917f62aa85408bf72ce42d38474854b0a94599415b82b61c8459b409d813a193c59842af96660b6c15745f388ea2cf229ec53d1679177e59489b30cfe1a9a1a7c34f06960f7a2eec3f90b4a226448945db966e116423080a3092a0fd22e9cb2f02da13e4223457b86a615ea2e4c967072e25b22e2cb3115c21f822e1c16d09051706598816304e116fe39383ee8b7b1dbc3ba857e8b77083415745b99146259a2dbc96f17ee25b22dac22b166116ce56e89668b632a342d7c1e5165d16b640485a48b57243c5fa89128b532ad459e45a793f227ec1f745a5923e24641fc45a395ba2cf22d0c6ab1651167e2b785388b3b27144e68b488b3315c45748b308b2b2bec2c1457f92ee15fa2c1c9ab13462d222c0c53112b215fe4bd83f88afb1abc594457b86a20f7a2bccb310ade026c133457796622cf429c806104cd15ce08c811b07e914d65d187bc8a672cc41388b8d04d914c659a895507362562295c3c507860f7a294c39f074a0fd2292cfc31fa511262248e248a47112471145218892388228fc4491c3d14762248e1c884f109c69c451b884e34da28bc4271a6914562138d328a27109c698417182e234aa288c1711a51143e0b88d268a1b05c4692450b82e2348a217c42f1a19)) (q (ReplayFast.packedGroup 6 0x38ea3a4c7491c91158e2b18e56889337ec22445039bf2140a25bcdf7096d1ace6f984a48a3b257428e886d1be21acc700486d90da383a4aecddb12b737144accdaf12af36644aacd8b10f735d4289cd610a1706546a644c599e2110a0cac6b9032a144c2858d1319de13120cac1951a7d1ae666c8525995a330a214cc41085112fe61f84288977149425d84bf1f7112ee25d8fc08a4b149435c84bf1f6d1ae625d8fbe89df1ae47be84ef1ee51ae635c8f8690df21bc7bd84ef1ee121be35c8f8490d321a47bc84ef1edd21a635c8f828a47148c2ad8f128a471a6c78f45218a42156c78845218d363c7228fc51f0ab63c3228fc69b1e31145e28b851f10d6390a28fc7491ca1145e2b18e5e8a2b145428b886b1c81145e3a48e4e8a2b158c72e450f8a1e14544358e3e8a2b1d24726450f8ac6396a286c50d0a1e21ac71e450f8e92392a286c5631cb11126224850d0d663822286c86d1c2d140e29185030d66381a281c86d1c2912de29084b70d66381225bc86d1c25129628f84a50d66380a252c86d1c21127e24f8517084a345c287449f832a350a221c4430a2a14342818d14888706546a04429896e21a421484a50886127c43745d98bb2010459448499eea13ec7bb48459dfe3bf44228efd080e3bfa422c9af16691efe3f787f30fea1fc4422889b07f217b448783b1109115c62b785710f962ce2045c08b16611ece209809b0f65052620a819902d2052230fc0011196228443d46198826187c30c407b8826020c03d47b9882602e404d807a8ebb09dc0a987bf0f7119be208866e8dcb105437246ef9662058c3ae46ed94b2296c37786ec8e9f10540cb816b02911aa659486770e9d16d620986588a732b7459e8ae715ca16d429c45bb96660ae42dd4465800a11922cfc59f167913262648b3a88c71a4c3c7846285572ca43548bd50af9070659982a7172a0aaa0dfcb2d037e2e0c0e046078c0e2cb230bc617166502de20b80b68a83150459e49538a722cf22a1c5431679120e2418b388fd31fa459847e58fca2cc23f3c7e716611f8e3f18b3090e7001c439476b8ed62cb21f1c3e316692546000887a929f1074552493f94362cda496ca4d167124a652a8b38923b293c59c442188422bca45fc005117d246e5258b388b2f294c59c44238846165a353c6a71651245e3548b28920f256c59a490392ae2cd2242c09d09091cae0b78b270e550c26000830891ef256459a441b883627a222cc459166d23ce20a814887c30f8459a43e587ca2cd21f3c3e716690fae1f58b34883f106c20f43e987d22cd23a1c4190e8523ae209807a81cf039c59440e981d22ca2075c0eb165103be0778b2891bf104401741e783ce2cba230c461166d115e22b8b3688bb117459b445b88b62cda22fc45f166d122e2458b388913122459c4519883a14620f1c1e3165d235e0df8b2c80d7000c03541bb83762cb20e1c1c3165913462688b3a91ab132c59d44cf899e2cea266c4cd16751c3620a870c84d709ac598426d84da2cc2137c26f1661134e2698b3a917b287459b48bb943e2cda3b3c76716591d863b08b2c8ed31da459647638ec62cb245cca21166d21de55a8b3c906b285c59b410d821a2caa085c10b16551b3e29d8b3c8d9b0aac59942ad855a2cca365c6cb16551b2620986188d8f1b3c59546c58d8a2caa2cdc6cd1655141e3638b2a894320d4599449b8d922caa004c0090b3510e624d84a1168d1096283842519ea33dc6768ceb01fa21dc2128cf501fa33ac6768cf70db62cac66b8cdb198a10e465480cb195521de59481211656335466d8cc5087212e665486911955109643b84b919ae335421284b919aa22ec43b88b90872331c65684b710d210a4252844310de127c61f8b5f188122ee25c8cd510ee2ca46608cc5117210e2212ccbf198a109421c48b9995202fc65548b7841a22d616b82b091673b6439c8eda837b06f459648b186aa0d5c1ef48af965220fc31685a0915b1dec2bf45b3914a16ca455cb2f033205a422348a9965e058c0f681ea912f274c461891282230444595488b931e264c5a4486f90de314a25cc4b919bd155e2ab8f9a90f3155c7cc487789723382214c42918fd21a64348c8e90eb09645c3825c90e30554054825a874f3a241d38e8a90c337043fb8dc290bb3b644be8eda8ffb37043fe8dc28fc300141fa46b39bfe0b646fe46999b9e37446e08dc31b6a2e946d6465f9d12248474546318fc22cc22f8cb2901d22dd407344fb951a13ec59c45e182da122a1c1c38716ba0e0a02bc0570be22caa2e3cb3b0b8b13e426441e983d22cba264c4d1175e1322260cb37062e158422c44b592f225d45a444458b3e2cf221fcb370626125422e40f18c5a18c4076cb2901e22d74076443d966e0c5c2a9845888672cc413a826e88632ccc0c882b7055910be598864b0b890b9e280818909a90b7658185e085b30b6416e82e7165d0b7642e8b2a85b32ccc16c82dd16622184595422d845e08b41ef442b8c961b12213c65f167905c60c882a682b70fdc4be8b3482b32cdc26d845881eb10442e340d182b2056c596400b885621c42138171086e347421784b50866002c218843d087e33f46758cff1952111407a8cab195233b46758c7b18fa034434c8b2881eb320c64b84c1195632a46768ceb1916323407a86b3165513066528c931946) (q (ReplayFast.packedGroup 6 0x10b62ae842281fb10b407e8442971b39a473e4b8b9ae21dcc6b94b899e9e29e47a84b859ae207d46b9449389262cc25c0c57f0e5a16dc44e864107f12dfe59687190ee61da25bec97b0c8225b25bccf331e892dce6cb8d9e900b046c59547579b8220146e143259db21d5c76d4303864a0c0c47b4b6f8fce0d0c3184b6d8656259a5b5c4b512e12d8610b821907bd2d7e04c80b696bb3ac475c4b5b8096078a5accb391e8218dc4f38f471eae2c62249c64312da0c943f34491892612423fac97105fe259a15fcdc1101e370a15ac2bf056a2d1a387c70f0e191fbe3f787f49033206447b4ad196621fc45684b578e3e2cb25aacced19d604c409b83f4969f2d3c5954b5387f215fc44c897296a3067c5964b4f85b6042a3fac7f516912d3675e8b4b9da23b9203ec07d11d52d1671383191c512d0e59982db168306741524b3f89ee134a195c32b06112c9e44c8971075a2452592cb1f0afe25b2304c2d70c112c8644c8914963f2f6c3218b0a85c71d8c1718768963b3cdc58dcf471ead056e0ad83f4963327dc434862f1326142433384ba962f1c7c3b0449189222d1a58ac7f307f12c4e6cf8db496231dec3b04a4b94962cea587cb3b09f224ba243c13f090d180e595864b12da172430186ca961b1fcc32187e6961715fc1fc889912e12c2631086c8960f1b1c5ec849a960b2cac36986410d952c0e59e821b15e715643674af1966a22245678774902b205459d4aef8c8e1b22576cb291376175c575cb290c5a2134353492f967606743614815833a140436145658aca2052495c92f12562d2256dcb3709c62cb438f8a871175298e5318b3095af13ec266431986360c6459a49b5934e26d4332488389f61404485461f9106187a569c4e3007e0dfa136c26b171209b2568c7250fd12b2e27d84cc8e0f06243834ac7910e20d209cc13b02722d1a560cb2d09c6055c560819303792b0659684e302ae0c3c56081bc958b292c5974ac1831a0f7a55dcb290dda29442e882aa95732cdc5a4866514fa22f2449c87d1126254242dc85310b6199255bc7a509360bb452847018e022ce255ac2d505612a963848b2e95471d1c3a283ee9543053454fc16b11e52a760a6818311e51b963a286e495372ca431486d30b412a663468b29135a18a436988410b412a5e1fc85a5113624521d5c8bb07561d7a54ac9ed13de0fba53fc87f12a129a60ce8189165a20f40cf84a094cb136c5254a638c7e1fcc52ac66d17ce1f9a526c9ed1499088e111814894a70f7c108814894a3297452f83f88127024c5944a4f965a07c401e81be8e6f2cbc39b85ae949b220430f4a4b91aa2e5c26946f396520b0c3794a3385a20b845a34a29861a0c22513cb350ab2021c1f1453f8a7e2cf2512c8571661288e4a98a21845608a41ef4a1f96520b0c04180e8943b05a447941bb965a13ac0ab81bb171e06f20f6c1ed03e20fd250dc08f07c5286616a82bd030a0ac2243c4871671285e59682c3029a06f2265c9eb0996136c59b4a15806a068446f4a118d0a1b22507c89f12a1101e4d784071669282659a89a90ee927fe26d847293f7136c1a684ce93eb3cc47a1451f9e4a3c0428f498f9dba3bba4b1ceb51d9d258675a8ec892bf3a3c751495d894a39e24adce651cf11d267328e7e8d671acc3a449599b8e37724abcdc71bc525562858db0926f366c6d849359b3636da220c4411b1901460288d689123353c6b4488f80a2358a436cd4f1ac521ae435898f1dbd21ae2b189631d95158e2b189611d6d158e28e895f1d491476286886d1d211436252886b1cf512962b184a50a1a147471745638ac6399a252c87b094a25746fa487b90ca256c6ef48658a2625646e445138a16255c6d9450b8a1625546ce450b888221ec6c74441869e144c6bc434f80a2142c6b241958826004c295844080a313140ca8d50805f003c006841100a20d3c01747818772249c49883af10c9196631084130f2a191c32c46eb882a27d43d186ea8bcf2a542f3472f95d627fa37fcaeb11211ae6575872e8bef2c143c04593960a1bfa2c8cb050bed155e58289368a4b2c0c4474511960624d2199c593066512ce2c884b2863f164418f442d885a1442221c42d19b6110c35c8cf2898b10b4262852519b913be2778556932326442ab499589de26524fbc991132927ce7a68f5c93e33d2c7ae49e99e9a3d6a4f3cf4b1eb527967958f3c93c73cac79d49e19df2148a4efced71dd5277676a8eea93b73b5c77449d99daa3ba24e8ceab1d8527367568ec093933a1474d49c79d0e3a6a4dece871d3926e628b8e70889337a422449b79bd611224d8cdbf1ba5267e6de8dd2933b36fc6ea49999b2a369a005c00b1b09146e0058d828a23336c262442d8a2210b46584511995a331a25dcfad097514267d68fb0884b10946b6449f884a35aa005c425001635ba21bc49f1aa510964cc85090a36144421284371a35266624f8d56932f127c6aa44bb9f5e12ea317cfa30c5d155e7c98556932b3e442ab48799f1e21e24c9cf8d10f113be7b484ee93233d9c277486f9eca21ba434cf6310dd1a6e7b088688a473c1c29145219e0a14822adcf030d36156c787469b8d363c6a4c7cec712c73acc4b0cea112bf3a34436ce7710d7158c73145179c6a145a28ace330a29143e718850e8e9338b428645638a3a158c3a48e2b10d6) (ReplayFast.packedGroup 6 0x232439e4ca580aa2cba640cb2f033a3202590c9cb164116362c68b011665328e59589d30d891bc609086f11651310e6218683195603f466b8cd5183a02f465f84c498872ca466080bf1956310a650c6790c421e24648425b892204bc09a87ae80df0954037825a993f2cc46d58861193b36d46e54c0f965a175c6074c9b965233046214b1d98762c725e6c9d31655071e01c81f1038d0a1e5e68b3485030a1c1408b4696bf15cc5af46f584ee1bd263fc3a118fd3266594803f0586039a64bc0b704f22cc264ac48301ca122a649cb3117a62dbc3014c918c921b221a5c3c3061a0d2c36f4c8f806a0dfa18acb370ac20c542ed4439823a047c21c85728d33374434c8dab1b6932361568b770549322e2e680f4991315743ab83f8901f37044078dc2808f136c3c1402d805a011c0734c69817202ec1ef4499893212b459c83f514d631a2643cee51eae3bd47a38521190b30ec79b4c83965a06346354c818a02111a63fc4d90fd6313c200840d083d31f620386a697532ea41f34c7b8c520fe24fdc50113f5298659c84f90905129e2538a6116712dd634a869307dd28260478091141104360858b75021931e604e8966953f066454f4c779396259a63ac16f11e531ce311888107dd31c642b863098db31b459b40939082053459640918122024a635cb2d09c631aa637cbf500060fd262ccc59165d31b649f8be3117131ae01f81bc8f070d343c1414b829609dc3a94c6980060fe2402c8a312a11a5e33f8697100a31725b8cb3104de2dc41354b63965e079c5b181e898cf0534632c2c304a9318e0a884588703316c1c04c61863222041f14c5f918e29fa62ecb290076101407747cb93961f2a62dc03b07e9316602582df088d177e59485d70bbd201633f868d100a2ca21f5cb3507ce0fac043830d07bd02fe05f86911655315e73a8e931d2a197c730895a98ab0eb41fc46878d0e2bba3fdc6d30ff5314e18b84db06fd02860de80a111ad2f5e595849b17ae166a628c311070d313e08e811f168d313609f83f498972cb426d8b370e3e2a1c3b14c49950e0d34266453b967a154c29d4c47966e136c2604c45967a15642a08543043e14aa621c0fd098a2fc466a4c1386fa2ebc1c24bc98ab20f8a5cec41907f12c6659a8ac30635240e59a8bc9120512fe58c84bf17392c6659b84bf1e9227cc6098b18886f21246af8b2f165a352c5c284371ace35ea5acc4bf16b1278625f8b18932312fc4c84845908a278228fcf21108a147a34dc4bf0d35156e422855a932f21244cb46b3968a1aca252c849168a10a42528e7e8a1f2d142874865909210a44328de28a2b2d1428a49b9968a26e224fc849093d3106424843680a310a44248050884b2124212456388522d1442485631d9114364248b45085214324aec42910922d144ae4955909210a44aa4513909210a4289451d885221245a2851d1d45223e2148849111d21ee424842910f530fe214884910ca3772220c849085211021a7c84908520d3a262c8490852131207ec849085203f2285c8490852142c6db4999801626624fbc4bf13ed13be25f84ee932b12fc4ca486f897e21ba434c4bf10d1279679089e493c73c844f14521908a1482291c8451df6148a61ecf211e4d30ee7908f28987319dc33d83ee8b772ccc16b85ba805706f401581c28337065c0cd83de986f05b41374c35834a069c1ef4c33899e2e6426948138e62373a407c813101e0fe2546ca8d0d8530c627c816b088d30be56f8bb1957a2ec2616cb2d0ed62f8c3b24c2b83c62e5c0f541bb965a00fc16181ba98533a243c08e8a984f2cec28081a10d852f364d68bcc984b370414a8dc298470e9401d83849843190c4b54c1f96660ae40e04c1d99da1b6c6754c1b94a227ac3804c19825e04b43f54c1793d6294445d4c159666067416a82ac98273d5c7ac87591e823d12608cb2d0b9a303e4268762981b3d3c5fa8f508d9b2ccc16b80bd0d99302e21488491abe1102604c4e303222352603c40713410e8e1c083a187420e8c5a340eb965203ac5b480ee8bd317a42e580f4980b2cec2718189099d300e0ab8c028de72ca401f84050de5300e01f84eb038d30066b88b850eee2cb25f5c7e317d618c2462cb390e0222943328a8b1235191646088c507dd146e53084a91671002e424851b180235745ff86450015300624f800a97ff2e146a448499a1e034468844bf90922cea214cbff0852176425f4bff965a12fc02184288c8b10dc212439b8d0e19143644049809200c446f439587360e544b74bf594f229dc1fc4bf199da0484675468b8d0e1a2c1f74b0d961a2cc25eec39b072a25c2019c03311bd2f5620389a083ef07dc0ef86c497a71b2c13086c48db31b5c36c8b4886372cd418d8bcd8c5a1dd25e4cbd50e152f1e59583f90bda1ffa5e2cb2b0da618fc3654bc389f213525e0c6450b692efe599819d05b60aa2542ca8509bf137c59b4b91966e17b42f783f907de1c5c1cc46df86520c2201bc03711bd184e595864b0c251b7636f86dd169120665c88818977b2cec0c88bbb89ba23525dcc5ed165e2ede16d8b2a976327ac43b4b4196660b545a04bad92ce2c9c4b882ff07f12e9e5708ba38c96259a5cecf4913e62c645cacf571eb218dc79f8f4497230c0417c8506971f35c41008d728abb37044008dc289cf357c436444389ce)))) (q (q (ReplayFast.packedGroup 6 0x112668b89171b7611246e789b91bca2724281869f109e27647408ccf1d2e279c7548d0913c11ace68b86b29ab3345c28149b79a2e26da6abcd170891143668b850c92bb345c4ae451d9a2e14726aac4db167527ce79f8b390ab63d1c25f89f31e66278479787591ead354e59982d50549153e2a784229aa32ccc2c58b76891f05b42474d4f856e2ad26a6cb41166119ae4e9866a9a8f2ca44dd85d70d4d2c7659e8ac310ed1b8e28086e2939b39a474181e5137a3aa44e68ebd13b23b446678ee513ce339458e89e09a8b2cdc0aa849708bd2dce6e7869910c22dca12ac56104a9146e253851b07e9350e2cc856f12593506572864912cd34fe27284db104134c659d84e3032223525bbcb33182a2ddc5a04d2f9a622fec6974d3d9ae21dec6b94d3b913225dc38249319d1224c47454d398e62372a69bcf2d1e6534d627284db1069037e28d80de99670b8c65987689a6715442114d31928a250441a4d2f928a25043af4d2d9672246c5fd892c9a5726a4461875489333d3c7a88a6d093134a659d8b3f17261c825e7c76b179e1da206ec0dd165d349e53e87669a4b26a468f48439072210c5a44ad3880e26a456945378a6e2cd2637c00507f1037e2538c6e81b7036c06f837e9a4715fc67d86430b6d33f605184609963191c3624c7b858e0b6415645b3966a16043148cfa8a6f31ec2c0452f811232c2296cb3512ee33f206ec52f01ba0004691852f01ba292c59d852d0a6e033c26d8b37139634844f585b315fa2ccc58782d5125e20dc27d84749a473494598852f1a4614bc5258b3b13d6136c59b4d239a462bf45994d2596722c3c57e8b329a472b8459d8b0f125e13ec4e588a50b6611d449486490e4e1c9430083ef119a17ac4414d21967205b45304d1f93961ada13dc27b04ea2d1a68ec16f14c1346e0b7826e8c3318f430c4167966209dc0b38b709a331e4c3ca83ee97972ca408c8cca95372ce428285c28d5b2ca43568bcb1535345e6f782c71bd910962128d5f1acd12667a784991ea1345659b871f1112344e41a8d1197f61d7a563cb37159e1fcc3f88a51158e0fe2687ca5f166a294431485808dc31b8437383f88d231a443614d0d8c962f4a1f4c0e101c60fa2685c13f022e0fa22e1cb390ade170a579cb3d0a562bca344cb29080a00fc2f8419598d20652342c6850d120fba0f9c1f303de2d1a038c6230d9101b61fa86f5011a0196036807100ca02da684cebd1eae341e7688f471dca33946424d059a9622445968d7b1afa2e146ae886c8c1318245994ab5841a2ad2681c2d905aa1f9a680c85d1dc11eae59982b90f560a9a369cb2d0ba21b4a319c9810c6533fe047825499fb221c4814cfb8afe0fe444e89708da7099461646ad965218a436986ac8c272cac4ea8612974b37041488dc293632ccc1538b7b055926765648420922f26c44ce8dc11b8636e46d68ba51b550c0648b83010d4d30f615c8c3b84360ac255bc6170b1a2cf21e7c75f079e22f23a7c1510e9d279617682690b350e8e3f583a290b72cac42d8ab693c72cdc3328b49159224fa422c84513c9148e29189e48a1f148c4f144b7896e143a24fc49f1afd10962128d8093cb30ec4f2455b98763ce228bc55b1dba3bca28ac515168a145c7394ae98a2a39ba427c5151cd9156e2ad8c3c8a433bdc290469189f62cea33ac0bf0cea2caa2bacae90aea2cc2165c0bf0d222caa163c2c7165a0b2c4278b288d1f02fc3478b2a96bf00845af4cf99652046c63480ee9837306c59c4c17982e2cda67bc6250d0d27ee4fd8b3a94372cd42b08a1a9897138c6254c038586300a604cc09167530c60cc8c30985f30bc59e46d78ce2214c36b849a8c3f27b430f4aa5833e2a92383c70716752b6e26d8ada958b2b1459d4a118f1e18945084aa183062a8250ac3531429178659c856f0bc106560068194991b0d5436f4033809e00ca5cec927102e24c45ce4499895e1262619cc8d166530ae6158b2e964730cc59d463b8f12187431d86c88887100c22147138f1a1c4c3a2870c8c731e3c31c861d142127fe4ff8b3a863b0c6418e488d86322c8c4464c01980235ca448c997112133d62c78b3a99a31e246684beb97d62cc2679c611185d33c659e858b0d9d33be55e8b3c9763229459c4683967a2b745d845ff95ba16a2062c9a10eaa17fc34180c5165133a659d857b19cf136c46a4ce59dea1482671c6470b6d13b6276842299c30aec1598b4699bf2ca401a80ee99bb17642e680ee99b71c5c3864cd996620b540b4827099a72ce452e889d123916d631185b499a3189464840cb818e03241ef40bf817e032c5944ccf908a278a0c3ce611cd100ce05d8187006533363ac8b38995f32b41db8b4696cb32bc42e8b3482232cac0888b650d550196032806704b1332e594808901d9332646588cd1969331e7708cc5987a3bc42ad4cc3952a2082136c02100322cc437a809904d932f65388f50997735c439f8d7280e709b4598407180e201d412c406d80da01cc12c4cb9965216845e586ac996f13e459c48ad9ae235cc5c588ac996b1e643cb83ee99670d7c1fc4cb18042007c00c86f516bd325e04e864b192d32be76c83fd1db50496010801f19da33ac5aa81251652307459543b79d120edc7454cad9d160ecc7444bb39d122ecc745498f931e147a653cb8b185123264698e608e7b) (ReplayFast.packedGroup 6 0x1e1e3c38e2c9ce73a24745893116b139c62f68bd69c07148464246a79c061a9a737cd4b165a39665978d5f170a396262bcddf1766315a09dcced027633aa736cdb10e62372a099c13304b5399e62780ea88672cc416884329ccb37946ac451b9e9e146c7a84d7b9af63642628c39f18a1119e233845c873718941cd4e639d26377a72fc4190dc139762388a509cb7023c1f64e5990da1cca72bc21f04420f7a72ac84f096e147a3c4c5591d5d0e6e3c4839a8b772ccc05e85ba97831e645e04e539d5e147a445c88b1ea112fe6728ee1097d1fc63928a5f0e3a1fc43a14e4192ae147a5c1ce9713b22bc46678ebd13ce3b44720425784ae2e0c12c4e518436375a727c7331b4112fe66284be9c9b38e428f48798e6624da1b5ca5906d62942333c8790ccd257e4ad87f912bd392e7358e7c9c9324dc6c74e479d9a39167498ddf1d71390e1488005191136c66d08db09c83321c4f04e3f800a219a71ec4b71b4237846d8cdab193e36d46d84e3b9d9a331a71ccde1096d01fe03f88ea84bf1bd412f4e37997e2ca45958cd5183a255271ac12b168d13ae59b855502ae13ac22c487b90f61aca719cb3709d63712718c9e7190a2c6e58d89e0911712b425783f486d72ca431487a70646222c1b585a09c5f3d3c6db8f509c5b1c9c66d4a15809e02ec50a46858d0a0fbc2f780f490230b4c08742298452204a2d6c8110b5938ae2c885e2805f00d40174d338592102c69948b7817a0ae445b4c63966e15546314e2987de28463238a109b8b371459b4e278ad2152e2a585409c4b256c4af4e23837215fc32086a4821b04345954e218aca150a142cdc1050a370a70fc65b0ff5387604c83f49c3705444794e199d1224ac7454e178ba21b541554e1585aa2cc222ec45d166d384e04e89669c23227439642cf859e0acc1564e0f8ff60aaa610c97b184137ee3cc8dfa9c1b2b545a44e0b8aca37b2704c5990aca1502703c67f0ce618245954e0593a62682701c2990b41380610a879b054e0adc5994dff935a1a9a6fec2ed04c224326fdc64900e137e62bf86290f4d0bce17983ee941f220450749bb8c5a26ea6fbc16f01a223ca6facb33041a30526f9cbc5178d37c60e78bc69bdf09d41384bc18c462f026cccb37110e36626f6c52d0a6d0a466e082911b851b1e5ec86c68e032ce452889290e02226c6f5c72507f137a604e82709bc705344794da9910235d269bc7250e010c0e20b83f8808b14c418183f8806300c4022495d92ba257a68bc91117a224525c3c881050d2d6649383f8968b272c4d049f3914a27ca492c7f30fe21fbc49283f893e727544e6c64b15ca259a4c9c16f0e0121ae4c98666909326b43ce44fd89fa0e822a3cb3d0a8e15a42a0454d8a8e15345a3479d8ce6273c4d0451f9d3e2e1c4e644bf970e27ca214cb870ab612fc5ac8d36817f3a7c05f879d1a2e147c5a28429109221ac77744499d3e2e1c2244d95970e12fa605c79d017e302a4f0cb8713c1257e74f895e894b1e7405f8d170949219605f879d10c9274674f89d08d3f3a7c34f4051817e01422b1ce9f017e1e7468b856292bb02fc3ce895c92ab02fc3ce89548a2702fc3ce8512911f02fc447487b817e1e7443d4c3f817e1e7461f4441817e1e74220434f817e0d3a07ec0bf01f91cce3ce87328a171e7405f850a93331e744cc400b8f3a002c6ca8da88c5f2e1c3174667970e199a6efce9f1d4d364e3ce8d929b231e746c84af19d3e3aa24ddc9bb15e137764ea8ddb8bde242a6eac57f0e09202e45289288b5b202c2d68604808b011446f4543967a150c5d086ce9ba72b9c4b34dc98ce21fec3584dc792ca01c258ac7f11629053e0a788f29b8b055c2aa84589b7f2cac33889d5160a2f1a28ec34306ca1972286c79d1d3e02fc286895f1b0e14726dec7311b5536de28d841717e936ce0038b469b6337346cb89369b5f1e7405f888f0e662ffc2204da7851a2d1a4abc957096d09560a88254889b159422688891171362609f80a907e91c2e444870a9b0f2ecc73a4b87970e2ce47ce8ae71f3d2e1e7ce85751f3d1fde6dd8698852b0da45348b2e850b1fdc1428b3085230a5414883f49027053c50e479d9b0e08546c444619676138c525421d966236b46dc8812842b0874599879d042a2cc222ec461170e11726cecc851e8d366e46588cd07dd323e2028c8e8f5b1eb46c14d99966e297445c425d966e0c5c0ac402b80561d7412e4d8f92b21aca023c3f50076011a2eccb37062e363a021c5d900862cb26c7c55308c1363661a88d49b1725844c7425d8dea0fd4046825c9b0b2cdc52e8c6c850737041418dc29b07365c3988d9f1939360605f8b2b19ae2fc41a74cab89ca13324a8c95107dd32a60a88148993702fc5958cd5183a0d3a262c6f504e112e605f84c5193502fe6548cab097202fc5954d399b4236d469c4d7f909e3a026bcc5530a762e842a14d779bb220bc6eb4d758f1a1e3c1f74d6b9676162c6b544c5898a03f460e8cd68e172cd44d4870a9adf104c1f74d6d8c9625ca6b5c1911ad3138c2664d65989e04e424d4d63833a2ad2639cb35120631cc3d34bf78cba2fdc2cb4d6194a2357638d88209ab72ccc15b8b33043605c221fcb37062610fc5c38460902f3a2440b8e8a9a1312dc6e58de08ff33a245ce8e8a8a071fe43a140a5814a0fd225bcd17096d)) (q (ReplayFast.packedGroup 6 0x295659588571df5243e52a8b308f9b294449f41c39e36070a3d0c8c316621e1454b41c3967a13ec57e81c289f713ec59d41c3965e070c27c8b3a8f3f2ca46608d8083872cec78d81c28e033a5c4e841c396662cec2c78b2f167a2cec2808b39165a2ccc0c28b310e022cb45998b2f030a2cc40e181d50f9a243a380cb37149a30bc4f587cd0f421e7c3088e0105b20b6c6cd82cb1656274c2f787009daf3b3476b4f379b1e218475e4bd79d7a25545eb4f318cbe39825ebc8611b1d2ef616d8cd4921f2cec5968b37165e2ccc0c281c303aa10c410c82170af62ef20e1cb2d09ba070a380c701121e0bb45eb41c3965a0adc0e147cd96662cb478d8c2f042a163c21847019656328c31f87cd0e01070e0ab81c29e57248c4924f29800a2c52192c1b906493c9e39989589e0b3c147724f25967615ec6984f238c9225ca790cb3d0f162c723d5cb610f553c7e644800305212fce4b68bf312d5380e7ab8eb91e8e3b347014f1d93ce3ae44f08ed3190d3c6e59680b1166e13746e24f17935a35e45a24f0f935a1e02784cb310f0a1ed452a4f079f16150c2aa8e929c6b38d46764e7f92ae39fc25b4e9d9ab2145254bc9d310ae298c2d28a970bda16aa74acee10a41281e5038928902702f44094a7b94f6296445c4e05829a05222aec55d10cd378e5748e80837f00e40df4d5b9dc614823dcc22b0f7119b6166854e8a732f6c33640b1965a163459d80b11352230c76a8538831b06346f14bcd952a317c1f74b7b983a21ea569cd9313a23a7250bcccf1d2914e66ad87ff059614e238bc3ef152a1c5c3af47ff966606446ad8b7b0ffd1e063398e048a732f344d044c3845a0af415841458456167a0a1c6950d262dd454a8881100902c65968f0f0586163459d84e3007e3c2478384fb1e2e2b4c1a684c3142e06fc050857b010614e4041814509c634cc01f84f50442272c3aa840719320df40588143168e2bf42a545399672104c4e588a50eaa24542038a1f06fa17c40318781165614e452f8f1895a72cb47878f091e0e2cec56989cb0ea93c666ee8a9512513c5e7838f090cfe26b45a24f158f0a2c543de4f138e221c32788ce891d1632bc003892a9e1f2ca4784867f135a3c1c5a24f0d8aca2af43674f0b935a19fc5a24f09965a2cec599819109c616346ad8f09007e285c060857b1a613c26596858d16762ccc6ad81910ffe2dec5958f07165219d44d68e048a132ce456e880a8977142425d4f078b1a2cb44678461165d394e4658e531b353c167798ed0969b213c4ec8e81199e3a5c5a68e929daf3b947708ce51dad3c0e3998de49e031fbc56c87e69dff327c71c4efd99da1b846754efb9656192c4ea81f70d09204e15e818510253be607e886c9def19043684ef59d023bce74b8d909de33b144b04eef959e37b2775c559011e096209ccced027233aa2a5c5670a953ba67318ddf1262256c4078d8e9dbf14842914edd830a1ffa76bccc508513b564e58d2a9d9f2ce457288a51a5939b66cb8d9f126a39b275fced31dc9217e42f841a9d7b365c2898d8f1b7a30fa752c22b0af1394e5ba8cd092df25ec4b7457996620b7c2bc4dfb83a206e429b46778cee37ea6d3cdc11b860a5c6d34de79e9e037c7a84d578a56394a4dbc4b518e50656009801503291d3e10b874e8a2b26dc28a4af19aae14524dcc9b7137118be6ab89b88a1318bc28449d195e227426c9caf11d7d36465788ebc893f127c6c94425884a364a6accde71ab135f66be8d909bcb37945984c7f89c231fa6c6cd8d1675389e7528b3c9c2f385c5944e079c4e2cf26bcc2cb1c0d2a166bc8b3c889b2a142264d2f9a5e2cda59fcb3f16752d7e00f8b5e862b008400e83148f0f27bc3c3402f817600ba4ddc9bb16692fde5fb8b38986330c459746d78dae2caa746c79713de1c9c372432f914e0cba6c4ce8d1b6134e603a8d8892b334e46d846b392b21aca25fceb91da63b944b184be9cab2b544b848119656313c4088b469bcb36b410e8d391bc337946f08d591ca93b2e04187b89cf733b46758e7b16a939366c18e4c9c8324dc7204c719662192c638433596722fdc19a88209d932ce452f872317ed3b1e2aa86ce9d873b947628ed09d8315cc08747b3810e1eca03fc09500fd3ade59c8bf712522b9c41b4d4f830a353a61fcc3f0d65222e4458f4e9ca73b147294eb58dea09ba759cdd71c71384e2cc8e129d5b099c033826e96b32d6445f4eab9b96255a746ce8d1a713aa67628ecc917f15fc52888bf07f13a9e00286f490cb2b3c29644b790ca12da752c5530a56150a751ca5112511d7625a897280db1d742ac806c8cf319e433e83ee9d4308241f747ff96660adc10d82ac8b6b191c2da46c796561fec36387fe9d3f0d7c4964e9d93b23b4474dcccf1dca3a566728e939e7e2ce459b8f2d0eb238c258dc9e716353a4639989349d1f3b3477284be9c470744711495992aa1cc44ac48bf913a221c45f4b4d95e22d346724437886e3642682cd051b21377e74a8dde9d1b39fc6e54e039dc2380a72fccd701f9049e676812719d5266e6768ceb1cbe2d5240cc81913361e92409c2db0561060e0c188129c6b33ac0948e349d0f01c41f74e8594c62b441fc4e7f90c236b2716ce2d0d6539ee00286e09cf32ce452e889b125108a60c182289cef156c7a3447b80ae11ea716c87912b1) (q (ReplayFast.packedGroup 6 0x21747628501166e3d0c7768f2d00aa3e2c18c89cb1a562d144658af715f639847af86c309a623ec466884f0332067c1b1897112f625e44ba875f18d202cc186839d1d5e10346b487590c1e35046f28b311e7e084c222460f966e0fbc38a8a950c1e2ae467d883905c51d7e57e84270b32014c5958b2913962f845a288fb12ce1404269837106de0d8c3618199119a285402a875f1aba03ac324839d023e047459881771ac935a642e8f2d166e2ce47a08a9b0b6636c40038e39096a147c65eccbd1e9d35962b487ea9abb229c059896707be0274697c22100f52f06594837109b2399a3afc05316562ca42808b371e862bf4213831909a60dbc1b880eb023e04746cd87150b662ce47468a95166238843af45b38ad6159c3f540539602014c59485b30a0221244678bab09a516ce58085b286372b3c18d45b395fa014c2d98bc11662084c18c8b29135a19c44208e1707aa02d44e78b37069a14047a18c970d86104c0c4819f1a3a15942a0856f0b322ce45c0860f0cb6173454a4d1d966e14b479c853697832ca442b867110920d3442085010d8620540cf8cc90941183e59b871b14be22f22d9c34d1602183c0298b3104262cdc2808afd17822ce479d8b290ce2210470b89ad139e16ca307c0530a022bf43074bc1884e15bc3078b308b672cdc18c8f43084e0f7478685991d6a16ca307c9cf165226b459b86711082385c42b864b1782183c59b83191e86109c60c85990ade0f7478681091bd9183e59c85b71d1a2b942bf85b90e360fbc2e6860f1a5e3d0a60cc905033e1b0a084c109166d241610a821b094120d64b38c71114e3472084c71b021220d208bc64b17a62b9459b8b7d022d123e660848e80cb022403243659ebe1b0c28f8189183238e208bca511aba180a084c34506ca1f8a070c64712cd014e1a6805305b21a342808d651602273c070864b020a134c264836f06c60dc40cf81170b32259c4538905073a042421540e190ba3b141a68b0105ce35246208425001634cc6b28f2d074e014c776868d15fa3e2c2808b311b5a1cc410982df05aa0b841688e07133e0f7466a8dd707423abc07e84e71b4a087473285151ebe134c264837306e21fac0ed81cb1cc203846b88d5f109e21b44e387330d3e25644ec8e39199e39a40f28d911da23b946728e930ade167c05a8c9700c201cc37a813500d50e4659b8d830f5a2b3c6ba83910ebd35961a6850117562c042694c199b063524273490389ce368c3bcc21d1b06378238bcb371506327446987450e2a0f3c41087630ece294441c87788dc3296452d8e5c891f3bf4605410580ae0154362408b831235a2029c34d0a02014c0cf8b010d85014e029868d0a02273c04588571602134c3258d3306de0d8c5d5837109b227cc59c81170b3215ac2b38967114e23ec482839d10921b146b28104822f34ec325850109a613943618189102a215c3468afd0632109c05a8c970442020c0318541022e159479c84a119923c2c07586e10da224142f68dd4822f0b1c42080e8820b0414075408b939e014c3468afd06321404598821316022bec36184d303121394070808b0006045c59c8e2317562cdc52888a5091e16645c089670e5a1c6c323897912ea3d6c45e8a951342081432d87670ee2210a247c50109a60dc41b78b3909ca0f7418c8427016a325c041890281172cc41098e070dea30dc59c8bab011615b42cc88a512ce1cb404e897d0b820fd40448c18822f3d7459840e196621cc46d685010d8606246a48c41084a002c4cf82131d8a134c27288151bae0f747578f5f1c0e3e2c18c8101022e038407f8f4f0bc234947308d3306de2eac1b884d9061618bc64b84130106123c79f89030ada04e438b8cd5189e04147b18c7e8e2f2cdc5268f2d10ba31042128dad16623bb407e84e71b4a08746f28e651816213c660851f109238e446687171b053d8e16080f28e2f2b3c38b490388262cdc2a084270aca018c0308073047a03a44d6884912061dd46cd87151a5d3d760b68f5c87bb0f741ea86ce81171504213808b07ba02d4030831d078e0c7c1e44f61966215bc0b682669eb72cdc49d857f1d6b1c6c41a448f8ade123a61bcb310ade30da029c05500ae1a340298b31139e10aa64ec9a90e7a2682227cd9f039b327471c405380aa013402b868d0a02084c75a82130e62015466a80fd132e1094005805300ae3bb43468afd1f1614045808f5b0eb23b1442e89cf085636b44cf8f5f102a1b0c2698dd7031206640ec81cd089e35245798d5f1ae23cb42738eaf10da3694399821d1cca14547ae8f3f1bca0dcc7304eb5967217842b7816d022e273c2158eb49ebb15bc2cf8577016a325a173c4e305cd34ce2708d329eb72c042808b371756134a75bca951d6d139e44884e71af910ae42b842a9e9b169c4024ec196560204760485f8b1602f442f4f4b8332087c0b58e1a81ff038407f839c9e872a1c2694ef584ee3bd2387c7230e1d3cf60cf86c2992f14046138efb0d85306660c8c969e772ca433f88411532385c5284f39966e07440eb871b196620d277dc19907bd3bd60aa875290bf067416d8c3c8ef31de43a082eb05de12d442f4e2b9b96356241dc7f31075094612882350a7930be6c78c2f1e6d2f9e4948be70cb9070e0e18b3a9c03213c77a4d819c5611ea617c2971c692a5e0e2871d1e29) (ReplayFast.packedGroup 6 0x215c38f8b311b5a357c6cb85430e62359c6d18559133e35ec757862f0ef12db610287548f13357c6b347179a9231042128d671af6369410e8e65109e002c48b89b91b5a2cc47968b371bca147c3998e3910da360c25c871f18223302342cb3112061e242a140fb967a159478685431cae03ec598460f966e26a44448c9d0eaa27bc38b438f8826191c5b68c9681f70cac4e6407b960214044e7834d0d8624bc5f68f3d15fa2cf45f080531a521b7c59888570c96109c2cc85c912ce0e3c0298b0115fa2cf428089cf069a1b0c36f8b310c96109c2cc8967166e32346138e571e7a2fb46688c9708262f8405c808300f6183c07d87971b36227c1f78685180e3372307c053191a273c57e8b3d17c22c042808f3d17da24bc36186df192e2cc46688857017212846978083058e210407d80ec871f2ca4307884110921734250838f19690c864bc8b3711120c82500cf511c5e280417143219e720c8269ac16f1a5934562138e131a5d34464bc83209703395c76341138e5a2e044ba871b0ed21dbc0894cd1965606245f08afb15ee2bf45808b3110ae192c3658bd3084e16644b68c930c0625e440f83bf8e361da43b883be99532b946104bed89ca134a0bbc96702ee324a5efc57f1c220fe21eacacf07a9240e6d68b3118821094420883d1982365c25c890297832ce459b85b719c619041f78a510669183e59486711082196c3074b4f8c962cc259fc2e31b6d1b7e36f814501fd195659b8a511176366432a481198220fba307cb291082383a283cafd16790f5659b8a831a29019637a806507e90f265c58732878f083c65443a38b362f7c283427b87be084465441358dea04d413d436f914e259a1b5c1fb07e9014e0298afd16790cce5c58d3d19f50b461688dee865b04bc09a83f483b7072c0ed806a864325d42bf85d50c1d0c7e6628e471dc109665a3827b0582096218ec8a709110b966888d3484ff09fc1d042d397c229a2149cb371e862b3c38f8d12851f0b7c2e941f98d2633420bbc8a71535044e171876919f60d7c1ac8771096a10845a4410b8d1a1e1442b8a6881ff068477d4053869a014a04fc09f014e2d8a029cb0100a502be0b7844681570a4c14783f480a7014c2808bab09a5014e1a68b0102ee02d41ea850100a62cac02a80ab01fe0c7418f83c906420ccc08980af0cfe21041ea80b500a62cac02a8aa5078e018c030810b169e0b6416f84a11662332478540af865a0e741b184d28157044c0558b390a02014c59589ad0cfe2c040bb89d701162bec57b8755081a103c42083d5016a2cdc02a8afd06323d0c64b84c909a6104c110806300c2067c1b9836f06e213843148d9b16621c544f78e070d5e10d417188bd074604741b540ab8a02014c59589ad0cfe2c040bb808b081a103c42083d5016a2cdc57e8319154a2cfc5f68f43192e0dbc1b884e10442017403180610a960e8c1698111023a02bc22280ab0aca3472089c17707aa02d40298b2b00aa2bf42808bc101fe0c74190831f06660f2458085011656015407f80b51baa2ca46998b2b00aa14041e3822100c601842a5810d02260b94169811f0ae620441d087eb03f13756196839d06c6134a0fcc49d03f12f065808bc09abb1c543b14bc180a62cac66b885d1d8a05dc1ea8eaf1e5a2cdc57e8d5d00a62cac207817715fa02d464b8063165234cc2398c9706de2f04110854a9abb2ce479f87591daa39847af8b291a663bb420780fd132e10940058bf11982014455c8da5122e217c6eb80b51f1614041738d49181636846dd86991cca145464b84d3109e147c110806306de2f0471c8e071b612fb61b98b3e95432cc416f8f608a33087c55041f983f2146255cc4e7115f2ffc6bd4177960205da055c129015622bc12c47e59ebe21a2128cdb11cda084c765856f04a2294a3f1c1650ebf07ec6154629949a19fc4d68b45119a3a3433b83ee888b174415582eb18590f7655d86ed0c5232e20bbc34d0a022cdc7a1817715fa109c796805319ae03f44cb842500163e2c18c8ec510ba16641738d4909ce369448b89ad0cfe3bb436184d3102a067c1b98dd71396398431789a115ee2bec47d897112ce0f7446588cd0cfe210433b8cb51b36128438a8851086a0b8c25a8771163d0f765988dad043a084c2228e6507ba3c3459c8f3f109e3abc143875906c9183e3a0876482ef0d3459480531656217c6eb8bf119822bf466b80fd132e1094005850105ce35242738c0b1b4a368448b8dbb0d32399428a860f13523984427817709a5094e3f187e517da2cc20bbc3a7138e2ca44d48e61080e2854699885d1d8a3bb442f8dd7084e3cb459b80551f1614041b1837109b2272c7af86c303321d7c63480b3061a0e747578177081a1a7c6d389d9199e2ae410984450a8615a454d8f3f07461d64160851f0be238e41298e6c95732ca42138f2d1f1636ac6d88e391cd207946c88ed11dca33946428e931b2a16cc79982c1198a17c47708ecd1d72398c3a48d8f126e365c11b8ab88ebf0dc41b18b2913523984203859910ba3b147968b371aba03ac1ce811f023a046408d81770b661fac28d8b391e7e15a44528db10ebe25c255cc2530d9d1d7e71c86fb0a3d183e0298cd701fa265c21282e71a92139c6d28cc116562ca45f88c0b1b4236ec34c800b122e217c6eb8e650a2a2f8457e84270b32))))) (q (q (q (ReplayFast.packedGroup 6 0x35246208425107a365c6d18841198212e42738d9f1b761a6400589170a0224bc6eb8e650a2a207c40d8839184e01ec36181991e823cb459b885d1ebe3e2c5f08afb15ee3bb406f8bf106f62f8457e8b3d1036207c06f8b01167234a46a48c41084a20f46cb8da31082330425c84e71b3e36ec34c800b122e14044978dd71cca145441c86c30332309c2698f4100f63cb459b885d1ebe3e2c57d8af71dda192c4b3896d114e25f425a8a9b083a36ac31888351b6a05bc2b3856b091229c47a88d251cc2138463f884f02f203ec6ab437b99ae302c7368e3915d234947308d571e9e3d4453a8a710b0612d40bb8b4486772cc42b785e1153605b41098541028e229c06783270aa2259c64b809d00c601742bb826b05c204d4076417791f625c207dcda71a11037e595864b02ed01ee1a68af701f62bec03d8b2917c2037c59b89ad0a022c0479e86c3031211145f68afd167a0cac59885430aca15646f681d10e36196c32a87690b9a27bc3b8876f136d0cae3148b36840b2cdc69187550e36196c1028cc280f703ec03d8cd701fa265c212800b1602140436181891a92139c6d28917125e375c5f68f3d166e037c3ac8b2b00aa3cb442e8ec51ebe2bf47c58b3d15f62bdc7768053084e16641bd8f3f071e272c59b80df1d1a0dec79f80fb16021404361818917da3cf43ac807b19ae2cac7968be115fa014c195871f159e0a4c3c281f905c61d8c56388810f7a0fbc4a58b6c86572cf421385990a021b0c0c48199125e375c7af8f8b089a03f44cb84251a92139c6d28d971b3e36ec34c800b122e399428a832b184235041998c9d1cc2213c19d8e391cda1ccc6af886c889b325c63488a51a290e3e598821d0a862e8476582df1cca15942ac8c970a2a3abc18e832b089a275c4e2810d013a25ac4bc832119760e3a226cb370eb23cb442e8ec512e225ec1908333071f3984781437b95fa2cf458084270b321404361819901be01ec5958053191a325c6348d2f013a272c452896681f701ec66b80fd132e10940058b010a021b0c0c48d4909ce369448b892f1bae134c59b80df0eb22cac796885d1d8a3d7c57e8f8b167a3bb402982c7108220f440d881f1652365c6cf8dbb0d32399428a80fb1e7e0dec0298b0115fa01ec59580df1036207c4208b29107a03ec79f8501125e375c66b80fd132e109436181891a92139c6d28d971b3e36ec34c8e6519822fc46058e6d1c722ba400589170a2a2cf42138599166e1d647968f8b17c23a344e58b291ebe229419d437b9662150c2b285591d5e240c730888914120de41bd85f0867721747628eed12e235044be8c9d1cc2147c75784050ab2396a07dcb3d084e166428086c30332323436f8c9718d234bc04e86311492272c68a40df869a014c59c8c8d1e8201ec66b80fd132e10940058b371d8a3d7c57e8b3d17c23bb458085011e7a2fb44978c270d8634a436f8dd7033235245988dab09ce369448b8db916e6399428a833b071e037c0298b39191a01ec58085010d86066466b80fd15fa2cf46948d4909ce1b7c5988dab132e10946d28db916e6002c48b892f1bae399428a8c97184e134c5f68f3d1ebe2bec57b8eed063a2cac6348cd701fa35242738b37167a395c7868af31d5e272c07d438f965221044d684451a92139c7968b3710ba3e2c59e8e571e1a2bcc7578d1d1bda22245c58b891cc2357c427851f10da3c9c71c433b967a1664213431d9a92335c07e8d5f10d909464d68dec81f72cf4697809d1672109c2b585671d8a3e2c68a896d114e25e44be8975064232ec730873318fe213c0bc8d6881bf014c59c8c8d00f62cac58085010d8606646348bf119ae03f457e8b3d1a52352427386df166236ac4cb84251b4a36e45b9800b122e24bc6eb8e650a2a325c61384d31ebe2f8477688411036207c6608c0b1cae34bc12886cf00fe2bcc04e8e391d5e18c4574831d0676272c2098f411e5a2cdc42e8ec51f163bb406f8c9d1ea203ea18ecf41166e3e2c18e89cb01bd0c767968b3710ba3b147a8844d01f5037e59e8d2f013a18c40b784931a2a037c18e40fb9cc2147a03dcafd167a2c04213859900a62c0457e8b37139e0d34613807b167203ec3ac8e231e7e14043618189125e375c5f68f3d10ba3b147af8f8b167a2f8457d8af71dda0ccc1c7860f1cc21a1410a881f0d9e1de454a89f31abe1c5c2ac8eae8ef3140436181891a923104212800b166e1d644978dd71e5a21747628f5f0caa0b8c38f8d9713e615646d18b311b5a3abc48b8db90e6218bc6e78e65109e147c71c87ad0f1235ea342caf715f62f844e78b010a020d34361818900f62ce47118053071e183c7308333166e1d6479f892f1bae2fb479e8f2d10ba3b147af8afd1f162cf47768779152a33445808501069a1b0c0c48d4918821094005892f1bae21747628f5f15fa3e2c59e8eed107a365c6d189170c5e1a144e788a51399334625088571662357c2a187170ab23aba3bccaf715f62f844e78b010a020d34361818900f62ce47118053071e183c730833315fa2cdc61380fb1a923104212800b0eb23cfc4978dd717da3cf4796885d1d8a3d7c7c58b3d1dda19543bc8b010a020d3436181891a923104212800b166e01ec59c87591e7e24bc6eb8f2d10ba3b147af8afd1f162cf4776883d1b2e368c48b862f13e61a123bcc4a105c6) (ReplayFast.packedGroup 6 0x368c4208cc10972139c6cf8dbb0d32002c48b892f1bae399428a8dad1b0638e45748f5f00a60e9c4e3869f13b2333c26984d909c22fb47c58b2b19aa388c07d8e611cd207946c88ed11dca33946428d951e6633147708ecd1d72398c45287491b1e24dc6058ced19d604ec3738a330caa3d8451d8c7882533cfc4818d251cc1045e02a82df02ce15e41368f610a52325c04e80cf0b6e0e744be840f18fd037e06f8f3f166e014c58085010d8606246a48c41084a20f46cb8da31082330425c84e71b3e36ec34c800b122e24bc6eb8e650a2a309c03d8afd167a06643ac8f2d10ba3d7c7c58eed022e2fc407d8e61109e355c71c8e6d181627cc66b411780a627cc59540df966e014c74688411982207c40d8839107a2c04613807b15fa2cf428086c3033214ac75781891a9224bc6eb8bed1ebe3e2c5f08afb15ee272c5728c41084a365c6d184b909ce367c6dd86990016245c73285151e5a21747628eed01be2cdc4448c9d192219246a085b7147e12d44a28a7a81bf39841d3884f138e1a7c4ec8ccf01be2fc408b88a51399045e66b8c0b1cda38e473481e51b223b447728ce5190a36547998cc51dc23b3475c8e63114a1d2465483331abe3af206fcb2b022e28fc4e64053869a2c04613807b15fa2cf428086c3033214ac59c8d29125e2fb479e8b3717c204a4580807b15fa2cf428086c31672134c09580df16022bf459e8b391a52352462084250016309c03d85010d860664295892f1bae3cb459b8f5f1f162f8457d8af700a6272c09a8ad9028e215c3ee87c710a22cac66b8dab1b86357c5f880fd133e21b42738da51b72373c73285151a4a39840bb8e391b9636c46da8c0b0e66367c6608b8b1a7a365c4d68eee82ef3d0442e8eed15d2355c65e8583096a1d5447d8704828f2f6c56c8afd167a2c0459c8d291a923104212800b1bae3cf47a0885d1ebe3e2c5f08afb15ee3bb425087990fa21e143cb87c31b56365c64e8dc3133e368c730862f1b72373c732884f028e1e643cb8c9d1cc2352462084250016267c31787851b2e368c6dc8dcf1cca213c0bb8e391b9636d46cf84e709723304664884882ef1e643cb8c9d1cc23d0459c885d1dda355c7a78f510952129c6648755180e268c611886302f1051e66b80fd09ce367c6da8dcb1c72355c65e8cc90eaa301c4d18595184638bc3a08c2d053221ca09ac0df16022bf459e8b391a52352462084250016309c03d85010d860664295892f1bae2fb479e8f2d166e3d7c7c58be115f62bdc0768bf1051a335c07e84e71b4a245c6928e610c5e04d438f8acf0f0a0b8c3b4831d09420a541b78dab1b722dcc732884f02ee38e46d88c0b0e6633045c589ad10ca14da09ac501160224bc6eb8afd167a2ce46948d4918821094005828d19ae03f42738da5122e2bdc57d8be1166e3e2c7af807b184e1b0c0cc8d251cc218bc7968d971b3e36ec34c8e65109e04d44288d5f10da05dc71c8e6d0e662e2c69e8b24826b3cb45808c2700f62bf459e85010d8606644978dd7167234a46a48c41084a002c1468cd701fa139c6d2891715ee2bec5f08f3d17da037c59b80ed1f163d7c5f88d251cc218bc6cb8d9f1b761a64732884f094204d471c8e6d181633044d68cc90ea904d67a0885d1dda355c7a78f51171229d46648b250eaa000c4d18a010e82283c61685cb196904ae598856f0bc22a6c0b68213028e033c193854b0a82325c2a880610aee09ac1708a330dea04d41d4803b03b504a65948841135a11144e583db165219dc59b8b01184e01ec57e8b3d0a021b0c0cc852b135a2f8479e8b391a522104222838f1a923104212800b197e12e42738da5122e24bc6eb84d317da3d04796885d1ebe3e2c776875506f639843178cc90942215c5958cd71abe21b41df8b3918161ccc6768ceb024a35c46b98b8f025204ac0e481fb07ea16cc64a43bf9b4236ec34c8e65109e355c71c83bf1b610f6e598856f0bc22a6c0b682130a82033c2b28c970a5a37ec6f68d1d082615dc5fa871b0cb6220416c88210b9a1cd425043bf8fba0dba1c7cb891bf230321bdcc9d0bae35721b7ca9b0fb60dba0bbcf4110ba3bb46ab8f4f1ea232f453a8583096a05dc3aa433b8cb63442146caf715f62f8459b850116023cf45f68afd167a2ce469480df01da01546a48c41084a002c3618199125e375c61384d31e8201ec796885d1ebe3e2c776864b16fa042c42b896712da365c2508c19114e25e44be89751b461e643cb854b153632ec48b8c9d1b5639846dc862f02f20cec6e08dc3174a3094146852918fe103c1ce433b9b9e39944278d571c72372c6da8d9f1af6357c6b34179997a30343a08471185a089436840ed9656192c5be885712da17245e986cb07f225e41df40df960214042698b3900f62bf459e82c71082037c2cc80ed16023bb457b8afd167a3e2c42e8b371e5a01ec420883d1072272c06f8ad9167234a46a48c41084a365c6d18cc10972139c6cf8dbb0d32002c48b8501125e375c7328515184e1b0c0cc8f411ebe2bec07d8e61109e05e41ed8cbb197a355c71c8e6d0e66357c43640ed9662178454d816d0426051c06783270a82325c2a8806300c201742bb826b05c204d407641798b0612d43aa88fb0e0903ee5f08d2481bf2c0457e8b3d00f60b1c42089cb16721404269833b16022bf459e8b391a52)) (q (ReplayFast.packedGroup 6 0x125c22d429982ae3192088cb2b0ae60fd404a8110852733f422c407f80fe0f7a146c213166101fe72b8c6900fd081638c8f14815f0b64057416382c61d7a0fdcb37167e20820fbc9cf0225079659b88871b09076e1a08d2c82f31fec65c41778d3e27620a3cb31042601ca09ac5851a6504ae0098017192d04a64308448822f395c579411397a6180a086c09700e503ee5c58d3d07f103b641e871f0ed1037e59b871b14be208203dcd61117d00261a680091602140426d84d280130d34004405385be22aa004c9cb1602140436181891a923104212800b01be32fc25c84e71b4a245c57b8b2910822bec5f08053166e26b41ee8f3d088a309c03d8afd167a06642958eaf125e375c2698bed0eb23cb442e8ec51ebe3e2c7768009135a2104572867704090026598821d0426381c732851509c213640048b29135a1d544208e6111921aa41bd400980121b0c0c48d49197e12e42738c41084a369410e800b122e24bc6eb8e650a2a2cc459488411e7a3b147c58a9901da3cfc08b40099656335c16f800916620b7c59e8213166e15bc7b08541013a15942968dfb114a195451d896680133cfc6f28c0b1c6a15b4207800881db2cdc59e856f0a82159432a8a3b147e044a06fc9cb0a022c047768afd15ee2bec0298bed184e01ec59e86c3033214ac06f80ed166236b439881891a923104212800b133e3abc4978dd71e7a2cdc3ac8f2d1f162f840868f3f02522fc4095850116022bdc57d8be115fa014c5f68c2700f62cf436181990a56037c0768b310312084c79e81351cc203ec7048e230c1e2294070413580a6388c2808b0115ee2bec5f08afd1f162fb4613807b167a1b0c0cc852b1d5e037c0768b310e6206246a48c41084a002c6d6899f1dda043479f8129125e375c79e8b370eb23cb442e8ec51ebe18bc08b84b9198204d441288530d7e16d46af85b71ace25e44ba8cbb0cca35ec38b8da5043a2a547328821109e1c7c72641358a022c047768afd1f163b140298bed184e01ec59e86c3033214ac75780df01da043479f8e23125e375c5988731031235246208425001636b44cf862f022e12e4660884917c2084c79e8b371ebe128409a85990a82159429681470d3a387a0a3cb37149a233447f89010da2191c4b28d9b152a1c541718bc0826b36b45988d491882109459b87591e5a217476283331abe359c38b8d7b1b4a0874732884f0a3e38e46c18da9072104ae66b80fd09ce369410e8e650a2a04ac6928e60825724bc6eb86c303123524620842519ae03f42738da5043a39946d68b311d5e21747628f5f1bca213c605836519821c7c5678865135a0b8c18e83c90a6d04a636181891a923104212892f1bae3cf47628eed1656335471180fd09ce369410e8e650a2a045c73089a90c1e1d5467188d30675045e4978dd70d8606246a48c41084a139c6d2821d1cca36b45988f3d166e1d64796885d1ebe213c1b2871f159e0a4c50882e3110e0fe432a8b8b152a357c38b410d8a022c0457e805300f62cf40768b310426381c269856f02da10cc08b8af715f614045808bed15fa2cf40768b31042615bc2a0856500a62cdc5f08b2b1c46043416c88531ec202742db897912ea12d433288a51512259c51d865513ca04a2086caf715f614045808f3d17da1b0c0c48c2700f62bf459e81990a56037c0768b31042615bc2a0856501f639844978dd71a9231042128cd501fa139c6d2821d1cca213c0298b2b1c463bb46d68731074e3abc2698f2d166e3d7c7c58be1094204ac5958f3d166e0a4c625824514221e344408073021a0fba095c12b147628bc32a882118da2f4c39488810c8e0fbc6cd85e882573b1442e8d4918821094005899f0c5e271c34f89d9199e335407e84e71656365c6c18e391cd207946c88ed11dca33946428d951e6633147708ecd1d72398c45287490e5a044c6c78977038a24dc6df848e82531d044a7410d813a07da07dcb3706421c2a076c9cb00a6037c5808c2700f62bf459e85010d8606642958eaf031224bc2698bed1e7a2bdc57d8be101f6136427083a71cc22cdc57280ed17e201546a48c41084a002c6eb8f2d10ba3b147af8afd1f163bb458089f319ae03f42738da5122e18bc0868af715f62f8407d8e611a923104212800b01fa139c6d289170c5e0e9c5728f2d166e21747628f5f15fa3e2c7768b010f0a365c6cf8dbb0d32399442789c70d3e276466781291a9203f427387851cda302c1958cc0825338e473481e51b223b447728ce5190a36547998cc51dc23b3475c8e630c5222943a48cc112ce302c3e787c10251043625082d91abe21b4095809d0c861f6c08683331b56103c3998db912b22dcc6ac8e39109e39a44e381e50d3e36444ec8ed1199e3b946728c851b2a3ccc6628ee11d9a3ae473186290e9233044aa8c2e825722944b341299b56370c72440fb966e3a3464e8799192219242db89450641037e4e58501160224bc6eb86c3031235246208425107a365c6d18841198212e42738d9f1b761a6473280df15fa2cf400589170a2a309c03d81990a563abc59b80530eb23cb442e8ec51ebe3e2c5f08eed02522c0457e80530a0201ec59e80df1662084c703873109a615bc0b68433022e2bf45808b3d166215bc2a085651e5a3bb4762885d184e01ec28086c3033214ac75781891a923104212883d1b2e) (q (ReplayFast.packedGroup 6 0x56a052c0a502ca0fd2613c4e509f61342611c57f11321f0a610c57515c21a0260cc4e30af62d0a238c4dd08e12f2e27984ff168d247e48f85aa96c32e0426884fb12352d3e7af8b811d251d9679f8a2b1e81172e2e585eb01e901e64e588cd179626845978afd0eca27ac59b8b3b166606744fd88a515fe132427d88cd1bba2cac26d8a4b06a22d3c27d88cd1bba2ccc595819d166e136c2088b6116660b6c03b807918662ca44d684c116692d865b08e1a969f032c5df4a17803e30a2444cf2d1da6277c4448a168ecb2d3c4e588a50eca082459d8afd166606a457f88cd165e220c26849e19d7222de76989df199e279c45b89e0969f2cec5d78aff15fa2ccc3b28b2f0412233445289cb110624ba3b2cb2f15fa2ccc59d8aff119a22944e58add033a1d945d78471099213ec441850908ea17ac1a2860090972cac16c82d5169e1b123b2cb3b15fa2ccc57f88cd114a272c6118afd15fe306459b8b3b1666067457a8af900ae077c2f78b2b05b6308405e8b29134e34c45878a8d10fe2cb4284847514b626d40b7884b0eca30aa611c883125d1d9639f876498432bf459d8aff177d306659d84db1495184e1528d5305b2184c5984bdb9cc63ba44938e8897972cec57f8b2f02fa05fc3458b2b0d2a0b2c5df476b8e321dcc3b54bc182de32025d8c6430c6625ca5ccccc50b773bc4771436596660d945cc85ba975312d441c83e4974715ec4b64ba1965a2a8c3b14b9b856e30ea5c9c57515ca17f45984b8f96760d5c6134b81967613e42684b7d9676022c5b6c00916592d0e0c48bc2967f2ca46348bca85c32cdc6a28bab05c12b9e7638b3c8aeb15d45738b388eaf074c0e88bf11dfa2caa3a5c7310eae2cc2191c32305fe0e8a24fc49f1ae210946208d4b1a922e6c6b9418b965e2cb40c5874a937f2cd45948405137d11de021847688f32ca402084788a3f3c1c59e410d802a0432199c51f066511162228b2c8a1724e47ad443388662cca220c4410a151fae22087ea871f0e3c59a4b2397022cf2569cf3916592b1e64b8b3a952f075c54b4805831e3d32147c28f165d0f6e11083da883b27b420e466d93da2012095c12b16750b861708b3685a30b44598416382c62cba2a5c54b167910ae2158b2a8117022c59d42e7869a0b9a204c4090cd905160a28b3c9573083c7024aa98a962cf2547c1d31bf51fa627d8a8e8d032cf434089528c9b193459e47b9878a1ee203ec0b900f90ea616683a88dc31b8459d4539966214e43f443a387462caa0adc15b1db12a9e00e801906d5007e011801f06d5295652a83ee819b03342414a9996761b0c5c984d28a4314847708ee310ba3ac44b04597917637dc2cb4a879676136c6c6413382662cd2394c3f30e5129ee59488410d4d29c607f870894932b945d14a1b883222ca1eec3dd165102960f480290149283e56e89709413233c43f4a01919e3554525433d919e1182179c33d05e5279619b8ea08ef71dec3b2415b9db62d940ad48eb813a25a23d7cb2b0ff60fe4320859a84b7062459641ad966a0c5c50d4133861a0f8a096c25b026604b43d741ab835a06ac07443e99a160fa424441ff83de07fc21a443396c210c2139cb31042610ca03ac8eb167101a603a806904e500a60f48029088d27360b7844682431b1409086d0898b131459849c595fa2cf24dbc56d1ac9262e599822d01962d0a4c1cb3b033213224b6cb3b09b6292a4a5c30907bd1ee604287b89207272c56e88a50fe90e5e1cb83ad121924062698b2311ff2c0459948fb919e1e02475c3271535234e046825691932cc43f78785121d22de7ab8f47190a3394444cea91dcd137e54384de90ff2cec27288d490cb159455f8542832f08340cb81511439218e15c8559043633fa1a4c35f069210d241cc98313162d222ccc59915c2254a402c87f100915765eb855d1b1d20d610a82270b51158e59e878b15be16a205fc563131e02fc40fc85d1d61206e2bf89708bb72cdc1fa83130bb51fae2858e388f87272c38247ad966e0c3c0ac4789914e29823bcc091011e177a3afcc790d551cde7718cc48e6b13e45d8472987f61faa2dcc9cf0b711c5e5948405006a17c20dfc1bf07e91c2e1618cfe8dc314041a68c0480fb025403e41e783ce05bc39b8b3110ae2faa1eacb2f031214041ea406585861bd403281530ea51b7e57e8b3d0b1a2bf42a14053965e140402a8052875310241d443e5966a2ea41f246cd932e2cbc6af8d6715711a766cf821d1b762dca2d0cb290c5a26b42d04699862e0fb2285c4b9132e359c6bd8da10a16362419946899eae1a16434842c8c633cb456946298f1e1b22307c55916022bf42a045b59e7e28bc7a045379656294437085ed0935084627984cc821b2cc410886f50219147e2898e7e89d336b461f44b793aa19044b9429981060a6224bcdeb0fd9123e5958cd717e2223a238cb3b09f21342226caa9154e24a2216c99510d62c0425d441d914229fa1edc00d0a56021c475436b9ae235cc5978b8f06d50f560f8804d0e6d0f264528dd2877f22944ea890a875313a42164391849208d44d8437b936619fc68f436f967a162c581436596660ae410686cc86772ca404782c30d110cce25c89971ace35ec43687331cda365c28984b71b7a255a195cb2b0b3215bc598864b02250c8661a88b6863b0f5459b42e182aa) (ReplayFast.packedGroup 6 0x2cc415180ad166e0a8459d833f0991141659888570c962dba19fc4fb165e13e459c87251d9d076e5978055165e05ac282844680e302b459b82a3054201c459d84c909f62cbc27c8b390126297c0ed407180e22ca405e8b2b139e02b459b82a305420a7c34785510e6613ec3888b3516762cbc27c8b391d92297c4528a4d0cba24a4318833f18fe17bc410856507de282449f8ce312722d12399c2a305421322388ccdb0d022ce42ba8a5f1015154659e8b3b0aa2229c4528b390ade348459745518d1e0a7c15180ad166e01c45948f5f16763e2c59e8cc10972265c212800b017a2cac66a8eed0e622e2479682a10e2215d43408541166a3abc42e8ed51cc2132459784f909e613fc59c8f3f13de27b45728dad133e357c3668da5043a26e431885ef1c52365c6c18e070aa2356409c8ec5109e36bc720471180e22ca405e8b2b015a2cdc15182a11676132417b8b2e8c63132459d8b2b139e220c6cd86471056328a17bc4fb09f2140459c818d93de0bda038c0ad166e0a8c150829f00e215940c68b3914be22945978b3b0992336427d81db167a150463f86cf1a8624a4391833f0682280c17b8b2b019218c419e8831086918c64118f1710622cd43b48ab90a550bde4e588a501c22a546cd8ddc83b72ff42844071831a02b415182a1012601c20c6c2a305422cbc59d84f90991024e59b8b3914be07440e28add13d6306c284833f1676309c60b407180e22cf40498b39015a2cdc52f82a305420a7c0c68b3d114a297c19f87111b363c5c59a868115e6350c0138a8c831b06340ed87231b363c5c5798b3483b72cf459c88a503b6233c78b8b350d02350c27d84c883b72cf44528b3710fe2a3445d8d4313de1a046cd8f171669063659b8411004e2a5443f88ba81272ce445280ad166e0a8c150841315fa024c0388b3b1046063419f8d2d0af62a320c6c41300e22cec15180931e4a104c59e8b39114a02b459b82a3054206344e582a3053e038459580c915e5063659a8b39114a3c5c2bd8a0910622a340ed8768812705ec0c080ad166e0a8c14f868f0aea1a0459a89ad18e620bc6e34071967a2ce44528b2f015a2cdc15182a1053e1a3c20a8a1d01a2024c0388d5f093e002c62186cd1b4a245c4e58eed165e0a7c1508a1d012603440b48f8b167222947af8b3b0e62074405682a3053a1a042ba8ec5031a0a8c14f86810aea272c1508415167222940568b3701c22ce44528a5f1676366c2648cd91a21063659580531cea34bc4b3809d0c920bc417b82711b5a087429a82791b2e360c0c68d5906f62cb46a485151cc22e2c43687f9109e1ccc4e48e81126e3a5c4ab89d11cd239f47318d930c622d744444d2f966e2ce459d8a5f114a034469789cb01262cbc20a8d9b152a359427d84c89acb34b448583410412077c55c8c2c80e32cd478b89ad119e282419e88cd1b3620bc4188c73151a01c43b4896503b52d7642e8b5c9a5f22ec61389289a2313ec78c4cdb967a15bc340455f8abe13b254ec169153933662648501165d2f963918f128ee707d43b98b2c8e7b0fbc39e866c969b3b641f98eda960f0e7c6884133966a023c2ac8132917b015c27d8446917322e45f288bc939b1c7c3b649598a0231222e0cf2d1b5a25647628d591699110e5838b2a877f273466d427784ee17020c1c8391db502b615182a1053e1a3c69788cf015a2cac05e80c716522bf459d8baf0306132427d8ce9167a0c5c3408575077e171c59743bf967222946318d2d02de386a0c1cb35135a2d12056cafd1a5e009c15182a1053e0a74347829b015a2ca406089d319d22cbc2e38b39114a29240cb8b30815b02b41a68b3a815b233c59d84c9175e20bc418882b10460efc27d89d3167a14ec3408317088614ac2ba879d164e101c0568b310926192c5b78182877f212459a418387f21fec2f686d0815b15d427d8b27167a151c2b78b39114a0efc5978d170fea259c52480570bda28740c18169013a30ac1fc80d1165a33643b980ad08760ecc5e54d6189f61342607ca830e3e303a46cc8db11b21d8a6aec9b30f39355e0928b8b1c7e0daa6aac4db178507f60fe8b469a67136c28084d49a5f0a8c150849c99cf18843434b518bae1d8a251c57515c2150224ecce716750b9e1a68b2f0a020b9c79e8b2c887310e424e84a3189d288e0bd817d06b3366c4e5890a851715d456e8a2316790a261a383590f7902ae055828b01560a245e5428b97960a2c1fa47a595322d44361449b8f4a126c17683f89a531c7c5d04d1d8b1a2e0268aca5113d624fa142c2851b1d2f6e28084cc901f398c5ed8e8a8dc70d343714285850a203a344cf4713d21a22688c31107092fa65f487609a1703f425c8cff99aa285465f43c192160f044894cfd965e0684027828e99a3054400b8e570aaa01ba3ffcb2b13aa10aa0c9cb330b161ffa01bc19306a600da661cb2b0d1a274c3d24c9d966e124422f4c979676136c26942e589be0b92407c861101e2cc4001828307e9323644e897f12e122c659d88b1102931fe59e857515ca15041138b3098db190c4bd89728f432cc43d0885715a1319659d88b10d852d9e452892c83d32cbc0f48b6703d516e63258ae50b71162659e856d167a16241138540987f2cac32589cf10ae1a34365430397160c0c1b54be797ce2ce261dc3ef113e2542617c8b30006)))) (q (q (ReplayFast.packedGroup 6 0x16ee75889630b7529de59980bd177d2226444890a94c72cc43c2885714c5129e7a78f5114ee129c1818b2d18af2e14597435f98ae398a1a3c34706be20826d8cb2f03e606245b14aff859619fc152495b95fa2bfc6fa8b3a8a8b1564276c58d0a89102e7318ddf1b0e256a166c40b059a13b2697cd2f1669369e6c78d6d954e34f472141ad966a10140d64a9b966a34bc72b432996720ca454d44eb966e395c18784ea9637397c27344299e823b444ef8ee7199e33942148c85198a2c6c7708b8911652fa65728d6c8ecf2fa43b34d99957e1b3a6cacb3b03122e026c6c9d30d6d189e1a6819d1a65177e59486270bbd193e02a864e9b13140400489830a562cd25d0cb2d02fe05ec54185cf174136165978b31167213e401447b3818e1eca6c1c57515ba1a0258bc58f09751bc66768ceb024a1bc43fc480189ca136c2718b37165a213458b427d900209f45984c81965e0154640451f9ebe2cf4109859f0a3d35a659e8b010426336a6b2c31307e91a2664286889a0b2cd46828f1a9a5f10140994039807203ca682c3190ee90abe0c282ae99571a7473240ad815a2ce2651c97b096d306e59880288f470b7c16d8c1a89eb027430544f189e213d45a346118f46184470a8b3285370a6c5964661967219943304c8f99562cea5abcb3717da2a645ab8bc09437286c0ad40e5965a17346164029965e2ce42f085c301ca00a20c1c1831db131de0ef8a22982f229463b4a27966a0f1451349c78aaa15024dec9bd138e361c74040338066335407e8d051cde305a019cb2d165e00cc0c48b3a806710dc60b8e6f097232fc5978b2d00660884647857b167500ce0198e57002a323c5968ca29a27274c4508d9b1215328e59d857b1945344659d850118c921b625c886c99b3192c4ea86d0994b2cec2718b80952f20fc3168acf152d328e59d84e30b1a2352647c00f002e395a639c575084d2e0e42789c91d021a7c5c14551966e221452e88b8846b2b942a841bd846608d40de4c719ace35ea621ccc11815309e732821b1bad22e645c8b369837327c7594c178436084c6eb8e3c86130d4418447a589f61e925fec353191d2f4e42c87ee978b37fc594466396521fec3314bc19a262cda5aec0fd0972335c3358cc0883f272c44f8966881b0ffc206812307e2107a44ac89510fa25425a8c9ad168929ce6dc8dce94df29bc5398b48947b0fc405b491f824e390a414cb3d044e336a40ec2cb1a491ac67468b2c860734f418145c18ff2398a19fcd970e6221ea14fc1b9053d0a8e4d682a18c5a1ac214ec29d16750a7e0e28df084a3094459d429d869a35aa128c501069a022a062cbc5015b29445f340718d0234ac59a406785460a84597883913960a841518b2f1676132427c8b39053e0a8c0628b2f00ce1a3c15080ad166e02f4594833f103a2bf47768b3b00e20a744ab88231cc2247c46588311f162cf45948f5f16762cdc4678a09119a0cf446a84e10b8215d41288681088a2cd22e0ce731cea32fc25c8997084a002c6a484e71b4a245c10e89b9139213cc27f84fb16622cdc69689670f9620dc414857f0ad222cc1fc8eb11c6a39e434f82f70b82335c605491f89f6220c48a826904a22eb241ccb3b114a2ce427c84c890532cb459485d10c0e0fbc1788dfd0af9207614f82a105462cbc03380bd167601c40568b37099213e459c8903165206e43fa82518aea31fc340856504a22cd224dc5ed123d019e57e868f015a2cdc0388b2b139e0a8415184c909f62cec5978501053a0a7c0628b3100ce2ce44528839067a20a446588cd141228f45968b39114a2cac4e786810aea0634070892907de2a8c38a8b5105c6207424d4b518d0215d459589cf0c0128f659a857f147920a659585ed09362434414881d05d22ae61778c2c89372cac0e785ed0936243241ccafd16762cbc15082a30992140459589cf053a0a7c0628b3100ce2ce445288830bda13ec6ee8071015a2cdc41c8681166a15fc51ecb39139e388c67186a514a23ada41ccb2b167222944e785751759029654a8cd280cf2cec27c84c880532cc40b68029186e3d8403380a4853700f40f888d6820b3b6476d83f31b6620e2062c9cb020a2cd451e80bd165226b403880ad166e0a8c150829f053a1a3c14d80c51062208c4678d31088a37b42b284a3164928f60828b3500e21a3c59588570c96273c5e9857f0d4a0a8c1508b39165e171459d49579366347a082c2a1054604142e38b2e8c632d4459641058c620a7c1518c21105e0a743478b3b147a2cac42b864b18e22cbc4ab8bc1139e04124abc957167220bc318829f0546308451e8b2b18e228dc056818d166d28f60568b371672255c59d82a3053e308403882a1053a2d7451b8a03147a2cbc4e584c917fa272c4f78ab91b352ff6441891504d22eb25aecb3916763b3c6b08baf15192ae63248966940732945e0495785460a844ab84fb0991255e14f82a31842255c59c88a51251255e14f82a3184202b459b8b3900e20a845978b3b099213ec4528ecf0e4e14044e584fb12ce18043248d9b1106222613489148c632bf431841f79656215c32581f690172ce44f58e788e67192c4e785c88e23273c5244631853e0a8c66d8c21015a2cdc150863109f61322318cb39114a272c69687df12cd15461fc8b150c861fb219fc48d16762ebc40a407180e2) (ReplayFast.packedGroup 6 0x2ccc4f58b3d14760f7c597818d16760d445be834b166906a64f689ef0d162f944f58a3f147628e45fd81a9147e28ec07041a9952a06a459e8b3b0b16233c5878b2e83532cec6268b3d0b16273c6ee864b166220a459a872d1342132414e834d13fe06a45968bed0bd2142a2e7cb2d1506173a626c4f9165d078661c884103c1310e03382b098772ccc59d834d161d308e295854481db03b45964c0b912a0872601cb3d0b1620a24c4c421131226141fc45458ade084c2a24be59476305a5e7c9d512cd173e2e78d2897573cac58a4a7f9b5621e239dc8cf069a272c444450394be1dbc281464592ea12d439d876f0e85117e3228a7e88b7117c5d5845a852717641498c4c97472cc46d6873116e736d471541cd9cc23bcc54e8c291cfa007c1418e691c9e073207ec0fd1afa357c77c4b5d900a393c62b8d488f0326643c049079122225448b8de5120d2d5e4488895122e087448340c5818a2ce2574cb5716750efe4f783be80a337ac0284a9d9d3236424e8ce991b25271e74c89d0937b3a5c6c9499795d226f249bcae91d05213e42789bc926b213c74148e99b9a3562473cdcd1c71231e6dc8dd0893f127c6d148c1893e3692005c49f001510962128da2912b10946d24891884a002a425cc0b126920e66058936900b302c6d044b989722242401c4b9132d03f607e88908de722541f7402980522cc2172c2e5166d132e2658b3a8dc706bc68946cd869a34ca327cba3167511066cd8c3a821b0064086433388820cca222c4451651139e6e38b308987193c59742af855e2cca20ec9c7167909de13b8b3087371b8c59d436183ae308a15ecadd18fd0ad616d884a849f05fc402403181920d4c0d38030845b27bc5f2420f841e2a72070c9cf01c106ae0078cd08277230420e407180e2357c24f407180e22ce4116813b1bae06f4730839b056a36841bd8cc1139622945248d0a80e32d7459e8b3b045a04ec58081bd1cc201c41098221043e2cc40d5857b01fa2cbc66b810b0e1101c65f08dd7049e0af459e8be11602093c0d5856f0ca235a40388b3713a626ec6608d0a857b265c2128caa856b37546d28af10fee3992116c1bd1cc22f8412786cc8357265c2128dd7166236ac5e78af11cca1b345b9413b80ce2cbc59d81ab1a923104212882f16022d7459e81bd1cc2067415e8b2b19aa03f427384c312da136c37188cf06a60d445c084c9045a2ce427d84f309fe274c1b080710aea1e8416a854705620ad409d8d5d1885130e0d582bd16562cb44118831106606f47308b370e3e231c6c643619baa20e46d08e9d156a327a18ec37307c50af659d8b5d10be2cf2127c0fd0972335c66089b31b1906ae59781bd1cc20dec5808b5d167a06ac0c28b3b12da0d4c1a884c90986075460141ab835606f47308185194a2ce418e86f3166906ae59d8185057a00fc5ae8b3d037a39844018c6b187a093c0ea81ab06c235aa463c8e911ce1d8a336c8c70cd90e6e6ea839a899706742658b0f16712d7657e8b5c9a532cb441e8d2896bb06f47308daf16ba1b326d7cb2f166637646af849f1baa36945788e651bca0ae44ad456393d6158a685cd5f165e2cac66b8bf11b5d1e0648b878087372bc41cd8e64995720e46ea89079cca2bc23c0ccab15e10e6e6d2821c837b0e6c6a58c41084a1e044dc8ddf07362cb43c0862f1bae26e401f89071676064427181bd1a15377e6cb8da3086e1a72685cd4b188210945968b2f086e204c41c8cd501fa3962483cb3b1bae37642c58afd16791e061cd8d4b1882109421b8dd487370e6c6af849e8737002c483839b1bbe0e6c3c0862f13723764685839b05721e043178dd916762cbc55a895b1679342e6d58b731a162cea6efcb311bbe18bc6ec8afd167a37bc59d49079b46245c31789b90d3a37646fb8dd7167637c44838cd49bef2bf459e4df181fa1b326f7cab5165d37ae07e89969a172cbc685885f15fa2cf2685ccd501fa1b3255ac19d0572162c0338ab4907336946d087f68f030e6c6ea8bcf0f020ae457e8b3d1676162c0338d63165d1e0659d836519aa03f4366439b9b2e2ccc6eb883d0c5e37546ef87850d9a03f425c8cd71982215c33884a116762cbc6858afd0e8a067c5808d9707362cd46228575107236da1cdc39b135a366c3c04a73966236b43988a729bcb2cc46d5886114e5241e42f8b2e872b2cd41ca8977120d378618983829bbf36b4598800b0e62267a6eac00b1b4a245a5b9cda51b722dca6a6cb2b19ae2fc40284c67893e365c0058da3122d2f3e6d58b310016267c48b88611b2e368a3b3c7671659096e004825a81573a247458cad075e02aa5d6ce63081630a400f86b28a27353459742998a260a624ebce751cfa0d7a439cbcf16590f6e00983da8c0f2cec3038873165d238e16f827091a3234447187548ebf22245d6470b951a03fc597413382660f7a274c08f0ab213a2087c10f13ae1d7a274c21f18cd0a6679b84e882a700540068e57053100e638582c302a60fd42b980389ba7160c2ce87548fc3049409387e110cd28c605487528ecb3cfc7a08765146224525b0c8a116c134064b18d0090e713945254847908e21ca6e7cb3d0a562c0a6e5c8cf1341371e59782d5044e06746c24b5b965e0b7c5ad4dbf939e1d526ddc041007e1d8a476c9b30bae23b26dbc64b139e259a6d9cbe10941)) (q (ReplayFast.packedGroup 6 0x3b3c696828b16612f765e0888d0426360c5ee4c739176297c639860096fb099411287608a3b171459c8827129d0bf633f89ad05422b3c3168b39107e1c7c3de88a516a223f4478851d05f9253e33f89ad05422b3c316883f114a2d444788a09067a2cb4076871f05121ef417ec8bf0afe0bf430545818a022df21b3cb390cfe20fc59a862d135a2b3c15085811a1e1e9c38e828912f225d43de836715f62bdc5a48b35135a19fc59d84c909f6341453e8b5111e2253a6e6cb011b9a2cec0d08199166e136c33f8a4b15fa233c1a88b3d16a22cd42958b228d83335c3608cd49b9b2cdc500849d15fa2cf433f8b51166a2cec1a98b3709b610f46e681510a55373659b835106a62bf4591447783be11da6e3ceb11cd239f46e289e106be2eb45c586b29b8b24dc61d441b92fe106a4f0ceb113c101ae100806a9b732cec4328adb149536be6d78b2c924f2cec28084c8901f398466b8b2b1a922cb4731880f1d123a2c3788955075e249c18147d98fb21f4c6964db79cc2335c07e8b2b18763bcc73486f1100a3bfa2e2cb3b0b8936be38f863097772cec5dd42a184c208941504da589f2133a342c9e71de61a1223bc22508ed368e7458e751c013686112857c9b3315ec230469b9ebe3ac447a8e8b1dda398c4f046678cce3d7c34d44779b0211da6c9c9ef0dc936462c8847a9ab32cd418b855307c52d3e6ac8b4e828f075c0e2862508c63c5429a809d028d285e41c8d8f1cc2389450b850c83c305f40bf81e09b1b3b1442e8ecd1dca3b8476f4d7d966a3abc42e8eb91d1d13d62bf84f49ad706845974d5d966236b43988e2c947f28fc7994d599dda33926aac3a71de5321e398844e8d0b3b4464386849a6736d4694c7311a111a2676889db1dca333c67286889a4f365c53845bb8b763312450c8a111112f260478bc898bf04941b546db8db604dc594404d83e2013403549359cd224d2150c83f054113761f788a318bd071e161815709ba06240e34d1d8ade36dc59842ff965e2cc467e82fe974f27545d34bc390da21e46c78e751c4a1bc42864b61833a2f0a556c00f14420522555c9d5149127e67358748812727e45978afd1666067446588a10b1a2aac55684c909f613e40498b1e93f3136c2c68b2f15fa2ccc0ce8d61119627e44508aad1a3a2d844948345163d344e0ce8b329a170d4c0d08d549a0313746e245bb9a0216ea668c16b0a56271265bc407134132ae42b8d0c993f27ac2648cb7167515962b28d9899032cc470e84c48347068c5974c7f97e2014451c8e651c56309c6eb8db5102635244024a4f965a06242718a4e98ef1c0460189c689832cdc1ef81510981315e77c887891a709e44694c4d860621e261dcef3153a300e6c38e7c97cb1b64429884697b30e7c6f047e783220adc1584049834e0122129cb370e3e2b345408bc0815f1f9c057825284bb034438f8b370aa60972318cb2d150618c225cc4b91afa357c4364bcf8c962f3a15fc1d117120afc3fc8448963f272c3af4a998aea15bc49443a18ad215b41d042af965232fc1574a719d2234244738a418e6229fa51fccc5185e3b82157cb3310da352415b82af14772cac66a8c1d111d28e66bd8bff01f925be43c8bff1071081e320896e835327ac59e858d040e2cbc3838b3b14722a544f589ed040e28fc59784f9082227bc6cd8b7517ca2cf451d8b2d154a172c7a18a990352084c5988a7113962902538cb350786311423f8a288353081c59d8a39152a27ac4f681a9147e2cbc27c8f4313de2dd46cd8b3d154a172c3848199139610445f2809d147629c45504a99840e2cec51c8a9513d627b40d48a3f165e13e47a189ef16ea366c59e8aa50b961c240cc89cb08222f9404e8a3b1cae0bfc538caf3166a29065a28b1f12da1f2c49c893b0e362f0251cc1a917ca27ac51c8b2e947f081c59d89eb167a2ccc2c58b0f165d13de5978be509ee06a44f58a39813a2cf43248b3104262a824c5c7f910531acc71244f7965e2a5410384f7147e28e44f6882913d6163459e482998ee1cb659d8a4b0e0e2c3c2728d291665081e4f58b3b040e2cd43968b31180635a4599472d93d62cf42c68207166a2f944f58b2f0c922a54208864596762cf41a882f5022d0bfe5988a211541081e51c8a3f17ca13dc59d835306a2081c46789eb167a2d142c689ab1cae28ec5f284f70f960bfc59d8a39147e1cec4e58cfb175e0d441a981a9013a27ac59e8a4117f62cbc17a8aa11b2a2e044c58649165a068c57d8a950e3631dc32287711a4d0bd659d84f91305081e17a8a95040e288a27bc4f7069a2cea27bc829166a1cb459d84f715322cb4538872d161e2cba538cb3300122cba414ca7110512db659782db190120a64f5872d17ca20a45988649152a10445798b3b09ee260c5974a7197ca20a459889eb167a192454a84110696395a414c72d13d62cf4414821319b520a63968b35167613dc41486c3165e2cec12d8c3a90530d3459d472d93d6163459e429d96761b845b641a9947e28ec59581a901c22a520d4c9eb167a16345958be517b228e451f8b3b165627bc34581a9069a20a20d4ca3913de28fc595868b167631340d48b3317ca27ac396829c9053005c0098b3b14e22cba396cb3b069a104459d8b3d15322cb45978d89028a192c598468b82f6366c6ed429d94722cec62684110352) (q (ReplayFast.packedGroup 6 0x35246208f5f1bae3b147588eed1cc2015c56282e71e7a21fc27084d91cea13fc385818f0f1e32845848ce70cd22cac66b847b15f62bdc7c582df01fa17d42928bdd1592001c76d81fd12ca1b4a003c347195a38640038bcb0426381a385cb371672272c54a82130e1504a67278129068d238e59c8d831a5a25444b3816f0fbe104c673809d0af62cac0a4824311c51b4e69a8c2a8c2f0d9c3d245b183462df443f453f966a2ce445289cb0a7e0d9c3d2453f92da2cdc59c853f13d615642a1453f92da2cdc59c8d0f0aea2b7429f43678ee619fc0da8b39114a272c59a8b3b107e185c25082150f1a1e3c6cd836706a22ebc1a685b10da628141e280ff1b06358469689510ebe0d040724a05907e19fc0da87730c2e128410a8b350ab21b3a4a8cb39152a343a2d8cbaf06a62cd459b843d02a2389a1b3c83f036a19fc3b984a10f1a1e3c6cd821516762cd459c89cb12da2cdc3698367078a0f0c2d88411152a1c2a1b3c83f0ee619fc0da84a1042a185c59a83668e172ce44528d830e16343a2d8c3c3078a03fc4b68b37165a2ce44528d891b061c2c43f875f1a5a0d0407643678ab21b3a0dac831036a019c59d858b1a9e2cb2145cb4b169d06d616a8b3b0b16089c0ce806705622cd459c805706ce138c0d98037036a30ac2d8816f02d214ac4a88351051610f24a8c58b1a610d9e59d858b05aa2cd4113819d00ce0ac41b3835106a62bf44a8852b04922ab24a8c58b16050d9e41f8b3b0b1625b459b86d312a213ec59a825d11ea067459c88a5140a2ed45b389ed13de0af443f8367031a34b40768c11194211ec1a085f896cf162c4b68b3709f6089c59c88a51396343c6c14a0595fa162c58149519676162c0ce84c891eb0674280834d0d8522ae7278ba291331cac6e34773904a22623b5c16f1a850f4e1e98e0c8e5736d469447199d623bca381ce6313a11ae63b58b2c8bf31cac35c85f88caf2cb438c861b0cae1d843b987030b5e2ce427d8b66913319fc4ab8104903722ac71347d591ea24246d147d392aa3aaa372cacf0c5a2cc438f8535042630da351cdd111651a1659a8405010a3562322cde31aa90fee76c83fb1db5174e5c588668acb2cc46d687311d5e398476283cf1a123b447348d7d0a3b39f4407447d9cd237121e7cb311cc235fc61d8d291cd10f2e7278d5710090da62f78e28840735c46b982031c6904165808104868f357c00588c1122e18bc4e4869f13b2333c5988c0b0ba6399459c8f3f1afe1d6434241fd9db23b6c50d83fb07e607f217ece4f1a6504160828afd16790a1e7278e9083d70fdc1b541059676041457e81a1033207ac1438351022d0a1e59d810515fa272c0d0819903d614ac1a38b39114a37340c48b2d0e3e20fc0d186d3172e25b47a180ed18220f3c14388651662328454a83ca850f2cb438f8c1115fa31cc54a855919421b7c59841eb868e2cec0828dcd166a2b3c41f81a303121b4c59682fd03d60a1c50280ec868f2cec08281a10cfe2bf41a388cf16a2191459a4347967604144e58dcd03122cb438f883f03461b4c0d08199172e015c2698bed189603b40f5852b068e06a41b489cb0cfe20fc45388f91132170c51489a116621a8c78a8e570ac90da66118b310e0a2bf459681170a560da457e8af715f60b645148559084e2bcc23e823703c61df45d44347967604140d08199107e37340d181890da62e5c5f680ed03d614ac269896d15fa2cb437289cb0cfe1c7c5a88d3f068e109c47c851c8dcb0f2c6118b308d830d8478a43cf939619fc41f862d159e2d44213828911f215d440d43cb907e373459d81a303121b4c0768369165a1c7c6088af715f6272c33f8857194211ec2fa85250d82272c47c889f1132268444689a7079e22e41e58b488d83180437283ef1b3625440008cb70632289c07f46018fa61f544b3451d8aea18020f5cb35135a07aa211c7271d9d0d9e5968aa310210afe2ac854283d72cd40f5862d159e0a220f5ceef1669041615f80570d8237342e283670a3a3ac408281ea857f2bf459e427b9d6239840058deb1ace28e446089170c5e213c34f8f2d1ebe2cec7628d4b1df2393c6da8d291cd237147688a4f13be056c74d41eb8b8a2cec271882b1bae2bf47af8e61149635841a98351167222945c28d5f001637ac6b38a391182245c3178f8b1dda3b1416c8da1166236b460588a9144239946c1884f1a5a1a7c0b781eb03e2056c4ec827b036223cc579427b9a963be47278db51a5239a46e28ed11dca33942918e9302c708a47134105965a39846af800b0d8237ac6b38a391182245c4158dd70c5e2bf47c5882715ee2bec6e6851d1d6217147768f5f16763b1416c8057099213ec2808e751b422cc46058e65109e35fc34f810511e228045048e8b1e5a03b4779836902c63b444ef8ccf1d2633947728dd1185d04166e685c5099213ec6d08b3b09e613fc2808d5f0d82209c57e882b1bae2bdc57d851d06ce0b6459c88a5139619fc65b8e751a923be45968e61001637ac6b38a3911823e2c7588f3f1dda3d7c7628b31020a2cec4b68a8506a60d441e2827a820b3cb42ac82131c0e360c6968c170ebe05bc04e8b8b068209c472780ed04f208fc26f8a7d057e108c08246338efa18ca6e8c7710305368659c88a515ca1f6460b4d0f96721fd47514d0584c23682145cb39114a) (ReplayFast.packedGroup 6 0x53c596883d0e3e3a345d086ca829f2e1433485011186197c73a8b9709f62cc43c28eed166a185c59c87591e7e33044018b2913962bf4452813b15ca3b3c7c583470f42357c0b787270e4a2cac66b8d4d091e2dd42d28bf1102635ec7278b0d0a7e375c44a87f71dfe0b64208820903be241c7328de30766265c38081f50d9a352c34d8f2d029d1b3641e8a831399053e29d814f0a5519a65988617167219a4596883d0e3e3a345d086cb9662272c452813b15ca0fbc32489668d373d7c5c28dab16623ac45eb8e6b1b8a278412889d68cd3062426442f789f60bdc687465d95ca192460b46539512232231dc2d51b65185e76a8afd16762cd42e2819903422bca2faccc109722ca45f888051dfe217c6eb45eb8dba1b2a102c1c503ae0812105c773000e19fc10587850b21082e598867f000e1dcc1058773000e17ac2b782130d01082e59a8b510416232c6ba85908bd719fc3c885908b632cb46a48b8b18ad16be2d8878f0f1a16bc33f8d9b16a116c6003867f0ee616422d7c67f000e1dcc2d88b35000e2bf42d7821519b516c659887850b2116be33f80070ee6164659d858194d217122a7cb3d15ba2c7229fc63b07dd14960d181891b5d12162058eb888ef359c51c443d85aa128221bcb3115ca2b42216cf3f16721d647628deb1122225448b862f13921a7c4ec8ccf13ce20143fb8e651afe3bcc7688ee519ca32147a38f57085a21bc7a98f451e6633147708ecd1d72398c73e8e691abe1faa1d9c05702de30aa1a0c3411d3d0d1e27d850112290cde11380671431001e003867f12ad0bf61138128854736b417e8b3085431c943f6428b8b6e15c441b427b900a2ffc72741f3829a05220c5ccd501fa2cac60e8c9b030337ac60588ab170a35244028ba2828f302c5ab8e65170504562c08b3a800f001c57e8b3c800f2c0459d80070cfe26b4150862d167220fc4e588a516a2372c10588fd11e2232c57d8af712da35d459b8acf03e606d423d81150b22060430c874d0316328445f8a510e3e2cc43de81470686350a0f9c77305a619fc4d68dcb12da2cdc59c894e836b2ce450883691c462a5476488be822b19fc59c883f152a2a8c4f284770cba1bb4151400796021dcc59d800716621e1416988611b563ac433f8eed1cc23cfc59c8ec5139622945728ca115a22c3408a8d5f0016267c0f983f9178e099411285ed1ae6200466b8deb1ace28e444a8de5137206d459d800716722cc43c2877315ca2b4458682d3194204540f983f904ca089440088a513961d146cd828b167204543a28007166232845518b3b0ee61e1416989cb15ca2b4458681f307f2099411288011b3609ec59b861f0cfe32dc27d8acb1306289c2bd428b91121cec5ed41b5965a352c77c8e4f1b6a38ac427869f05162cdc3ac8afd1f160cdc1a38f2d1d62398402b84fb12121f5473a8ed10d36277c73e8ccf1cd206d43d18081185d0d1e3708888866f23f446589e51d9d0a2e3668a011ac2222213dc6cd1ac222820f9c20916722b940f98b2d09c609ec59b8a951cf2334c47e83370de509ee59c8ae5114a272c3668a011ac21d7a0f9cb3915ca22944e58745124e366c3af84fb099104560038b3916621e143b98ae515a220fc59d82d3166a36cc033811504d2099411285eb177209ec41f87730f0a36cc6508b3915ca22944e582d304ba23d43b681f3166e1e1c54a8d9b088224545058993117909ee5cd8b2c822b20fc3b9800716621e1457e8f8b1b66019c7af8b3915ca2b445868e731d8a2cec16988611b563ac47768e6111660fe44938e7503e63cb46af800b133e09ec5988b3719422ce43c38d9b0ee61e145728ad105a6015c08a427b965a352c21b8b85188222546f289b913921a7c4ec8ccf1d2633947728ed11de635fc7158db51c9e3be45de8b9a822b20fc3c2867f15ee2bec6d9806715ca22944e587c30e22259c3af8c8d03ee261404e84fb15122d2416d81150b5e1fbc37c8777108d07ce45284db1402358458f41b589c6068c73087d5051506ce07e8cff097104a616a80670561001e58081b304122cec59a800702520d4c57e8163166e0d445108b39114a272c41681b51676001c27181891ac106d639d88e283672ce459d8b35000e04a41a988cf15fa058c7c5834d1abe2e140da8dd7114a19fc3b9883f09421e143c78dad04f62cec59a883f036a19fc3b984a10f1e1e14003812906a6233c57e8163166e0d341a88a21167222944e58dcb196e269c1a3873b13962ce4452891509c6062402b84c91b061a0427f8d2d12a2259c3fa875f164e15a40b7834103be17bc24289cd1656194c53e82df0a2230ac49981b30766153c0f9427b868e352c21b873b1882302c732827b0aea311213dcb39166e22944e58eed12a21d7c2f7841919ae09ea1b3c0730ed609c21a3c4e303123582094c461000f2c046a48c411abe359c3b9867f036a2cb47af88911bae2ce445289cb1d8a3ac459a8b3b1dda398479f805706ce068c0038353069a2bf473a8f8b068e1d6421e81c5053e17b44988d3d0e760b7c66b8d7b09f6020440d8ef9112a30bc7968128887b2cec4e5820906a20d4c5108b35105a2ebc59c88a511c6068c6b0434786a62ebc59a8b37087a054471340078c2e2cd441f867f1676272c59c88a5165a09740da83670b6214fc1e183c512da2cdc79682090346)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2df46168b3b09ca067c5258d6103f905ce013822504ca2ce40b981b1965a20f4616819f0b8905ce59d84e31b29009e0d88173004e29340f985ef1aea2f441048b31165206d4596883d14220da454a8aa30e261c3c2bf86a505161aec31d425190121d0a0dacb3117a217bc3468a4d16762b3c01f84e303120cf46ca8d61180e2bf40da8e23142222941b48a51152a2a64764854116b22e44229837c83e7009c73081b1022a39d41048cd716522cac5f88cc11006353451c81f31a921e7c0c08d7f00e2213c6d688051b6a2cb438f883d15fa3e2c42e8ec516623d7c59d82510332068c5cb819d1bae34a47348c771cfa27646af8163101e1d8c4e88f431da215ec7728eed0f72026c6728aa10a461592128cb29004e01c4730820919ae2cac5f88cc11006353451c81f31a921e7c0c0884f1b5a20146da8b2d0e3e20f40b98afd1f1606c408a88a510ba2cc416f8a4d1cea3d7c2e284c909f609445518d5f02c61d8c776832f1bae019c61e432f9cc235fc4528ec51b5a2cc46948e6918ee39f44ec880f13a23b447728ce50a4615947498d83141a281a128cb31159e1e3c31284630d26186429a809d14a20d9a0f9c20913962cc459d8461067a1d5420381f306a22ca401f8b2b0af631a450f420982e627cc595878502e62cec0d88acf004e2ca45268209165a20f438f8e8d16ea07e457288a513962a8c636816314a21d8c6258a4b14fa2a046e589a315f61fbc3de885f127a36cc21088510b29045659d834d022908260b9820916760944271818915ca22944e58a4b119e358476787250ebd09a63c2883d0e3e36cc3e287bc82e73d7c59d81b1004e3984660880316723d042e282f509f2096c0c481a1033a39d46a48dd709720824598856f02da09a42e185e1192a3abc4538173114e2cec598816d05ea17145508579013a13d407f857b1396259c53c80cf1b722abc2cf417396562f4457e8f8b0b3e15047768ec5040e033c225817310ba30345fa83df065e3cb40308331028e01cc25983b7015212c2104cb3b004e17140c48b2d0e3e20f40d8819d034613e45678785021636cc0b1885910a21d8c53e8a811e86233c1b089cb096a374c58a8f1515b218ac585842107ae29ba0f8ccab165506c60d88265044a07c459d82091676062427184611ac207f2104cb2d107a1c7c5be8c2d09ca068c5628d6103fb229439d41ef803e39ea0d8c02703e206c4596883d16762cd45948afd139622940f78cdb041207c40f781fc84132cac50a82df0f72360c20483c30a56362407f8c17082a260c0b488bd1a5a343c3ef83b313da058c1a08b75119e372c1a3875f07a20eec4df86b9138208246c84409966a15642a1434196762cb438f883d149613940b18c4b0ece08243d28745068211ec2fc8d2c85ef352425c8b2d1cc2201444c41fd95fa2cec59a8cdb114a272c6c181fd078a0f0c07f82f7099107f659a8afd0ab2150a0f7cb29004e06c40f88b2d16623a340f78b2b1676285459a81fd16622b943c288a513962bf459d8409078a0f0c29580ff182e171c4c1864909f6366c3af87d9086d10262ac86ce83fb2cec596871f107a14041a682e71e86058c3b141ef96621e1434685ef10ae0ea20d8cb351652009c59d84e3081206242e282511cea2e140f88eb11cc23304401843d03622cec239835303e222945e881890b8a2cd40f7852b1306360c17b41ef966a10f424b41b19656335c6a68bf110260b7c3dc8d7b1bae13242308d6109e613fc2bd8eed045205247968b8515fa22946c18f8b0d0234b42b483b303de07f40d88caf1a9610b224bcafd0ab2150a239cb3b09c6292a21ecb35087a2cec12884e303e22f441df443d86762caa1dfcb3110ae2bec3c288a515ca192c7428be912fe0eb452588cf16422bdc32943a98c962b942dc87330a7e2c5424b41f196722cec2e281a303122cb441e83a916722cd41348eb11652009c0388e6116762ce42e2819d1bae330440181891a9212e444a8b3503e22cac5f88cd7100a1fdc732884f0d3e2cb441e81a105ea14ac0d18f5f080a36ac77f8e6908fa023c6af8d591e5a058c62584731cea39f4776880f1d8a3ae4766842915fa3e2a1d4c265044a30b2134cafd19b507c60858b3115fa336a0b1c1df1b0211e2013c0271675053e13d8db4804f3b5401381f1029e2cd430b805716522cac16f87b9165a20f459c8afd114a272c4618a831b06058c1d483c301fe1d5413484c8875315642a1426989f60d1c3af88db0cad07c60138b2d0e3e20f45d08617167204ec6ba88a513962cd40a78a8316fa2bf402b868d03e214ec6c183c50786038417b8c1701fe2a5426e8aa30d7610f41df41f196722cd4596871f107a2e8409d88a5139635d45418d8301c22a5426e8aa30aa21c3c3fa83f882c7014c57e850102c60684579416380a61ee463240278c2e2ce446189cb114a009c134834703121322013c61716723d7c452865f15fa3e2c0c48b85029e3bb47588b351982200c4488b2900ae360c34085690ada3b140138b39114a272c17b81890991009e5958d4d05be204c6bd8dd7112a245c34d84fb0a0213cc6968e750766357c45481f1091e056c72787f71cca2bc44e4869f13b219a41518de31de63b447728ce50a463a4c1d481631776313c013810e8d37062426446699672229469687df182d053e59886171672) (ReplayFast.packedGroup 6 0xeb659a8a4d1c5212d4145870c857f12d472a8dd2848716b4595868d0ffe2cc466a80451982352479f8f5f107a22944e58afd1f162cf4776896d075a2bf459e85ad114a272c1218411119a220c4c1852b16561a343ff8b3115fa2cf415f42438b5a2cac34687ff16622bf459e8ab504850eb659a8eaf149a33dc55183ad119a244c1e08dbf15ee0eec2988afb114a272c42983d3096a25c2298cab509410eb6551885d159e3cb46d68b3109721c7c3ac8e61037a38a454a870d0e4607946af8efd1df206044278209156a375a104c4b9100a36d473a8e611a5239a41048e7d17590e8e1dd8b4486470f4c462424395fa25b47968d49008a330425c8c41112a16b4595868d0ffe08746d68b3119aa3cfc7af89cb1cea3e2c3ac8e61037a3bb46eb8e651abe213c121863919ee191c75883a30d3e0bdc67581250db61b9c3fc8ec51436051a121cd4919aa2cac3468d5f1cc206f40228cc10972310444a85ad0ffe08746eb8e65109e101457e8b3d12da3cb46d68b311e7e3d7c45289cb1cea3e2c3ac8eed0486000452686e31196187c3128eb109f6244c1e2869f13060f7c17b8035024a1d5c29d4243952a16b4595868d0ffe375c41e8afd167a2cc438f8aa307de36cc386824315fa2cf402283c5078603fc2648afd167a0f0c1e280ff1656214c16c872312da3cb42d6868d0ffe2cc46a48cc10972310479f8f5f0e3e20f445289cb1f161d6473084fb121a21fc3b483cd0426060a121c5590a8501162d6871f107a090c595863b0646339c54a80450b5a090c19188a513960eb4467835106a6220c4c18afd167a045a1d6cafd167a20f438f85ad0c2e2cc41218b2b19ce0eb42ac8542808b2cd4567862d135a293471485310f7a2a8c38687231b9217440224323965619fc3c6878f1b361e74412863c83073b1457b8afb1662272c73a8eed0516060c19184b51ce63ac40a343ad965618ec1e283c301fe194c16a822709922cac31d8a950cfe22944e584fb110624343718d9b15461c34391828b075a21fc17187ae8ca72a5426489cb0dae2cac33f88a509f6220c48686e31b362a8c38687231b662bdc43f876905c60f3430c87ae8c7b1a84221463b8e8e23343374625880a293430f8bc88c3b174455c461992460f4c73c42438b5a185c598867f1a92310479f8f5f139639d457e8f8b167a1d647308eed04862cd47578acf0c5a26b442e8a8f11ee372c4be88ad12da3cb4297885f0ff2375c76281471af6357c6b3424396620b7c50a8afd167a1ee412180ff078615642a14243966222944e58afd167a18641e1852b144205a44798d8312ce0274121827085df0bbc3b04619967a15642a146178cfe22944e58afd167a32842158e8d1b3628544418b510812260c59a83ef0a562f5430f8bc88bf317b436a8cd88bb72cc46d5886116e516e618b8bfc8b5f24345fc8910806f013c01b44d789ae13cc26844098e8e322a1afce6308120d7a2d6c0070065119644d891908c9159607f85c48aa3042c2e2453b973a304a281caa31b65123e660848e89bb16b444b44bf96562fc466b848f12dd12ce6268d8e89632c045c044979242345a23dc5af006509ee6d58e2c83eb200c6b381f5111e09ec39544738de21aca231c3ef1546322a22ac2e51495114e392850284ff09fc2944265971634f4132444b937a300c4e8443d99da1bdc675442d932e108434f868886fb330459483d71cc60df435944299b562cc473a83d71cc61bc45eb43bf966e15541df85da88132cac66b8408884339d46f1833a88131bc443d43d79cd639f41af42e18aaa0b821dfcb370aaa35121d9cf3112b90df61a08369133509f66e1827d1b810da60118021102d0d9e0dc81c51ce50d060e981d71ce5006e00c801b102d0cee7798f3108f900ce0138afd1679009e013821300650a6e0138213006508961a88f4283eb22bc25c4033806607d459d8b3102160e6a0fac033004e08542f685ef03ea2cb41128b391662215c3468e8d07510996637836a844b2cc40198b3b021617120fac03317a217b40fa803316762cc408585c483eb2ce459d84e3077d00ce01382130065077e59d8d9880672cec0198b29004e2cac50a81150361070e4e58e8d114a2b944b38649179900ce0198b29004e2cac59d8a1503632cd410f852b1535058e7968ecd08521d640d488b70eca22e2050c6850c9d00ce59881f9006620f45958b3b004e2ca450a81c31652009c5958b310066028459d8a1503f22b3c4e5871f107a171417a84f9034634ec0d88f150442395c315857b0c9e00041fc872d1e86058c56941c396723a3452683ef1546077c6258a4b06a2395a0b1c8e502c506c613282250361028659d821f04423662019c033166a2cb419d8b2a8067009c76a82331cea335c6608b291006353451c88951bca309c0198de31122245c28a899716762cb40c48b851a962cc44308dab16562fc4730803f09c631ac2e2829b1cd2235c0508b391cfa31dc0fa87f11852398c4e8815b15fa357c4ed8f8b068238947768ebb1da63b947af8ce50a463a4c25f84551d62070c264434192aa39446c743318c7a1874314432f9d8a371475c8ed11b1a3b5a104c69f08fa276c6678f1c83e733947c58e30836b07440dc88b282e70ca45104027804e09941128173036a05cc0138b3b0312138c2308d6103f906d6596883d0e3e)) (q (ReplayFast.packedGroup 6 0x2a2c57e8883130601743c28b3105be244c25c8c41112a08746d682151e7e3d7c73a8f8b0eb239840de8eed159e21745268143168a20b46038d7515ee35dc1dd85cb01ea3994020884f02623abc34f82bf1c9e2e2c6008cbb0f52199411542bf9b6a34a41e781831cd2276c7968e7d0c9e02e404d8ec51da23b9467288451afa398c1b480eb04ee15ca145cb3515e508ae56a898882632cf44c18a150f722534713857b15d1043602e8a1517e235246208045198212e444a85ad1e7e3d7c45289cb1cea2bf47c58b3d0eb239840de8eed021a335c40287f702621a544668a231106244c1e08a8b1abe260c11589cb0262357c45285ad14462a2c466891311061a543a385cb1a920114086879f00ba330438f883d15fa2cf41218b35159e2d1457b83bb05162b9449287bd10be24f46d987db12e50a2e59a885d1d5e352425c8bf119ae20147af8e751f1639840de8eed1b5a06046da884f0d3e1324762819d13b2375c69483cf1cd23b4473e8ee5101e33944228d7c84572cc42ed85f5109e35fc7348c7703f22cd429580a11e5a0e8c42f8dd683f31c7c41e89cb159e2d1457b83bb0fde1ef449e8704826301140868cd700ba33042d68f3f114a272c57e8f8b167a1d640fc88a5139608ac57e8b3d119e25b47968d491882011466084b9112a01745f8810d19ae20143fb8f3f1ebe3e2c3ac8e61037a3bb41458afd167a0114660805d17e2043466b8a151cc206f442f8afd119e25b452581311d623cb44658d49188212e444a88050fee3cfc7af8e751f161d647308eed1bae3994427869f057e2a8c6af82f71b5a2b943248c16857f352462084b9112a20143fb8dd71cca2bf4467896d1e5a3d7c41e8e751f161d647768db31abe0bdc6d68ae50fb6305a145cb351d5e21740a38dad1b6a060c42f8dd684572cc45728e8d1b3619244b341f99106357c1cc8d4913962bf41218b351d5e29343aa822b1d1a07e2115ca4d10ba2b3c16f8afd167a260c38f883d13963e2c3ac8eed057e3cb432784c9082608ac04d819f152a0fbc386816f051609c449e853487332cc47468399166a39840de8d4909722fc466b8805188222543fb85db109e3ac434f8983142a3d7c776852b01423cb41d18dd7033a13221d1ceb11cea39846a48c41097222543fb85db1afe36ac77f8db71cd214744f04399949a07e60fc83ee857f12e45f888051b5a36d462088950fee3d7c73081bd0306217c6eb41839cca34a4762842c828f3a3472941318e3e272c59e8acf05ca250c2b88c44821b01742d688a513962bf43468afb021a1d1c46685e91106244c1e0813115f61a3441e88a513962bf459e8dbf15ee0eec1cc885f094104c659a82431662215c325890f15ee2eaa086cafb0d1a01742d6871f114a272c1d1805d021a2bf442f8b3c821b16b402e82bf0d1a043454a8aef0c8e051c57e88a50261051e59888571e11043645289cb075a2bf4467896d1e5a232c6a48045198220f46eb8afb188212e479f8f5f0e3e39d47c587591cc23bb452584df021a3ac40c18db30ed20b8c0a388ef1196043426f883d15f61c7c4e58afd167a36cc625876905c6214c57b8479079a18642f286ff111a278c1de82130ae2183a0a3c85710a62bdc3518e8b1d8a051a1d6ca4916610e8e59a8a4d19ee38a454a8aa30e1a0c8c441890b078236fc2648a43135629a442986bf0eb90e6642986bf07a61d72191ccf7152a29344678a01021a292a15fcafb0d1a22944e58afd1106244c1218b3110ae192c6df86d1121e0f441768baa8487285459e89830a5615642a1418395fa232c4528aa302632cf41098d8301c1043626f871f107a22945678cf71c5234fc0f28aa30e1a28b46518cb280bb060c6bb8b2b0d1a060c3c7878d1b3620f42d68045114a272c48983c102621d1c2f4841115fa220c4c1890b042a2bec38f805d146e2fec51a8af3166a36fc7118bdf12e226ac41284b508860dd41b6874280bb16b4595868d03061e3c3c68d9b107a011445289cb12260f04098874701ea01042088afd167a220c4c182150ffe2bec6608f3f0e3e0174595868d0ffe272c452878f0f1a366c6af8913166233547af871f15fa3e2c59e87591dda14ac54283a3021a2b3c6df89ab129a216c49f410d9e5a101473081bd1a9212e46208895043a39944278dad166239d4758869f05ee1ec45e483990622266a02ecb35159e36fc60389ab0776209442d8819088604343278ae700c6017466e86e9057d043669f8b31117624fc3ad8319127210ec1bf8571075e2e74086857a82631e3c3c68d9b16561a3454a8d750de629344168dbf15ee20941dd89bf0886330c4e089c305da155c2c985e7126611e45ce8c2d02620dd437e41838b5a2cac34687ff16622bf459e8ab50486272c45285ad119e220c4c1835306a220f40c187471b662cac57d88a513960f0457b88530d1a2bf459e891307460f4c08b8b6b1669060e2d68b2b0d1a090c57e8b3d139622944678883130615ec20981831546293430f8c07144d060e1218afd167a272c45285ad119e220c4c1857b08262a546eb8b2b06a61a343ff8b3106a228841e08afb008a330438f883d1b660b644298af7075a2bdc595885305b2104c54a8e611a9212e4620868d0ffe22944e583c112262cc479f8f5f15fa3e2c59e87590a562a1479683a30c4a0c8c1f787230305) (q (ReplayFast.packedGroup 6 0x11ac7a78f5f014d02567c58f411cc2254c20e80611e5a1aac08c811b102e146c7af844880eb2cd475881950a5601d421080950d0a11ac40b8afd1e5a3d3c7318f8b1ebe2782053cec51cea39f47a08eed085a0cbc7968429140233044d68754810b03fc0cc8045167200a450a84f9016602140228b3909f202cc64a8ec50aea008400e851b0046056c07f8199005231a44e5819d1bae01a46a48c411662042c66b80fd112a37947328b2d1abe3be43c282d3033e28547a08e61037a3bb456780a715fa12247c58af3114e3abc4b3897104d222b449e80a8810b2cd4202852b010a0fa2059c0ff033200a46348e61037a06746eb80691a922cc40858cd701fa2cb46af8ef90f0a0b4c0cf80451672285427c8f410166352462080fd112a37947328b311b562cb459c80cd139639d473081bd109e1e1438f883d17e22ce477688a708d201d459a8eaf159e217404f869f0f7a3b143e186010c5a2764456893d19822f5c3aa87eb07ae3d7c7298e69065e1bac7c540cd8906029c59a8afd15e502ce7a784890916229c2ba80b31d8a272c6eb8d49188222546f28e6516622cb47768acf10ba259c57e8d3b12e209a47c58af3060624f475780a881672cd457e8af28153393c3aa8eff1ebe280408640a78ad615d44e5885910a22cb438f883d010604d421c80a7119e1d544d68407134626ac0758dbb14fa2f4c2c184b514ea2672053c9cb1a762b3c2ba8b2d0e3e20f47a18dbb05c62c9478a8a9701e203bc16084010b66134a04fc7c50f8e259a03acafd0d0101a60228b3909f215bc0b68c950bc200a403489cb008a027c3c2807505a5027e0228b3909f2170c01482130ade05b42bc8b7101fe033c12284ec80d3027c10982df167215bc0b680690a5d027e62c809f07e901d63ee87db167213e42e188a712cd016626384bd167213e42b7816d192a17842e1821305be15bc0b684f90af22dc475680ff015202cc1fa838300b22d6a014c0cd014e1b840228b39014e2cac27c8b2d02862cc42f0807500522cc42b7816d00122cd41a58405107a0d3434681a1033e06740cc80ff14422bf4295814509da161c2c284bd156e152416c8ead186e09fc0548380805300a42c682e680532cc4596883d16721a3427c85c50b162adc10982d90051033657e8b3c814f03340228b39014e062427184b0819b2bf459e40a782862cc45968045167216342e2819f02663abc59a804519aa352407e8deb112a050c10e8e61037a06746eb8afd0b1a3994427869f014e357c0a340a795f62cac5968afd1f16011459c84f902662cd40b6856f0b1a06640d0868d1ebe28445678eaf192a170c45385e102861c7c41e89cf19aa3d0477680cd12da3d0c796876305c6072c596883d0e3e0b8c3b187691a92357c77c8e61037a03f46f58895043a06746eb8e65109e21746d6817d0f1a1b9414a8cc108f2178c2fb818316fe029c1008b551c5e08220c1cdad1ae2393c6da8183171232f43bf41cb9b3621246df80331346244c48583c10fd22a4454982dd0a221cbc23c817f13fa07ec1d583b91265051e66a8ef91f1603f46f58895043a06746eb8e6516561a347af8a1110ba36b473a8e611dda0b640e58a691ae21e341518d9b1cd210844248e7d13b60df419740cd967215bc066857b144215da099c04516722cb40a18133033e2c042e24133965a20f4595868d167213e40998b390342066461141338b8a162c55b82130265050e59589cf01ea1634013c20b004d04ce16c8c1a808b0114370813315fa2cf42c680450a021322099cafd167a16340228afd167a2cb441e871f001204cc0cc8a15166a14ac0cf834d028e10141a6830d028628a20a3cac7008a2cb40048b3515fa2cf400a811682870d3459685011e8636ec1c58c12826701140998b010a021322099c04515fa2cf459680091656042c59881a1166a066429585590dbd04c66b0890a808b011459684e3031222944e58b0108f60cf44858d60808b2bf459e858d00890436796842c820b0d9c50d405d966a10142958132808b1c7c45289cb15fa01142e2819f00ba08543c6878f0f0a366c5988cdb166a29340a187551aea2d444d585cb15f600cc48583c1145629145238971096a09442bf405d95fa2cf402285c5033e068427c82f509ee20f445289cb05a604340988105021a04c457e8b3d05ea13dc38f88a513961d544d68033121628ac69f8a4b06a215ec02e8b3101360bfa082cb35080a14ac05081051226242c1218a8b14562cc4428814706a2045a128c5bd04a108ae5e181f99716285a0a3c71f1e8636ec45d88b915922b3418c892b07090416082829a82632bf459e85c50312067c0d084f905ea22944e588cf14023d0c098883d0e3e0b8c27b88a513962b3c32a8821145e1fd2098cb3518462cc45728e8d1b3619244b3410d95fa17141698b2b0aa2214c5988af7021a2bf459e85c5107a1544598819f0312068427c82f509ee1c7c45289cb119e23345008f4306460b8c59a852b10ca31ca086c10d16562bec45289cb109200cc48583c1148a12d44b8410d9ad22cd2022c045031216b445289cb067a220c26440f596561a34215405d9d1a22944e581470286244c1e08afb03f101162d688a513962bf402e8a15021a08543c6878f1b36220c4c1828b1a92011466085ad114a272c086878d0f1e366c4858d5f10da) (ReplayFast.packedGroup 6 0x91612284ba84a316c46c7424590d205f2100cf2f166e08045ca886902fa12ec277824393e2081431b8f3e846f3ccc10042339cea2724798884e84573b8428b422593ea3d52105c55b13d108262ad8f48840b32144f44201990a3d220fdced31dcd07a676889dc83cf26644cf41e19122245a005c00b122d076e4cc891683b33e244fb41cb9f1226520e1cf8910d5067e7c589f683073e2c4ca417d9f1621aa0b9cafd1679045e08b8b3c82d713ec2674165831e117a055c01b0155058e26d82e48033008400c4147831211c20a2c0fd0795050e41e82048277369459d41339a022cda090cbc9166904660bd85ce822305f4345410f8cf61022086c1e11651040e6d98b3280930d5c02440f18e36114a077c45b166d0336044884a8167068c26440a9839e0d82053c6450841022625c880480eb06bc0be8610803300641618157011201d2050c8570ce217e2025cb2b0236012c08740959872118a042cec51a0d01d6109855504bd01460288d7a80d71a7c4ed40458b823ae2019c8b30ede1a8a014c58b066d009e5808027008a00cc59d81890052272c46188a511061322022c033167606245808ca5167101064d48dbe804f2bf459e8b01004d00ce57e8b0117c22cec596802900d6002459a8075139e010459880450cda02540198827154611ec6584033812a00a40358041166201d45808b2d107a36bc0198a830e3e1d8c4398afd1676002459a80450cda273c59e8afb17c22e8457b8085082a005c0cc816902562ab41f7848d119e11444688dbf0c8e2f044d286c515920b6439f81e8812b2cec03580411662014c042cb2d15fa2c0459d8009166a2cf45c7852b0ab2150a022cb3d1672336c5c78172808301d45968b3b00d6140457e8b3d17c200a441e871f17422a0c3c281430216215c325805500822b9474681e7010a0ea2020c0750c96215c59d810b165a2bf459e8143139e01ac0048b3516022bec5f080290e3e2a0c57b8b39008a1c245c788cf06aa36fc5ea89a5136600cc09080410f0a002459a8501012a05ac5b1877d1e021cfa04ac355167a045a020c7670082045c075810303b501d659d806b165601d45988053165a2cec0048b3515fa2cf45808b8f0a5615642a14045967233f4022407580ea2cb441e80290e3e2e840e14085965a1754588407596562cb459d806b00122cd457e8b3d16022e3c03a804580a61ee4022407580ea2cec0358b0105cd01d659c878500d62cac02a8b3b0a022c045f08029165a2a0c38f883d05c602145958afd16022cb441e80291b5e2cec541871f00d62ce43b1800900822e3c02a8b3505b230c42028074810b29a4250872100ce2db416d839302de3b04794853880eb023c2f8823315e501ae5808afb17c200a4596883d0e3e2a0c57b89cb118601ac03a806b0052230c4e58b0115f62f84596883d0e3e2e8457b878510ae192c0428ae51d1a04ec452849b08f614fc26e82a10bb902160358b3b02162c042e28b3880eb01d409d88a5010a2a8c413864708f6347c2d586d111b61d841ba860515aa259a03acb311daa2cd457e8d69167101ae0148ed5166a230c4e58afd16022cec59580750052230c4e58b0117c22cb441e871f17421e140358ae51d1a04ec45289570a7e0fbc0198d1f0c92244c42a88d90b4a209c150406b80523b5459a8d5f15fa2ce46b48d491882335c07e88951bca36ac7a08b390f0a21845958bf100523b547588b351186272c32f8e7515fa3e2c59e8b0115f62f847af8b3b165a2a0c38f883d15ee3bb403885c505ea28542c889c9033e14940ce852b10a21a7c439876305c633042fa8dd701421a8c47088e518fe10847968ec5085a058c253806a80eb2cc403a88a508f6220c1214085965a20f438f88a51186272c5808be11b5e00cc48988d91a3d01d66b48b3880d73ae45eb83d6805300a459d4069966205b4752404586520f7a014c02915fa2cf2014c045167200a40c484e3096100a62c6802880bb39d4730822a805300a402285c5167100a60348b310f0a2cb40228b39005213e40cf819902160b4c16c805d069a002459a834b01fe31a403584df120101762c6805c80d72cb40048b35080a01541a6871f107a36ec0768b070fc604442b983a500d501760ce8dd700d235246208b310216335c07e88951bca39947308e751afe06f44278b2d1abe20f40cc819f0e3e011459c8029142a13e47768075010a08946dd82e300ba2b3c42e8afd046608dc7c58ec506c23c54316862b198217d42f883f91cd210145c58c771cfa3abc4ec84291ebe0cba02ec01500b9021603a8029142a395a03acb2d00d206640228b390052285427c8e61037a01d400a822500ba2cb441e819f0e3e0b8c4e5819d1bae35246208b310216335c07e88951bca39944278d5f03322b3c42e8afd1f162bcc76283611d5e3c5434f862d0c5627642fa8c0d07f239a45c58f5f014d01d60ce8dd700d235246208b310216335c07e88951bca39947308e751afe06f44278d5f1df206640228b39005228547a08eed01fe02140b281c91ae2393c77f8e6918ee39f403a8e61037a06746eb80691a923104598810b19ae03f444a8de51cca213c73a8d7f1abe3be404281c91ae2393c77f8e6918ee07640228b3902ca03fc0cc802918d2272c3c282d305b221844488a151dda217457e8f8b1d8a276408b8eaf012a)))) (q (q (ReplayFast.packedGroup 6 0xef636a8e70869f365c6a484b91b3e2cb4066834f07790f460268afd0736344c59d43bd9a1230946cb8a711a120e963a58264820b006c082404d99ea23fa01ec3a5007a0132093cd9719ae03f46cf8db5165632fc1de8d0911ce0014148812710710f3676e8b328797162c31343bd81fa367c65f8b291b6a3424473827d06ad0eee599858b177d0ee66b28b3702aa21c4077439f96760d344b6438789b60d34189839f070d0ece599820d05ae10c21d7cb2d108224121d6ccbf14762ca2197cd97197e21b443c832f16510eae6fc83f8875319fc5a8433b9cea39946bf833b1de6342413e8c28874738ac52088e887330dd44b0439387ae3ae21c5c6230d0d0e16623815119d10cbe2ae81cf065d0e061e183c51869082679a820886fb049c21e8a1a85db0bb42be43759cea0ecc2864361840a27c43ac8f4086af219c41c43558c6e33320b8cb33056e05c21a3ccc70e6e2d944af8960866f366c58f432f9b2e363c48f82988647230410e42f79bc60472177c1c3162d0b7608883ee85a7274c3398df284232cec26c8210859b273c686411f95ca047a15fc30318e109fe52d8a5904fe14da150c0eb1996316a14dc2bf097109fe31f85ea84bf31c4227424590f2317c4b7407180e2006459d825f16620bfc122425384a62d2212fcb33044e3542122c01916662cec2c5819d0b8a2ce2115c1830535012e7a08b391d8a029c5a58ce50a463ae4766804a8453007c40b42019db21ca476d41df9676162c59d8187833a17120c0c5530a561b3a0a4c0850b5d047e45289cb18d9009e7668026813726f404d844a823b1c0463b809b8cbe061a025c029198e3cb473b86370095009e6638026810b0ba4177407180322ccc59d885f165500a67628f411d9a07ec6728d9d13e200a415040579e822ce46ad8d9d13e2067c25d817d10d23d5c7ac8f4f1ea22e247a284a900ad0166650881080af3ccc617822a8097279c12f40299e822ce47ab8f591e9e3d445c48f45095228fa013cf2f04fd00662838027166e06ec5808027166e2cec50082dd009601640048e75139e1a3442e8f2f00e2136c04288a51abe3bb457e8ed516a236fc7af896d1cc233041a88353100628841698ec51c4627cc02b809b18e235246058189028e00a46b08f3f1bae222473286b5046635fc34f89d9199e279c0cf82451eae36746728b4b1de600643fc409b804e2cdc59d8a0105ba012c3468b51198200240428d5f10da12e44e7805915fa36fc4b6835306a2288416988031daa39847af8eed00e239d442e8f2f1d8a388c4f980571b5a302c4558e4f046636d434f89d9199e2ad439886511bae342479f83cf1cd22d2c73e8ce50402367479989f1198e067c76682451d723d5c73183670d6902160138b3716760b74025805916722bf43284059801216345008b310216192c42b8785139e136c2e28b3915f60c8c487404b80b2009c59b804b0375016657e8b3c80972c040254057915a0cbc57187ca8097052459d8b2b142a009c59b896d06a2288450084db05ba002402c88a513962bf42a3804b1a9206241148d610992135c0ef8c6900ad012e16e89cb1676009c59b814914021d545958a1512da0d445108afd05a602147628bf119ae26b466080511b5a3b547768071001239d416f8059114a3d7c42e8f2f0f3e02240c08db504661a7c4ec8ccf0bfa2ad41e386510aea15c46eb8c691e7e25f41e7804b0a5e2d2c44582f680af242c27f809b00ae1abc08e811f189e153416642f799ca279c6ce82f6865f26ac4d188ad19762b543e542d39d5e1bec2b88680810b2c0416e80591676009c59b84db010905260a4802703762cda0a1ceaf1c89021645289cb0e0a0024572878514021d544d5893d1276050c58f8a8b1512358404284b482932cec0138b3709b60b7402c8b3113962c045008755160200245728785114a272c3828979127a24ec0a18b1f151235842ca808590a20b4a02cc05915fa2cf202cc2dd16762ce40138b371daa136c595832f010a28540a48027166e2ce45958069066e016459d414982760d440a4433785ea193a197c08516762ce427c89cb065e170c453878517c22c042c8828b8fb61f744b3408585ba0cbc6d58b3b004e2cdc59c8ed5053a39d459584db00e2398477686371e823d7c66b8deb17e221747978be115fa2c042588147140206746a48b511bae357c07e8cc1112a02241458de50bb6265c6f18e6918ee39f4407844b13b6333c4f3819f048a02147ab432f95fa2cf20a4c06914420f7c0a881488653154c34c432395ee2c046b087be85bb2bf416e42e596ca099216ec027166e2cd459d82dd05ca136c2dc832316022cf459a8b3709b60c5c6318e268647273c3468b3d16621e1408588570b1a27ec2648591093a13ec59c88cf114a345c4448a63086e31545f442e585ba009c59b8b35167a154c59d88c306461b7c34689cf0d6e0f141e180ff0b1a0ca445282e4865335a459c4323967a2cc4085858d05fe171459c42ff914a2aaa17bcf57033e0912173c73911d509165808f5f04890b9646e834709910b765958b3d004e2cdc59d8b3505ba136c18b8a1518c614aa16ec027035a2cda15fcbff18e10a860cf8244853705f425d42958f121c12145cb2b1dfe217c6eb405181fa2ffc028427f9e660802134c2d9020507ce4ec8b4b199e07ca12fc19f1eae) (ReplayFast.packedGroup 6 0x1fda1d8ce4f0fed0e6620589d0870f102c75d43579cc63aea17ecd9b086909fe13f8b2a85ef0834224419b83362cca04dc09b09bd0b4e1ab8b388303060459e42cd85a62caa023c387008d08ae2778b3882cb2b745c94145859a2caa08ec96f165d04660d78164819b05fc08c409f802e2ab204dc05116b900a60288d5f111e2d740148b2e80bb145411940579cca1e0411940458db2269c1d8841a80533a445ff80cc804f2cbc59d8029004e2ce42e2819d15fa2cca014c58d0a39009e59d8b390a3a009c597811d166233f416f8b31165e2ce4611821303323612013c027165e2cec59c84f90a3a015c264811d05ea06841a58116804f2cbc02b811d085a2cec5978b3909f2147402b84c903122cb46a48d5f023a01140ce8b330216335c0a282f5034214ac6eb80270a8a3bfa013ce7516762cbc59c84f90a3a015c264819d1bae32fc4018d5f053622540c48b2d1a9204740228b330216335c0a287f71cca2ca40d1845f1cc20bd40d081e10a2a08cc776825d1ebe0bdc0138b290cfe2cb4426862d159e111436040279d6211f417e80271e5a193c1108180804f11f401381b50051015e2c6851c808b32fc4018b2f1abe0a6c44a8b39167613e428e811d1652365c123869d008a132417a8189033a06840d18b2d1a922ccc6eb852b15e6045c6228c23108219fc3c08e65120a0884186834b06120d442ba856b0ace36ac42b864f1cea08cc453846909a6335c0938f2d1e9e1364270820305ee378c71a83d701360bf408e89cb10ae335c7628b290cfe21047af8f41197e1fd43e1809f1b86015c65f8eb91d763ac402e89491a8d015e0fd8ecd0a1e015c4f3822b1eae367474a8b6510ba09947588398808b163428e40299cd239f40138ccf16ca011401444358de60fbc1fc8643083d0eae65f84b910da393c6da8ef3014e1bc43e9438f878a1eca1afc50716510d2659a8b29135a19fc3538dec85e71f84447411d965e3b1459a885d197e200c59d83ab167214742e281891a9212e444a819d16662cb40048e75165221046eb81a309f23d7c29b8eaf1e8226b44e5867f15ee2bec0548dcb15fa25b45f68b371e5a1114197838f19122e2c54b871b0692196c6cb8d5f0c6210d441085cd1b3e1a743c0886d1cc21dc43b78e6514e235fc25a8233084239a408e87050f4e2d2c0f488a7113e0bcc28785c30942279c6d5885704560d7c701453b9b360ea21d5cb3b0a3a162c5808b32865f0eac59a42039b56352465f832f04060eea0a2ccbf028a2ca225ecb35159e2e1a0f9c4db0af62d82013cec508fa276c7a08027097a07ca013cec51afe3bcc5a58ce50a46009a29ccde703720e3a29bc51d0a6e2ccc59d84e68a6f147459c8b310ade2cbc034816d04262cec5808a610b8a03fc0678afd0b3d14c661c8e86821b2ca459a862d0eea04346d4451d967a2bf428e40959b36025221bccbf1a9221b46d68d97086d149659685d10ef507e673a81f88a3b2ce40268b3b0a2f2cbc599819d09f21322288cab10f2a1e4c68c8881088114362718b4283f307e41ba45078b9a2baa028c051165d00de064803686bf335c6cb8cbf065e1d241af42f79cea0bda27bcb3b09f206742644463965221342eb89b308c513be572844a86af01e42fd424586ae001412242838506342200fc01f17161f820a2c86d0289012e5b28cc6804f39a473e8e631d72012c01344ed967a27ac2ff422b90d22c0411544099abe2cbc5948b2b183a102226fcd27170a0d3a26ec0071105135e59e86590b4e153a172cb4b05ca1aca267c8671d79131e59e8add13d62af432644bd80360d9c71744b18c4215f2246c84d0e3e14d2245c673176e2bfa241cb3d157e158a1dec3bd165511ee5c28b2c88f3331c40f8452831b063454c419b85b6066c152447186ce22ca235c1fb19c9118e59486210c19117e6078b2c88b70d54796445392c62e620fdcea903f50bf676281e8830b0adc0c282fc88a3019c6b1444b9672297c69b4449856e019c45a44439656273c582443d8e4a2cbc6fa8b308877140459743a5984a0e9221ccf1f0a190eee6cb8d491b5620e45988b2d1b4e3af21dccb33019618221c2c2c7108226c2037cb3702ae155403783b91c65091e1c28247167a16345948673166e091c5978a0116a210b459a438596522cbc1238b2b167a2cdc1c283bb166a163421644379b1e0f4c0028356885b2cdc18b8b3d167625b426d835306a2318c08b43bb960228041d44385967a2cdc59d8b330776162c5008675018e0e14214cb511669102665f8cd5075a25ba123c247165e2cdc59d84f909b6102459d819d009a1342204cafd16650fa659486711082385a167c2cf16650f8e59980cb177d091e1f48b2f166e2ca412389ad1676013447d8a64848f091c1f482ff1671091e5988b2907d219cc4e98b2f15fa2cdc59a8b3b188e2ccc0ce8b3305aa054459a83170ac201344ad8ce914020aa41238cb700c60f8a1f4cafd07d10fd60a8821711e50fa61f48b2b165e2cec5948b37009a2efc33a8a0116a10fa65958b2f166a013459d8b33177e031c1c243d39b2e2cc46d6873107a5049665f8124870b2ccc0ce8b370709051e0a38b3a824b0d3c0928d97197e352425c8d9f165a29c41f481d304c90d5e6a48cbf165216c41ab43e99b2e32fc6a484b91b3e2cb4594834f0ba629c21e9c2451b1d)) (q (ReplayFast.packedGroup 6 0x137c29f8f5117122de4254831e836b398424281fb1d9a339429189e7033e06d425d463d8a4639dc10586288c77333c672863993ce18c66ce8629833e18a2315c9cb0ea911a62348667097518a626f862782fa12ee02684ba8c2b2b9430a46259c9618861d38e448c330d7422e461596561a340fb449389261852238cb4b08e2148230bc035071117fe6bf8b8d1d8a1c0c290854d0bfd01c60388b2e8c232cf459d858b093a2a141e18c34850b05dc7828552836b05f426f8e77198e06d4142460d82fa137c29f87591e822de223fcef90af10e0659d87030a4211fa1b7cb3d0b160ae41b7821b0701089e59e822719b5182659e855904361b3a2a9cb3b16723cfc3ac855288d727e41eb854d08d517ee426883a819b033439e446b88d617ea0a7c703029e0e62097c12f016d12c642784b08b2b102c38185948c0b39140a783d687030e04153460186f633022ffcce50bf72cec66782ee8b4f217475f458f80f2169a038cb3b00e22ce42c784f683df33546a48ef90b6207ba05ec9f9073101c60388b3b0032163c1068b7680e302f45958b310c9601c459e8adf182d07be66a8b2b10f207bc08e44ed89da2cf205ec0bd05b62cec0ce8019009a0aa212fcd4918822cb45a585211db23b6c5b28b8d131a099412f42bf9a92310459684211de634241b48341057e2c4a276cabf09d917e6507802685ef083459d819105ee175a2fbc2b70322310c21845f18a9a17c22facb2f1676136c52545f1999e391423582ee85a72cec013809300f216fc16945eb9652001c21544b182ee11f42ca42eb965a17445884085965221344e58027114a174417180850ec21d1448982eb0962366a2f4c9c9109e0da41a083031155179e73a83931c9607ec23fc54d0aa505265be814886130c3423f83088bcb009c59e8add16523c8465085a68bc71d6417745e1804e2cf4288c0791586144427644d7966a2cf40138b29109201e44658d1909ad177638f8acf1676009c44385db82c6292a2ebcb33056e06444d842ef9b3a081417745d589062cda179ccbf165234242bb8ba505e5174e73a8de30a39170659d834d0b81173e79f85928b83163c40a44b386d20d042b384b28b7b39142b38d8e803f335c6af8cbf1a9221b4596801f165d116659e8a4d19e50e461c882ad049a11621afcb29135a0d7a177c4df0a0e0bba141ce65050516ce00b8ce88b5f39dc4f881d90976070c2d6c4df0a7e116c5bc43259d5e0e4c7668324852f3d4c22d822484072cc410182971b1d16966848d6d0af1112e1c381f90ace38920f2cb3703ca112c1fc42619652210433f89ad0ba21aa415582610129111659488410ba211143548aa28b3f0b5421880671a9d16565a585528b27367426f428388420a0c19d457d965217442be45919676009c0498d1888b7116c797400b8016161614d88c08b072d341fd8ce08afb1b542be431f98520c7a2bcc2870aef34a453f88e68acf0da400d82908aaf31b45a943579d8a0d5a290cb4b03f621742ab435786ae07ec76685208ac702fc4b08aa71a7a286c4c743259d5e0c92176c67f0c4218a20facdad03ea2cc2152cd05121a0ba4176422f966608bc06382a48abb32fc6af829b165200a46ab828686bf19f41af42459abe32fc6a4886d048a2cba2adce75197e200c25c88950466272473286f10111147673a840b0836139e7988b8c88e739d4725855a87d3200c028889507622ffc04442818816106c5c68cad076e0a0468441eb886a05dc23e8ed91db62d940f582a287af27e4242401f9b5a2cc465f829b16520a8c00f81f482f32ca43398178879f21741eb43af997e0e4c2398e44864b0c940e88284872739d41c94347901a299c3a143259d5e2cd46638325050b39d41a342078c6e3cfc5bc40278a3a16340138b390a3a2cec1d78b31165e171417a81a11845053e1b483410509009e28e858d1676053c59b84db166a009c5958b29165e292c4678848829f14742c684e716662cd40a7829d165d053e65f88031652009c5958c1d19aa014444a83af043a139c6eb8e65166615747578b351672147459d8b310ade36b40f08f411cea017477689d31d8a21744248ed502ee2cbc6af8d21067a28041d688a7165a3cb40a7820707d2333c1e78c0d13ce2d2c0cf8ce50a9212ea2afc1a11441139e28e8b3b075e139a2aec55d167614741d784e68abb2bf4599455b8e063cc41cc45579d6239122a3c21319b50ebe1d7851d1676163459c8b2f0b8a06742a3414f80a2053a2a9cce50a46279c0cf8549162d15465bc853e8a9f3d4c29b454d9d8a11222a4cd9d09be05f21d7cb39167615341d78b2f09f2067426443af804e2cac59988570a9a2ca433985491672147459d8b2f05ea17140d0818903460ebc579454d8b1a14722a4cb3516722cec59785490a9a06742e2454d967615245948027165619cc59c84f91666215c264818903462cb442084a119920ea22a4c58d0a39012e6f3804b16f1129619982991cd61292162c403058a157a2a3cafd16650a6e401829b165d11de5978deb08ed072e7ac81ca83073d640c1453f9eb21f9229bcf5910dd141e7ab81ca89df3d5c0c144df9eae1f9226ccf351e8912d67358936833f3d7c0cf41d99ebe0762234cf5f132107a638081e88893271c0f444358d3e07a220dc70113b1102e4e389d887af271c4ed40898112) (q (ReplayFast.packedGroup 6 0x156c3ac8eb11abe21b459689cb114a39d46c186cf0d02381c77683c5078615b460b87cb01fe027426484fb11060e5c69688cf01f605bc3ef8a4b07620a8c45582d109c208040f58caf0c790c265988ae519421e147468d9b061217ec5868acd10b21dcc42883c117610c26599802715fa2cbc59d81ff0b8a0bd40d0852b188a0c2408b434195fa2cf2175cb3b16521dcc2c0800684532cec4b6835106a6288401388a51652389c66d84dd130507fe02c8b291942009c5968e8d1b3621344e588a51676001c04a85ab110627b444984c904560fe40d1861c839b2b947468643083e02520c6cd49197e200c25c889503c239843178cd70ab605dc6af886d1cea36b400f81cd171a2d2c2428ecd075e08a472240859bae32fc4018d49097222540f08b33166e02cc730862f004e2bf43ac8f2d1d62357c4368b2f16522cb402c89cb1cea084c66d8ec51e7e001c04281d1037207fc45988571b5a302c2f48e6503d635fc0e68b4b0a1e279c0cf84bb02fa137c6ce8eed19c902165978b3316522cec0138b3715fa084c66d80070ab22cb412e8059114a02146c186cf0d020f141e180ff099213ec0c64085804e016457d8b29165a213452f8a5914ba296c52885d10afa021433187b51502269c4da874117c908765978b33043a2cec50089cb004e2294594810b12da2cc457e83531c4e260c17a84dc843b32fc4018d49097222540f08cd516522cac60e808900b2375c732805d16662cbc10e8eb11abe2cb473a8027166e3cb43ac8afd0166042c7308b311b5a07d449a847d171a15341098cdb1d8a3cfc18081fb1d9a0bac2428b6504ca262a180c0591cea2e346a48b2d1c8a18141b48341060638da175c50f090a279c5b2819f0ff212ec1ab854885c7336c2a942359b3a153a10ec1d303720744594867f08861dcc5948b2b139e1eba076cef31c8a169a066cb4b095102ce5968b2908be1d14066405980b21b8459740af967600241e58b3280b3013431c8b3305d618e45998afd165a01341e88b3b069a009c594825d165e0e7c0958501166e19a427285eb00aa02cc02c8b2d0c722ccc05985df1cc2074c0dc81d1165e17ac02a804d022a3ac459d850115f62bdc5f08afd1bae0f440138b2905be157c00380af0346209c416844702de272c0ff8235197e200c6a484b9112a07843178d5f10da2cbc59481d103a6219c66b83e91cca213c1e88b2d109a3bb401388a51396157c79f839f166e1d6479683a71b5a007c31d87f50d662b546b98cbb0ea20b8a057c0b3004e272c45280af15ca190c4b340af8c722ccc02683d1165e0e7c59b80b3165a2cec33484e501da2bf42af8f3f197e200c6a484b9112a07846eb85df1cc218bc0dc81d1116617ac0138759022a3ac47968d5f10da2bec57b821d1cca213c7628eed02ee333c4f3819f097605f426f8d9d19ca2d2c23e801f054619046b88c010c661a9202ccb3115ca190c74687850fe62c34057882703420164000811685d72cd408a8b2e85c7269c18041ff83a6074459487fb1ded02ce59d866909ca01341e88b2f073e14041a68b2d04ba18e4594884d016617ac59d866909ca2cbc1e88b2d04ba2ca442682df03fe0b8c17581a3098507fe1e8804d0c722ccc57e8b2f0abe17ac59d8669022a3ac41cf8f2d166e32fc6a48d5f10da14041a68afb15ee2cb47768f3d004e294479f8b3b09ca1d641e88b2d04ba375c5998b29109a117c0768c111cc200cc33681fe816702cc1718f3c81672ccc5988b3b15f62bdc5f0804d0166009c59b8a5116661e145968e8d1652328459d84e507a2097442680ed182201640818a9510a22b6c45c8ac910fa0e341fc87710b3a2d244d389a083ff32fc4018d49097222540f0862f16763b1410984e109ca2cb4594821d1cca213c0bb8ccf13ce067c25d817d09be36746728b4b08fa0a8c6b8826503fe09b44db83a108190336596802708c60332336cae519423a343c28059152a040c45187d7123917ae597863916662f84026810b16622cbc59d804d0a0202cc59d863916662bf45948b2d109a2f841e8825d0cd21394597804d0abe001c3368ec5197e35246af886d1656307466a83e9100612e444a81e11bae399428a89cf0bd607d44cb8027073e2cdc79f8759022a3ac47968afb15ee117c0768e61006611f40f58b4b0a1e279c0cf84bb02fa137c6ce8eed19c9042e59589cf167617ac08585c48cdb2ca40e281cf05c6209c363455f967617141a5855f19b519a60268b3b165e0d3452546679c8a12a231cc04d16760d3440a8b2e8bff3cfc2ff43d1965e0f4459e460d966e3cb45c4863886c33cb459b8e7508422d2c6728b8d1c8a3b34663823706c2067c30684ba8ccb2cb4161803f1581081e26f82070a7d195e0388b3300322cba31dc4b51de627e41eb85a78a9a07ec31d404b8b4e3b346728d9d13e2067c25d817d09be012c29f465582ee18f2329c0a71b0e3bca242c50f0909193624885d88a9f13bc5bc854e8c4f13bc2a7c54f0c4d19160388b3300322cba31ec47d171a2d2c7228ce51d9a18f2314ce751cc22e34210831f969633947a0831f1b3a3d3c314463f96723d0431b86388c530d843144631893e36b45988e6106462c4c02b82830c6118f6663863c8c6301ac5a5863a8953143c766848593ce3a54318431f9e822ce45a58ce51b3a27c40cf84bb02fa) (ReplayFast.packedGroup 6 0xb3204ccb3302322cc43c28b291942016c59d8b2f0312138c02c80271b2a0bac0918b370132272c02d8b3302322cc4597878505d62cec0c48027114a220c26440cb86822ccc15b8df51662032c2ea410b8436016c59d8067030a1f9c59882db0215048e4e58027114a28040984119804e2cbc5998b291676084c66d800700b606244e588a50992220c19e410f86ce30a468785750ddd02664678d9b02d6108a02dc05b00e62cba044cb290cfe2ccc2ac821b167635e40d381a50a5633c2039cb290cfe19cc5958675167601345df405b809a01cc59d805b165e2ca44e580890132136c065810f135a372c525410f9d62016c04c8561062e2cec26d8089167a009c0398dd9165e06746af88a5165237d416a820d078e354c124824b021e2cec26d8027167a01e44e584ed1a32232c1278cb718c2292c031857a821f3cbc1c88457165619ac7768e61174e2ca45958c1d19aa13dc79f8cbf1a92200c25c889503c22cb402c8e751676009c6d68c0b1cca01740fa8de308422e34180854d03f6333c67282ef0b5e3d442298a6b14da12b42578303185220a2065c02716762cf456e819d16522cc42418ca10f16163c2d487b701962cec10c82170af617d2065c0cb0492311a065c9b1055a2cac3258d02813301640138089167a01e456e80731bb232fc6a48d5f10da2cbc02d8803097222540f08b2d1396229473a8b3b166e3cb43ac84ed090614444f582151a322cc460581191196187c4498df505aa39947308cb7049608fc126805d07c21fd460b87cb07fa3bb407d809d0ff20a8c29985fe811301cc59d805b165e06744e58b290112280465b8099135a372c24e4099804e016459d8b2f033a136c6b0816514020c5c10d89cb114a289c58f809916762cbc0ce819719d102665988a490e4a2cac16d8391030e34b2044cb2f00b62ca4596884d013218b44d686a70112009c59b8acf06be2cec5948ae51942047c54a818703c90226598805b00e62cbc4e58099165226b46e5862d165a21343538aed1cc216846af8089004e22944bd82fb0c1502265968b370bba016473a8dd9197e200c6a484b9181639946bf889503c218bc43685e91b5a2cec6fa8249013e086c5a0885d04ba009c52880fb054602244f58d3f1495022602c8e75171a3cb459b821b1bb202247628e371dda14740a78b4b05c502ce5fb8a991a35026605980cb0166016c5978b3b166e086c596825d00e632fc6a48d5f097201640138b29168237d4124809f021e026455f80790b2217ea087cb3b04362d046fa8249013e3bb459481d103a6219c0dc88b3030e3ac47968b371bb232fc401889503c2016473a802718163994762890300ba05dc044855319aa2d2c0fa80a681972cc40138ae5139622943fa40b380b62cbc59d8187166e01cc0ce8059165202cc02d8b2f1676061c10d8073033a357c02c8b29168237d4124809f0196328404c82d309f61322065cb3b033a086c6fa8eed047e0b540c38eb1166e272c01380cb13d618d404e827102de132427d847481972cec6fa8249013e086c5a081871bb202247628cbf1006352425c889503c2302c02c8e6500ba36b479f8027166e1d647968b2d1cea2cec5948b2b19aa30740fa84211bc610d42f382e50aa502ce5988ca101660b4c27d84c881672cc410d89cb004e22940598249004e2b9459d81870ab2086c0ce84c919e2292427d83c507862cac696819b18ea032a059cb31004e2cec0ce89b105fe2caa04cc02701120bfc59540898192373a039c04d06822cec02d8b2f033a01644e58027114a2ca403984db140235844858187000d01ce02d8b2f165a043c597805b16762cdc0c3818100b6086c0338b3b165e06744e58b29165a009c59b8187000e0ad4158823f04ba07fc04489ad1e2e2b3c6e580730ae2292c4a181628113016473a8cbf1a9212e45968b37016639844018c0b1abe21b444a81e1137217a4758805b15fa3b1410d806716762cbc0ce89cb1652061c00382b5056208fc12582bb05663cb404488cf04223bb403985690ada32bc5a3858302ee154c5a58ef31afe062c45582650246026451e4181966207fa087c33116522cec59b8187000e043c0138b370436019c59d819d13962ca40c38007056a0ac411f88a5011201cc2ba87f4821f009c0e68b2880e723344658d75004e2ca4137807302de02746c982ed07dd022659d819d13962ca40138187000e229444184c8810b39cc459863c80b701345968b2f16662ca442689cb004e229459d834104ba016c316835f135a168453d8dcb12da2cdc56785dd149a3c546ba8b31091a1ef4109830706da29441fc828906860d1c6c98531013a01cc2b88d43128625d45458a8904a5016e5978b33010a2bf42168b291396280457e8229166232840138ae5165a3a3404489cb1676280457e896d06a20d4c2e282f501fe0604295805b196e3562044c00703fe025408781d1037227b417e4085965a2cec12e8b2f166601644e58027114a2ca459b830916662cdc0598e61004e2bf43ac8f2d043a3ac45978dd7197e200c6a484b9112a2cb402c8e751652021466b821319b63b1479f800703d607440dc841703a60cc44598867011239946bf81cd031907ae5978b3316522cec0138b3715fa084c66d80071e7e3b142ac821d1a9201646eb8cbf100612e444a81e101663984317808519ae))))) (q (q (q (ReplayFast.packedGroup 6 0x1c6cb842503c229cc59887311b5a015c17b8d4909722c4c715805d02520acc15d82db004e22944e58e750192019c6ec8a8d1a1206d42b78c37047a15020dacec50eb23bb479f81b50aea360c13686ef166a3abc40b885d0ca906d679f8b8d1662381c7628d7f1dda259c696809d106e05bc2b68271195e08f411c87030d9e28740f4852b166a3abc42e863c82932cec2c58093165e086c5988129058e015c17b8b2d033a2ca42458027114a272c4f5807915ba061c26484fb123624a41a28635163e343c4678a0902921744152860714260bc422040939676015c42f8b2e80af2cbc049821b00ae2cac4e98b3b0b1606740cd8b31034e06d40d2864b0d8906d62f68ab30b16086c0ce89d303362cc40d38ae11662192c24941a785b2215c6194179967605e404941a585961a3460f419b857211445bb417996562cbc59c82b90436162c09482ff1661024e02b8b2b13a62cec2c58b29004e2cbc04989eb114a01e456e821b033a061c26484fb1a5a202c49483450ff6343c0ce84c909f62294595867313a617b41de81fd121a166c598846105d2191c09483ef058e181a062c02715ba22944f58d2d101624a41a28a5102f20c1425b40898436009c56e88a513d62cac594867313a62bf44d6884919462be457a80c5079a0ab459682c71c2e0f7403d850880af01dc3ac8b2f04362cec02b8eaf166a2cac2c580891bb2066c73081a516ee27cc59840c585b20b5415a829f166223f406241a599aa37ac00c8d97084a07843178b2b0b163bb45948cbf183a21744248051030e280419e869d1e7e3cb41a78e651d8a12c20cdc21b166a2cac2c588c3103a212460f8b2881132cec5958057166a2cbc042868d00ee06742c584c909f602245978b3b0b162cac03380770572358c4f98b3081132ca442489ad15f62334500833d1412208c4178af7165a0f741c58d9b152a0cd2042c58b030d01de5978b3b1672162c0c34057965e2cec2c5818700ae2cc459582ff1671015e042855904362cac59d858b182a0b541138b3900ee00646cb8cd51bd610946af84770d3a02146ec8e651cea086c59d858b16ee0eb45958b29183a32fc04d8de31d8a089c59c859f1a922cb4044873100ae3bb4007864f1e5a0bfc4ab8dad086e39840fc8e4b08e60e1c22481fb0aa501de367852b04460af403b8239182e0bfc6f44085905620bc595868d0436274c59d858b03363b14415882f10622cac4e980670d1a357c00c8d9719aa37ac21284770d3a078410d8b3b0b1639d477687311ac6167c11382b9165a352459c8f3f165232fc1d6855d02161d6417f8c1d06f60a7c582805d1b5a39842048d7f1d562e3404288a50eb23b1459589d31dda233c3088f2d07023a2c73988ef11e208b46588358810b0ea47588197086a06d40428b8b067d066e598864b19263082094c19d025230520cbc47d032e3bca0a9cd9702a5065e2b38eaa831b227c5e741559e7e3d042da81a9104103be59b80df0876312204ccb3701320554077418b85c22cda0b3cb310ade059a03dc8cf09f623bc647807a80b306e402c40bd817a11aa0c0cef3153a361c27341638d3a015a00cc019000d054e085847b0745053e78f844e8263399473a8d7f06763bcc653828682470d442864119809a2bf453b410d842e0952085cd971c560e941d140cd869a1082065c9f11c4a362c04a40a38aaa054a04cc0a31461025626c853f052e11a200cc07100322cca039cb350ef20de418e405b84822dc202ccb35165226b4123801f83a2074c197400b9662084c123802714a20fe475380b2800f001c0398b2e800f016c59a8b29135a272c59d80271b96001c59e85e115ba01e458c8ac3009a2bf459b85e51666136c5988b2f099620d416a819d09ae0e4459540079396016c59a8b29135a16346e58b2f01322cbc59d858d000e2ccc0c38b2f1396016c59a8b29135a16346e58461000e016c59a8b290c5a26b43d3897712f6357c4e5858d1b96009c65f8b2d1a92213407d835f10da1a9c528857f012a016473a8b2900b626ec7308dd9197e357c2c2829b076239946bf800b00ba3cfc5978b3b1666067410d82cf166a2b3c013875910ba3abc6fa82d5057608fc126801f09962a542c48e0719423bb46578ec505463bcc0f4863c812b2cc46508094813325b459b4095952a08aa00fc027114a2cec1158adb02d602ca003c05b166a2ca431689ad0f4e2b3c25e831b165e272c59d858d1b96009c452883f06921c7452f809906be043423087bd0686364c0038531033a061c4b2892d1519001e594805b166a18b441f8acf06921c744d68b2f063602640868535152e2cc4109896d1e5a375c0038aa504d230da003c0591cea2ca402d89bb1cc232fc6af829b166a2b3c41f862d06922a5c1918e651afe002c02e8d49135a04343d3897b12ee03ec6d68b3104fa009c57e8759165e21747578f3f000e02546738b2b19ae007c1d58b8d1d8a01ac1d780cc812b016c59a8acf165220fc3168349097a26b40138aa3012a04341164099965a02c4045405b80b601cc597405b809a016c59d8027165e032c02d8b3b165e01640138b290132024c03c859102320adc085821b079a064c60a82d916562cc421786590b7d046657e8b3281332cbc02d8b3b004e2ca404c82b70436042c1e68193182a0b645958b310c962b945f587250e66) (ReplayFast.packedGroup 6 0x13ba139c05f0a8d09c602f8650822f017c08b426f80be336a134c05f0a3d099602f853c84c3017c6b4407580ea2cf212ec05f0839094e02f8cda80f301e459e424f80be1a02126cafd1679092e02f8b228493017c2a5424180be2aa211fc509167908ee02f8e26845f017c2a1422980be2bca113c05f0d9d087602f8c4483f3017c21341e580be17f20eac05f0a8106ae4f58b3c830f2fbc59e417995f22cf2085caf516790406620842514e61a7417f8b1a81bb391405f40c5900629cc59784250032365a02fc05f167502fe762885d1c75025638b825507bd02260d58b3e80bf017c04a80bf16621e6c5708088817f0254595805f1662192c5708c17165e2ccc2c6818716710256597858d012a14041a68afd166624ba057c10107cd025604a8afd16650256597885f05b602fa044cb2b0d1a075202fc05f15fa2cca02fc089166a017c59582d70436163406285f7165a02bc04a8b2904361634165867f16822cba057c0dd015e2cba06ec089166a02541238abd044e2ce44f580c5069a2ca402f8b2b00b2086c16b858d0bee2cb456e80dd033a2cba06ec38515fa2bd457c81e515760ee446a84e50d22165a062c05f16560b5c04a80bf8b1a091c5978afd00620674117409580be2cac57e83648113017c5958227167216341c780890062091c190801113960372044cb2f069a163440a405f844e163411d8b2f033a017c16a8247043a17044678afd00621274117808880bf2cd411d821b0b1a2cbc2cf8d49165a0b540ce8d5f044e1cc411f8afd1bb2354c2e08b29183a08b46cb8cbf00163354199829b10da0a1c40184250d3a042c75e84b503c214544cb8ec516722b741238eed04363cfc73a817908e60bfc33587cb1c96017c2248dad1cc209dc0fc838703f63b3467284790a4639dc04a8229017e3ac437d8e8b06ce087447780c4847f08ec123838f0062014c597858d033a344211dc2b90b1a08ec6b18b2e8477086c0338d51165d0376202808f0ab2005c06e809306a228a418688a707da25f4507422d8cae001a113c227165d032e7578e75064a39dc065422992c2263c2b1801b02b5089e2c6818715fa2cca111cb3709b60efa10ec849165108466a48c411626357c63841f19512210a07acae5114a272c59581f101ea17bc5f4864b10ae15fc65a8b6e83fb06a406f41f79abe31c20f5c3d912fa252c45387c283ab2cc4595850503ed015e7678ae500ad016e59e8b310426016c2a041bf86d2006c64041b590ba3b1462080191b2e10940f08a731cca01740bb8b310e6236b473a8b3d1656335432380fd07922c4c1398d09050632bc0da41578f9e1f444b34121892a04b4150409593e20252068c0d102ae3452089c2c303121eec0df40fb9e5a2cdc59c8f3f0bc5002e0058b3a81272cd42958d2e8017002c5968b85165d002e59781d51662002c10d8b3d15c2086410b857b042a01344e5812115ea2be459584cb0c9621dc4978b2f1ae235cc3bb877d09f613e439a844d176225cc1da80fa80172cbc0ea8b31033a2e2c00582b9009a272c09080931656192c0d38113165e35c400581eb00ce07f2089cb3d15c2044a0f5c00b009a2cbc0ea8b31033a2e2c09082b90382171430a8b3883ab002c15c804d03d50486005885f0233046459e400b809a2cec597800b0a020d3449740ad966a2af4296400b96762cbc0ce804d1ae2132427c81d5009a2cec0908b2d165e06740138043114a2ca412382011ae235cc3bb877d1a7a272c0058add15fa2bd457c8509055226d43308a510dda26044b982f9059632e2005c04d167604845968b2f033a009c02188a51652091c1008b8b1a7a2a9c59e8031001a004c00a811700b202b40054201833a013464f89ed13de132459e8501006200340098015082619e408b8d9b085104865c28b2e8203040409041ff857206742c5821b10be15640948b2b1662273c0d281a70946180a0fec21b0b16067461981d509910306060803083eb14040ce858b0d8507ae106812883cb005c00a804d03ca2ccc4588b2e83cb2cd40e68b2d00122cba0e9c0270aea2b941468540839b01342308b2e836b2d2c5c686668293003400a87aa81930b2c34682a681270b2c41982a68063024c013803115ca2cec597819d114a162c0218057030e3b3a02bc65d0e4a1c9c19b404389f61322018cb3b0b16024c597821b166204a40ce8b290916015c16d8027114a272c01888cf0af62d4404f8169166a08e41388d8318f100c60498b3100ae2cec2c582f7165e06740a482db01922efc0da804f0062237c5948043165e162c596802712da3cb40c38ec51cea001c6cb8cbf100610945398b310e6236b46a484b9162638ac0ce821b0916255c7308d7f03c2017409482b305760b1c45289cb1dda381c43f8a8d0992292c27f8bcb06ee0dc465781cd0ab2360c3e589670fea34b41f9809d02de181c30d8271098a2c7c11d800511960f8413083f8836b024c5978b3b0b16015c59882f7004e25b4796819d0422061c7628e75000e365c65f8803084a29cc3988dad1a9212e45898e2b1652086c24589571cc235fc0a481e100ba04a415982bb05b622944e58eed1c0e2a3426481b509fe3aac6578e351072335c0e68d8315e6259c07084150d7a0d620e6cb351d5e217414240c981262cec2c58b2f033a2ca410d848b12ae39840a48cbf1006)) (q (ReplayFast.packedGroup 6 0x36b40688213114a02741e48ec512ce07941278eaf1dda3cb442e802b1daa39840de8b3b001239d40e8897d0a5e1fe44e48177199e217c6eb871b08260b3c5398e651afe03bc59d802b142a13942c68a4b06a215ec529816900b503be779810d1696339415840d194e62a841338e651e7e05a46bf857b1de61184762806b04220c72059cb2b19aa2cbc32380091daa357c23b865d0b1a084c38d81c503a21ad420980311bae2cec7768f2d045a365c76280e10792093c757828d1e7e043417a84f90af63d0a056cf2d045a084c59d8d97171607140e886b5114a00ac42e857100f601342db809d0c8e2cac66b8deb165e357c7628c71142a217c0048aa1043a3bb476a8dd71e7e3abc146407b95ca3c8a03ccb3b1dda08b46cb88a510ba15d42b8856f01c23b1432e8f3f19ae11dc1468eaf0df6250c4a380758b1a372c2ed4059965a1994099402b804e091c00984c716662cec015819d165d00ae0158247004e004c0268683042a131c5998b2900ea174403d838500f2116459882d715fe2f14311805880f72ca401580750ba2073c0e28247004e004c0268683042a131c59585ed0daa01ec33a86c718f60aaa03dc075165617b401382470026131c3418215009a2ca43098b2e80eb272c03d857f004e004c452828480b301640158247004e004c0268683042a131c2d181ab114a2cec5948079149a26b4085817907de1c5419c80ad00ea2cba056c2ad058e07d469f8ad714ad01ee12380270026013434182150b46131c0d588a516762ca452f807b0cea02b43928512815b295c021407b9676009c1238013035600ac38d8a5f1a7e013446a80599652233c5a8402b848e009c009804d0d0608542638b330b4606ac4528b3b16522cb42718191056e05c421885d70cea0b6459589d519460a7c528802b087a295c02c8ad68057091c0138013009a2cec2638683042a001c59685d708620b6459481710cea2cac4ea829f114a168c6518b33056e06442718cef178e08d40028887015a2cc4068802a80b3233c5a8401396762ca405c89ad00b22ccc0098b2d03262cac47d8c0880272cbc059805916662cbc4e58b29167602e410d819d0916077c79f89ad1b9625b47968dd90576001c6cb8cbf1abe0a6c3c08d251cc21a74732884f048e01ec0058eed0386217473a80311afe004c00a83e316560eb435682870aee39cc5c68ec505f902ce4e58b29167602e402c8b330436067424589ad1b96205203dc0591666086c59489ad048e009c52689cb167602e40e281d1165e06742458b451b962334100896d03be01ec0778ec91ade00c202ccb2f165226b431588cf0cfe091c0138a4d167602e44b6805909f21c2438382ef03422cb40e581fd0afe1f2c2ba81d3043a382a02ccb29135a2cec05c862b119e25b433f8247004e29344e588a505522cc418f8b2d0396016405985750ae21fd467d8943128e1c6c22a40b38426093a02cced51cc20af40038cbf165226b459d80b9022a0aa406289b916621cc46d68d97063e352425c8b131c56213c596867f15ee2bec42081f5048e009c52681cb05f6084c79f862b119e25b479688a510ba01641128dd7033a358c100803105aa01ec5fb8a99016605bc133823d00c2099218fcb29135a2cec05c862b119e118217dcb29135a18ac4678b3b0172118476a8e61165226b459d80b9022a39d40338dd7000e32fc15480c51cca35fc15e862f109e2cc43988dad1e7e18ac467896d1e5a3bb46cb81c310ba2cb46a484b916263424762851d199e279c0cf84df1b3a33945a5830708e612cc6af886c85532ca44d6862b119e2cec05c8247004e19dc17d86b11b3508965988cbf018a3bb40e18eaf050601ac66789e7033e137c6ce8ce51d8a2d2a05cc58b16022cca03ec4f9090215ac6d84039844201f405c80870ab202bc01c417d89b20aa40be845b044a14da18dc9e706350c7668482a08637164c0cf430996261692183c70303022e3475880091ce9082e10584df033d0c1677980ed0be102ce5f380b3166109de2c58f4283eb009c1ee824683e72cec0fa41cb965a111412341838e9e07ca049c011002e024a0a4c01302922cca0bec17d0306072a0ecc17d04ee141a0cfc17d033e0762180c04d09a101ee03d8b3685fb2cec02f859485f71184597411382262cb217ccb3300be0dba159c519183106e600c83d281330264123401f8372007a0fec1fd166d03ee07d8b3a82530834094419b841a066a0fbc5990565026e04d8b2e82ab2cb45c58d49188207da086c155166d01c6038810c85ef017c30442f1802a16ca093c007024d0496003812485df01345f642ed8426017c70342eb8436017c67842e98c420e4a0a9c01902a50b96312839285c701c443142359656192c15988a513aa0ef42ab40dd81ba08d20bec17d09750b8605f823485a7357c597801918cd0b3e6af8b2f0032365c24f407180e2001a166c645000d0af615d8cbf1006078215dc0071b2e32fc40184248387009c3ac824682fb070c02f817c856b017c57340ad815a2cf20e9c05f03a503460688b3c846b017c11a405b80be016a159cae116790ac602f860c8553017c31342a780be0c7a025c05f00950a9602f863e8547017c1b042a180be18f214bc05f0c5103b602f80ec851b017c318428980be18ea142c5f91679060e02f8182833f017c0cf427780be) (q (ReplayFast.packedGroup 6 0x2cda01fc85d1d8a0b3410980131aa2272c6958e611dda07a46eb8d971cea2ce445280431672229442e801300b63b1416682131aa2272c69581351cc206f41768eed03d2375c6cb8e75007e155477a864f03ca0ad450081650146020c2b68571078a01841d487f51a9203bc08a897d1d5e33040868e6502ee12e46bf80511e7e2ce476282cd1cea0bfc1318b2b19ae2d7c5f8834f102e0a82028c1c9029900fe59c88a50426004c4e581e91aa22cdc526803f05161c1432e815700ae25d44bc8aa302062a2c0f8403f8026084c6a8885d00b63b144e58d2b026a39841768eed00ea01b416184e3007e062419e846109a218ac78b857b09fe13cc05589af1982020c09c80e7143e03e4028406d859a084c0098d51139634ac7308e7503d2375c03a8e651afe016c7628d971a9201b41668213002635444e58d2b1cc239d40f48dd700ea39946bf8d970e6236b40f3805d1e5a2cdc59c88a510ba016c76282ed1dda13ec5cb80ab097206cc07e8cc10452335c66a83851e1e3abc08882df02ee333c11280df135a011c311864719c60e542bf85d11b91037e5048a9519ca037c0878f0480db13240d181a1003e08a40e48eaf0299010e5968d4b149e06ec161806f03120cf462081011e5a010c78b84251cca015c66081e100ba35fc25c81c9171a174c0368ccf16963394112414d8302041a055c4ff1cea07a46eb8e651afe0b346cb87311b5a079c02e8f2d026a084c0e48b13171a174c667822519ca2d2c3818283195e02ac75782c11dd5016e00982131aa2272c6958e61037a07a46eb8eed1cea105410783c7029a05a404f819901de045459b8e651afe171c26484fb09fe1cd402b8b3716721d645268f3f1e5a352442e8ec5059a004c09a821305da07a46eb89cb1aa21cc46cb8e751b5a016c1e48571013a22b41688211195e342414083070369015e02b8b38836b333c02fcb4b19ca089202dc24f00b63abc59582dd00be06d211ac3ef1b36172a0f4c58b03350766796823709be07620dfcce50a1e08920a5cf2d1cea0b346cb8d49188210945398e651afe1cc46d681e700ba3ac45978d5f05be285415f83df039605a40a58ccf037e089412f8ce4818b3cb41668cc1018a399432f8f3f1b2e39d425c81c91bc610840f480ed199e392c1128ce516963b6476d8b6507ee0dac6ae8d5f10d9089679f8b39166e3cb43ac831a80db084c54e87031d5e0da400d806c843b339472289e705c108065c68e451d9a331c4228e77054227c422d8551033d07d6381852083c7106c0f4885d0e31074e73a84731c9614820e8cce5039f3cbc59b8b391e8218dc18d41cb9d623b1421a41c9966236b46434171962605c20c9cd49165a12e443683088323365c14886f504f501c615c807080732cd4274852b00720f7a0bdc2d910ae30da0b8cd091d56375c005887882db25e456c8bf2829b2cb4161814d190505562dc852a825f223c0dc41079dda3b1442e802b037a213c2e98b4b19ca211473a8b8d166204bc00c8eed1d8a217401581bd109e174c4228b3104d20bb41098135139639d445281070aaa0594138864f03ca1f2c3fa8f3f010601842b6897d021a0a8465683b704b104be59c8271166e3cb4153410d8956126412c8279025d041e5988213166e3cb41518759195a0edc1b4801b040a28cc37a819f186e173a00fc02b16663b5473081bd1bae0454732884f10ba3bb46a48b2d097203f403c8cc119ae335459889ad049a210447d821305be25b41778229166e3cb40aa8eaf003e05dc7398ccf1de62d2c672810d0eb22294102819f09be367479f816d1542041c27a852503c5043659c856f0219045600c8d971a923104212807500f21a72077c0191b2e352462084250466058c732807900e902867968b3713963b5442e8ec516723abc77680191b2e35246208425199e03842b78b311b5634ec03c869d1626399414b85a51a1221b477c8c891982028466b40e18032365c59d8b3909f213240c48d49188210940ef8dd7166a043434e8e651672077c5998b351676096c0c48d490346375c7968b370032365c42e8ec51e823abc08a886d1df2330466b8cd5135a19fc4208f0f01c203bc146826d0a71045659d8b3510ba3abc7628f41166e3cb466782970af235c425388ad03920a54146410d96762ce427c84c903f2077c59981891a9203f403c8cd5166201a469080cf016503be59988571992040a070c213144a2412068c2f50c9e088412e40b38aca2cea056c957165101e66a48b2d005612e407e8cc119ae335412683a90cee210442b885f1196332428140758032365c0628a73198210941d48c41067a3522023c047166e01d459d8413165e0f1c026864e80eb197459840478d26063c0bd88a50e362cec03a8079016601e411686930826365c0e281d10d6a09f420c88a5005621744be804d02ca09c40708ec50cba3cfc5958cd71b5a2fc42978deb0ff2109453980ad1b961bec76a8e61037a2cec1168d97080e26b40238cc11cea00c402889c91dda375c58981771cca0c72059c5710b1a079203acb31196a2cbc03d8c91127a25044a28074815b25b459740799676229442e80ad0166163432e8413167600ac3498b2f038a074435a871b1e5a357c0048ed510be375c03c822d0426093c7578e61037a39d44be852f0ff2272477682df059e365c5c5827d10ba) (ReplayFast.packedGroup 6 0x2dc037824700ba2cdc0308b3b01ae035459c8097016e02ec6238151009a08a2037ceaf00de2cec26d8351061e20741bf406f98d205446318753062601340ea811d1d8a15d466b879f10ba3b543e5834f02ee398445680a7199e02ac672806f04020c9400d8190816f2cac026811c812f2cdc26d8247166a024c0d68c47062e0f140a888a507be15ec634802517fa0e24595816b1186125a030cb37048e2cec26d82c10592037c0308b35012603ac3264061809a39d412382b91bae08b46cb82c31a923104212805d01b2330425c869d1cca2ccc76a8e611afe1a3c4e58b371676037c0b180d319d6035406b84db05820b242aa8f2f1dda07541208271195e2cc403a8ccf00c2192c66b834f171a1c0c0558ce5054a01bc23680bf0bb2050a030c575166e0f245f981cf19ca02ac7798eaf0df6372c629405d966e2cec26d855500c20d44187804d03aa01742338c9680bb091c15c8b33167601841a88b37061e136c116804d0126025c76a80db19d6398473a885d002e00441148eaf0aaa07542ba8ec50f5a08e404c82c31a9231046cb842503c22cb46eb8b691e5e3bb459c8f3f0236047408087cb182e330466b879f1cca01744bd897d013a12e41a7813102ee02dc5c680ab199e205c24c821c812f091c59b8b3b0aaa0184049804d09b60c3c22e81d502be0d4416082c901f20e0c27e8c9680c32cdc1238b3b0aaa136c5b482c1059204b404b824705720b0c59680610196013408e4061848e08b404b811b1e7e2cdc2aa8099165603742b98060825b2cd40d68405188e0c5c2ec83c502a20f841ef857b02ea35ac01a8389028205745a385870939047659c8b3b13e62cc401f8b2e81972ccc59d8009165d0186660824716562fc411682c30572375c66b834f1a921e7c79f8b3b1b2e04745978a1500c206e40548f1f1b1e20e46d5804d007d018612382b916663b547308f2f1dda3b1442e8dd7045a365c1618d491882109466084b90d3a39943c089970ba6333c73a8de3166e2cec26d8b6908e602ac67280cb00c20c9403740cb9dda006c62e80ca823b091c15c82c316662cec5968009165d03e612382b91daa2cca06ec2470572375c1168d97058635246208425198212e434e8e650f022cac5f88cd7069e265c59b8b33167603741a68ed501f1037659b8b3b09b60c4c22e813d048e037476a838281bb39d46f18b371676136c010801d11160da41238f2f1dda0d4c0308eaf00ea108476a8ccf015639844f380dc8237091c15c8b33166e01341d48a01165d025e59b8b3b01be025c026824881bf161c2b5825c812f037c04b80eb848e100459b8b3b09b62da42aa8b35035a311c18b83c502a20f84260857b0282185a04bc11b048e037c200822d166e2cec2aa809909b62da404b8eaf062a311c196815101d6337c62e852b04460fc434c411b967613e45974097848e2cdc16480df023a04b404b8b37048e0ae4599804d0235025e04b80eb848e0ae459989ad01d6233c31540eb96762cdc05c8c96812f091c59d8b3709b6318c16082c9195e037c08e812d08022da466080eb19be00ec1ef822316ca091c15c8dd7045a365c1618d491882109425c869d1cca3b143c08b3316762cdc2aa81590472125431b8b2d1e5e3bb476a89cb1cc2213c0bb8ccf012e34ec181804d1abe09744ff886d08da39d42bc8132812f08b46cb8eed166207242b7809708fa09ac055846f03a104ce7a082a0823b091c1168b3705722ccc59d85550132136c22e843f065a013408d40df848e0b041648b371676155426d84f10922327459b8b3b09b6117421f82390bb22cd41168b37048e0ae459985550132037c5958573009a046e59d84db0236134a06fc22d166e091c15c8b331676155404c84db058e1a3406f811d1676068c180411d956e0474269857302350476599868d09422adc12e827109a615d459888cf031a1e5c3cc8a548237233c1ad835d075203aa086cd5f08ee2cb46a5810c8223044400c8b2e8223365c0c9410f9b2e047404d8b8d0b7a0b92086cb2f1abe2e1423f410993e205f206ecb8d19ca037207cc4db17b102d6599820d009a305459d406f9e5e2cdc11b8243040e067a021c04309d601ba058cb390022005c06484f90b862cc46eb8ec5004e08b46cb801510ba0acc03580b5016235244a58c410a5601e42128eaf02c605dc6af8b3909f22ccc6eb8c970141033e0bb80a08193229c06781f90aea3472058c06b06a22cb40998b2d0162301205ac0b506a200240f98b32816b1b84596406b86a20c6418780b5166e01ac28080c904360a7459940c981f200245998d510572162c42f819d04ee2cc40fb8f0d1656069c32580c9139e0514084860281f301ac3708b2c80d70d4407c804d00d503e6596804d08c101ae1a88a4b06c63a2473a83731cc206f44e48461016a07e41878b37002a00c46eb8b33061a3abc796830b002e004442e8eed022a39946bf8ef300d6333c07c8e751bae2ccc08a8e651afe3bb442e80191b2e13e4552856f1d8a007c5988dab054602a40a740f9844a33947628b4a81e7023c2028221043e15ec1098b31173e285472b852b061a07ac1f640df82f62cba055c85d1d8501fe23e806a80eb3b140f1406586d2006c032406d823604dc61f4061966e0c5c202808f0ab2318c295807f05260ca2028c08f080a03ca021c247038e)))) (q (q (ReplayFast.packedGroup 6 0x3c76a8e611cea004c59d8b2f10be375c1168d97059e357c00f88cf0752330414d869d1cca35fc0b1862b17e2272c42e800d1e5a00947768b311b56047c52487c3097e2c4c66b80890df6065c0bb810f199e012a00fc035165a0024009800f16762cbc42f8dd71daa285473081bd1cea21740068f2d004a3bb402384f900f2084c026805b04a63b14552811501de3d0c0388eaf1cca07f452681771afe0184667801f00b101e60238035004a01e40d7818f149a01ea03cc00f0012004c59d8b2f10be375c1168d97059e00d4598807902c6011c5968061009a01c659782f5001e2cec596800900262cbc42f8dd710ba00346af8ec5013e2cec0098b2f142a01c204fceaf019d01ee00780091daa398473a801316762cbc42f8dd7045a365c1678b3100f21a747328d7f02c636ac5968a1510ba00346af853b009a330417a8111171a3b1420580a100e303cc1144061801e2cec59784f91396003401288a51d1a2b940268b75154a3d0c0fe8d41046a348a023c035165a0024009800f16762cbc42f8dd71daa39844e58e75001a3cb41678d5f004a08b46cb8eed16722294526803f166236ac03c8e8d023e013434e816316ea39946bf8a4b09ca01c433b8799008e1924364807b198239cc4a48111060e3abc5c6809900c101c600780091daa398473a801316762cbc42f8dd7045a365c167803f166201e434e8e651afe009459c8a4d165a3a345ba8163023e36ac4528d4917e2272c0068f2d1abe3bb45518d9b07de14ec31585cb1982294443681110a162e345f4805d19ae02641dd8ccf044a339422581fa80c33914053403f80122cec597804d007d00d659d8b2f09c601345254009801e2cbc59d80090dc22cb2007cb33001e162c59d400f9666086c5978025001e307c0608b3b069a02e2007c00f00262cd2007cb33165e003c59d858b069a2052007cb3b004a2ccc01883c50ab20baa006c00d006a2cec59a8b2f009a0e7c4b68351022e054404f898300822cc2006cb3b165e0684007800d009a33a2020cb2f004a13ec27c873500ad00d60098b2f037601845998ed51cc202ec167822d1b2e01846eb8d5f0082335c23b8b2f16662cec00481631cea1a747328b2b17e200941aa8eed1d8a21741d4862b198202244d5809b0ba60134038804d1d8a2cbc0308b3316760024167822d1b2e375c6af804119ae11dc0b1869d1cca217405d83a901122cac5f88cc10136174c73a8e61171a35fc50a84db1dda09c47a584f9166236ac054805d0156339429189011b2a0d446a483bb022e3abc19280a3131e00d44b0407196723cfc01f8071114a1f2c598805719521bec4bc8a8b054238640788e7281772cbc0268a00806b38941b4803480c301045958b2f10be2cea020cb2f00821a34599821b034a162c59d404196762cbc0208221043e16343274041809a02ec0308e75004a0d541168555059e357c5978d971dda07545008ec500822d446df885d1cc233044d58afb026a25b40de829b023a0d4c34e81df0ade09247a580df028e375c5988dab045203bc732864b13e60444757817702da3d0478882a080c32cbc0128b330436162c03040bb965e02ec5978009037502ee1e58b32817307cc59940b7909e24d403a406f9d8a01ba053c1fb037d028e012820902123d043ac820a81330f3c0e54097845a2cd40498405007102566cb8b311b5a1cc40b84089891e2ca2041cdd900ce375a037c521020a2d2a031ce7713e216b40cf40618182307a02cc22d1b2e3bb40e4816718520a8a021c4e30a3206242bd813a805b2cb40f68112804b08b40128b2d166e2cec12380a300b100960168b35048e018c59d8b2f00de2ccc004802505fe020c5984025967602e40168b3510ba3b14757824700c62cec597806f1bae08b46cb8b330012335c6f58425004a2cac50a80431a9203f40b18177020239945f889cb114a2cdc03887f51daa398473a85551dda25b4500806106a20ea479f8e571982022404c834f102e12641504083809a018401f4071809a0592037c85f03d22cac17f8b3080c72cbc59c804d00c301844e58b3716763d2c26d8247026a062c0168b35004a342c327896d1402034400a80830eaa0ea42b5824b135e018c090861901d1018659b8b3b048e2ccc2c5819d0292060a016c02d009a2cdc59d8c4702a2091c202808f00c22cdc59d800d1ad633a2030c52b049608ec194801506a207ac598402d848e023c59b8b3b005a2ccc17c858b043601c40618228805b091c59b81ad005a19fc123868d045a2cdc030808f004a2cac1e183c501290186016867f048e1a34595808f004a087c03087170a55018612381ad166d00d66cb8303087100b659b8247035a01341e283c3166e2cec016821f1cae35ac674402d966e091c116808f004a095403088751676155426d81ad080a176418b83c50a560f844ab857b006a34e4016838880c32cec1238b3709b605540d64025966e0094110821f009a193c597405d9b2e1c0c2598398804b16341238b3b00c20d3402e80d501ae2cdc26d82c1059215540ea8025048e0ae403082c301962cb2012cb350126311c18b85d902a20e240af811709fa009426a4061848e0ae46eb822d1b2e0b0c6a48c41084a017406c8cc109721a7473280d319d6035406b8b33166e2cec2aa84db165a3cbc7768e7502c6018459c8f3f012e) (ReplayFast.packedGroup 6 0x2e345898018803705ac09d8ecf1e7e1c940768867171a00a444785a502190066684827d05e5005659d835316762cbc0c4802709c605ac4528011004a1b8409d805680270054595801116762cbc50a8041002500565958b3b165e140400981a1005d004e0048b35011e00442ac800f165e004c202831107c20fdc071813f0f86229459c8cd10911004e0048b35011e156420280ae8023002459a8b310426004c0048b35001e2cc4130801080272ce42c6826e802300241168b310e620b3c5398dad1d62003479682d31abe365c77680111656335c23b8b131c56145400980150466375c0e484210396333c00d800d1e5a3bb400482d3045a0b3c5398b310e6236b46cb8d5f0022335c23b8b131c56145400982331d622cac00a8dd7039210840e58ccf1cea378c0078ec5165e089400c8ce50cbe074c6c78601097d006e5948cbf003608b41678a7316621cc46d68d971abe11dc5898e2b00123ac400a8dd70392108459a8ec5165e2d2c0fd8ed91db60df41c983f7025d006e67282248027003c580801116562cc400d401180260044598801b1602003a00dcb2f1676014c2808213002e0684264401780122cd42ac852b044d004e0088b31004a1d640048b35001e2cec1168ec5059e29cc758800d1e5a2cbc6cb8eed1cea013400a8dd7002600446af829b197e00646af829b1982003c34689568027058c73281c90842005c0e581c5199e08946728b4b00de2d341fd8a1b171a293c7308779002635241bd80c480332cc40048b350f7200546eb8b3b045a3b141098559001a2cbc7768e61080a024c50a8039029500560048b35004a0e3c018401196622cec1168731059e29cc6d682d31abe2cbc6cb8cd508ee2c4c71585150022013400c8b310029006611980171a123aac6eb819b0811005e73a89cb1d8a0024758800d1e5a3bb421081cb199e0894672847116962e344598e611186126a00acb2f001e2cec280804d00122cd42ac86df171e260c295401199aa00540268010802b33540128759009a08b41678a7316621cc46d68d971abe11dc5898e2b05a614544cb801717662cbc59d850103ae071479f8009166a3b14758800d1e5a3bb400a822d059e29cc59887311b5a365c6af8477162638ac1698515132e2cbc0078b3b0a0207140048b351d8a156475880b702ee01d421a8e61143612d406686e11306293c2d880191b1d0056667822519ca005411682cf14e62cc43988dad1b2e357c23b8b131c5600240078b3b1d622cbc329847d019a12d4730808b0b62363c6eb819b06f62ca200ac06f16963b6476d8a1b07ee2a9c1ea8d490b620054598800f16760f546a48aa70d1a08b43988dad1abe365c730801b165e003c59d850113060d3473083d5165a002459a85590031006e00d899b094a255c660401b845a2cc43988dad1abe365c5948cbf183a129200ac015051100666eb8083033a0124266852b00e5005e169822d059e29cc59887311b5a365c6af8477162638ac28a8f3f00123ac40068f2d1dda013411980110842005c11682cf14e62cc43988dad1b2e357c23b8b131c5600247588011084239d46f181c5166a003c59d8ec5165e006420c81c5045a0b3c5398b310e6236b46cb8d5f08ee2c4c7158009166a3b1410985591d62006c32f8817143639844698b4b1afe16c40cb401983a607d45a58b8d169a0fec50d8e61154e293c3bc80131a9216c400a40178396339466782b0802b363c6eb819b165232fc5bd4013845a084c0048b350ab22cec597818904ae0b1413a8bcb099100466d6822d1b2e357c23b8b13001e2cc43988b2f1a123aac6eb81850b6100260078b3b001a3cb41678d5f165e00941168d971dda21740048e7500263b54730801f1656335423b869d00222ce479f8759002a1cc410981e91d8a0bfc7118dd71b5a072414681631cca378c5c685d31d5e333c2ac822519ca02ac0fa84731ce601941284015804a004459c8a4d001e007c595868d01ea2cc2008c04d001e002476a8e611cea08b46cb82cf1abe007c66a84770d3a2cec59789cb165602146eb8e651afe058c27c868d001a3bb44c184c9031206845968011119e005421589f30c9623e447880b112ce3a2c08b857500ea038200acd5f003e33540078b3b165e13e40048ed5099206246a48ef9165a260c7308e75045a365c16784770d3a02146eb8e651afe2cc46d681c904e62e34757805d020d00460078b3b165e13e4004801f1daa13240c489831cc239d41168d97059e357c66a84770d3a02146eb8e651afe004c1d48cc1006a003c00f8b2b15f6002431589ab1346357c66a8b3b165e13e426481891a923be459681a113063b141168d97059e11dc34e80851bae39940b1801310ba00344f9864b02da32ec2bc85d30142045c03580191b2e2ce40918d49188210941a88ec509f2005c008801510ba2cac66a80fd0192252c2958eaf00ee2ccc6eb8163192e357c0674035966236b40e48273162607bc7578197020d007e007800900262cec00682cf1abe2cbc012822d1b2e217c6eb801f119e2ebc1a883a90c56330414d8163006a01345c08d950166068c5968071082601a474688a5149a06a408f803f0f862dd41f78be3127624e42e587cc807f003c0128a4d1d1a2dd408f88a5001a104c5518d9b07de1f0c31585cb14a2142a01ac03f1d8a002459c88a51e7e)) (q (ReplayFast.packedGroup 6 0x4c00880191d1a19746cd89cb00122cd459d8b2f03420664295801d0002003c0098021165221040048b3516762cbc0cc81a10a5600742ac85cd005a004c0108025001e004400c8e8d0cba366c0048b3516762cbc0cc81a10a5600740d185cb16522bdc57d88410312039401985cd009a22944e58ec515ca008c0068f2d1dda08b46cb82cf165e2cec0ce8dd71abe00141b581891a92310463887810006342434e8e2b132e00247588177199e06640d080250026006459a87f9005e003c594884116762cbc0c48b9703460024758800d004a3bb432d80151cc20a8c1a68f42805f0fe439c84651cc211f41518b4b19ca08941a5811680030fbc65b80010c3e289c07f402d87ca0fac0488c7c8047190c4c689688043002459a8b3b165e06640d081b1009a08a200ec01900221974012800f00263a340048b350ab219fc34a8b7516522a54220808f080a318200dc009166a2cec67e8c2280332ce401380090126005e59d8009166a2cbc02682f50b8a068408b4013965a2cec59781890022163437080410991000e0028b3b165e0a445278011001e08b40028291002e01b40048b35011e006416982cf0e6236ac46380130a2a000c612836b004a1d2c6f38ba504fa30bc78f8dc11d622cec0068f2d1abe2cbc6cb8eed00362ce47a08ec503fe375c202809300761a5c4e5801d001e2cec0088009166a2cbc01288851232230c47680e7046208e454f8cf91656215c195860e803b39844278177199e279c0cf84df1b3a33945a5847d067615dc1a6803d1a923be466a8a15009a395c09582288037006c32e80108037009400780111d1a001478f801b02fe27b443e84408037009400780111d1a001478f801707de1044010889d00222b940048b35011e0f1400d801d12d5008659d8b2f002e0024008809307be01344c1801f8a02010200ec009166a15644c383e4803708840088009166a027432581951655005e4e5804d000a00440138f1f15ca1724594800f16762cbc0028291149e004400b8841004e2b9478f8dc3004a19243e287c10f92040c0d187470b8a029200bc00f16762cbc00282910436162c033801b0a0201244c180168037003c033800500223c7c013889d15ca0a44001827d00122cd42ac80250062272c00f4019800a0a4400180111b82370c4038f1f0ffa09f40048b350ab2003c59d8b2f004a00640138a4f15ca227453e8a810b3a006c2c5819d00ce256400f803080372cec59784e5003614041a689008037375c16982cf045a1cc46d588c7002614540128b3b165e00141488019149e2a0c730884f002237046e18807150229f45948cbf174a09f4617856700123ac40068f2d1abe3bb419d801b003a072c3f08cd7199e223c04d8ec50545007e1e2808707b60b9c1f24019801e2cec27282d3059e1cc46d588c7002614545d2827d185e00141488567184a00440048b351d6200347968d5f165e0094776808f00da00b45418a7d15023984202803b109e1e0c73a8d7f1de6072c66780191bae007c008800f045a0014148806d007600646eb800d1e5a3bb400482d3059e1cc46d588c70026145442785671d6239d46bf8ef30396333c5d2827d185e37046e188071676357c5978d970036007450a809719ae352423b8ef90b4a3b14151401f998232640888ec5054500760088dc11b86201c3fe859d000a3c7c3a5827d001e2bec0228b48803700440078b2b187e2bec36c401980122cd4007806705720142009c2cf0e6236ac4638b2f1cca054c4748dd70106004c597800f16760024002829100222cd46af806d10be0b8c15c8cd51df235246a581b700a1004e59d858b0436357c597822d1b2e32fc204886d05b61f9c6a44005800a375c59d858b00122cd417b8b2f167600940028dd700122cd41e280310a0206742c584c8800b002459a8013011e156400c80050026002459a808f00220bfc2028b3b1672002459a83c3165e0f1407f8559062217141f0852701c6121a00cc405015d004e002801105fe009a002c22d1b2e0b3c6af8cd708ee1a747328781002600146a48ef9024a265c5968b2b004600740ad836900123ac459d800d1e5a3bb400a8e6100fe333c00d8baf09c2006400f8ec50042008c2948b2f00aa2cec280800d1e5a3bb41168d97059e357c23b869d1cca00247588d491df204943c0899700fe333c23e8025003a146c59a8b4b19ca08941028545064e07646d5839d198e09142078ecd07ae001c101401f9d8a0a8a00dce61004a003c01389cb00223a34594867f004600740ad836900123ac459a8b3b001a3bb4762865d0546366c1a68cb718a100660048eb1166a2cec0068b2f1dda0f141e18ec501fe0a8c280858d099100560078b290cfe02b2002c0131652003c002837b1cc100161168d97059e357c66b84770f021a747328b2f00262cec2718b2b1652009c37082331cea00540c48cbf004600740ad80250042146c1b4800500220024758800d1e5a3bb46bf801b001a3cb47768009045a365c1678d5f08ee1e0434e8e65165e1b8411983691d6239d46bf8ef30396333c59a8311004e156459d83511cae00641e28087144e09941f283ff08060584762807d00bd00661168d97059e357c23b869d1cca2cbc3708e751afe1e041198b85004a008400e851b06d200247588b3b001a3cb477680430af63cfc10780ed1b56) (q (ReplayFast.packedGroup 5 0x2cac0e18b3b165239d401589571bc63ac4730801f171a0c143788d5f0531005e0048b33000a2cac16d8b3b006e013421983510399000e00280031a1236f40934011967600240268516800b0134012800705760014539800316621cc471580171aee34246cb80111666002c65f8d5f16762cbc10a8c15056e35244368d5d096a076c28a8997033a36b45948c1d005211cc01580991d620ba40fd8eed19ca21140118b2f002e00445998b3b033a13e426440239e7e008c03183c705e216ec1f18cd506e900a600b801116662cec597819d0735009600b8d77000e365c00280111666002c65f8d5f16762cbc10a8b31182a0adc6a4886d1aba1cc40018d09165200a44fc4017965e2cec00b8025033a0e6a014c66b1cc1005e0038005197e357c14d8025165e2cec5988129056e35244368095057629cc00187311c56091c01380171d6210846cb800b001237646ae839303f6076c28a8997039606746d68b29183a00a427b83c705e23cfc1f18cd51dda0dd467285bb108a018a014c007000a32fc6af829b004a2cbc59d8b3102520adc6a4886d012a0aec53980030e6238ac1238027002e3ac42108d97001600246ec8d5d072607ec0ed8515132e072c796850f1dda33940118516804b002459940018002168a011c00101f500860008118803f000405e401d8002327c59e401b8002271200cc001047d005e0008682802b00042f94013800206aa008c001030d003e0008178801b00040854009800205ca002c2ff004d000e00080071b2e32fc0018d49097205cc599800b050e357c4364003800205cc026800319aa001c6cb8b3b197e0ecc6d58b131abe0a6a001c00100062cac0038d97004e091c0d58b3b197e2ca45978d5f00520a6c6758b131b5a36ac4e282df1666002c106819d050e0abc77c80f71a9222a4147822b0fc1000e0038d97197e2ca460e8028800300440048b3500062cac00083c305fe005c59c400180122cd411680011b2e357c0018cd508ee2c4c6d5821316560044325855904ca15142ba8c171671000e00080110012357c1168d97000a002459a8213001a000c59c858d04dd00360048b350ab2013411740059b562c4c14d8477197e335c049801705fe2ce2001c003165e00140268982800b00440048b3505fe001466b8b3b045a19741e18b2f078a03fc00182df000200946cb852b0036104450a804f152a32fc040822b0fc200a2002ccd7165600041168d97165233045f88028800300040048b35011a00142ac83e507fa004400c8ae50f9500162c68b3b00122cd41e28b2f078603fc00184c88003013400180010991000e0088b3b003e2cba000c025001e) (ReplayFast.packedGroup 4 0x1800100362ccc15c80b5165d000e59d80010036000c597819d009a0524003857b000a2cac5988b0f05fe2ce2003c00100122cdc597804d000606742e38b39042e00145958b31034e0074006800f000e132427d89d304fe0062004c001009a000c597819d0036136c00482171c3630cc0ee83008013000400d8003165e0674026814919d1001e0008b2f00360b2c00182b9000e01340e040078006086410b800516562cbc598804d167615ec58782ff167100160008b3b00422cba001c01b1665000659780171a9200245998b3b033a00440028b2b004e091c0098b29009a2efc33a80c700020d345d7857b00463cb46b083f502de0052000c005165600245998b3b009a2efc0638b290cea005c6a48001150e3cb40118814800300245998b3b033a01340028b2b05e23cb45948bbf0cea005c6a480230002255c7304001801237640038d97057632fc00b8d4909721a747328003126a1e044cb8b330016004479f8eed038600ac758801f004a009c00b8d4900122ccc0028b2b05b6002c6ec801119ae091c0098001000e2cec65f8b29140608ac6698d5f099d00966ae8d5f10d9008e0038d97057600246ec8cbf09721e04001869d1cca265c599800b00223cfc776800519ae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x800040008848000000040000000000000000004044020000020000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800040008848000000040000000000000000004044020000020000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x800040008848000000040000000000000000004044020000020000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 77, 86, 90, 98, 174, 207, 210, 215, 219, 234, 251] 0x800040008848000000040000000000000000004044020000020000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
  · change Q7.OrbitH7.ext p d 49 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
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
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
