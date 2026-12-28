import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1d21a433865) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x19222424809)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1d239c728c9)) (.fork (leaf 0x1021f43a85d) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xc9d8c240)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1c23746a89d)) (.fork (leaf 0x10c16f) (leaf 0x114e22442))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1de39c578a7)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1aa2744c895) (leaf 0x148689510))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xe3dc024e)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xe21b43282d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xca15422843) (leaf 0xea1942a845)) (.fork (leaf 0x1171a5) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1e23bc738af)) (.fork (leaf 0x11718d) (leaf 0x13d673282))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0xd8daa248)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1e639c718c3)) (.fork (leaf 0xfa1d439855) (leaf 0x12363f272))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xb9d6c236)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1b62ec4d893) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xf05d9256)) (leaf 0x1d633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 7 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 14 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(inc h 18 3 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e635c69853)) (.fork (leaf 0x1d61b435863) (leaf 0x1318b2))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1c629451883) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x19224444809) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xd1d9c244)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x116a2b)) (.fork (leaf 0xf61cc29833) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xb1d5c2b6)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1722644b889) (leaf 0x1468dc))) (.fork (.fork (leaf 0xd619431843) (leaf 0x1298a2)) (leaf 0x1ce33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1c23646b859)) (.fork (leaf 0xfe1bc3584f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xa212423809) (leaf 0x2023e440879)) (.fork (leaf 0x1622a453889) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x2023c4768d1)) (.fork (leaf 0x16224446889) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xdedb624c)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1da39452865)) (.fork (leaf 0x1021e43b869) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xc2d7e23c)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x6b056)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xde1a433847) (leaf 0xf8dea25a)) (leaf 0x1de33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 9 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 0 4 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 13 3 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 5 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(filled h 42 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 20 6 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1e6354698c3)) (.fork (leaf 0x1d21c434865) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xba1540e815)) (.fork (leaf 0x1c22844f821) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1de3b47586b)) (.fork (leaf 0x12622c41803) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xcdd94242)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1e61ec3a873) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1ee3cc6b8d3)) (leaf 0x1622bc4782f))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xe65c5388)) (leaf 0x10e1c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xe21bc3584f) (leaf 0x10d613266))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xea1cc2a853)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xdc5b124a)) (leaf 0x17a2d45683d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1da39471865)) (.fork (leaf 0xf21dc33837) (leaf 0x126645274))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x11d88a)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x4e01c)) (.fork (leaf 0x1422744d81d) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xf45e1258)) (leaf 0x1be3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(prev h 15 4 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 19 4 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ba3544a855)) (.fork (leaf 0x1d61ec3584b) (leaf 0x132834))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x620bc1682b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x19626c45883) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xd55a3246)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1d6394718c3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x11f637270))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xb5d64234)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1762744d893) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xecdd2254)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1be36c4d85b)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ea3545a895)) (.fork (leaf 0x1d22e454889) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e638c69873)) (.fork (leaf 0x1a626c49883) (leaf 0x145683504))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xe0dba372)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xfe1ec3986b) (leaf 0x13d84a))) (.fork (.fork (leaf 0xe615429813) (leaf 0xc658523e)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x17e27c4b88f) (leaf 0x14c868))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xfbdf03de)) (leaf 0x1c2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(inc h 10 5 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 17 3 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 13 7 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 6 3 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 21 5 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ae35469853)) (.fork (leaf 0xf21a433849) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0xda1341680d)) (.fork (leaf 0x14227c4e891) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e23a473869)) (.fork (leaf 0x1021fc3d85f) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xcbd9031e)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x1151dd)) (.fork (leaf 0xf61dc3a873) (leaf 0x1368bc))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ee39c6b8c7)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x14968b514))) (.fork (.fork (leaf 0x10aa13) (leaf 0x128820)) (leaf 0x1aa324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xda1942682d) (leaf 0x1338b6))) (.fork (.fork (leaf 0xca15426845) (leaf 0xbe16c2784b)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1de3ac738af)) (.fork (leaf 0x19e27c4888f) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x12589a)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1e63ac71863)) (.fork (leaf 0xfa1d432855) (leaf 0x125643274))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xbcd722e2)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x5)) (.fork (leaf 0x10f19b) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xf25dd256)) (leaf 0x1d633c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 7 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(bitC h 45 1 4 (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 15 0 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 3 5 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(forced h 1 0 (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 18 7 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1aa34c4a855)) (.fork (leaf 0x1d61bc3584b) (leaf 0x106605262))) (.fork (.fork (leaf 0x10ca17) (leaf 0x15a29416825)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1e23b4758e5)) (.fork (leaf 0x11e23445883) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x123816)) (leaf 0x1101b9)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e639c728e3)) (.fork (leaf 0x1e61cc31853) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x11a804)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1b22e44c889) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xeadce252)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1b235464859)) (.fork (leaf 0xfe1bc3382f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1722a452889) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1a22c448889) (leaf 0x144681286))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xdfdb836e)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ee39c71867)) (.fork (leaf 0x1021e42c839) (leaf 0x12c651278))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xc4581300)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x610a212422843084)) (.fork (leaf 0x13e26c4b88f) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0xfadee25c)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(pinD h 10 0 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 16 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 13 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 5 6 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(inc h 21 3 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1b635c69893)) (.fork (leaf 0x1d21a432849) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x10b13d) (leaf 0x4207c0e81b)) (.fork (leaf 0x14227448821) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1d638c6586b)) (.fork (leaf 0x18624c41803) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x122814)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1be35c6789f)) (.fork (leaf 0xf61dc39863) (leaf 0x13783e))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1de3ac738e3)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xe75c738c)) (leaf 0x1ae33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfe1bc35867) (leaf 0x10e615266))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0xea1cc32863)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1de39c5786f)) (.fork (leaf 0x14224447889) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xdd5b324a)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1da3a472865)) (.fork (leaf 0x1ee1dc39837) (leaf 0x128649276))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xc0d7a2f2)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x5b036)) (.fork (leaf 0x1ba2744a81d) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12d8aa)) (leaf 0x1be33c6584f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(bitC h 29 0 5 (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 15 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 4 6 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xda1ac3284d) (leaf 0x10960b414))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1722dc1c837)) (.fork (leaf 0x16a2b452825) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1181ed)) (.fork (leaf 0x15a2744688b) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x124818)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12163b272))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xb7d68236)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x17627c4d893) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xee5d53a8)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x10416f) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x15a2944682d) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x16a2744a893) (leaf 0x146685508))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xe2dbe24e)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x2f43e83f07c0f61c83503a) (leaf 0x13065927a))) (.fork (.fork (leaf 0xb215429845) (leaf 0xc7d8830e)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x18620c21803)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x12f82e)) (leaf 0x1c234467851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(prev h 17 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 14 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 29, 125] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(prev h 6 6 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xe21a433829) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0xba1340e80d)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1d239c72869)) (.fork (leaf 0x1021fc3d877) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xcad8e240)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1021c437851) (leaf 0x115623444))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1be35c678c7)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x10815f) (leaf 0xe45c124e)) (leaf 0x1c634c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ee3646b897)) (.fork (leaf 0xfa1b43284d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xca13424845) (leaf 0xa213c2684b)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x19e2444788b) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xd9dac248)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1ea1d439865) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xbbd702de)) (leaf 0x3603c0600b11582a048030))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x1498e2))) (.fork (.fork (leaf 0xd219422825) (leaf 0xf15db256)) (leaf 0x1b633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 7 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(inc h 14 7 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 11 7 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(prev h 3 3 (by decide))⟩,(low h 88 [86, 84, 96, 72, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 18 5 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e636c69893)) (.fork (leaf 0x1d61bc35863) (leaf 0x105e04262))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x14227c1081f)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x19226444809) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xd259d338)) (leaf 0x1f22e45a839)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x2023846e8d1)) (.fork (leaf 0x1e61ec39833) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xb2d5e2ba)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1722644a889) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xe619431843) (leaf 0xe9dcc252)) (leaf 0x1ce35c678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1f23646b859)) (.fork (leaf 0xde1ac2782f) (leaf 0x110619430))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023fc4087f)) (.fork (leaf 0x1d22a453889) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x2023c4748d1)) (.fork (leaf 0x16228448889) (leaf 0x143856))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xdf5b736c)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ca31452865)) (.fork (leaf 0x1021e43a869) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x10c151) (leaf 0xc357f2fc)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x79072)) (.fork (leaf 0x14227c4d897) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x12e82c)) (leaf 0x3b86f0d019e3184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(prev h 9 6 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 0 6 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 16 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(bitC h 39 0 5 (by decide)),(prev h 5 4 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1b635c698c3)) (.fork (leaf 0xf21a432829) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x2782f03e04007a0e81a01c) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1822844e891) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1da3ac6586b)) (.fork (leaf 0x18622c41803) (leaf 0x13666527e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xced96242)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1be36c6789f)) (.fork (leaf 0x1e61d439853) (leaf 0x11862926c))) (.fork (.fork (leaf 0xa213425845) (leaf 0x1da3ac728e3)) (leaf 0x1de2fc578a7))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14c691520))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xe6dc638a)) (leaf 0x19e324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xe21bc3384f) (leaf 0x10de14266))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x20238440861)) (.fork (leaf 0x16e2bc53827) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1de39c678af)) (.fork (leaf 0x19e2bc4780f) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xdcdb224a)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ca38c52865)) (.fork (leaf 0xee1cc33837) (leaf 0x13b846))) (.fork (.fork (leaf 0xc214427811) (leaf 0xbfd782ee)) (leaf 0x1ea2d452895))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x5602c)) (.fork (leaf 0x13a26c4681d) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xf55e3258)) (leaf 0x19e32c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 26, 14, 62, 94] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 87 [83, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 15 5 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 12 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 4 4 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 19 6 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x13a2444688b) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xd5da4346)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1e6394718c3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x139842))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xb6d66234)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xeddd4254)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1b634c4d85b)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1622b44682d) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16a2644a893) (leaf 0x145e84506))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x12789e)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xfe1ec3585b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xc758723e)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x12620c09803)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1646c1298))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xfcdf225c)) (leaf 0x1a233c64851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 10 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 17 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 6 5 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 21 7 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1d21e434867) (leaf 0x1308b0))) (.fork (.fork (leaf 0x102139) (leaf 0xbe13c0f80f)) (.fork (leaf 0x14227c4c821) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1d239c64869)) (.fork (leaf 0x1021fc2f83f) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x121892)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1c237c6b8cf)) (.fork (leaf 0xee1d439833) (leaf 0x11762726c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1de3ac678cb)) (leaf 0x17e2c45788f))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x16e27c4c897) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xe5dc4250)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xfa1b42682d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1a233c2884f)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1fe3bc758af)) (.fork (leaf 0x15e27c4788b) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xdbdb024a)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x10d1e3)) (.fork (leaf 0xf21dc39867) (leaf 0x125e44274))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xbdd742e6)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x7)) (.fork (leaf 0x1422744d895) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x12c8a8)) (leaf 0x1d636c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 15 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 12 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(bitC h 48 1 0 (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 3 7 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1d61ec35863) (leaf 0x107607262))) (.fork (.fork (leaf 0x1021041e831) (leaf 0xde19c17827)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x19623445883) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xd45a1246)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ce394718a3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x11e635270))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xb4d62234)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x17627c4e89b) (leaf 0x1478de))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x12a824)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1b23544c859)) (.fork (leaf 0x1de1bc3382f) (leaf 0x11161b434))) (.fork (.fork (leaf 0xd214424809) (leaf 0x17a2d44e895)) (.fork (leaf 0x1722c454889) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ea3cc71873)) (.fork (leaf 0x13625449883) (leaf 0x144e82502))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xe05b9370)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ce31c53867)) (.fork (leaf 0xfa1ec3985b) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x11f80e)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x640a813024043084)) (.fork (leaf 0x17e27c4d81f) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xfb5ef3dc)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 10 3 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 21 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e635c698c3)) (.fork (leaf 0xde1b43582b) (leaf 0x103e00260))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1c22844e821) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x13224444809) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xd0d9a244)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xf61cc31833) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xb0d5a2b2)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x14d693524))) (.fork (.fork (leaf 0xce19431823) (leaf 0xe7dc838e)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1b235c6a899)) (.fork (leaf 0xde1ac3382f) (leaf 0x134838))) (.fork (.fork (leaf 0x109147) (leaf 0xf61cc35863)) (.fork (leaf 0x1101a7) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x2023c4778d1)) (.fork (leaf 0x1a224447889) (leaf 0x14267d284))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x12681c)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ea3b472865)) (.fork (leaf 0x1ee1dc33837) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x11e80c)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x6604c)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xf7de825a)) (leaf 0x1de33c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 0 2 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 15 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 20 4 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfa1b43582d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xba15426845)) (.fork (leaf 0x10e1a5) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1e23bc758cf)) (.fork (leaf 0x15a2744680d) (leaf 0x141852))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xd7da8248)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1d639c718a3)) (.fork (leaf 0xf21d439855) (leaf 0x12263d272))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xb8d6a236)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x110a1f)) (.fork (leaf 0x17627c4d88b) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x12b826)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x108a0f) (leaf 0x114621440))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ea3945a8a5)) (leaf 0x1da2f45682d))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xe35bf24e)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1e23a4738e5)) (.fork (leaf 0x10317b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x120810)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1322240c809)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xfedf625e)) (leaf 0x1e234467851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 11 3 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 14 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 22 4 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ae354698c3)) (.fork (leaf 0xe21a433849) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x7a0b40e80d)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1d239c728a9)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xca58d240)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1021c437869) (leaf 0x11562326a))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1ee39c5b8a7)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xe3dc037e)) (leaf 0x1c632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xe21b42682d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xde19c27847)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1e23bc678af)) (.fork (leaf 0x13e2444788b) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xd95ab248)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1e639c718a3)) (.fork (leaf 0xea1cc32855) (leaf 0x13a844))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xba56d236)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x149862))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xf0dda256)) (leaf 0x1d636c678cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 7 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(prev h 14 6 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 11 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 18 4 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e636c698c3)) (.fork (leaf 0x1d61ec3686b) (leaf 0x105603262))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1422741081d)) (.fork (leaf 0x1c629c51883) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x15226444809) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xd1d9c336)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x2023846e8d9)) (.fork (leaf 0x1e61ec39853) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xb255d2b8)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1b22644b889) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xd619431823) (leaf 0xe95cb252)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1b235c64859)) (.fork (leaf 0xfe1bc3582f) (leaf 0x110619268))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023f44087d)) (.fork (leaf 0x1722a453889) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x2023c4768b1)) (.fork (leaf 0x1a224446889) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xdf5b724c)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ea39462865)) (.fork (leaf 0x1021e43b839) (leaf 0x13c848))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0xc357f23c)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x73066)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x160eba296))) (.fork (.fork (leaf 0xde1a433827) (leaf 0xf95eb25a)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 9 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 0 5 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 16 3 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(inc h 5 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(filled h 50 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 20 7 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e635469893)) (.fork (leaf 0xf21a432849) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x13a2540e815)) (.fork (leaf 0x1422744c821) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1da3ac7186b)) (.fork (leaf 0x14622c41803) (leaf 0x13f84e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xce595242)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1be36c6b89f)) (.fork (leaf 0xea1cc29833) (leaf 0x117e2844e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1d239c728e3)) (leaf 0x17e2bc5388f))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x16e27c4b893) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x10218428821) (leaf 0xe6dc6250)) (leaf 0x10f1c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xe21bc3582f) (leaf 0x10d613424))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xf61cc2d853)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1fe3bc738af)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xdc5b1360)) (leaf 0x17a2d44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ea39471865)) (.fork (leaf 0xfe1dc39867) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xbf57723a)) (leaf 0x1ea2f45a8a5))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x4f01e)) (.fork (leaf 0x13a26c4a81d) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xf4de2258)) (leaf 0x1de3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 15 5 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 12 5 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 4 3 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 19 5 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ea35462855)) (.fork (leaf 0x1d61ec3582b) (leaf 0x1328b4))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1622b41882d)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1da3ac5686d)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xd5da4246)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1d6394718a3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xb6565234)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1762744d88b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0xed5d3254)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1b634c6585b)) (.fork (leaf 0x2dc3b83806f0d41982702e) (leaf 0x13583a))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1be35c4f897)) (.fork (leaf 0x17a2c4568a5) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x145e84286))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x12781e)) (leaf 0x2023045f8b9)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xfe1ec3985b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xc6d8623e)) (leaf 0x1ee2e45b837))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x11620c05803)) (.fork (leaf 0x13e25c4781f) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xfc5f13e0)) (leaf 0x1e2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 10 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 17 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(low h 55 [56, 53, 51, 39, 23, 119] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 6 4 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 21 6 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b6354698c3)) (.fork (leaf 0xf21a433829) (leaf 0x130830))) (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x14227c4e821) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1021fc3785f) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x121812)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1181dd)) (.fork (leaf 0xee1d439853) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1be36c678cb)) (leaf 0x17e2c4578a7))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1ae2644b893) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x10c15f) (leaf 0x1288a0)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1da1b43284d) (leaf 0x10c611266))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13f677282))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xdb5af24a)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x3c43c8730e41c630851062)) (.fork (leaf 0x1ea1d432855) (leaf 0x125643484))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xbd5732e4)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x85)) (.fork (leaf 0x11719b) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xda19422825) (leaf 0x12c828)) (leaf 0x1d636c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(bitC h 45 1 5 (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(pinD h 15 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 12 3 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(low h 113 [114, 115, 121, 97, 81, 49] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 3 6 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(forced h 1 1 (by decide))⟩,⟨(bitC h 12 1 5 (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1d61bc3582b) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x7e0dc17827)) (.fork (leaf 0x16a2b4528a3) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1e23b4758ad)) (.fork (leaf 0x13623445883) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x123896)) (leaf 0x17e2f45d89b)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ce394718c3)) (.fork (leaf 0x1e61cc29833) (leaf 0x11de34270))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xb4561234)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14785e))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xeb5cf252)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1f23646a899)) (.fork (leaf 0xde19c2782f) (leaf 0x11161b268))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1de33c5788f)) (.fork (leaf 0x1d22a452889) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ee3d479873)) (.fork (leaf 0x340580a012223846010) (leaf 0x144e82286))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xe05b924c)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ee39c53867)) (.fork (leaf 0xfa1ec3986b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xb615429813) (leaf 0xc4d82302)) (leaf 0x17e2e45b837))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x2402803004003004)) (.fork (leaf 0x13e26c4781f) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xfb5ef25c)) (leaf 0x378680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 16 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 5 7 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 21 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b635c69853)) (.fork (leaf 0x1d21a432829) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xba16c0e81b)) (.fork (leaf 0x1822844e821) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x18628c41803) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x122894)) (leaf 0x1822e45a839)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1be35c6785f)) (.fork (leaf 0x1e61dc39853) (leaf 0x1378be))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1ee3cc738e3)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ae27c4b817) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xce19431843) (leaf 0xe7dc8250)) (leaf 0x1ce33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1f23646b8d5)) (.fork (leaf 0xde1ac3384f) (leaf 0x10e615428))) (.fork (.fork (leaf 0x107147) (leaf 0xee1cc33863)) (.fork (leaf 0x10d1a7) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1de33c5786f)) (.fork (leaf 0x16224447889) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xdd5b3364)) (leaf 0x1822fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1d239452865)) (.fork (leaf 0xfe1dc33837) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xc214426811) (leaf 0xc157b2f4)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x5d03a)) (.fork (leaf 0x1ba2744681d) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xf75e725a)) (leaf 0x19e32c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 15 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 12 7 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 4 7 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 20 3 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xda1ac3282d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xca12422843) (leaf 0x20230440841)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1e23bc758e7)) (.fork (leaf 0x15a2744888d) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x124898)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1d639c718c3)) (.fork (leaf 0xf21d439865) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xb8569236)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x10ea1b)) (.fork (leaf 0x1b627c4d893) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xeedd63aa)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1c23746d8d5)) (.fork (leaf 0x10616f) (leaf 0x11462126a))) (.fork (.fork (leaf 0xb613425843) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1da2b45282d) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1aa2744a893) (leaf 0x144858))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xe2dbe37a)) (leaf 0x1c631461883)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x102a03) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xc8589310)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x12222408809)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xfe5f525e)) (leaf 0x1e234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(prev h 17 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 14 4 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(prev h 6 7 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 22 3 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ae35469893)) (.fork (leaf 0x1d21c434867) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x13a2340e80d)) (.fork (leaf 0x14227c4e899) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1021fc3d86f) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xea15422815) (leaf 0xcb58f240)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3b83f0700dd1b43304e05c)) (.fork (leaf 0x1021c434851) (leaf 0x13683c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1de39c678c7)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x10b12b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x16a2744a815) (leaf 0x14968b288))) (.fork (.fork (leaf 0x10915f) (leaf 0xe45c1380)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0xfa1b43282d) (leaf 0x133836))) (.fork (.fork (leaf 0xca15424845) (leaf 0xba16c2684b)) (.fork (leaf 0x16e2bc548a7) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1de3ac738cf)) (.fork (leaf 0x15e27c4888f) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x12581a)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1e63ac718a3)) (.fork (leaf 0xf21d432855) (leaf 0x124e42274))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xbc5712e0)) (leaf 0x1101b1))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x2023c470881)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0xf1ddc256)) (leaf 0x1d633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 7 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 110 [109, 112, 102, 126, 78, 46] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 5 (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(prev h 14 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(prev h 3 4 (by decide))⟩,(bitC h 23 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 18 6 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ea35469855)) (.fork (leaf 0x1d61ec3786b) (leaf 0x105e04406))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xda19416825)) (.fork (leaf 0x15a2a4528a3) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1922a444809) (leaf 0x140850))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xd2d9e33a)) (leaf 0x3703e0600b916c2a04c038)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1d639c728e3)) (.fork (leaf 0xe618c29833) (leaf 0x138840))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xb355f2bc)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1722844c889) (leaf 0x15069928c))) (.fork (.fork (leaf 0xe619431823) (leaf 0xea5cd252)) (leaf 0x1ae33c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1b235c4c859)) (.fork (leaf 0xfe1bc3384f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xa212422809) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1622a452889) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x2023c4748b1)) (.fork (leaf 0x1a228448889) (leaf 0x1438d6))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xdfdb824c)) (leaf 0x17e2ec5783f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1021e43a839) (leaf 0x12be50278))) (.fork (.fork (leaf 0xb615429843) (leaf 0xc3d802fe)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x2102202402803004)) (.fork (leaf 0x17e2844f88f) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xd219c23827) (leaf 0x12e8ac)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(prev h 9 7 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 0 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 16 5 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 5 5 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1d21e434865) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x10213d) (leaf 0x13e25c0f817)) (.fork (leaf 0x1c22844e891) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1de3ac7186b)) (.fork (leaf 0x14624c41803) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xcf597242)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1e61d439833) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1ea3cc728e3)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xe75c7250)) (leaf 0x1ce324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x1c23646b8d5)) (.fork (leaf 0xe21bc3382f) (leaf 0x10de14426))) (.fork (.fork (leaf 0x28c3183305609c12023806) (leaf 0xd219c32863)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1de39c6786f)) (.fork (leaf 0x12223c46889) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xdcdb2362)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1ee1dc39867) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xc214426849) (leaf 0xc05792f0)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x5a034)) (.fork (leaf 0x1ba2744d81d) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xf5de4258)) (leaf 0x1be33c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 15 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 39, 43, 51, 3, 99] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 12 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 4 5 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 19 7 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xe21b435865) (leaf 0x10960b264))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xee1cc1b833)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x15a2444688b) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0xd65a5348)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e6394718a3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1398c2))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x11b806)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1762744d81b) (leaf 0x148860))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xee5d5254)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1b632c4d85b)) (.fork (leaf 0x10116f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1da2f4568a5) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1aa2644a893) (leaf 0x146685286))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xe25bd24e)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xf61cc3585b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xc758730c)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x14620c11803)) (.fork (leaf 0x1be27c4781f) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xfcdf23e2)) (leaf 0x1c234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(prev h 10 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 17 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 14 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 6 5 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 21 7 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1b635469893)) (.fork (leaf 0x1d21a433829) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x420740c815)) (.fork (leaf 0x14227c48821) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1d239c54869)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xcd593242)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xf61d439833) (leaf 0x11762744c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1b235c6a8d3)) (leaf 0x17e2c45782f))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1458da))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xe65c5250)) (leaf 0x388390660c818a30842044))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xe21bc35867) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xce12423843) (leaf 0xba16c2a853)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1de3ac678af)) (.fork (leaf 0x19e27c4788b) (leaf 0x142854))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xdbdb035e)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x10f1e3)) (.fork (leaf 0xf21dc39837) (leaf 0x125e44486))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x11d80a)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x87)) (.fork (leaf 0x1422744d88d) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xf3de0258)) (leaf 0x1a233c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(inc h 15 4 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 12 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(bitC h 48 1 1 (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 19 3 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1b235462895)) (.fork (leaf 0xf61ac2582b) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xee19c1b827)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1da3ac728ad)) (.fork (leaf 0x13623c45883) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xd4da2246)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e63ac728e3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xb5563234)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1b627c4e89b) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x12a8a4)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ba3544e895)) (.fork (leaf 0x1d22c454889) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ee3cc71873)) (.fork (leaf 0x13625c49883) (leaf 0x145683286))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xe0dba24c)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xfa1ec3585b) (leaf 0x12de54278))) (.fork (.fork (leaf 0xe615429843) (leaf 0x11f88e)) (leaf 0x1722dc53837))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1be27c4d81f) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xfbdf025c)) (leaf 0x3b86f0d019e3286308e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 10 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 21 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e635c69893)) (.fork (leaf 0x1d61bc3686b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xbe16c0f81b)) (.fork (leaf 0x14e29451883) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x15224444809) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xd159b244)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1e61ec39863) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xb155b2b4)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1422644b889) (leaf 0x14685c))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x129822)) (leaf 0x1ae33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1b235c6a859)) (.fork (leaf 0x1de1bc35867) (leaf 0x1348b8))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023c440871)) (.fork (leaf 0x15229c52889) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x2023c4768e9)) (.fork (leaf 0x14224446889) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x12689c)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1da39462865)) (.fork (leaf 0x106a0b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x11e88c)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x6a054)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14b866))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xf85e925a)) (leaf 0x1de33c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 0 3 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 20 5 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xda1ac2682d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xca13422843) (leaf 0xda19426845)) (.fork (leaf 0x1161a5) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1e23bc758af)) (.fork (leaf 0x3183305609c1202344200c) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xd85a9248)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1d639c71863)) (.fork (leaf 0xfa1d439865) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xb956b236)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x2023f4768dd)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x12b8a6)) (leaf 0x1b633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x10a16f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x17e2dc578a7)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x16a2744c895) (leaf 0x148689288))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xe35bf37c)) (leaf 0x1c631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1f23a4738e5)) (.fork (leaf 0x104a07) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xea15429815) (leaf 0x120890)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x15222414809)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xfedf63ea)) (leaf 0x1a233c48851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(low h 70 [72, 66, 78, 86, 102, 6] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 14 5 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 22 4 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1f244a387e2852b0ea4147c4d509590a2626c89b113b1099e42c826684df21f443d89f084db0d8c1a5826b85e60bd40c3426982e220ec133c85d0319099648886a284c709f40c3408381061b62130c9d909aa024c0f7425f8c9e230c312425d8d522a04351425b821a043c0c54259932e262425a4257933e278212ac803100e06220ebc58503ae0d8c4e8417193be20dc0b8883a849f0bac1738186849b09fc0ef424785960b440c542439cd639ea0e5c1cb198109060e58cbe8477072c65e4239839632ea11ac1cb197106960d28bd6846706945ea4231834a2f4a117c1a517a108b60d28bce834f069c5e4422b834e2f1a114c1a71789089e0d38bc28447069c5e041ab83562eaa10dc1ab175108660d58ba6842f06ac5d2421583562e8a109c00b173508460dc8b42841f06e45a0420583722cfa0fec1b9167907b60678b20836706cc58841eb83662c3a0dac1b5160506fe0da8b0083532bcc0df81a915c9079e0df8ae0828f27240a34059939a01620ebc5890b0a075a0f1c9e3133e07863d288ee83bf0d741a541dd8d5229ac35341d793a2010407141d58c921a9a0e9c6ab0c621a120e8c0070e961c6c3bb41cf832215f44078572839b04144e941cb996a000465b41c7975a18e45d7402993a604040148106838b2314463818883872754343829d0a7a01044e8403193ba0a7c01882a6837727543428a670d0506de58c8b1b0363161c4eb41af8b3627820d5cb9f03262e820d3cbbd177e057632a865713b205744f141a59796065c5e641a38b6e276a07ccb8b17122d745118b5e81df2dcc0778b748017002c5c28b7316ea068400581ad03722e1407c8b3316862d5400581b9019e2e1407c8b8716d62db45ae8b5f16a22d040e18b3083432d1c5108b4881f32dd45b98b29142e2caa005c1c501f206e45a281ad166e06dc59381b3162e06940d181a7035606bc0d0800b1cf239dc553400b80162ad20d0c1a1158506be0d78acc835706ac56d41a7834e2baa0d1c1a315f506960d88b0881f306e40d680cf036606d45ac8b5b168e2d245a18b33166a2ca45958b2316222c0c07c81a9034a2b8c5728adf15a6036456840f995e62bb457780f9037507160dc81ad019e2dbc5b88b5d16be07045aa8b43166a070e5908b1914262c6a0e0cb5f16ba2d1c50e8b48837f06fc567818f15a106fe0d28ad2837717a44e941b99672065459d41ad819e06dc59240cf837206ec0d681a9034a2bd457b8aef15c62b9456f8ad3019e2b420ddc1b5160906e60d98b12836f06dc0da81b1160d06de0d98b14836b2bf40018afe83672c2c0c88b0c8363068c0d68af88347069c0d18ae8834f06ac0d38ad8835706bc0d58aca835f06bc0d88e771cea2a920d8c00b156506be0d08ac0835b068c0d48ae68347069c0d18ad6834f06ac0d38ac8835706ac0d68e751ce62a8a0d6c00b156106ae0d08abe8353068c0d28ad48347069c0d18ac6834f069c0d48e731ce22a820d4c00b155d069e0d08abc834b068c56281a5034e39bc7368a9c834f002c55541a583422ae20d1c1a3034a39c47378a9e834b002c55641a3957606864e68ab680172724554400980122994005419f8012298c005419d80122984005419b8012297c0054199801229540054007801228ec0054005800a28040034197800a27fc0034195800a27f40034003800a27ec0034001800227e40014193800227dc0014191800227d4001418f800227cc001418d939e272c4f6418b939a27244f541899396273c4f44187939227344f341859386002a0bfc9b7001505f64b3800a82f72584005417992ba002a0bbc8a5001505d63db800682e71ed400341718f66001a0b7c7b1000d05b63d5800682d71e0400141698ef6000a0b3c775001505963b9800a82c719c400341618cde001a0afc66d000d055e334800682ab1994003414d8cc6001a0a2c661000d050e3118002827f16a4003413b8b4e001a09bc5a5000d04d62d180068267168400341318b3e001a097c571000504ae2b78002825315b400141258ad2001a091c567000d04862b28006823f158c00340ff8ac2001a07ec55d000d03ee2ad800681ef156400340f38aae001a075c53100050386297800281b314ac00140cf8a52000a066c0070a4e0012065c0070a4a0012064c0070a460012063c0070a420012057c0070a3e0012056c0070a3a0012055c0030a360002054c0030a320002053c0030a2e0002052c0030a2a0002051c0030a260002050c0030a22000204fc50b0011027628080088137139c004409989ca002204bc483001102361c7800881170e34004408984de001203fc26d000901e6133800480ef0994002407584c20012039c25f000901c611a800080df08bc004406d82e60012035c16d000901a60b5800480cf059c002406582660002031c13100010186057800480bf02ac002405d8152001202bc0a7000901360528004808f028c00240438142001201fc09f000900f60388000807301b4002403780d60012019c069000900c60338004805b0194002402b80c60012014c0610009009e0168000804b00ac000402380520002010c0270001007e0028025000d00760028023000d006e0028021000d0066002801f000d005e002801d000d0056002801b000d004e00080170005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x1b644eb450192f22792274c97513c9040e08189d2820304044e944af895e279215ac2b513c110260c8857288071cdc4ed42198e62276a102c72d13b506d6004850e8343100c20489ee808301044ee40b9843202e45c98b9517162e2407c81a101722e4c07c8b8917162e543058b7516f22d8c0da8b4703462d220d0c9d1022a2dcc5bc8b63036a2d1c05f8b48817313a41028b7516e606841028b730a0213a405c81b516ca2d2c0fe8473036e07ac0df848703ce2b745038ade8a0308145b984e913a22d7c5b180b9036906865ae8b63034206d205ccb4701722d221c9cd7b072635f227ec72f13b513e64eb8585131218e436c44f1818603040c343a398161acc60642f98746061a01cc03900560be2083c10713a5075635581d4882f097420b86af0319121e2438af0840b08145be431f863e38fa275c31f1c7913a61028b7e836f06dc58e447388e62cb2273c27f0506253c48d44e593ae160c271c9d70e1e1b72169cd2705a634a2270cc5d0e26317a26fc9d70e1a18c437044d99af6217c6be44d793ba0a7c03c82a089a700140c544cd9936070464c44c998d631b462e8c5f18a228e462444c78dfe2762262c34914360d4a260c9e5122e25d2151c2a313b912f63b1872c896716fc39644a78e7e1cba250c15b07e512764ee82a7140a0a8a24dc2490621126612489de892f24bc225448f931226344ef824907a512261a78a4706910fbe4a783cf12350df642d885713e10a3e402880904270a3c4f2420f848a0ff41eb41ed8492130c1e941c18ece276a0dcc37b06fa274c0d6c5990bf106ae329869e834f0c8442f89de834b0e7c21c83d281df0fbc4f140ed831e14ca067c9d70dc229f436e40c58c5e1b62005c489091e06940d381b3177606ac10781ed0016033c0d681b917362e245ce8b47038203b45a48b4717162e2458c8b1b018a17344e840ed96422cd40778b49168e2e2c5c48b29165603b42f289d281df2d0c5988b4116ae2dac0778b8083db07b45a8821301f22d9a107c21301f2083c5b58b8300162e72247cbd917c512265fa8be484372f645f041b3843612241028b830366083c5b64489973208145be8b7316ea2e5c5c58a25171108160d98b6916ce07040dac1a9169906ce0d481ed16a506a61028489091e06cc0da84870351123e0db8b1e891311cc597448795da15545774485994e001c654448399c60014672438193ba33c41418cf2868b0d144e98dab070236b21a2cdab068a36b2240ce11077e384a18fc31f1c76131471c431f863e279223fce5b033e3972108ce6300123992107c1ed16ae084423981ad166507b6107847f036e07b223fc473166106de58c89d7163606dc04389d088fb278466a87a719ad07be0f789d888f70e5c16d447793ae261c23ac6370db111ce5948095165511be5c48b8b0c32184c0c644699a4234d469b8d271a52346c5268d1288c714e42ef4461831a117e0ca818a88ab14ec34344538c921a92222c7f108891146498891c889b24f449589208897248c546891c88931b7c4eb4447921a23e2222c7f70319110e49789208883057404a86fb03dd0b7e16f89dc887f1f0c3e4834a887b1a8c20b8125031910ee41a89de885f1b5c4eb44178d3e0514351441585c20b640c5441398ba317c39289d683f307e44ec441189662792207c9e5133e22e44b9440d916222cc0c444078d0227521f5c36313b901fe4ee82a700620f6c1e9807f07d50fde12d803b01c90fae035818a80eb01d40c543e98e7e27521f0c7a510a50f760ac81ee879f1f043e38188879b02dc4e943b787fa0ffc0c543b5876e0ed40c3413193a617f409885f88797091c15043c9906e277a1e3c4c3073e12e21e2c93304920a7a1e1cdf1120a37ca1e0c86910da06321dfc44b13b90ef61fa8a2d07dd0eee4ec8153040607c2104cc5d0412317a1dcc61b0c3a27c21d5c57b0bbd0e464ed874707210c7e71c8e3b063e262c4ef43958e8e1cba1c9c86710c606321c8c9db0b5a1d8c398438f909a27821c6c8bd117606221c5cc111849042608489d287131cdc4ed4387907e277a198c39906610e164298a7510a104ee4e8813b026e17721c1c62d0c490de6711819b1c490dd66f88df3121a243c0c6432d93c21e944cf832c8217274c110810a86e7042c4e943718e8e276a082c9d3142a04120d7c34d149e0d2204ac095035e274a1b5cd4b1ac10da66db81991b710d9e4a78926868f39141a3435b8e0e27621abc39f095d06760ce8e4e868f06747264345913e278216bc64f05ad0cc626184b6865f23d44f1432d86122122195c94f123d0c9e35686b113e10c966f884011be50c7e71c84cb1c750c763f68a6b0fd50676724819d1c950c5652983508613207c18443138f3e0622186c9db0e8e1d8c2d68730825f04bc0c4430b93c2223c4284309903a0622183c67f13a90c0e4cc899d13e10c061eb8a4107b10bfe4f088511522212a17ecc5d0402317a17cc15b08ba06f2173c73513b509a613489de85cb1d8c3984095812a27642ce89e085c712c44f2427984f209cc0c34087810e16244ef42db87a60f6c03583fd0315098e142826285af064c315862485ab056c1f642c593ca0b064c48974857f193c34f42bd832618ac31242b993c21e8c42442b590a22a2442742b393c2216c4cd884a855f26244c68310855b230446181888557)) (q (ReplayFast.packedGroup 6 0x17ee26185fa82db1f8c3f3816d08790e6e1ce839b030d0ece46489e5076622fc4f142a5929e246a150c2a1147e0a92304c8ab115a0622301c73f0e7104fe4ef85830ac204fc29146018996130c28045ff9202240c0c64395872a27522fec98709d106c60d889d08a6b070429a45fb899613a22fcc92f124d0e8613f80bd0bdd0be61d082f886630cc44f245f783b607640c345f387620ebc0c345f1898612e224dc9df0996277c127835d09350ef61de89e28bdf00d40c1851c852716e4204429185220a4c0c345ed916a22dc0c445eb8f3e1562125c24b13b917a64ed873f0a09179e4ed85c3040916260ac83ec88e737d423945879ba2379a2bfcdd11bc508e66e38da3047115e66bf8d908aef35546b845739aaa35aa2b8cd2d1a8513fe6818d16890b340c68e447d890a11f227dcc6318ed13366318c7c894f30dc6264483986e314a230c46118490e065f58c02842b08545fe423597d62ff2113c1eb099a34ba0f5c1eb090634620f5c38103d6089c11a8cca87030e0468241eb894e07ac2c48c8e894f12042c38c78890311fc2bf8c6488ff11e42bc8c4e88f311e42bb8c3888f311842b98c2688c308b42b88c12845b08541168bfe842b088c10a8bec87ef276c25389d4805f006400b89d1016e0fda006c00f001a063c0288279005d0b6617087f50ffe0b642304379915a064c327862f0c4908ce27f8478841b13ec10641a9835208ca0dfc1a916f206fc2408b90844706a4111847f16f50c7e1bc831e8b27164c18f459b86f2166a2f2c5930b35178e6f78e008bc337b470045df9bde37fa2eecded1bfd17666e68ddc8ba737346ed45cd9b3609022e5cd791b1917266bb8d8c8b8f35e46c545c59aee362a2ddcd4b1ac516de6918d388b5f349469c45ab9a4a34ea2d4c2311a1d072e64181ca8b4f32140e545a598b631ba2d1cc5b18e116866168c428b3f30bc622400b8016307a119cb79044506a611981a9169d08ce5a58b648423394c108422b9ca2084210dce531cad079e7288e56817302e4603400b8172002c60441b383ce2fba05cc59f043608cc11580b903662ee22cfc1e717e516760f38bf084233954108419d9c8e067218fce37063d166e71a831e89d738cc27545999c6213aa1bcce0f06f1164e7068378890f382c243458d9c12121a239ce0708e50da67028472848336a4120423b9b4e08ea1a2cda506d20d146d8436986d236f2266cd1509070e04680423199a608c2117ccd1045d08a6666822888fb33241134381846a0e042418cc708fa3362241c48319cd0e061c08cf48397325c0e54217992a085a0fecc9103f9121664681ea846b162411a84851916133464e4485890a32aa2c4cc750b0f31842bfcc4b0af330d42bbcc230ae7303c2b8cbfb045b08545f44223971e06fa10ac4810ae208b41118bb1171a08522b8cbd917b512065bb847f96962d820dbcadf036d090e56e81b68423090c108847f1cc108461088e688487090c240847f1cbd12061088e6686f30de471084811c310de61bc8e2a890f121c70f84811c2d121e1bc8e2888e711cc70e84811c2911ce1bc8e26848309041a28db484830da46e0423b84760d146d9423b86d236fa11cc239068a36ba11cc3691b7508c6118823908fa338211cc48319dd08c61c08cfc845f08bc118847d19bd08c62418cec845f0e0467d4229845208bc23e8cdc845f120c6754229870233e2113c227045211f466d4229890633a2113c38119ed072e0e58227099a3292113c4851965085e1208217099a328a10bc485196107f611d81fd099a32820fec485195d07ae11c81eb099a327a0f5c4851959079e0f3823101722ed411441e797b22f7a0dfc1bf045e089c10b8bb2837f2f645ee41b783fa11cc0db81eb037e079c243453d8a7a01044e842a79b420d946cf42379136278203ac00113ba0a9c0188075046d111e4f1879b088d114e35584528967276c3b184b28933261c4c6898909320f6a22ac9d50d5e115203dc1910166024c03d448f930e123a1c1c193070515be000823f073608da2b6c88f113622641e683508ad700244e243ab93a216c41d54569933e278c4d189a505aa27622b3c4f7123d074e0e989d484bf064c12f4295852a27920e7c5c1039d12d64eb86e114e21b7a258c9e5096a294c2584105820a042216bc8c305ad02c60ca80b08acb12d44f244ad895a279225bc4b713c90fb61f689e28ac71c144ec45618dba275a2afc6db13ad157637089d68ab71a1c4ea43118622277a2acc0010f0d155e47889e28a9b23e44f14549800a1ef22a3c8ef13c5150e47b89e281cf039c4e845418bbe274229fc5dd13a114d639989da8a671cbc4ed4531832a16aa297c83d13bd14b642889e08a57212c4f0452990a62782293c83913bd149600082368a4720ec4ef4521800615aa09cc19302710c3e18789de86330c644ef4317862e277a28fc19100f5038e07189d081cb03944e840e981d2274214fc29f13b914760c7802e853b0a744ee4271800a09c21fac3f513c50fce1f989e287e30fc44f1451b832618920f9c1f313b107d60fa89d883e307c44ec41f783ee276228cc2a713b90a9615289dc85430a844ee45178d06275228ac68513a9144e33f89d4833f067c4e04511909e2782287c84913c114364bb89e48a1725ec4f2450980122712283c97313c9141639a89da8a07) (q (ReplayFast.packedGroup 6 0xb744ee45799a4e293469442398af208e23c3c9db0eba14123c2c81b13c11e0e2e185c10719197e447865e85571e94155478186ba277a309c9db040a29dc2824115822a184c4e844cb8996275a3bfc9e307fe054c33d41e1928e078230ec2550c390a0e14189dc8efb314463346b993a22d7c35c46418b1a1c04320477b911e278235bc6b713bd0fb610482fd13dd02c612d80b080ef0fb403b83f28d43205440c818885df20642cb8408847b0bbc11e82730d411de64ee8439048a0a1426bc035053d06864ed81890b82081206bc1110226068412d40d381a6035c26b825a899331b42648c4718a11dde29c80ec8eeb0b944ed477398ba1bd462f43cb93ba10e41e546398c722752059c0b3016a061a399c4010832278c0c5890d0e651dc66c38dfb1b2e37a411d876f8e02375a3b6c58103191dae4f1845d07e51da62e185c10311040e0808a1902051d9e04a850e8eb7276c2e181b08eb3099c4f0414193ae05044ea87538e7e140a3a5c08701d11d26447850e8e8b268c4be41b18e8a276a025c04b0209021e04381b08bcf179c4ed47458e7e14ca3a1c98912f91cf601d83cb93ba09dc1e54737849606944ee47359312140a399c00303191cc64ee824900fd1cbe3d1855883e727640fb8a1503e51cb61b687148e53276c39f84fc83c725540f143e1911e0f82390c72113b51c9e2df89d28bcf1d742f347239152267c4be47218eba17a238ec73f13a91c5e0e6803f020105ae27b824c825f03ac0b5812e81cb344c6998cff09fd038e4f2866f13c2205c280404d81c60134072471593ba092421c829e8e0f044408989ee811302240c546c993aa18dc49785128c1b1d8c306435793ca130c1ab46c79bc217742f2819d1bd237ec2c68599068e1b1a35cc0f904461b0c5b946b5849e196a172c5bf05c91a260cb818c8ce3277c4c486b88c77277c35a85268b9b276c2da84fc8487090c34444038b5a100a2cec2430ce1164e121863a8903090c2c942a7854e173211cc6c9054e08e2239c24308e50da61218368868b0a9c1a241c7838e167223ec66d08f908a63368228836f071c0db848118f908be336822e8b5319b42d441b3838e06ca05cc1c7017107ae0e3866d036e07aa23fc1c7036e11fa113c1b7038e19b41138d42842b06dc0e382148e0b06dc0e3848118ed11860e381b708c108b60e381b70459088e0e381b7044503e60e381b701f111e60e381b708f2314a2d0c00b0b41167e005859e8bcb090c2f2431f84860c7a2cdc2430b35121e12184868b1b090c2c645d98d9217622e9c6c90ba508ee153823a84830a9c6ce82408e071b246e447018d92372a26dc5b10b6606221bfc4db08b20dfc11284f503691bfe2d885b303891bce3a086f2897b12f44ed466f8cde278237ec15b03ed1bee2648c3118751bd6391871f03191bce3b187388ddf204440981888dc3349c16c8d288d6f21fc35b46df93ba00d415046dd8aa625543f14087810e275a36dc27b0502061a36bc9e51346141a36ac591071d10f64a7843d0c41182e5c5860b17110b3e0db81c7045a0e8c1c542cd859a0b3c4f746d3911e21e2368c2431bd61a142f1859b0b1a1b360ce8599068e1b1a365c73f13ad1b1611b888f035d002e0e38be50d8a002a364cdc3076637120e3c9d5038e275a121c94f1c3506de4ea81b70a7a090a153c2a713b91b1e72c82108d8b06cc05c446d88da117448f46c3971604545c446c1825203640c446bf83120e3432882bc8d7b253c3f146bb93ca268c28046b993be092c35bc58507911ad653783868d67253c2a9816c8d63117421a46a98f4a23ea353c94f0aa61f8a0abc50302ae158230dc9d70e9a186a350c2530a490dbe350836f13b91a8644289de8d3b0224191818a8d33048c08f853e8d2f1c4c0d444b98d56191c0ee408f89aa12e203ec08f00f90a364ce828c82eb1aac0c641358a1e05d4294813503191a266f585e30c761a166fd8dfd064a377c6f246838f1215622afcde51bed06fe1d18c148353275c2af8a7b0ac103e60d480f9037d1a066838d1a8cff302c3608c0c8cfb19bc26a85008cf7278c0778a4307e519566e98de48a2f195428b41ab83ce08aa07dc1ab0ca603ea33ccc33187519de4b7891a8ad704cc0c643c19af60f046be428d929615aa143c28d050e061a058c091016119d63f38a850fd119c64f18de1064a17746f48dfb0c7519be4cf84dd13c519b6661824b198918d61fd86348ccf14a409a850e8c4f189c28d40fb81f61a9a096c70b0ccd049e5c58b89024e04b40c5466b8a360622334c79910a9199e38889f08ccb35cc6c3407d80fa147a331cd871b2d10f606380ad01fa10f2330c37b13a505d64f087990a5205d43f6465f8f321fb232ec9e114ea1644307465b86be0d2a32cc51301fe145232bc92b126227c232aca7b080d192e4a481aa8c83375c31fcde91bf513161bd84c48c7b1e944a387ec834f069c0c5463b8bca16340ce859903ce0d1c115463587f227ba316c70f0319184630889e28c4b30ec62846238c3e2a14310c54b129e1fa230fc54b129e1f9a30ec57d0811186e31885028c230fe422b83f28c1f2784133818d0f3214a22f9c9d90c8e1c342b144cb932e132c4ef41378a0604dc22440bd8ffa1fe44f840bb817602f40c3417b817602f42f9417782ee27c40bcc17902f6247a306c73f0e71) (ReplayFast.packedGroup 6 0x1a6431044418696287c1a9432f826602540a683d307ae122c0fa84410e261ccc197416393c619240b185428f730d643dc48378a9620da316c70d0c5924e624983d2926f26b440549338ac212d42658868925b18e42814117843a045c3ee46a791321a9a369c4f106910ade15b87ff0c41089e43f85b50da505360a68163065d02661e9809907ad07ae610890911aa07ac2b88911044d1b36485859b0d9924a64c389d6924b256c22e891a899b13340fe416d93ca261c2744131826205b2488c5791a25242e4f0890b13c639044d78e429217390426e8e42921334f44848d3d13c2202469f490993be0bb469f459f984230ac2cf44c998ae1322483c9e51172142a2fdc4c313ca132c2fd8a9b0a01198605f85ad0cc206ba389c713040e276237dc9d91892315437d490593ca130c17484ae8c17028c2a888d8895b279430584ac806700cc0c5466d9b0619b2481c36311c90ac615885188c83361c32047c58ede37a23dfc7bf0f8a0622480c8fb053d09be137838689af0db426b48f586da23d20d2c249034923fe27f88fd89f611f21e5c9dd031600ec1e548f9849223e247dc53d13a923e626183da91ef092428c48f580760aa2479c24907a123c662e820318bd23be1a88a4b069d23b61bd80b7069923961bd80b706a1238646a89d316ea1b0c11648db83121a842ac48d9879e19d23c0c2f706911ae63808817100a1e041a8422391aa088c35c48d5968e02fc5a44887987a314444348d18e06347a1abc4c3073e0d5c51b84b68c831f4c32048cf86be02dc1a7460b94b21042111c22301f2182c5ba48cd85b20c722a1c32f1512150a2d2c181030609aa016c02d006e0a8a1acc3590b49232e4ed874109f9232669384151a51230669a84691a4e34a44448d070fea1dcc45fc1fd18ce31ea408cd270d1234a2336c3231ba507b61cc81ec89c71a0c0c6421789c6204202ec31100ba0c620fec66d03f9072e33685a318ae072c63585a918fe16dc10b836b0e06171468f82a71a6a17746a488230b2511f6336847c916f19b410b45a78cda169a45ac66d039507ae33681ea844f19b411348ad873622ae1db830085f30be421c84348487377c4f183451bd2090c2f18dd30b26373c1e18dfa904b275c2c28824887f2774174835d087d22a6061804f0a3905b644a816c8a1b27944c488050a190b064f2880d058122964f288170a0d228e45987ba914313646b3467998d613242708678913f22cc24b489d877e23441d983d28f6f152c3db46f58dea275a44dc9e1135a165c295488b93c21e6442c83849113349c3ff8d28910f31a461884a6910b1f142a887e287cb377c1f28de090e737dc6fc83c31b9e15fa436cdf11be6243c41c486b930a1c8a434c3d30c7318e44eb48558f3205d2429c54b0d5e1a8a3b6c76d13bd21464f082670bb2164415a484f834a10e4035c06b07b51db63b6826880bf017c0fa4383916e0e0a009c013002209aa426c0910f25212e3a8850490931cec3ab8504908f194428d484593c611ac16a483f93ca1c04283483d8996130c285466d99121d4464340b98cda02e441d8c00817302e460c483b9816303451a8bf8907337c43998df28cb70ba432d46c993aa1cfc36442d593c6135416a483792861fec3f248358b7216f40c4457b8af61022419c9f10e22263c2b0452b93c2143c547852a905b08dc4478352905727741ae8249006120964eb89890e9a1f52411cd5d1bf620866b98de91b0e1f4c3b7481d8a46206e1b289dc903326a4284481389ca20460ab818c901f253c493463393aa1aac31985148f4f1e9c4f0480b93c6194c4a485468e0320844f045d993c2099c0c6879d0a5116961b089ee8b4716942d18c5d18be31546248a39188d174e05f8532848309042ec42298482174a0fec1fd045119b605c8c1a8bb31c042ec43458e023762118c3451afe3652117c22f0cda08c468847f7845e3432381c22f1a150d161a287028477366411d46878a7a1a1a26ec9e1136213744ec475193aa1d444eb461d814e18723f7c0ab118a0f3c12585588163007405840b393a2043c05980e88de716b4379413f827e275a24dc98909351fae40687428e8b20143a241e183c2278a39bc78b0e6d038e26a80e28807276c3b184028fcf10e41df844a852715f414945ef850a17ba250c9e309aa12820d1c0ab034508f61d7823c8d131fd420a87ff0d111cce20d8732851b225c14647e18c56146a150c2a113b906fe0df8381838e0e023eec9d30122041a3edc7cd0f9606223ecc9890a011f5e4d18500875b0eb40c343b5876a14923eac62b0a050e161c289e08fa7365c11d42c593ca231c16247cf876622e425746bb93ca20144c486ba8f93278440289a30a21190e40286428f7b14f414f453993aa14e436447bb8c5e146a3dcc2cd0a311ede35786a48f6b014408447b39326067a321c1c50e89189e32186268e8b26243a247b1834606221d2c3a5074e061a177c57d05dd1ebe1bd83548347029c05186be817f02fc0d189d08f5b274c0838a0b02110a9e15385d28f5733fc68347a98786278a093c12713c213644ef479b90fe277a3c9c9d3020e28341b94791914e251c2fc478f9b060c8e3818d93068905d63578174824f35ec1918d7c8233007400d8b8b1712049c08c89d10c16274a331cd730cc608ea16fcd2705be34a216ecd291a4e)))) (q (q (ReplayFast.packedGroup 6 0x27544b980bf084e10ac00389e506e2276c21489e10012116c04f845d0b62275c2c28425083e0d64045875d0a06033c49686390c560f8c09c84db079e0c143cf843d1025022e212800713aa25cc21389e506e2276c21485ad13a6002404f841f13ae113c2c289d909aa133c067892d07c607cc100871308b100262138973000e27944ed89e10b6216cc4eb858513aa0dc421289e300120bdc40182550d7e18ac4ec808b0a05002620f842512e627541b889d70b0a033c4ed85b10b66278c1c689e112b600240d189ad0d7e1c4438587a30a8e0e3c2878857112e0f3c32b89268117132c2a0400993c6109c214800713ca278404e89d903b2022c3d289d513ae16141b8841f12b600244b3854b056e24543f1849d105a1cca004c427000e25cc4ed89d5017e10ac4f2837113ae161404e832f13b204ec4ad841f084a033c2d885b313c60e3421485ad13a627840ec87a5029a037c00484cb0d9e150413588a90d0e1a3c2f4400997ca06cc05c859f12ba30c461f85a313aa25cc4ed85ad16ea03e40df8959187613242d3809d000e27944ec8c7318fe22dc1178c4907462fe411a838b110e31ec0fe87f703b2022c6898d1f0b56129c4ad841f084a275c2c280bf084e0dc406785b10b66278c1c684290b6a27843d2814d04ce3144197892d012e373c26c8d651b1e38bc6a7836b0b8a0a9c06f84cb131e264c46a86cf1a26347c4f189e10f4a373c6ef8d6513ae2754212842712b6277467f88c112ae35746b98d870fa61dbc6f485e3109e051c3708149064e08cc099871908e214b4004888d0cae0ac209dc9e505d20d5a06fc9d70b0a140c13486391272258a045c9d512e602fc213842b000e27941b889d70b0a0274197841f084a033c4ed85b10b66278c1c684290b6a16b44e989e112b624fc045837b092609ac1a6816307a6014428e86390a7a037c22a8513075604ec48a87a309c50cbe4eb899508e90c9e6ef8d071a3634c44af8d591ade360c1918dd30c42379434282390b3615cc0ce8571035613fc1a3847d0b3213ec2438c5d1bee1c4c41c428998ba1c4c62f409f93ae16144ca86370a0502764b989db0b6216cc4f1838d13c2275c4ea809f013a0af412a409d93c610a44b980bf13b616b44e989e113aa275c2c28371083e27643d2809d0a76259c15b89150a3212741b787330a7e0dec1638619020902764ea897313b6109c2128429083e001c05f89e506e216cc4f089e3013a24144eb85850a8616c41c6895b051207042f442bd8c9e0af204fc9e3071a26b404f428993c627843d289d70b0a24b44998267064e096414484470ad60e3a193c9e104ce275c2c2893313b2140c134863912c61e2c19782370a590c16385871113aa161444586c5105a225c44681710cae264c36782b1864e06ea04fc80b0d7d02764ea89d70b0a25a204cc7650a11022e1b782b10f15001e4b980bf13aa109420f8429084e256c4eb88250b0a1d344c489db0dfe16d42d985ad08ee16c437789d310e613e4499892d08821d0c4b1834901320f4c04b809d060a05fc04f852313c20f3c0458857133a249c00386568243048429f461b93ae1d3430d813f031911a64f08d6509b211a2439c9d713121d3427484f9092a0f4a310cddf1baa21cc6f286208f2b18e428946838f2a1a0a4bbcd27017a34a23cbc7970d0518ce4ea892f0c6525d61ae87308c4337f4310492d87b60f5c265892c856f259c48a82b68a87275c212841f12b6074c4ba89130996150c1ed497593aa275c0e986311226058c21749739196275a4b8c9d50d5618c42ad46d593c2217436a4649933627c22a1c9e30c92243c2a1482d86de08dc44c882d0f16274c061826a92d325a44eb496b914e17e24b4c9950c6e140a4b3c9d50d5e14ec20349658b8a0a9a062c99501891bc637889e292c70dbc43f834a8c9b193445149378f4a24da2bdc5970af524fe2d685b5127d1e2e1b7887f069917ae3c585ea92c3121c36644698b8a11a415385dc90d71c4c0c5470f900a21aa113c801044d11a66898d0908d2346c4ab80e51aba1c3a485c78b07911c3e6b9895f1b0e356448546f1935a07821efc91909d103de07b853e86b3132c12c83df07b50d563fa818c811727741ac89ef0a32022c1aa46ed8e1e1c3409687f30319151e37886ed0a8d1886243859b0b3206741a381aa8247048c310487393c6377c6f288728d670f3c359490b9ade1f4c6c1876f064637a46e98dfb1bca166c6fb819d090e06ac2b2c599068d133e4f284bb099e1592484c4bb097e27ba46ac4cb132a0f4a405c7a3101501662aa80588487242c12141cb9212242c0e546c792161b1a368c90b0da10b3e61088d5059d1676485859c8b27242c2c94571921215c20dbc8d5184206da2ddc9090b750dae484836a88ff2354610847e842b235410a470591aa3084382446191aa3084230422d91aa08b207cc8d501f10e2e610838a88f3308446a84788b4330842d0400b9842002c6168c44833b242c0ce434792160d1a4afc9091a8d25766108c2a92b330846144957921235224a8c09103e111664ee8459076e0d6401842278f86089a4a6c6990fc9153e44c854f0fc5033e067893282df1a64133818d02de14ba4a1c3db07be12da4a0c7a50a9915064f284b7146e12ba1d5c5410756136c1c6864f0a3524fe4e9837b069124ee0ab82688e67) (q (ReplayFast.packedGroup 6 0x19ea378c9d3030606040c384f10de11b4e1bd86d285f308fc17c83a18302061a0cfc935033d014e02983a084db13dc1cf8a3f086a060c0c0823f017609b24e2c73f1379270e40289e09383140454d84e8937f265431785850e821b623eec9d3021a1f724dec53314f214124ddc3630db615b24dcc741136f16d429949b598ce22da4d9c3b31235269611189a4936327445af88e0935734d42dd49a991fa13844eb49a58702153a271c4e312352686032889c93370d8c22043c1815a0f02108c4db119506760ce8210932f0c140c649918a222a141c7498d8dc20e2a323c64713ad262e26589890a8117ce4ec875d0be51b7617e826c8c3f1e9444c86dc899b133430f81b6912b360c11d413193a61d8c44a81308f5f02dc3d749859b0a08ea4bfc1db00f5191e2c2874102ad17ce4ec86470e1a17ca1adca7506b5239e27887ae8b03160447343b997160ee45c4497b8c5a12d23ffc54b0ffe19d2371c62d0dc525060af82668457278c4cf894083cf079c115438b871625ea2e6c9db0e8217324bdc4a708e117ce1ad8a750be525e654286d492e7296c25745eb916217aa4b4c7410805257e07c823492bb34d449949599aca15ca4abc2e906ba11022bccd830af237ea444c52d106a222427f877311f91a7e6ba8d8682871d8c35385530f3e1a7c0a1814c92a31bfc465476d83b61db243fc9d3017e12f2389c71312a22762399c10d0222043c399476d93b2088413040c5818a1b3a2d3c0c9015a1db22bdc5b10af50c5643f8314856f22f415b422f8b4e08ba45ac8b5045d16a62d385a8843722d42d4419d833a086a0f3c19d03cd16ee4ab85ba927f255c6af493392ae357205cc0b912b922de64088b68c37305c4ac417182e2186a0b7c16f13bd05360a689da905b02fc49f47ef9266276a3c6c82d13b517ae40185ea8cc316d433044d789ae2772305c0a10c1518362df860c8c3b028430e40b181521fba00dc01b0161003605a800c8d0f18e4343447d8f1a11f2320cd730c81192e2a8875d0c95233e17488ce843f274c383821f13dd012e4e9810f0095250e12d81cc8de3024c08040c5818a275a328c9e30ca21bc249cc1d903b61b6a382c70508f921ce13a83631206294c47645498382184a27cc4f91be10d963e1891a83ef27644d6875d10e5010e0f7804303ed02664d38098862b0d9418a878a86ab0d542a44937926e278a499c75d0409241663384cc822f045c4e9488785d21c4238cc719110d208e6b28d6e8f13025415a454984ce17fc2a4818c8b27177469a859312ae208a0efc2e903bd07f63c4852e836f06dc0fe48ff911e18f2004c7a50011155e0b0855686e317741b848e790ba14ba460c38b0905090e6b78d8704851e7644788848f1b30c438245498f3a1e342a448738ca6131a435cb5f03d520e62828a790a6520d6699895e90670704282482d8b5a12f2409c9e5038a025a2cec76f0b39202e1d98399012d1cce08987328ff318e422447b98b821f6a399c39912120b6a38cc61f18cd1c461ae83508ae317146b98570835706740d5411d971604745c446cf8e82136c29946c59066275a30fc4e11891117e30f847c86eb37c46f983750836106422f46bf98ba317c357c20310d5197e110810089f711f41f684fa87cb317462f8773040e080c26943c39bd21b442f18dd31b9e0f0c1f246458f86151a31fc3451bd118a669387f91a51187e26f84fa87a30f5c52c83d08bdf349c694888906a9167e37081388af337a411d876e81cb257c2bc80e48b330efc48f4595899612c22b8cd87054e1f4c3b786c68ad731fc45b454f982a25622a3c91f152a246a2a1c40d124514f614180de8a5b34c44af4271859609c227cc36f1be5090e3e98d83048510f669a85c512ae0a9c6ae85dd1ae610f2275c38b1879138e44e891e84870c8c12144df8716129a25cc3bf123d06ae0d5847586d20d1e275834688e323fc2b8446989fe20442b844599a12346a22acd3112be3562223c74109f910f63b8859288571d74309441f8ede38bc20f442998f607f2212c38b187a314220fcde907cb37ec2c686cc87c7277413a87b8875717743b783718c7e164a1b7c4190836062a1acc75d09710d5e3ff861e864f22bc2fc43058fea197a17ec04f016a17ba10fc21f03990ade31486450a350ac631884b4852700043b4400d806a0032132cdf1083637ca119c73f13ad08063b48783037f193c3f041639326263c4f8414d906a12f20a4c5950525051e45c899f0e8504e627f85708267144c3608502820703841c640df93ba0d8c14f40cf8f1a239a04fc10313a5027605e87ec812f27944c484e88117096c0824009879e153a003c425083e109c4ea8973000e27941b889d70b0a276c2d989e10012022c17b82550c560cbc28184cb1285022e004845d084e10a44b980bf000e27944ed89d506e2109420f809f0116025c3ae809d12ce1abc2a58264813b275c2c289d509be033c4f0862d11160c14362806511aa037a04bc9d512e6109c003837113b610a42da85ad0012116c04f841f084a275c2c2892d07f60f9406783251b9e2dd407c8be508ba2fe411a83a30716344c22781b30172167c4ae8c31187e168c0df8959187613242d38d8f1c5e2764624813b110e129c6398d4f190231ec45b81fd045e1fdc68f85ab06d611a423e84fb18ba0bf438984588117) (ReplayFast.packedGroup 6 0x262434b448f8996262424789df14ae23ca2cecdcf0b3914d611087270a6928563158a14909321244ed49c9915e05b2494c439006123be11d8d831b0a13646a88572915727244ed47519392276a35cc197072514a60ba81dc84af095c294402f805e2772278c37b09e10fd66fb8e2d12c10f364f183f5145e0fc2146c7650519069e1458a26808f018402381f081cf08dc44c83cd11dd036e6be8127034d00be4ed802f13a6275c4e289d4805f205c701827f100a277c1ae8a910e02110427b842d0846276c01789d113ae1d0429986ff0a16132c4c3824900ba1cc2017c8171c0609fc3808805103e2a4405b86b906ee08dc4ef8e0304fe289c1ae844113b6108c21684f709de13d40178e03084610b427b827f13be1d4427e80e701b6270a073c9df0492380c13f89df06ba0c44265850b120e244c0e288af1466278c06c879913861d4401d89d5080e144c0ba8639115500be49489d7005e1cfc4ea402f93b613f405b835d1c06244c45c81c5115e1bfc4f180d9005e092451d80e7022228d418349298a16132c4ef824912520c4251dc087010a0edc496492993be021428584cb12521cc251cc6930cd522ae0ca88aa946b18e451a4a3793a60dec02a87169467380c48b89191466071251ac3970c6a0c02519c0e10fc528c64ef835f01020c42004c9470011211642289e283f7018402381fa90cb22e44324a2d928e1e0c1b249fb93f6247a515c9e1135a16442954a29817e16d41a84a2786be239203cc07913c91b5e49789d4876b279440b807980f22a5c36b4187876a061a512c08112fd11de043847691ef277421c88f684a7094c2b7484584a22112511cd750b960a9c2ee85e5033a15942c68dfb1bd21dbc3e98a21904636222bec57d13ad21964a387c312352186430886513e1287e3a68970943b13646a8403f93c600fc0c54a1b8316091416d44738afe11ca50cc4790851285e4f0888f0709285639f873482a3278c0c583b702a1284e3b38372942336141914a0f810e1b2c2814a0d84422132505c2070e61213e124884e87c30f844f047358e6a275a504c15b044207ea503c5550fc528164c385ed12f9280e02e807e8e47261c3914a01831217b4317866a8e47205c39149ff8eae1d941be426f86fa09ba4fec64f0cd50b8e17189e493f72a6448e467998761bec62b86788e33223c3e187a50fc50d2605f83488637092418d44f193a6061c27880510e2d11e611181c71802153c61e84790e32275a4fccdfb0d9b163436649f786be1eba4fac92f123927ce04a85109153064c26d44cd88fe1332382cc490e09197e4e980930cbd0e1e12583868523061c14888a893db274c5ba86c3042927a61d189d48beb02542fa810080cf01b403381f0938727741ae871492d7279440b840e8e5b27944cf88a488cb1cb44ee4395900a2782019c28b00650b8e26a82e280670e544f289d700660ecc04b880513c100ce1ca89e513ae00cc4e183ac8067275c39f80330a6500fe1db825107e900ce4f189d70e7e00cc05f846513a216b42c289d300aa0dec4ee8439106627ac016803f076e0cbc4964465817e275c01989dd0872127416589c513a6278c1ca89d70e7e0dec2328833043e096c26e893488cb0e544e189e487a724241ea4395872a11944e887470b6a14ca035c06b07a511961cf846509ee27b44f489d309ee25ac4ee49ed886a10e44ee49e9872a16fc4eb83f6872b0e7c23284f7072a10d421c89dc9067274c02a8833039926de6e9855e872b13dc1ca873f13ad0e561ca89bd13a513163a389b6872b16941ca84c513a1147605a851c872b169441683948da709ac36945799ade15e42c649c186d617124b5c3630b4a1eba164c25105960b224a1c0bb069515f62be832e8fb31cfc31b85148dc7160c37147d78eaa0df21c8c9430722088a3b5c9e1135a1b520afc9d70c6214540af84b48de318c44bd4033851600ca1c8c39116bd19be3ed896a875b279417cc989138109b63a3807080f31f5c4f2405393c6056c3b5403384da27944f0880500660ecc04b89d68067277411f824500a627443a389ed04da2784019805313a21d1c4de403393ca201420789e5100a278c0ad80331312275a019c5010cde24d429989d30442015423280bf06f61bc40e68717006606f2038c4db0a65014e13689e513c22014029899f043e275a029c9dd13da1f644f1805313a6088402a837b013e024c038846500f20be2038c07107591f664e289d6843f1f644f2407993c6056c4e9822100aa119427784f5016e0dec082807913d2044c10f893493df0df4288421f89a21bc410f81c9037927b64eb826d13c21aec4ec49eb90660402136c28b04d927a611f89dc928324ac493426d873e13dc13642ef8b820bba473c4b50a2a19644a0426d93ae09b44f4846513ba28fc21a85a511cd27a64dc89d091cf11944ee8a3f086a08fc4eb81810e7e239c4de89d28abf278c6f083250abd09b64eb873f08ca277451f826d086a27442d2882d0a650e860c183a093cf1cfc28249cf93b208844e549cd8eaa14120a8c1510ed5239e1b188e6898b0a2c26247918f861e424e5c9d909aa056c0f746fd93b2135437e49c98e7e14ca4e3cc3b0efb1df4214494387020e8c2a741ad8ebe06b203cc9d300f2250a045c9d3011601e60398079059121364e9810d109924d64f1815107fe))) (q (ReplayFast.packedGroup 6 0x2605180088c0b02bc30241318262274a53fccff0e691b7613f84f70db906c62d981b0808f30044f4854e8037011c00d47d78b461f5a45ac56b11691f5e3eb88b492b30b1446287688e6b256439a4a7d81f2071a53dc8af092d1cd66398735043525664ed80b90366071c5f380f904462dd45af87630b5a1d1c10c48ed848a127239ac00b0b4630c461f472f93c60e5c128425793c21e9412b470584ea2772331c80513c10afe3b182be8cbf275c2c2873488ff11fc382459d9b9e171c15386630b39193e39f8532887f0a2c476432793a60dec32f41e38c9e078a12fc959064e27442d885b304be277c15689e1100a1d0c4eb436f8f821cba07bc16f0fca03ce07980f684bf251c19389d10b6216cc15680bf12b216d412f843f12360ba40b589dc84bf251c4f082ad09ee127c2488a250896297414183bf13ba097c15689e1100a1d0c4eb425f93be0d7412f8a1284570edc1b7822a94d31d74309488784ea221a14cc247053201aa41ec5c10ed21f6c3974327928e29a4193843913b90c9e4ee832713c229a41cf895906c609fc41e8a13028e275a387c23710e2235a193ca6909ee1c3c19389d491af0d8c13f834c826b1c2409a470f93c202fc21f870f13bd097e327825f11ae1aa2534c94713c222e44ac80bf13aa219424b891b12460a0c1f583bf107a2924509814713ad284e4ee89df04920ba450149a9839a08dc509483d9172132c41e8a6913bd1c164d4870494f3277412484d694c70d44251834c9493127c254834a8d971b2c4ea465f93a6015432f4a158ec20df2377c9df06da092418844d38dde1d0a08cc119023a134c23749f98092042a4acc99f13c111ce2398346808b274c0c5825b008a041241aca1513ad1ebe27b83ac8f3735442bb89588f0b1cec53147098e121f8a072c9e5038a0b0201bc0e50a5900ae015803702091d9e3e1878505d21e6c43c44ff8a5a20d448884fe88cf0d8c3d741b588ce06d2338c9df100a19c228fc0a9014e276c3b48a488887229c22140c181821d9c28f443584fe13dc21a40ef93c6054c1ff80ee92a325444eb485390a629fc3db411597162e2408c8115102123561248439072e01ac16d824711e9181606686f4843f2794402821e862f09140c540618ede27e202bc06100ae0c5a1eec9d909aa0f722a9c5530c0922161b1827511d921865fc83a314e51f5e33c856a8e93025418546b98bee084a1adc9d906b61d843eb40db8d72036a2d7c7a512aa2212257c8611af50ff64f087a50e9109464f1825107fa0f32208c9e5082212bc4f183b3073e25e22d5c5ab0b5e244468f4235844608d2297c8d50a5d181644c860491ab092c46a4a7780aa0dec04f443d8e0616dc68f836b0879271e6248c3118e6271a53ac8cb13ad29ce600854e94df31cc2b54a6d8fb60e3452c452584fa1492172c2e513b529ae4ee828509ad289e3b0812c850f0a1c51346ab930e038c4f1872313c1035e4e980d70f59097626e84d513c61764355825c94d3267c402897c925324a44ee4a67929e1f0c48f4a619ab2219c5304a65911e1e7c2874645929e1912531c7550e712986408852c911324bc49147ed91122792384c0fd0fd916460c6862d0b221c22337c9490cdd297e3e182a4946b28d44f2486190c235f252ec3cf14490d964a3836494b71f0c5124a599292246a098c5530261295e343829e94ab10e43584a51877e10e449147d58996130c178457d855a2222003c439000e10d215ec8bd057906de61881b713d1102e3ea89d6880b275c39f857c81af035c202840b0e0d293e0a983f2949b28f447e472d8e5a278a525cd1b0feb14b43fa8d28947b0a2451e49b79bf615cc4b08231136d27e66f485df13f129263ae8204948f13744cf84ac8be30ba42f84a45900a2782520c203096928f6270877313b2000c478818a8a63160c298423393b608cc4de4921928e0f3c49048db83121e7c46d4a35915e28d24c8c99113c1145e4ea81750a2d285e1c9800301b501c603889da8f33275c4c485850ac117b64f082670f32200450b416d8bda05b251ac98705e1180626e860094672794261839905c515164f184d507321dfa1b3c7c306cd07564a481d48a6f0efc21c89fa81db14dc2a280ec8457278c4a3822a945f00cc4ea4a25917225e64a3891a9113267c28347f58a5a22243fa8d2692e70c8c4acc9591b091f264f0859110ba268c40289790f9117ae3e085ea882327944b98410898f05740ad84c687131d741c44a1f85d227da15fc55312aa0afa0dec22100aa06f250cc9dd04fe20aa4d7c9dd04fe270a167c2cf13a9137626e89e3135e2782506c81d04960a7a480c9dd04ee24024fec0b903662f920a1c14313b509be13789de899b13344eb44f1814627f20dbc461036d11e627889d288c3118423c429187420a424bdc4611431057e0af89d484db09b44ed421192f6275a073c21113b5028644780e68013028400444778d9611da4e2ca1f13a926e650689d292d327144ed44c5898a276a0d6c1ad13a5254e4dc89da92a325a44ed45818b02277a2d3c95113b502664a98098885710ac4ed45638196169a0a3c805028d0bc64f2850b152213a2139c2f11449094e139825286b727641ad85628beb07042fa49bd937a276a2bdc8070af50526403814881b7036c6bd48f389ee09fc4ab472793b61d044de4697810e) (q (ReplayFast.packedGroup 6 0xecc1cb872c89af1e8438440b593b616fc25e404593a602d4022416d82da2792269c9470e310d1668389fc8593130c2a0422393a2274c3618b5f16ea31cc4ea83a317ca275c23e8721189102c6423818880bf07043ae805f0f2502ae4a289a70a1102764ee89d5013a1c844eb40a987fe290431b83d4813b27641118663013a02c43cf89e0813b27544f0879f13b6198c3e080a501520714055880f125624c4353828d13a60b2427b827f0872253c4f0849d13ae1e7c3e086a713a602dc4ed828d014a02a40e2880f126202ac04e864e8593274411388f313ae262426985e90b0a21244cc89ff097627c2111c7c1014a02a40e282c913c6135421c827f075213dc00080ab13be0ba41e385f703b20d144a78927044623cc4f084cd11be115a111c9db13a604c43c6822313a112ee4408522813b134c38788491332027222bc9dd13be130c1ae8a1288872784130802902690fa64f4847c869f34242424345850a060c46142c993aa276c12f864f13ad088e13f83630445098654389e0844713dc4a1420f8bfa2792106c46b00aa0dec164420b84fe266a101c8c913b907d64d580bb0b7505ee0bd8a48834b27740c5824702f1064602c886117cd05e61b18a828287092414084d6820f2fe44d240d793d2137a061c95d126602ee4888d1a8097274c1bd804a8137277421c809a813f277416588ec8137277416582450545024e4e980c30f69020e31c86370986069203ec1c5054901ee05380a904d901be1e7891a80b3088c2a7861b107608d2014c2370ada294c1a6400992721b6c140826b04f602ec00489db007a00a427984ed066e01644eb89d50e7e20e202dc0090732278a02cc9d713c6274c139807b0126277c3d680d70732278c4e784d51412128422b870701360b8c34b89d48053275c01e833704fe276c00489e309aa1b6c49c827b01760a04135807d04ea0a0c4a782a50a8e247c1d983bf0286274c03d8093010e00a402c8029007a1244041405982f20b8a014c6db050624e413a827f050209ac13d80bb0012278c01e8337054a253c48f85470286274c04983bf0766135403e87ef040a07040fa8029020e027c130806f0aaa01640ae815300b61a9412d89e11436083400286750976082c09286f482f325b40bc81c10eba1cac0fa80290ac2080c50d41798bd22752041c275127209fc36d827b017600244f184d513b600f414182a5129e151c140826b066e275c48f814313a601ec0438093077e0ecc25884cb02f207043ae872b03ea041c2b08083040618e4107825a82f3275c3df89d48287253c0a189e0811f30c404789d681a3275c27283e8811f22fc21484e11892137a01ec9d513b600244f1828104d624e40688399011e275c265873f05ce275c4ed873f04fe00244f184d50db624e4140826b032209d414181c102f2021c01e81a90dd605944e581ef03ea0574392894f054a1d943db891f038a278437a86570fe2182a0bcc97f137a274a068c9390012278c26a828104d612b2004c9db0db60a0413585ff04ea09fc49c827b06c633fc39a89d517ca2a440048a9104ea08dc4f08551055500264f081910146297471789470506110c6e781b319fe02ec1358e031a261e9426c80091512274c5ba82730d8601ec04980f91a9e275c618808711aa19e439f879d1b1e0d3c2b3817918e624c42b5870306d62a5444b888d0fa21eb40688b5f068a1efc3aa86c4868b03e461d82cf0366235433c856b11a231243fd84a71bbe10a46838d1b0fea24cc6ac85c71aea0a9c6b28d871ade1f4c1a247d18fa233fc0d980f911aa19e42b588d11b1e30ec6a78e2f1b9e251c5fc864b08a60e8c4af8c491182137c3be84290b8e341c1538d1b0fea35646ba8d870fa61dbc3688dd30646360c6b28d6e952b1544155402b807600ac14e4a9393ae1efc37581a8868b360c1a24a9184fe1b6c4a3819105060e3448d4a8d8c5612d2544c5510fd12a1e44781348bff277c12484c31461057e12f84fc819f057c09b818d0bfe033a542c247150700ec150434586460d1250bcd730b960a9c5108d6f14461f4c6f88df3068a243c1918a171b050f0e5f280f8868b0d141e14a8186121fb251fcbe5094d0e4607c839116e91fee4ec85f7139d04b63fd812c87bb07641ee4753896e275c26586370ea5118e26d874708c51f663ec89d4843b235437d41ff843a07fc04881f48ff71fec37643d587b228fc1ea408991f201ac0444a6585060fac3e184408efb33fc4ee895d12661b8468d89e911e2341c275877c8d7b1f0c35e413193a616fc09840f981f2153c30d883b12bd269653e8c010c3621845f3895e8faf27545f283a3134916862d087d6916b120c46a85a30df622d2499cd37126524fe69b893e8b7734dc2dd47f79a6a24fa2d5c7f70b5529563fb8d208e071c0c2d549fd8e06348245bcc69116d10a6634842893cf27f461f48db93fa3102005c9fd001502e605c8c3e91ab02e462044838172002a167c2cf0905129e16784a687030b3c61e422384460e020e3c223038d03e607c8380853309dc46a4297852e0a6235cc6b913c915f62be89e491870e5c52a47bf93ce276a266c7bf11b5118623084cc89e302ac27841b18362276a0f1c8c303c50dbe45d836e88cf09d42334815902a299253bca7713a5222645788888bdb03342f649c993922792327c64f13b5) (ReplayFast.packedGroup 6 0x35446898cff18620c44683837108c906b64e985bf03591dc637f85328e2309d4388461d8b62187208ac11504591d9e6898b7513a6346c525852d022a129a33ac94f0ce90b264f282e905911d664ee824914d518664c4864682a718640a947558fca2a2c3f440cf8cb2033a39dcdcf0b521c0c468836b12ca1cea3a4c9b509c20c1239dcdcf040613e402247398016168c61889e68e6b162c1ba4733872a1eba2cfc09712b2193a06bc0d711f913ee16e82df09f50f962cf8572842b22fc10a811d823a18641f2472d91e21b82336c7d31ab21dbc6b7866d0da102ee3fb80bb127d18665c5861917111cae39f85328b5722fc008c5ab0aea0dac00846f1802a007435f88be8a8f253c2a340cd926227ea057c73f015e0334378459d8b5615d42ce47259272115a38fc0870ac11c3e37f870e8e330a0c1f58a628e1f231c0e283cf0eed15c64f183251b9e380c2d5857506d615c201bcd091a3600da2cec36b0b391bd639d89cc8c0b162c09c401f98be181462e401d803e0074101458b815a02bc2f74017819603342f74015802a005c101450193c614041cb84dd00ed15d667f8370881302fc29943b193aa1cfc31b892f0a290ebe2c5857508110eae3e98e2f075500f61d783b10079038607087388d8b0a2c4fb46a58732169421ac45d087210d201ec03d12851a5e2ad83bf10d1198613a8660885f1c7c318842e8a1b27944cf850c8b27230404745579bbe278c2f7886d0b25153627f8d58828b05142ab40239892008a0aac9e30f4a251c2a6815503c11a464ee827505a205e2342ca7d043a2f941c08304887b087445a856b0879192634d86128c43090c27089b48a2b1a4428a424389d6090a18cccff13ba377c4f18c4918620c44683831907ae35cc6ac8d871ade1f4c6c1876f064637a46e985e30d0a37943108961047237dc2b98df11be624344878419083628f44f4898c830b0614324467f93a602dc08946738a5a24fa132ca2304ca285a335c0bf0a65186e50c81831055182e4f2840f11721c0422085fd84fe060a2a7c935007d14a661886788a371bac25a450986f6221a238cd0707ad11962278a2281531b840544463927212b2227c3d71ab110de20e838118a1090e6248c51048622da210c24909860172040c9df06da02040d0441d93d2023a1f9c4cb0c720f52188cc4906210f66299826d0b6222ec03743719a0e0c62061cc4913b233fc468877d018619fc0478d0680e7377c6a78dcf1aca2784468895d1ae6361c03987d30a5a1dbc68d83711a0e37c46f988bf0832243451e406f928e01ba1ebccff149627a426f43d3873e277421c83d286df200c1b743d384fe115a011c4eb00450dce27588c086cf22043624329869214ca18cca5501850c46618862504750c166248c51116e27a4121cc3109bd08ee04789e8840324f4495891e808b17744ae8044836f277c12484c3063106864ef824909860c420c7ce2f04be38b20c1c283128e246a0afc3a51315054e5ba80f9186230ec62889d713a606dc482811d07c904ee31584f0826302fc299411393a6024408683728033006400b89d304b602dc4fc41118ef61d9a077c3b308420efc22540a588720efc48e40a38146029423140278cc625f2002c021004e270c4eb89df004e00844ea800513b6277421c89e11002089c4e880df04960dbc1008750816704e44788289040502a651e8470811701a4054407393be353c26c8d59048501863ac8748809b13dc09d402582be276a007c3a309d60092002c36713aa001400789df09ee04ec4ec872113ad01166b987710d9900961d18c7313ae1c84624802398a2023a007c183001e00141b380230042009c4f08be513aa00944ee89e308b610e44e880df008a151405a89d306f602dc045404593b21c844eb402593ba253c26c81b310c223541d18bf916be08d427584c90016168c639856b045e33fc38189d108ca353c1b58d650b8a38bc4f183251bc2373c4ed8d1311a20d8c15080250e42275a012cc4918a2275c618808f0e7e137c6838d1b12661fd46b98d591b0e35bc1148d830f86177411d877502621ffc182876f16ea1b0c3b98de903d626da008cd730b8e361c15387d300c1003e26289d4800b00142e689d6800b27844ea81a113a2009401180210966274c002810d012204141b983290382212c026400593b612cc4e989e306ce135440b89d1073e275401080270a120274447800506520ddc4eb87510ed21de40078087106a11944ef400f86ce0e7c4e889e309aa12cc28489d3004a0084008800f016603a41db818b022203ba002c367073e278c26a89db030612cc284888f13a602741bf881709ee27540128023031e0414087811302220edc0778045000a01cc25989d306ce278c20e844f0e6609144ee4073879a0fcc3d3807302ba0f644b78153038217d408081e50be2277c1e986390cd6073c4eb43d3873e0f4c21b83f907ad0f6628786670bea14a20d0c9d90e42275a0a9c50503420774339851a81df276c25989d306ce02744f1837f09aa0e7c4ea818f032e054c07783f30f4e256c20e844f12120f644eb86390ea217a42e08877026a1f8c4b78a388a13274c3bf854f06f601121b3c18f0a12276c4f289d5098a274429988750b82008401389dd06c607141b383c513be204c4eb454f93c6116c397450993b6275439f89d689cb))))) (q (q (q (ReplayFast.packedGroup 6 0x19e461d80cf033213dc27684f31c0631cc0b28a530b0a13541cc873f13c21efc0708a930dee1be428d84cb0c5612c436781d903b61e7c4dd852a82cb31246288d6502ca277403c89e30732275439f84c304920ec20b2cd4f035638bc3cc882502c906ae2b58d1313a602dc6c780791b9e004445f820911e20a241f6870703561cea0ccc0cf16ea2f9407c8c31187629f446a86790622278c03c89d513a627744398a7f19fe02dc4f0818f09b2363c11d82171aca380c6a7819900f2274c05b89dd0622278c10b8d4f0476380c6b2818f019e16145ba8be501f230c461d83250732378453e88d513aa1cfc4398d1319fe120c4f084d91b1e373c27080af01c208447178c73039506666248c510332274c05b89dd0622085c11d873f031e27843cc882502c906667178c73033106ae1bb8049020906662b589e3064a37846898dcf087a1bc42ce4165931220142c286130c9e1bfc03d8165079e175c48d8451089a148c4a5837c819f2dd45f280f9186230ec53e88d50cf20c444f184d500f20e640ad8611064a37844ea873f13a608844ee88731a2629fc67f80b70d8627840c784d91b1e373c5af89b1059e1d2438188d1019e13dc27684f31c0631cc20e8d0703ea06644ea873f0f0d06666248a3f0ece359405d85c51ae60a9c6c385dd0fa61dbc6f48dfb0d9a1634717831f092212940ce86fd00860d1c045820306d2157c6e983231b0635bc6ad813911fa317c20983ed0e3606641bb894f051a195c38c891e819f33fc4e989dd10e62dd453e8be501f223546188679187626c43618b5f059e1d2453f87030622278c03c83251bc202dc4f0818f09b2363c6e7823b1aca380c10b8d4f06d6171415385dd0356277453f8cff13aa2dd453e8be501f223546188679187626c44e986c316be0b3c3a48079062227840c784d9015e31cc06741ab98e631244ea8b7514fa2f9407c88d50cf230ec3a489e3064a37846898cff13ba373c20e80c31a0e35cc3b381aa819f278c1928de11b9e363c4e98d650e0602dc10b8d4f06d6171415385dd0476380c5f289b110e6344c067841d0f92341c2ba85ef1a3635cc29681ab9b0e06aa10bc4d50732196c49c85f08423162c00b86e10422085c1ff83f281c327842bd873f0e8a190c387869b01c10c4e0398011002a1cd2126c36310e602dc13f820b1012110a065c0af016e21cc0d181ad135a1e944a3873f05d2093406580cd0c7a04d45158709088a209c414818d0ac21fcc51388190dd90c464ea873f0f0e27620d5c7d31ab21dbc6b78de91b0637ec191858d1ba60c7c2af81aa854b169c152423b8d4a082a067cb7514fa03e446a89d30d862d7c1c084c90ad626c44f180b71b1e38bc067803d1a9e30c435282cf1c0608ec2ce42e393c611ac2a7418f831e09ec4ea418f87160d4c4e989dd13c201e44ef835f05d2130c1e982490342021c4ea8873031e1e944a3873f0a6626b40d185050dd61bdc2ae863909c60a0c097856d0a1d063e6a88a7f19fe30c45ba8a7d01722f9407c867918e615ac381836b1a261cfc7018533031e0c4412f87a513be0ba44ee85ff09860e64171872503b21f9c29b89bb11d222f41e7812f0256143a188cddf062226c41ec85b1117a04ea188cc31187631246288b7514fa02e433c856b19fe0c440618d07089e0c4a1c5c07913ba30c45ba8a7d0172277c1748be501f219e44e988731a26275439f835f07a6380c21081b7049229fc67f84c31aa2363c4f089e3073231cc2b5870306d61c846b2838b13620ec629985050baa1a3c34b8406871730c461d8c4918a2278c1928de119fe27746a889df1b9e0c440618d071ae60f5c2e58d59054e28846b785dd0fa61dbc6f48dfb0b1a0c7c0ce834706d2157c6e983230f36360c6be886310ce0c8451e89e910220e2a1a9c9d50e422762132cdcf04c90c4e6c78dcf144637c46f9841b1aca285a155c2e906be2784065864905561102140c949124509ee39f89bc83730bbc3ed41ad85061e941f583cf0052226a01ec363007a0d2c49c8212819f196c13d80ce82670dac2e340cf85d20d7c140803d0d7101e603c89d50e7e227c24b88b10a6624bc31b88d30265032e11b888f119d01e64f0807909ee28d203cc9d50e7e01e44de89d28053223c014407980f228d44f0407980f2275449780cb0c6e1cfc4ca88a7019d01e64ee89e30d4a01e44f183a908ba0b544ea89dd019600cc28a820a8197278451a89df05d21b144ea807913ba23cc3c8877880f3278403c84f7146901e64f089d900f206b40658312835b27944d1821e8197275431b873f016e01e44ca89d913c227741b1827f125e1f6432c80cb035a276439f86370bda08420d6c20b00522024445817480f327644f089df00f20d4c4e981b9112606b41d8435385160d7c21f8a1f076901e603c831393a627643af89d50e7e141203cc9df06be27644f080b7062601e413f89dc80f3110432d82ed00f10c4e1d889d913c20d4c10285c106250d4e3ae89d88373278451a835f0ebe0a2c4f082e90cb60d4c05f83b10371032e06586e28dd316fc05f884c8c9b27640ad876c8627223c32685e706261af2373c6e70dd2143a334c659111e200425a88e704221b9c37486688ef3278c1d4845d05aa14564f0888f0f4e275431b873f125e145435e46a18b861a8441e47759a2630c41eb44659892) (q (ReplayFast.packedGroup 6 0x1cc2ea80d5078a1a3c203407399fe278c1928de116ea363c6e78b5f0206341c1b88a231ab214b424288fd186228fa022c0dd05da033c639802913ca27543278e03019601e47168dcf13c2011404b86ff01dd011667f89dd1aca2dd453e8be501f231cc45a821d0ad627944ea873f05ce193c70188d51892278c1928de113a61b0c7168d8f1b9e354403981030dfe1754178883f08961f9c4c1899d1256123c31c855b02ce12bc618804482cb277c6a78805012e1bfc08184d91b1e35942b8412d93c6278410f880b09ba0b8a081cb7517ca03e45af89b1086d03761af80cb13c6274c05b80dd00960c9c4dc846b11ca0a1c1db839d05760f3206ec0cf18e600a44f289d50c9e380c4f18079064a37847168d8f1b9e278406e8805012e1bfc07740dd96ea29f45f280f918e622d410e856b19fe1c0c4ee824913aa193c7018d5106d611944d8807b03621bfc03e87d50fce1bbc06e853c81df2dd453e8be501f222d410e856b19fe1c0c68988d1136231244e986c316be0e04628841d1a0e07d426c89e3064a363c3ba80bb0b8e0a9c363876f0fa6361c6b28d7281c3277c12487d50fce017416d40cf8e422752065c9d90e422752054c6b103021ad2039ce031aa21c0c1b58d1313c60c946f08dcf0aea15c46838a231af635f40938d1b14c100a6014806f84f62752022cc491a261bec61d856b18a22344381801106d622fc2e2801f11e20a9c370804480b71f9c29b87c7071900f64e9810f009226a2014c31113a627740818d4f04e600a41d383a501de016c53c4029819e274c4ee89e100f2063c67f89d517ca00f403980cb1aca31246ef8a7f16ea29f407c88d5186219e4639856b0e0613dc70181471c5e21cc3d2894706c602dc36184d91b1e130c12480a90c921cac2d885b3071a060c3f3806f005201ac24e82b701c102a65ba80f9187631446898a7d11aa19e42b588d11b9e27845af89b1147e107468381f50ece171405d82a71ae609946c38d5b0fa61dbc6f485e30d9a37ec6f88df308361064486890f0151040e06789d313ba278403c818f19fe27545f2803d019635945ba80f9186229fc53e88d50cf231cc2b5870309ee380c0a38e2f10e613646c78dcf06d61714153816516be1cac2d885b3071a04ec03740e185b21f92065c73f0f0d01ce4ee8a7f19fe2dd453e8be501f223546188679007a31cc2b5870309ee380c529818f13c2033c0a38e2f13a621cc3d289d50e7e0c441108363016e13646c780791b9e0e6426a815b00e61cfc3c340738c9a359406584d507321e940a3873f13ba0d8c2618a3303b224e429989bb00e61cfc4ee8095025607c404587c7079e0e3431587e7141612d2039c52b00e623a447588070fc201ba039c9dd04921e941b1852b056a23a442f87e70c3601ca065cd4f06d61714153816516be161439585b10b660e340c187e700de00a431587e1081612d447584cb0a56025400c81f10776081c50d408b928e246c08187e280e728ec18d403d96ea2f9407c8c311876032c6248c51007a274c18889dd14fa235433c818f13c2033c0a38e2f10e61e944a389d514fe33fc05b84d91b1e01e4639856b0116192415580731c06235c36e823703261f8c3e084db1155022e01e89d306222774618818f13c2033c0a38e2f17ca21cc53f8cff0d8613646c7807901c20e7c1d3805b1c06255c04540e180f2373c6c789d3062227746b289e1031e136453f8cff16ea29f45f280f911aa30c433c856b0e0621cc68988d11876032c6248c511362107468381f50b8a0a9c01e80cf028e38bc1648d4f063101ce6e78d650e06353c1b585c5054e377c6898073003a00542c586bf06ea16aa065c03d13a6277461889e1019e27540c780af019631cc4f0818f13a6277443980cf128e1e944d680b713aa068c0d6824d1c06353c1888d6516ea29f45f280f911aa19e40a38e2f0442344c53f8cff0d8613646c780791b9e15ac38188d106d61714153808b0c921f8c11b87dd0912155c40486d48117373c6b28d4f16ea29f407c88d50cf215ac381836b0b8a0a9c6ef8c3b1a262d7c4d882cf083a0c4a01ec9d30622277443980cf128e063c4f0814713aa1cfc05b839909aa08ec01e80e1025a19240d582f31012056c26a83990f4a274c11089dd06c602dc24989390bee00a402786df0fca19fc344841510ba022c0cc41ab84b21cfc2c2840b07b104b65ba8be501f230c4070831113ba063c4f080cf028e274c05b8079042e353c11d8e031aca38bc43989d514fe33fc36184d91b1e373c5af89b10d0a1c0c1b585c5054e31cc0964199856a02540f8416596ea29f407c88d50cf215ac470812c8157225c3b280aa825b2dd407c8c3b189231446898cff13ba373c061841d1ae6341c6c387670cd903864f0818f06222774067814713a602dc01e880900f2085c6a7823b1c0613541cc8d6516ea2f9407c8c31187629f446a86791c5e21cc3d2894713aa1cfc6898a7f06c633fc36184d91b1e373c27080af135a068c3b585ef035a16dc066813508860dac44b888d1272171412c82a718e615ac468895d1ae6361c3e9876f0da2374c1918d831ade35642968d1b1a0e22fc1678b5f0b0a19242bd8561025a2362067c31113c613541cc815b0c220c946f08b7514fa120c5f280f911aa168c4ea873f13a627744398a7f19fe27840c784d91862) (ReplayFast.packedGroup 6 0x20044e9822114ee025415a81cf0d221c144fd83bf013e062c0cb80cd04cd03b62618730819b0d9451680ed071901564ec89d50022012c4f08085034606e44fd892b019a1cfc33589d3003201541bd89eb012a03e4438853281f3068c4d68801057214443b486030f0a2852025c01900222784042880113c6202c07c8545108a062c4e980b7009503e64ea89d300320dec00887c304022784447873f13b219ac4f1846b010a200440589d300aa20cc4f5810f012a0b8c1db84dd0a1e14443d387df10ae0fc448f815d098e24c4513835a8033004400c89d5145a193a01ec01113c2223c4ea873f010a200401e866704c21a240cb8631028a062c12281c280931cfc299404590021bd428287610dee1be44f740199aca01246a7815113ba29fc4ea8be513c20214008822713622dd453e80f911aa274c3618b5f00521324022830503ea0dac26c85c51892314403c888f0f8620044f1880b04220d8c67f84d502b60c946f080b71a261cfc7018dcf18e610740618d070cca08a42ee81e913120aa43f589250ad2128403b87a707fe0edc12d80190076018411d80e883d30c940bc8c31033a0f5c0f4423b810e055a0f4c1651ab215e2022c01113c2223c3e180851002278c4058211008a132c06880af00720632022c0850022278417789e309aa01e4400880b0e7e08ec2e18643096207a400c8505076e011437583d514e21fe211dc73f0a6508464f184d500060edc25083bd12b61e9c384415193b21c844ea404980220d7c03c84c313a61f0c05b89d502a22774124823b0092043c01d810506720f14533415193b21c844ea408593aa084400889e100f2054440b89df0bf62774124836d111e219406e843907b601ac13f89290e620214187869d04ad05464f1807913be2774124836d042200444f088170e7e0abc06e845d056e14d413d827704a214cc49486e9053218040a8427b8022278444789e3056e084439f82af08ba037417382a90576278c22e82d50f4e09ea15dc8a50ad21e9c13d42b78e422762157c21100220aa452f8010855710e424c42a98eb6193c2e081c4851718ac289428782ca079a13dc69b0d7909966b28217835a35bc15381af042d093601d82d1053908ee4f18399076e0b6c25083bf08d9011639f86f70dd61be4022855d0c561da2115c0f917c9085e2ee87d3083d084610889e500f20f4c00889df05d20d7c03c84c313ba09240778081042e08aa118c8770ea108ae4ee89470f8614dc4d98730842f0a0c1a185fd0db627ec4d087ce842308444ef804d0e422762108c01113ca01e44f1839904220d0c22b83bf14cd08464f289e30732277c17484c30a821c844ec420d8b8a199415383aa840705e46fd820303cd08260e4841e840716340b241ff8c8206020fdc5e103920c946ef41bd9ba606f20faccff0e0506ae0d68d6f054e06ac2ee87d3031e1f140ce8dfb0b1a06020f1cd830461072e2bf8df883931dbc2ef41bd8ede37aa0d7cd751b1106b66b985c8835735cc6c441998906168a005c00b0b45063e71685e4830738b42cd41819c5a15920bcce2f0bc9059e717859a82cb38bc2b24057909a015a09dc72513b9017e3b1805e81630e3405841118b6a0442096ca8113c9044e13d89da82070e244ed40ef8842277a070c42f13ad03761cf84e481ab05e44ee40cf930e123a053c0a709e1032e2d98776815f02bc4eb40a381462742026c04d13c902a60ff89d880e70f744ec405d94d2276a02dc1e313c5011640a89e08073031c2f6402980b20e02008c01104f62752008c02913c200444e989e51172103c40f814713be0d7c4cf883f0faa241c4ea89dd0c16016c124861b00ba08ac24c842d02762972017c2e113b9004606589e302b6274c05b89d50e7e01141bf839708ba004402589b906f600cc397828b05c6062c41989df035e134427784330e0e07240de401193c6011406589d3005201944ef8011005e00e44ee402f93aa1cfc065802913ca01e44f0877100e62772008c9d313c6011406589df002200e44ee401193be0d7c5f289b113a61b0c5ba80cf01f22d7c342807913c601141cb89d50e7e3124065815b044200a44f289e118e6193c08189dd04920bf421c827f002228ec48982f10faa038441f848f09360c3c39884dd005d01ce4ef87d506be0e5c4e98221016e092417e843904fe038423d80a906661f72032c9e308ba0e5c4ea873f02b6274c11080b713ca278410f88051312025c26e856907be1304280891300a61e9c1ff825b00ae0edc001801900920254082823705fe074c13340578fba044c11b8a0680730d7c1cb8221016e092417e803b087209fc15480a9086600e2017c06503f500464ef835f1aa22dd453e80cf17ca03e410e848311aa168c117807913c601141cb89d50e7e032c0ad83251bc2274c11080b7005227947168d8f1b9e278412482fd087209fc51d80a91aca01cc09387dd01220044199802f00ad01ce21c8249072e11ec1db87d5125a0c0446388c50d821e5202bc057055e19f40f8404596ea29f40678be501f208744ea8c4913a61b0c01489e51c5a01e44f08c730c9e15ac45a816516ea29f45f280f9019e31cc45a821d0ad600a44ea873f05ce193c7018c490196278c4e980b70d8638b403c835f01ba0bb4022804b13720dec419812d1aa2277467f827505a6083438186bf06d6))) (q (ReplayFast.packedGroup 6 0x16144ea874713ba201422385a71312009c05f8a29109226744cc8315103a01dc115405193c60e6426a854900a1081e4ef840b04aa20720f2c9d11196275a0cccc4918a207944ec40d193ae27444f080d113ca277c40285a7012d03464f289d10b4e0adc5ae81c70fae087446a819913aa081c14f8cff0b52276c4f089e5051a253c6898be51c0627741ae8a350492278c19289d10e821bcc5ba8dcf1bc20bc42258a5f042e08244c489811256363c3568d51077225dc014822d0b6e0c141b58c7301a10a7e4f289d10b4e27844f289db13a21d044ee827513aa081c1ae824913c60bc4309807b053e1f9c4ee429f819e0a7c343868b0fc20fba103c9dd06ba27844ed8a350492081c4f289d10e82174c37989d3056e27644f18431085a108c30984f509de1d5c29985a70b620bc43ea82ab07f20fec4ea82b107c601fc1bd8116856f01744e8420793a227944f082b713c227444ed874113ca278c4ee82491196184c2d388490b62081c1ae82b113a90ade4ef88050b4e025a158c9e50fce253c17889811306139c3b282090a321a2c34680bd0fc22362157c8cd032a2152052ca51014a1a543f087da8413279417884e714a2295c067420793ba19844e8419193d211f208acb5d13a222fc2148413040d00f667f89dd16ba341c01e8d1b041200ca061cb5d17ca01640e3821d0ad633fc46889d513ba257408a80c28167344c23e80b30321099667f84711ab108ae4ef858503a6259c1344215941a149a107cb5d038e087411541e593aa0e8c10a41db93aa1d3429c41cd8ffe265a068c0d113d2008a08dc9e5115e291410741019b9e37846a88d5904c9023647888be80a3278c4e9837b03b2076c2fb847900a20734080808d03ca19ec31a811b076d098630b82608553036c332411d96ba016461d8c5113a226d445b811d094d054e5ba8c4916ba08d461884df13b227440a9846081d327940e280e8842b2d744e882150b250a1e3c78a1d049909864ef837d04c10a062c5839284f726b4329875d0b2109860b1852284af1d04465850501ce16c445987bb0d2a150a128c8a7050109362bb89728477208c0d74019912a00644c2423183120f3c3cb42179262112a108c23706f604d2104c1150a59081e1dc84a684070dec38841ff92ea27720f8c0b9033107be4ee843904ee0914165851883d7155420b401f9a2615ac468857512ba22fc00f86e083d3278c49b864b071900de01b8d5883bf253c42941ab915e06aa0e7c5ad0ec6073a08fcdfb023d073e2c786070aa5070e4a788af0f8606e64978926835724bc491419199fe07aa0afc3250f51032e2a880ca8033006406d415184fe077a093c78f1422049c2348572824b1f14092414f838e06420a2c7d31ade1f143c781248287236c37d41259bf6374c6f2811f83920fd2087c96716bd042e0a189dc81fb0b4447a40f9915e27d2074c9e5134603a44f240d19a26359406889e081af28f406b40859af635f4190886313d20212074c8170a0d03564f2881711721fb2068cd070aea346c0d681ab054e35642ee852d031e00542c5819d01b607fa066c9df08961f5400d40c1812a264205dc1810339021651e845e80f3380c101407790ae195a01cc9e3064a373c6f082171ace13642e3869f007101be5f2805880d3380c2c640678f8625e2032c16500c337ec2434057849a2772023c21d008d01562438167050d013e08f8516809721f43a787b280931c34158403d8f5602ea019ccff08e1006e49783bf1405006630285728023004400c85bf07ed006600c804913c2021400d8079002225ac02589d5003627844d689d3016e00443e1804904421e944a380570032021401988ff13ba10e41b1804f0079012e4ea89d3016e1f0c11087a5128e015c4478801006623fc38489dd08720bf413f83630096105406a83170939012e1108197029e110c03084dd03de07c403385f700d208fc1e8404993aa006c4f089d9135a00640088085100200cc02588ff09a6223c07e80af10a1006e4ea89d30022278400c80850066200405b822713c611744058049009e2764032815b09aa12841fb807713ba0ffc12d864d003213dc4ec84d502b61cfc0428011086a0bf435283630742057c00087690c56102c25a808701d200ec1db86af0035013e4ee80850022278417780191002202c01986bb07ee170c32184f70f86223c39f84350d4a141403784dd01820bbc35d873f09ba123402a85c30f86223c40087690f3e1b9c05784b5026a18e448b804e8183104426580550ed200043cf83a10dce1c7c060406f911e200444582ef0b86190c3e1873f096e132c057805501a206343b4879f070a1b9c3848561122e20bc26640558c561cfc33484b512261b943f0404f8e6e133200cc01900dd00e615387d30089006601c89d3003202dc51b89d500931cfc02a40459b9e278c6f08325041100e600889d5007228b4024403980222754042803913c220042cf89e48073021400889e113c627543e182010e7e274c05b8019021a06540a880910442056c26a810b0aaa013c33a80cd13aa1cfc4478039015e063408f8125080e24c402240cd8ff607c40008533040e2a343b44019810a278400c801110020b044f288c5058a1da438e84fc80ab0704282404b8f9a1f2c17787b08033275400889e10462223c04289e113aa012c00c80550022) (q (ReplayFast.packedGroup 6 0x4640ce816502be0522032cdf700c905be3e2814902c905a66fe818282cf37f40b340699bfa01a20adcdfd090d055e6fd816682a737ec18f41499bf601a2091cdd51bc904866e98586823b380c23a41199c0605e208ace03031d0406701848081ff16ec0d640f786d606b2070c9ab0b8903462dd85c4818b16ec2e3402980521322061c4eb099102e627f893e815313fc6ad40a38a5a356a03ec38d046101de3c186a080d707bc1e540498092275a025c9310095017611781f4806715ac2d081f4804f03444f1805d13b21354019802713ba27444eb83990be224e44a9895680bb01744e840338066034427b849f004e278c4ee89d113ae276c3a0894f0b4e0a944918283077e01ac06880330946274427b89db13ba009c1ae89d711960a942d883cf0f821d044c380770c5e1b6404381a080d7115c0f686390cbd00ce4eb8033004e03444f189dd13a201ac4ec84d512a6255c1748939095901ae21589d0808b0aa43e9403d815218d2019c0d113a2009c17489d50746275c4ed878d16ea10ac62489d90e8231cc4f18b5d038e277427b84ed09e60d747018cff0066276c49784970a8e22c43e382568067130c1248325073228cc6188a75127207c42f48849098a174c2d88a29041e086c3b28d8f0a1208dc1bb89e11aca15ac68981f511a22f943eb8c3b18a201ac1e7862b006631246188c3b18a2373c4ec89d109b216142818993131e25dc4d585c5054e01143e98665007a271c08a819b07d900ce6a8801b06d6030c0dd81010d1e2fe4019406b93ba09241ae894f13a21d0419584e3077e0f1403587bd03fe146434389c5055d01664ef8995121501564eb858511060d9a013c9d10856009a029c0ff0241009e01389da80731854290403397ca30c46248b5d046a054c019402793c2275c4e889df018a278c06880390c9a276402a81d913ba274401389df044e1b6c4ea807d00a6353c01380d118e62d740e389df13a21d045f28059116a30c405c86fb14de07d41b58c491876314441c8b7509ee380c6e78d8f1a26136406185c7054e01143e98d650cc9014e06889d9004e00e402a89e30c9a07644ee89d113be089c36d839913aa01f41928dcf1b1e2d740e38c31017231cc26c8c491a9e37846b28be500b21bec45a8c3b14de31440fa836b00a6262c3528e03041a15d44e388f119fe007a029cd4f13b2034402a8c7316ba071c4ef803903b22f9402c88b5186202e437d8a6f03ea0dac6248c3b18a227744f18d65064a193436d8d8f13a216143a0822102b6136426a8de10ac2055c205871301c203444f1839909aa277c4ee89d100a61a941db84410006206c051817081c3380c1068575138e10744788119045a100c5ba40a38146095203ec9d113be089c2c28741094a20144c484ab0c261864412807b08821a6c1e7881b0ac605bc33a405593a2277c2c2874100aa26544ea86370db101564ea80d113c60e644e8802713be276401c82211396025430e86fd0b0a1d0426a894f00aa12c426580e108160f3c065825503121e7c03e84f70ace0fbc100893102d20f24293885b10b2217413389ff02ea1c243118123112e07440bb407d96ba071c4ec89e313a2009c4ef822701a200e411089cb012a18744ea805518621d042c2839909aa12c4265840b079e032c0c4879f0d4e2dd410781f1064a373c6c78d651a2613646248d4f1bc2277410986a51c062f943eb811d187608bc0fa8c5106d6083463980c280ab16143a089890db218ac1e780cb0312027403e4039804e344c4ef84d9189227646a780d11bc2278c4ee8b5d13a22fe40a789d70e72050c3a08585044e363c01c814914de254449c8c73186208bc0fa8b7518760dac0cc85750b8e03dc4ea8be5065e08d46e78325054e17746b286650fa61f146fd80550abe374c3c78d6f0066356207bc94f13a2277c11385850e82277440289890956169c30c866b091211044b18743046e20742b1893b108603da0a4c1b51a9e009c5ae814f17f2050c39c89d507462f9411a8243045e07d41b5803913a2277c1138d8f13ae16143a08d1309b203444f189d909aa31246f08c31065e373c192839904b2359420585c5054e17740a481530aea19943e987c51bf601542af8dd318e61e3c6b780331ab105260a48763039e226435941b593aa274401389df13ae1d0406888250b4e01ec038809d07dd01de4df80e68073009c5ae814f17f2275c6a78b5d038e03444e889df044e31cc45a81430ad607d41b584f71c06363c4a7858513aa2f941d18235004615d401c89d50bd6076c4978256807300e440285a71312184c03d884912460fbc10b86270e8624ac1818077097503162c287410bd6031201ccd131892353c4ef80391862099203bc26713fe2104421883680a327544ef892f132a08aa013c9d9004e275c4ea837b13a21d1c03b895112a6277413a80d113c613544e886130cd60ca40e0834d05e606d41b0805080ef009c4f189d913be03441cc828f09aa275c12c89dd06f609d44e880770f1602fc0f2407793be16144ea87470456148c498892b13fe17a2013c9d506f6277413a80d113c6276426a89df13a213cc52984ed061a275c1cc8253004e07942d980bf14520c5403b80510b2901de4e889df13ae16144ea8747081609544e889df13ae16144ea87470a4608ac498892b13fe1412013c9d113be) (ReplayFast.packedGroup 6 0x276c0088bf918e600644f280db1466092426183991862279c00d89df0032278c51989e50732036c3228a67077e04ea00dcd8f12721b2c4ea8be5107227846b283a30e42006c0d989d316ea29cc624821703a6011c361895f0c4a1a040908033002e05f407b8d6f02e60a1c3c7810f0245036e00c89e513c627744ef836d13b60ea451981a1010203bc21c81d904c61c5407686cb13aa01040418a0f11ba0c1a066c16b11e621fa043c9e50f86253c1d484d509ee27544ed873f0bf21d4c3ad84fd02521032037c9db146a277c4ee836d034211dc4ea401f8aa21a4c500401993b6004461889e319fe27846b2801901b6278c4f08d650032276c4a7832513ba277c1248de106da06842618399010e007c4ee89df06da068404384c313b60924533864514be0efc44e8a0312da0504004401f9b1e007c141800909ce138c4b68140803f276c008894f17f2277461889e713be09241b68d5119fe31cc36589d517ca1e1c4de81ab019a06cc624804713a62dd41c88dcf0b4e18942b580330d86257c5af801f002e076c091806e81b7036c6c78a351b9e2fe44f38d1318e627545f281130e4206cc5ba8391008e085c2b580330029036e4ed8a5f118a231c3b4872913a901be11d81988033276c0088bf913ba30c44f389df0492344c1b68d5119fe31cc4d78439072e09fc50c80a1008212744ea8be50d92044c1d1864f0e4207c40d98dcf1406274c5ba83911892011c3ea86c30376257c2b580330b4e23144638919003e005c0ed8b5f0ed20d5c11d8d6f08fa048c6c780db045200642b98287047201ba0f8c9dd13be0db40d0847708ad005646889e3064a378434080150b1607c200ac8d11aa2278c1928de10aea0052110c80513c101163e981910cc9005634080f703ba0a9c00a80450441042e4ef87d513ba139c1b187e707de042c0c9824f14620e6c066410f821e0e4a118c95b0972027a117c77f13ba09d4348803f034a256c2cc809e8077253c1338859007504d64f087a50fc6154416b899f026900ee2a5803b0fc908b611b888f11ad04de21c8249032a0e5c49487590e6222b42658639026d01462ed8050809f2784133866312de0714307899102560eba01dc0ad009d00be4ee803b005e0a720f0c9e307fe293a09ac309026905f6332828102f9067e3a7819e81fb278c22d8277072e10e4124829901fa132c0f0422b93c613541cc877f150a00fa110c9e31bc20c9405d41dd92ba07720f8c67302f205f40f8421d91e20a2439e86be803b00743c74013802608fc29240b18b8617043c180b0831310140c4405780ae286a10dc4c30e6229e41d241af90021f0c100837d07c103fe6b78dcf01ee06bc15380fe842f31245fc8be50376257c20e42118b2e01f20f6c86b0ae50786071803e83bb05e422a81dc807f1dfc01f413393c60c946f0837102660a9c05d87d31aca19920eec23b03e107462e085c3038906fe3138188836b19cc0da80b88377041c5fc89d517ca0e8c4af84248303279440682f882d304ac2be40179a2610743408016824327a43128d1309be1884468857512ba1cb448240fb8e0627a412140d793ca278401388b90a190126024885080ab009c329894913c202ac325875d01f601540ee406f837a0484037405993be161405f84db0f160162030c1bb00c100760548d6e802f00dc22a801d002e035a091ccff03d902a662489d907d202cc054406f824617840b4806f0339058622a84fb006d007e2b5801e811b353c01b8d6f02c101be0c0815b1bee01bc0e5406583c6019200fc575011a007a037c15f1b9d002e005806f11b5066e1e188da811f0dcc04740799a9e00dc6b781af02c21f4c31f8078833308a40cc417d8cca08ec26c819a82ef028c11d8d6f11dd05ce3e9817682c3353c0e840cb8196275a04cc891013102c60df8a6c80ab27444ef857b004e0e344d685850e8227740f086a9073210040b0817d0b22099c0b9836f016218e41ea84cb00aa10ea0fec9df10b207f2079c0f31299032e4ed89d104221f1c06589d48423276c01389d1042216c41c683ef037e2752109c02713a217ac1bc84da8423276c4e8874109f9083e45d83ee841b26cc51282c880ab1584385805480a7014c07986a284130afc1e74177848205da0ffc88f0b5d07d668980d119fe1a020d6cd1308b206b20f8c2a70fa602ea0f7c7c5023205240b2819c8243377c0908325023d06466248191035907b605989e881c30344070868105ba0b7c1f688be82ab055409a41db81ee0dc44f4802282ef05dc0ed41e7869e15320edcdcf00d103fe3e98068818b031445080fe8393251c0ed41bb847206ea05dc7c5039202ea0f2c1e513bd00e601c89d083cb09a4133852e83b708dc108889b079d00e629d80f30d3200e20e8c1db0192049a034c1bd03f60464034819c806f344c01b41159b9e074205dc115029202ea0edcd4f13be1e3c1e081279a26049a0e8c1bd03f604640f3806982ca052403483251bbe19520e7c16506e220840a441c7873209620ddc1211bed06d600e8017149906663e9824d0f8a19546fb8198804f275c01389d30e4e27420ccc5e100d206620d6ccff017102a667f80a880f3090403c419b9aa211520ccc11d020206720c7c101023a079a032c65500c9060e6fb815a82f3359407f40798bc201e20b7c6650fa605ba0bbc63f0bc2)))) (q (q (ReplayFast.packedGroup 6 0x2dd46e7856b0d8623941ca8217064a1c0c68989e11aca025c1a2868109b219f448985a701a207840e98b5f054e1b8423e81910272199405181448027175c33840018026000400c89db13c202644008a2d0f86223c10288790eae21f443d89d50f8627841008185035d004e4f080b513a600044ee80d50026007a006c73f057a00ca002c0050019007e4ed89d50e7e0004269854b111e1f0c00c880101aa051c4ee801f04fa0a1421885f70069007e4ed800113aa0af4017873f0f86134c2a58555111e277400c880101aa051c05a89d3003e00cc27b80358f4a252452382950cce17640aa891303a500ce27e82930bed007e01a80050a3900064ee800104ea007c0008033008d013616182c70b11011e4ed89d50e7e27942a289dd0bd214cc0e086e906c6069443b8231045500de0e0884c80670064000801f13c220044ed89e31312038c4ea802b0bd21ca404b81c107321ba443b822e803f278405a89d313ba000400f801313c9007e4ea80b513a60064400800113ba00ac04b801389ee119a000c9e113c6276c0098011064a2fe405a8b750336041c4e986c31a2637840008d4f003233fc63984d9044e2d7c4f6801f0a5230c42b5803311a22d7c3228dcf016a2dd467f8c7313aa2f941118721001e0d3c0d680371892031434f8123045215dc2ee889503dd007e52f802b13a9004e4f0801919fe276c53f8c7300222fe45f281b313aa0e8c5398721028615ac3818d1311a200046a789e3003e011c5ba82170aea1a0406289d30d86312439f8de109b2089c5af8223006e1a7c0268dcf064a08a461885dd024615dc44a87c502ae06740b28013030501363e1894f0bd617e4459876909f9011e4ed873f0ec616fc10c401f93b6006440689d50e521d6c2e088130032275400089e1101a276c0158743129e1f0c4a0804b13ba10e439485c10bd21d94424875b0e7e2624181899910f609bc13f809d027e092c24e81bf0399004e32a81e31aca15ca000c01313b600044ea873f016214ca000c9d5003e27944ee800113c608f44ed80b513a609cc1b6873f0bd213f40e086e900dd007e00c801f028e278200fc0191312278402380130002007c4ea404785e200ac4ea401f93c6276c4ee836d049217a4394802b00ce07042e086e90a8a0e6426180a500ad004e4ed89d50e7e004c4e987630b7e0862009c9db13aa000400c801f0e7e004c4f2827313ba09dc2f484fd03821ba401789dd06da10e410d401f93b600044f1845b13ba09dc1b6801913aa1ca42f481c10dd203f4115811a8003276c4ea8001003e28b4455401f8002276c4ea873f00320134009c025030100064ed89d513ba1cfc1b689e30002011c00089dd08721d644f183970492276c4ea87210e7e0db400c80b513a602044ed89d5016a274c00089dd08721d644f1839704921c8439f836d00321ca44c485e90eb6038c2e081c101ca020c26188f904e613dc1e3884f089207642fb82630026007c03a408193ca28cc04184d5098623e413981d90bee213c28284b504c615bc03a81c1003d011e52f80b50766299c1df802b13ca135420483310a0a07041a1833b0fba03b2015c9db03a21ca200fc3e70e25000632289e3010e275431b8019132a276c39f89dd06da183439486ab14f62034424875b0a0a274c2e0816d140a1d9427b8273065e12d4418817f033e092421c83c714d607642fb8263030e00044a788f70f4e007c05e8754803300ac00c89dd04ea240c4e9823313a900ae01589db13aa1cfc02380b10a65011e05a89d313be011c4f28273003227741b689e3047a03bc037c5451466091c0ec85f704f21b7a033c9db0bd21ca444480f90d2a0e0c3dc404793b600ac4ea87290eb617040e28a5e8057276c00c89df0056069c4e987630bd22752015c02b13c100be4ed8379008d00ae4ea89db13ba1cfc17289df06da006413b802b005e27944e98273049210e407789010d92086a023c66f0b8222aa017c9df13ba1c8c40b8249087203742fd8a028057278400c89df005e27744ef836d003200ac4f289e30752135422d89dd04ee277c124892901de00fa017c1a713a6276c3b185e913a900ae4ea89dd13be00644ed84b30e7e17a433581c1109a01bc07e4019803227744ef836d0142019c4f28249098606dc04080ef01b600ac4ed801117f2277c0508be5036627541d18a7313ba30c44f38c730e42011c0198c49003200bc03389e505061b2c1b680db01de020410d83bf03a60af43e08d8f1aa233fc6b289bd04da26c44e98b7516be0dcc36181210246005c12680fe805727844aa89dd06da14dc4d9820d0c3e086c0448337068200aa06dc2510dad019e4ed88b9144a1f1c4ea89e105ae1cfc012812c805f028400c89dd13be0db40338a5b0c8a299c3e183b313ca0efc12484c3036e03bc044802f11fe2782050c9df13ba02844f280cd13ba277c1b680a113ca03bc04081b7034200644f084c3073e277421c824906da1e9444789d501ee276c1bc873f0106283c29988e30b82036a07bc21b01120a0c017831c81b707fc30484cc8143276c00c895513ba277c1b680db01ee26bc02089d505ae1cfc394897113c2028409a80eb025e05a419640f7819a277206dc01913be276c4aa89af0082275439f872912e221dc4388134803727942318440803337844f18d1313ba277c1b68d5119fe) (q (ReplayFast.packedGroup 6 0x353c67f89db14fe31cc0088bf917ca06cc4ea83a314e6236c5ba895f018615ac3818d651382294c6c7873f004a1c844f18de11892085c19281bb06e219943e982410bba007c6e787c50052274c00a800f003e276c4ea873f002200946f089e3064a00044f084d905d2353c67f8a7f18e62fe45f281b3074629cc46d8b7512be030c2b587031aca2704390821706e219946c787d304821774361809d00622d7c41280708063353c0d98a7311b6257c061856b19fe0dc433287d31b9e1f1462489d913ba11f40468655030637dc0a9819d08e608e42b98c31024500a60a4818f1bee19543c78d6f1862005a00fc9db13c22754364892f0bd6007c3ec400f802a00a40188dcf13b600445fc80010222088c6898cff18e62f940d989d5074629cc46d8b7512be030c2b588d1001e1a0405c8a7f0e0603145af87211892276402582f713a61b0c39f833f05d20cd44f08d651a9e136433281e7045200246b7803309a615544f087a50f86276c4a785330a0a1e0c2fa894113fe0c2a019c9e31bc20c943e285dd1862055c059819d0ae60192018c9db13aa1f0c39f894f037222cc458876909f900a64ed800113aa277400a872113b2012c3e1873f129e070c17384a9092a193c4c4802b109204c40e087650b8202944a082f713ba0d8c1748335067a21bc4f087dd06fa0e1c03f402393b61b244ea873f00a1007e4ed873f0bd213f434580d91146062200acd1319fe31cc4ed801117f22f940d989d5074629cc46d8b7512be030c2b588d113ba29fc381873f0002277c6a8836d05da007c4e48dcf0e42312410b81bb06e21a040bc801513be344c67f8c7313b600445fc8be5036627541d18a7311b62dd44af80c30ad623446a8801f13ca1c8410b837114fe1c0c34081790e7e0b9c3b2884900020bb44e48dcf129e1f0c01585cd101e25042748223126226040f38977047604e41148577004500566c782eb054e27846b2840f13c6378400a832504fe26bc09b8041186225c400b817d1ade1f4c3e2811f0caa1e3c0428126804727846b280d5095e05dc2b989e31bc2078c1928124803f277c1748000803b17a44b480368037031c05689d3021a213408281c103d5002644a8d651add000e6248cff1862005a000c00113b21c844ea400193b600444ee800106c6002413a88e513a61d8c001801f040a16e42de838d0412296200cc9db00221d8c10285b90b7a0e341048a588013276c008801f0006002415f89db0ec608140a685b9041d002600489d513b61cfc27e400993ba000c01889db0032006c4f28009032617f445d84db16be276c0088bf913da0a0c00f85471b9e000c000801900362dd40cd810713a61b0c6898d8f14fe33fc63989d517ca0e8c3908029004615ac07d83450d02064406282a7003a13644f0401d9aca2fe40cd8be5005215ac67f834513aa344c34081910746373c33287d300d230c400e40318002274c05b89dd0032007c001836306a208dc4f087a513b602ac4ea873f057a00c4403812b10920ad415988570cae074c01d4031879e022a00dc14713c1000e00089dd13aa25a44e9803113b60044639801f000627544b48b750e42085c67f8bf917ca06cc1d18a73028615ac1a28a7f0e06278c00c832513a61b0c6f080011b1e344c340801a806309d4481401b93ca046c6e7896916ea1c844c48c7313c2359426c82f103ea169c1538b5f008a02ea001c00313b6275439f84fc8007000c08989d48027085431d874a8007007c4ed801113ba00044e988731a262fe45ba819b020e02fc6f089e31b1e006453f8cff18e627545f283a312be030c2b5870311a2006c27684f30e42312410b868100060a0c49c80090656151c10089311b9e0c940198a331862353c26f857502c2031415385dd023206740b281490f8a1f4c34f84d913c1000e67f89dd0002274c4398d1313b600446398b7513aa006400f89e3017e006c39082170d0231240dd84f309da2fe40cd810717ca257c1d180c30ad6234453f87031bc2363c4f08d6509b2038401a89dd0002274c4398d1319fe31cc4ed801117f22dd40cd810717ca257c4ea83a3018615ac468801906c6278426c801f13c602fc00d8721189206ec53f870309da13cc6b280e106a20ddc11b82170e7e253c36184d51bc2363c53d817b0bd212942488dcf03820c9415385dd0006276c53d8dcf18e600445fc819b020e257c1d180c30ad633fc4ee82491a9e15d433287d30f8a0524080819d023a37dc32a808d08fa004c5af400380620efc528832b03a603ac02780030cb21edc31c815d07aa010c1db4035806a27544ed8547113e17ac0758188806b373c19282a70bba30c408c84df033a06d40b7403393b61cfc4a7866305ce19dc0e089e113fe0304039403180620b6c01e83da8037276c39f894f09aa0d8c1a5848900362994004823713c2198c48f82e70f0e19dc1008931038227fc4f98072803f000400c89dd003e00cc01a801f13ba0064000803309ee082c25e89d2806b279401a84bd13a500d6399820a806709fc1b180bf069613dc4f282210759007e00f84bd13a602dc019401f8002277413f8363017e0d2c00f403393ba00041b1827f0696007e00c800109ee27944c489db084e10b40088de113c6277413f83631b1e29fc67f8bf918e627545f283a30e7e1e1c4b4811b036629cc624814313a6) (ReplayFast.packedGroup 6 0x1c840008439000609dc1b182f7073e003c15e80b5005e274c002800d04d6002426e848b0026276c00880b513a6000419f833505ee003c4a48003032a006c086884d020a07042aa820510e20972009c06b00fe04f40a5824b07aa01dc0368205038207e404a83fc8013005c6ef801509b233fc4ed89dd14fe31cc0088bf917ca06cc4ea83a314e61c840a1856b0e0600046b282e91a9e2704007802f1b9e02d45ba821706e21994114800305a6004c22a80090f8a17846b7839f0e7e009452989d3000a0034267826b0d860cfc19a843904ee027c1b1821d0d220bdc62482bd0962096425f8c310046276c05a89d3001e000c4ee8091109a045c02f8225059a081400e849c804701ac27c813d0296055c0f9819d00da05941e881830496195435b81ed03c5007e439811313a500761258076802f00544ed89dd13aa1c84000800f005e02d40018a5313a60014006826b087209dc04f869105ee13540ac81c703e61abc39089db057a1cfc2f485330352070403b887100e620bc3c4401580020ba44ef400f802a003c4f0401593b21c844ea400f803a000c4ed800f0002279438089c9002a1a444ee82751b1e373c4f18a7f19fe004463989d517ca25a4390801707222dd410b83b7028615ac381801f043e202c26c84dd007e1dfc52181a5048a09c409982fb1a9d007e4ed801118e6003c4f289d512d22dd4390821719fe2fe45f283a30722050c2b5834513ba29fc38189d30d86312400e80151b1e278c000870113920c946e78de100060b4c4ef8d51049207741a7847d16be169c03d810a803b000c007800113ca1c0434889dd13c60e5c00e801713a900764f1845b007e0edc155867c802f276c001873f0cd6007200ac9e1001e00544ec801713aa276c007800113ca1c044e4800313ba1cfc015866b0582007407e89de802f27944ea802b14bd00562f3851f01d1004e4ed834f0222088a007c00f13a625a44ea400f802627740008a53000622143e1894f016a02dc1bd827513c613540078a6713660efc2a2809f034a096c048809302120134135401393b21c844ea400f93ba278c00189d508b602dc13a8363003a08aa001c00312d22752001c9e1002a13646b289db0006279400a89d50236373c00880010e02025c0158d8f17ca274c3618bf90e4231241d18b7518e6169c5af847d1a2633fc0d98a7311b6257c061856b11a2085c34080b914fe1c0c06282a7075a278c1928de10cca1f4c3e2811f0caa1e3c6b78c310151000e00a8cff13b629fc639801117f22f940d989d5074629cc46d8b7512be030c2b5870300020bdc0078d8f14a60ba44f08d651a9e13644e0801f0026373c1538017000227844e980b714a6005417b89d513ba276c008822d000600dc0018001001e27844ee89d3016e294c116801509b20ba46a78cff13b629fc639801117f22f940d989d5074629cc46d8b7512be030c2b587031aca27046c780131b9e0a9c00f82f70d861cfc618808f006a312401184df006223f45af89d513b60af44a788cb0362039c2d8838d0f821a0c26b87728047003c6c780150002278426c8d6505d2353c63989db00222fe45f281b313aa0e8c53988db16ea257c061856b19fe085c1b886650fa6000c4ee8a7f0e0627040098dcf054e007c689808d037a07ec01480150002003c4f084d905d2353c67f89db13ba29fc639801117f22f940d989d5074629cc46d8b7512be030c2b587031aca27046c780131b9e0a9c10b83710cca1f4c04681bd03f6007c68983250046003c00f8c7313b600445fc8be513aa0e8c5ba89d30d86363c00082e91aca00544f084d90026373c6a78cff14fe06cc53988db12be030c2b5870313820a9c0018c49042e00c45af80ab05ee349c694858b0c521ff4019402382ae04e4011819c806f27640fb85f303be197200bcdcf13c213646b28bf917ca06cc4ea83a314e6236c4af80c30ad600dc15e87a5002e077c1ac864b135a09ec1338211071d005e4ea83a317f22f940d98a7312be236c061856b1892085c0dd83710cca1f4c08a878f1ade30c400b403793c6378419285dd1862046404781cf033900d64f081df135a0122019c585119621242eb816302e100c66a781b314e6236c4af80c30ad633fc1b886650fa6344c4ee847d011a06f40fd8029064a055c618819d0166008a014cddf0caa059c0ce81650306056c6f88df30396243c20d83e50471008e0b2857300c1000e61880150002003c4f084d905d2353c67f89db13ba29fc639801117f22f940d989d5074629cc46d8b7512be030c2b587031aca27046c780131b9e0a9c4f183251bc217744e980b714a608b400f82f70d861cfc689808f06e61a041b886650fa61f140ab819d02ca060c32a878f011a35bc23f800308aa2d7c0ef810306b2197444585ef0ba2099c31685308027007c00a8001001e278426c82e91a9e33fc4ed8a7f18e600445fc8be5036627541d18a7311b62dd44af80c30ad61c0c6b289c114a6363c17b89d30d861cfc0af86c9125e18dc31980230cb22d7c0098029114e0af420289208053353c0d98a7311b6257c061856b19fe25ec1b889dd1bc201e4618847e802727841338041132a02dc4ee83630872235c13f822d01be0854150824b0b06075c0098355031a183c07a80f101a6278c44584dd077612d200fc0150002003c4f084d905d2))) (q (ReplayFast.packedGroup 5 0x16c4008801513b226b43d881a3015e200c0e4401593a2004c00680bf001e277c06589dd000a09fc4b18011088216cc3a0858513c2262c0b88a8f040d004e00789df13c2032c01384f713ca267c10f4009801e277c06b800913c2004c4ed89d1001a16c40f480cb13ba001413f8c73004e097c05f8d65046e1e040054009801a27444ed85b1004e278400981e918e6097c6b2800905ee002a004c00f13be00344f080030026276c00289d1017e032c4ee827f002216c40f489d9073e009c4aa85b30e8216143d2844112c600244c580f304ce081c4ea400b801e277c00689e10006084c6e780051b1e13646a78b5d17f2002c0a781430ad601744e082a7189227644e885ad16ea16cc2d8802713aa2f9410b83a3057a00c403e8b8b08de173c4e2401393b6001c11b80270006032c1cf894713a200342d885b3071a19243a0800f13be16144f087a50fc624541e7865113b2004c4c5840b13a9001e065839f000a2774008800f13be274400680bf04fe27840138349069a169417982f5000e092c14d836f11520a42009c19313a21d0400880cb05e60bd414889d511f60a2a008c9d1001a274c2d689da801f274400689e10196009c4ee800f13ca267c008843913b616c42d982ad025a142c0678639014d004601389e1001e27944e8800d13b616c42d982ad00b604b2007c00d017e001406589dd09ee0542006c9db13a21d04299400981960e7c4e884f71316191a002c5cd13a1000e4ed8003000a274406584f713ba09dc007882d05e600341cf800913be1e344e9837b017e1e0418a834d087216144f08011019202b40ca85630b020794265824b052e001c03186d300420a8a008c0050006032c00489e113be13dc4ee8a2f13aa27443c689d306f609dc00780bf0f020c5401387410b0a252415e84db03fa05d400889e1004e003c4e889d50006001400489df019613dc4ee8a2f0e821e344e9837b04ee02fc39089d9057a136c3d185b10b660e344a487810872065c4e281d503a6114c47d81c1122a155404d85590e2e04140c5824b005900460c68967007214ec029892b126214fc3b28260801f27443a084fc801b27444ee80cb04ee000c27b8009004e0de4006874109f9003641685ad05ee274c1bd80588013032c001800513ba0ba4066400593a216d453a400393b62744001872713a5000e00189e513a21d0401389e1133e277445c80d5107e19ac101400393ca009c4f0814713bd0006000800f000a000c4ec872113a900164f28701081e2782001c9e1001e000c4ee8005001227544ed800f000a1cfc05884fc801321cc00c89d2800b277400189d5003e00544ed89dd13aa) (q (ReplayFast.packedGroup 2 0x97c003821300aa000c17b800a8007276c0098009001a009c0038003001e277c4f0821300aa27644ee80cb12aa27443a083a90b0a02fc002827f0f4a0d244b1823701e600544ea400793c2009c00187a513a21d04065801300120ea44ee89d5128e003c4ef8585000e08dc00680bf04fe1a944b180f30b66) (ReplayFast.packedGroup 0 0x13ae000400789df01ae00346b2800f13be278401389db18e6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400080000009000000484000000000000000020084000000410100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400080000009000000484000000000000000020084000000410100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleBLeaf.s0 := TripleBLeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400080000009000000484000000000000000020084000000410100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 52, 58, 86, 91, 101, 170, 175, 178, 204, 207, 235, 250] 0x400080000009000000484000000000000000020084000000410100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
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
    exact (j5.mp hpred)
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
    exact (j3.mp hpred)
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 85 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 89 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j8.mp hpred)
