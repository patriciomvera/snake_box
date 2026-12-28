import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x19631c61883)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1da39471865)) (.fork (leaf 0x1ba2844e81d) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ae35469893)) (.fork (leaf 0x15224444809) (leaf 0x12a824))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x2023fc78881)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x19a3144684d)) (.fork (leaf 0xee1d439833) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1b235c4c859)) (.fork (leaf 0x1aa2644a893) (leaf 0x107607262))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xea1942a845)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x19231c62889)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x11f80e))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ee39c71867)) (.fork (leaf 0x1822844f899) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ea3544a855)) (.fork (leaf 0x19e27c4788b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x12222408809)) (.fork (leaf 0x1762d4598a3) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1be33c4784f)) (.fork (leaf 0xf21dc39837) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1762bc558a3) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1422644a889) (leaf 0x13583a))) (.fork (.fork (leaf 0xe619431843) (leaf 0x1f636c5d89b)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ca354668c5)) (.fork (leaf 0x1d21a432849) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x10a13f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1be27c4b88f) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1aa34c62855)) (.fork (leaf 0x15a2744888d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x6704e)) (.fork (leaf 0x1822c457891) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1be3446784f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1de39c5786f)) (.fork (leaf 0x1622a453889) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x16e2644b893) (leaf 0x10d613424))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x2023c440871)) (.fork (leaf 0x1722dc4c839) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1b633c658c3)) (.fork (leaf 0xde1ac3384f) (leaf 0x121892))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1d239c728a9)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1be35c63857)) (.fork (leaf 0x16224447889) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x13a26c0e81b)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1a233c64851)) (.fork (leaf 0x1f61ec3986b) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x112a23)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x2023846f8d1)) (.fork (leaf 0x17627c4d893) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x1a233c668cb)) (leaf 0x17e2ec5783f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 61 [57, 53, 125] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1aa334628c3)) (.fork (leaf 0xf21a433849) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1d239462865)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1b635c69853)) (.fork (leaf 0x15623c45883) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x7)) (.fork (leaf 0x1622bc568a9) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe618c29833) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1da3345686d)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1b23544c859)) (.fork (leaf 0x1aa2d44e895) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xea1cc2a853)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1d234464889)) (.fork (leaf 0x1da1b43584d) (leaf 0x120810))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1822844e899) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1b235c69897)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x7a0d40e815)) (.fork (leaf 0x17a2e45a895) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xfe1dc2b837) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1da2f4568ab) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x17627c4e89b) (leaf 0x11562326a))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x17e2ec578ab)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1ae33c648c7)) (.fork (leaf 0xf61bc3584b) (leaf 0x11e80c))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ea3646a855)) (.fork (leaf 0x10f18d) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x2402803004003004)) (.fork (leaf 0x1e22c456891) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x19e32c4784f)) (.fork (leaf 0xea1cc2a835) (leaf 0x12681c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1d22e454889) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x16e27c4b817) (leaf 0x110619268))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1da344668c5)) (.fork (leaf 0xde19c2782f) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1d239c54869)) (.fork (leaf 0x1c62cc51883) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1b235c6a859)) (.fork (leaf 0x12e25449883) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xde1ac1782b)) (.fork (leaf 0x16e2cc4b837) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1a233464851)) (.fork (leaf 0x2022043c861) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1de2fc588af) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ce394718c3)) (.fork (leaf 0x1422744d895) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xb0d5a2b2)) (leaf 0x2023045e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(prev h 0 2 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1d21a433865) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ca38c628a5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1b635469853)) (.fork (leaf 0x1922a444809) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1a61cc2a853) (leaf 0x2023e478881)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xee1cc31833) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1da394668ad)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1aa25449815) (leaf 0x10960b414))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xda1ac2684b)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1a232462889)) (.fork (leaf 0xfa1b435865) (leaf 0xc758723e))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1c22844f891) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x15e27c4780f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xba1340e80d)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xee1cc33857) (leaf 0x12789e))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1181f5)) (.fork (leaf 0x17a2c4568ab) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1b22844c889) (leaf 0x11462126a))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x1de39c578a7)) (leaf 0x1fa2f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 105] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(bitC h 57 1 5 (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x388350660c818a30842044)) (.fork (leaf 0xde1b435863) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1d239c718c7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x15a2744680d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x7506a)) (.fork (leaf 0x1e22c4568a9) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x19e32c6388f)) (.fork (leaf 0xfa1d439835) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x2023c4778b1)) (.fork (leaf 0x1722a452889) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x16e27c4b893) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x19a32c6288d)) (.fork (leaf 0xfe1bc3582f) (leaf 0xced96242))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1f23a4738c9)) (.fork (leaf 0x16629451883) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1a224446889) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xea1941a825)) (.fork (leaf 0x1ee2e45b897) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1e234467851)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x2023846c8a1)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1ee3cc6b8d3)) (leaf 0x17e2dc5783f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1aa334648c5)) (.fork (leaf 0x1d21a433829) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1be2844f88f) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b235469895)) (.fork (leaf 0x19a2444688b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x5602c)) (.fork (leaf 0x1622bc56831) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1a233c6388f)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x10e195) (leaf 0x10c611266))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xda1ac32863)) (.fork (leaf 0x1822e45b839) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1b633c668cb)) (.fork (leaf 0xe21bc35867) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1c22844e891) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ee35c698c7)) (.fork (leaf 0x11218f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x7e0dc0f817)) (.fork (leaf 0x16a2944a835) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1a233c66891)) (.fork (leaf 0x1021e43b859) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x17a2c45688d) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1762744d88b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x1ba354668c5)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ce33c638c3)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x14227c4e891) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ea3746a895)) (.fork (leaf 0x15e27c4888f) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x11620c05803)) (.fork (leaf 0x1161b1) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1de33c6384f)) (.fork (leaf 0x1ea1d432855) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1f23d4728b5)) (.fork (leaf 0x15e2b45588b) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1ba3546689d)) (.fork (leaf 0x13225c4a889) (leaf 0x11161b268))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x17e2dc4f897)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1da3446688d)) (.fork (leaf 0x1021c434851) (leaf 0xd259d338))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1f23a472869)) (.fork (leaf 0x16a2b4528a3) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f23646b8c9)) (.fork (leaf 0x16625c49883) (leaf 0x105e04262))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1722dc1c837)) (.fork (leaf 0x17e2dc4b837) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1e234466851)) (.fork (leaf 0x18622c41803) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x110a1f)) (.fork (leaf 0x1de2bc5588f) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x1e639c718c3)) (.fork (leaf 0x1ba2844e895) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0xb2d5e2ba)) (leaf 0x18e31461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(bitC h 23 1 4 (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(prev h 0 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1c632c61883)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ea394718a5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x15226444809) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xe615429843) (leaf 0x2023f478881)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ba3344684d)) (.fork (leaf 0xea1cc31833) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1c23646a899)) (.fork (leaf 0x1aa2744a893) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xde19c27847)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1b232463889)) (.fork (leaf 0xe21b435865) (leaf 0xc658523e))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1ce38c63867)) (.fork (leaf 0x14227c4c821) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x19e2bc4788b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x15222414809)) (.fork (leaf 0x1762dc598a3) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfe1dc39857) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x3e83f07c0f51e43905a074)) (.fork (leaf 0x1762bc5582b) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1b22644a889) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x1ea3945a8a5)) (leaf 0x1fa2f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(low h 122 [121, 124, 126, 114, 90, 58] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ca33462845)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x17e27c4b81f) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ea35469855)) (.fork (leaf 0x19a2b44888d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x72064)) (.fork (leaf 0x1622bc48831) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1de3446784f)) (.fork (leaf 0xf21d439855) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1de33c5786f)) (.fork (leaf 0x1d22a453889) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1ae27c4c897) (leaf 0x10de14426))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x2023f44087d)) (.fork (leaf 0x1822e45a8a9) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1b633c6584b)) (.fork (leaf 0x1de1bc35867) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1e23a4738a9)) (.fork (leaf 0x14e29451883) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1be35c4b857)) (.fork (leaf 0x14224446889) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1422741081d)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1c234467851)) (.fork (leaf 0x104a07) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x2023e47a8b9)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x2023846e8d9)) (.fork (leaf 0x17627c4d88b) (leaf 0x13783e))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1b235c6a8d3)) (leaf 0x17e2ec4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ca354628c3)) (.fork (leaf 0x1d21e434867) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ea39462865)) (.fork (leaf 0x14227c4b88f) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1b2354698c5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x4e01c)) (.fork (leaf 0x1622bc56891) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1a233c6588f)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1e23bc738af)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1f63746d8d3)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x1b23542c855)) (.fork (leaf 0x1822e45b8a9) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x10316d) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x105145) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1422744c821) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1be3646b857)) (.fork (leaf 0x10d18f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x13a2540e815)) (.fork (leaf 0x1ea2e45a895) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1c2344678cd)) (.fork (leaf 0x1ee1dc33857) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17a2c4568a5) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1be35c6789f)) (.fork (leaf 0x1762744d893) (leaf 0x13683c))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x17e2ec5b8b3)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(bitC h 53 0 1 (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ce35c648c7)) (.fork (leaf 0xf61ac2582b) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1d239c638a7)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ba35462895)) (.fork (leaf 0x15e2444788b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1e22c456831) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1be33c6384f)) (.fork (leaf 0xfa1d42a835) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x15e2b4558a3) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ba36c6685d)) (.fork (leaf 0x10d197) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x17a2d44e895)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1da374688cd)) (.fork (leaf 0x1021c436869) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1e23a472869)) (.fork (leaf 0x15a2a4528a3) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1c23646b899)) (.fork (leaf 0x1a625449883) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xea1cc1a833)) (.fork (leaf 0x17e2dc53897) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1c234466851)) (.fork (leaf 0x12622c41803) (leaf 0x1298a2))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1622bc4782f) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ce39471863)) (.fork (leaf 0x1ba2744d895) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xb1d5c2b6)) (leaf 0x202304588a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(prev h 0 4 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1aa324628c3)) (.fork (leaf 0xe21a433829) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1da3a4728c5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x13623445883) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x5)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xf61cc31833) (leaf 0x124818))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1da3945686d)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1f23646a899)) (.fork (leaf 0x1aa2744c895) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1a233c2884f)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1d232462889)) (.fork (leaf 0x1da1b435865) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1822844f821) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x19e2bc4780f) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1e62dc598a3) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xee1cc2b837) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1f23dc738d7)) (.fork (leaf 0x17a2b4558a5) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x13e2744d893) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x1622bc568ab)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x19e324638c3)) (.fork (leaf 0xde1ac3184b) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1de3a4738a7)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1b235462895)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x2102202402803004)) (.fork (leaf 0x1822c456891) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1de33c6588f)) (.fork (leaf 0xea1cc32835) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1f63d479873)) (.fork (leaf 0x1722c454889) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x1da3345688d)) (.fork (leaf 0x1f22e45a899) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1da3346584d)) (.fork (leaf 0x1de1bc3584f) (leaf 0x122814))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1f23a473869)) (.fork (leaf 0x15629c51883) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1a228448889) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xde19c17827)) (.fork (leaf 0x16e2cc53897) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1c2344668c9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1fe3ec798db)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1b62ec4d893) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x1d239c728e3)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x19a32462845)) (.fork (leaf 0xf21a432829) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x17e2844f81f) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x19a2744688b) (leaf 0x12c828))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x5d03a)) (.fork (leaf 0x1e22c4578a9) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1de37c688cf)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12589a))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1de39c678af)) (.fork (leaf 0x1ce2dc53827) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1f636c698cb)) (.fork (leaf 0x117195) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xee1cc33863)) (.fork (leaf 0x1722dc54839) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1b6334658c3)) (.fork (leaf 0xe21bc3582f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1822844e821) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ae34c63857)) (.fork (leaf 0x12223c46889) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x13e25c0f817)) (.fork (leaf 0x1722dc59897) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1c2344678c9)) (.fork (leaf 0xfa1ec3986b) (leaf 0x128820))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1ee39c5b877)) (.fork (leaf 0x17a2b45288d) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x116a2b)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x1ea3946a8c5)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 91 [92, 89, 75] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ce35c678c7)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xc4581300))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1de39c71867)) (.fork (leaf 0x1c22844f89d) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ba3544a855)) (.fork (leaf 0x19e2bc4888f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x14620c11803)) (.fork (leaf 0x16e2d4598a3) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1de37c6788f)) (.fork (leaf 0xf21dc39867) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1762b45588b) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1722644b889) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xd619431823) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1822f45d89d) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1a23344684d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x123816))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1d239454869)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1f23646b899)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x106605262))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xba15426845)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x18628c41803) (leaf 0xeadce252))) (.fork (.fork (leaf 0x104151) (leaf 0x2023fc7d8df)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1422744681d) (leaf 0x11f637270))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x11a804)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1a632c61883)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xb5563234))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ea394718c5)) (.fork (leaf 0x17a2744a81d) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1b6354698c3)) (.fork (leaf 0x19224444809) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x2023fc60881)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1da3746684d)) (.fork (leaf 0xea1cc31853) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1c23646a8c9)) (.fork (leaf 0x16a2744a893) (leaf 0x1328b4))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xbe15c27847)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1a232463889)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11f88e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1c22844f899) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x13e23c4580f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x1322240c809)) (.fork (leaf 0x1762d459893) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1de33c4784f)) (.fork (leaf 0xfe1dc39867) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x3e83f07c0f51e43505a074)) (.fork (leaf 0x1762bc5588b) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1722644a889) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xe619431823) (leaf 0x1da394568a5)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(low h 122 [121, 124, 126, 106, 90, 58] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1aa33462845)) (.fork (leaf 0x1d21a432829) (leaf 0x11d80a))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x13e25c4781f) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ea35469895)) (.fork (leaf 0x19a2744888d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x6a054)) (.fork (leaf 0x1e22c457891) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1de3446788f)) (.fork (leaf 0xf21d439865) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1722a453889) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1c23746d8d5)) (.fork (leaf 0x16e27c4c897) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x2023e440879)) (.fork (leaf 0x1f22e45b839) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1b633c6588b)) (.fork (leaf 0xde1ac3382f) (leaf 0xcd593242))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1d239c72869)) (.fork (leaf 0x10e1a1) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1a224447889) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17e2e45b897) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1c234467891)) (.fork (leaf 0x102a03) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xc214427811) (leaf 0x2023e47a8d9)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x2023846f8a1)) (.fork (leaf 0x1b627c4d893) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1be36c678cb)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ca334628c3)) (.fork (leaf 0xf21a433829) (leaf 0xb956b236))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1da39452865)) (.fork (leaf 0x14227c4d897) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e636c69893)) (.fork (leaf 0x19623c45883) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x87)) (.fork (leaf 0x1822c4578ad) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1e61cc31833) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1e23bc738cf)) (.fork (leaf 0x16e2bc538a3) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1f637c6e8db)) (.fork (leaf 0x1aa2744a815) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xee1cc2b853)) (.fork (leaf 0x1722dc5a839) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1d236464889)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x120890))) (.fork (.fork (leaf 0x103145) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1c22844e899) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1b235c69857)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xba1540e815)) (.fork (leaf 0x1722d452895) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1a233c668c9)) (.fork (leaf 0xee19c2b837) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1da2b45588d) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1be36c4f85f)) (.fork (leaf 0x1b627c4e89b) (leaf 0x115623444))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x1722dc5a8b3)) (leaf 0x1822fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1ce33c648c7)) (.fork (leaf 0xd618c2582b) (leaf 0x11e88c))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ee3a473867)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1b23544a855)) (.fork (leaf 0x13e2444788b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0x640a813024043084)) (.fork (leaf 0x1622b448831) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1be33c6388f)) (.fork (leaf 0x1ea1d439835) (leaf 0x12689c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1ea3cc72875)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ba36c6689d)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x110619430))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1de33c5788f)) (.fork (leaf 0x1f62f45d8b3) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1a23346284d)) (.fork (leaf 0xfe1bc2782f) (leaf 0xd159b244))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1e23a4728a9)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1c23646b8c9)) (.fork (leaf 0x16625449883) (leaf 0x131832))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ee2dc59837) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1c234466891)) (.fork (leaf 0x2022043c841) (leaf 0x129822))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x1de2c45788f) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ce394718a3)) (.fork (leaf 0x17a2744d895) (leaf 0x138840))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xb155b2b4)) (leaf 0x2023045c8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 93 [94, 89, 125] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 91 [89, 123, 27] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(prev h 0 3 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x19a324628c3)) (.fork (leaf 0xe21a433849) (leaf 0x11b806))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ca38c62865)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b635c698c3)) (.fork (leaf 0x11e23445883) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x2023c460881)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xee1cc29833) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1da3946686d)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1b235464859)) (.fork (leaf 0x16a2744c895) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xde1ac2784b)) (.fork (leaf 0x1822e45b8b5) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1b232462889)) (.fork (leaf 0xda1ac3284d) (leaf 0xc758730c))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1de39c53867)) (.fork (leaf 0x14227c48821) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x19e27c4780f) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x13a2340e80d)) (.fork (leaf 0x1762dc59833) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xee1cc33837) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1622b45588d) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1b22e44c889) (leaf 0x114621440))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x1ee39c5b8a7)) (leaf 0x1822f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x10e1c5)) (.fork (leaf 0xda1ac3182b) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1d239c718a7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ba3646a895)) (.fork (leaf 0x19a2b44680d) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x79072)) (.fork (leaf 0x1622b454831) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x19e32c6384f)) (.fork (leaf 0xea1cc32855) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1d22a452889) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x134838))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1722d454839) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1da3346588d)) (.fork (leaf 0xde1ac2782f) (leaf 0xcf597242))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1c629451883) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x16228448889) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x7e0dc17827)) (.fork (leaf 0x1722dc4b837) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1a233c48851)) (.fork (leaf 0x1021fc3b85f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x202384688a1)) (.fork (leaf 0x1b627c4d81b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1f63cc6d8d3)) (leaf 0x1fe2fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ca334648c5)) (.fork (leaf 0x1d21c434865) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x14227c4781f) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ba354698c5)) (.fork (leaf 0x15a2744688b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x5702e)) (.fork (leaf 0x1822c4578a9) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1a233c6384f)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12581a))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1fe3bc738af)) (.fork (leaf 0x16e2bc53827) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x115195) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xde1ac33863)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x19e3346588b)) (.fork (leaf 0xe21bc3584f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1e23a4738e5)) (.fork (leaf 0x14227448821) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ae34c63897)) (.fork (leaf 0x11718f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xbe15c0f817)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1a233c66851)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1da2f4588ad) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x1b62744d88b) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x1da394668c5)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ce35c638c3)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1de39c718a7)) (.fork (leaf 0x1822844f89d) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ea3746a855)) (.fork (leaf 0x19e27c4888f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x12620c09803)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x19e31c4784f)) (.fork (leaf 0x1ea1d432835) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1762b4558a3) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x1ba3546685d)) (.fork (leaf 0x1422644b889) (leaf 0x11161b434))) (.fork (.fork (leaf 0xd619431843) (leaf 0x1be35c4f897)) (.fork (leaf 0x1822f45d8ad) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1da3446684d)) (.fork (leaf 0x1021c428831) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1d239464869)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1b235c64859)) (.fork (leaf 0x1a625c49883) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x20230440841)) (.fork (leaf 0x1ee2dc4b837) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1a233448851)) (.fork (leaf 0x18624c41803) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x2023f47d8dd)) (.fork (leaf 0x15e2ac4782f) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x1e639c718a3)) (.fork (leaf 0x1422744a81d) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xb355f2bc)) (leaf 0x19631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 91 [75, 123, 27] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 0 7 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1c634c61883)) (.fork (leaf 0xd219c32829) (leaf 0xb6565234))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ea39471865)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b635469893)) (.fork (leaf 0x19226444809) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xe615429813) (leaf 0x2023f460881)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xf61dc39833) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1ca2b452825) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1c23646a859)) (.fork (leaf 0x1aa2d44a893) (leaf 0x10960b264))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xee19c2b847)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1d232463889)) (.fork (leaf 0xe21b43584d) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ce38c53867)) (.fork (leaf 0x1822844f891) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x19222424809)) (.fork (leaf 0x1762dc59893) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xfe1dc39837) (leaf 0x12781e))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x10e1f5)) (.fork (leaf 0x1622b4558a5) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1722844c889) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x17e2dc578a7)) (leaf 0x17a2ec5683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ca35462845)) (.fork (leaf 0x104169) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1be27c4b81f) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x19a2b44e88d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x73066)) (.fork (leaf 0x1822c4568a9) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1a233c4784f)) (.fork (leaf 0xf21d439835) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x2023c4778d1)) (.fork (leaf 0x1622a452889) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1c23746d89d)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x10e615266))) (.fork (.fork (leaf 0x10aa13) (leaf 0x2023fc4087f)) (.fork (leaf 0x1822e45a899) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1a23346584d)) (.fork (leaf 0xfe1bc3584f) (leaf 0xce595242))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1e23a473869)) (.fork (leaf 0x15629451883) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x16224446889) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x14227c1081f)) (.fork (leaf 0x1722dc53897) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1e234467891)) (.fork (leaf 0x1021f43a86d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xe214427811) (leaf 0x2023e46c8b9)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x2023846e8d1)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1378be))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x1ba36c6a8d3)) (leaf 0x17e2dc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ca31461845)) (.fork (leaf 0x1d21a433849) (leaf 0xba56d236))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ca31452865)) (.fork (leaf 0x17e2844f88f) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x15a2444688b) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x4f01e)) (.fork (leaf 0x1e22c4578ad) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1be344678c7)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1e23bc678af)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1f63746d8cb)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x133836))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x20238440861)) (.fork (leaf 0x1822e45b899) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x19e334658c3)) (.fork (leaf 0x10616d) (leaf 0xca58d240))) (.fork (.fork (leaf 0x10c145) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1822844e891) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1b235c4b857)) (.fork (leaf 0x11018f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xea1541a815)) (.fork (leaf 0x1722d44a835) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1e2344678cd)) (.fork (leaf 0x106a0b) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1622b45288d) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1b62744d893) (leaf 0x1368bc))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x1f63cc5d8b3)) (leaf 0x1822fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ae33c638c3)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1d239c53867)) (.fork (leaf 0x14227c4e899) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ba35462855)) (.fork (leaf 0x19e2444788b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1de33c6388f)) (.fork (leaf 0xea1942a835) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1762bc568ab) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x1fa3746d89d)) (.fork (leaf 0x111197) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1ba3544e895)) (.fork (leaf 0x1f62ec598ab) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ba3446688d)) (.fork (leaf 0x1021c436851) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1c23646b859)) (.fork (leaf 0x13625c49883) (leaf 0x105603262))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xee1cc1b833)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1e234466891)) (.fork (leaf 0x14622c41803) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x10ea1b)) (.fork (leaf 0x15e2ac5388f) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1e639471863)) (.fork (leaf 0x17a2844e895) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0xb255d2b8)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 30] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 93 [89, 85, 125] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(prev h 0 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ca324628c3)) (.fork (leaf 0x1d21c434867) (leaf 0xb8569236))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1b635c69893)) (.fork (leaf 0x19623445883) (leaf 0x12b826))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x85)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xf61cc29833) (leaf 0x124898))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1f23646a859)) (.fork (leaf 0x1aa2d44c895) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xb215c2a853)) (.fork (leaf 0x1722dc5a899) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1b234464889)) (.fork (leaf 0xfa1b43584d) (leaf 0xc8589310))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1c22844f821) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1e62dc59893) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1ee1dc39857) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1f23dc738b7)) (.fork (leaf 0x15a2ac5288d) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1be36c6789f)) (.fork (leaf 0x13e2744d88b) (leaf 0x114e22442))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x17a2ec568ab)) (leaf 0x17a2b44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 59 [57, 43, 123] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ce324638c3)) (.fork (leaf 0xde1ac3182b) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1de3a473867)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ea3646a895)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x610a212422843084)) (.fork (leaf 0x1822c456831) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1de33c6584f)) (.fork (leaf 0x1ea1d439865) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1d22c454889) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x10218428821) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1722d44c839) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x19a32c4684d)) (.fork (leaf 0x1de1bc3582f) (leaf 0x122894))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1d239c64869)) (.fork (leaf 0x1c62ac51883) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1b235c6a899)) (.fork (leaf 0x1a22c448889) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xee19c1b827)) (.fork (leaf 0x16e2cc53837) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f81b) (leaf 0x1e2344668c9)) (.fork (leaf 0x2022043c871) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1622bc5388f) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1e639c728e3)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x1ee3cc738e3)) (leaf 0x2023045f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 31] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ca354648c5)) (.fork (leaf 0x1d21e434865) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1aa34c62895)) (.fork (leaf 0x19a2b44688b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x6604c)) (.fork (leaf 0x1622bc54831) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1be3446788f)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x1de39c6786f)) (.fork (leaf 0x15229c52889) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1f636c6589b)) (.fork (leaf 0x13e2644b893) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0xf61cc35863)) (.fork (leaf 0x1f22e45b899) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1b63346588b)) (.fork (leaf 0xfe1bc35867) (leaf 0x121812))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1d239c728c9)) (.fork (leaf 0x1c22844e821) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1ae34c4b857)) (.fork (leaf 0x14224447889) (leaf 0x130830))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x4207c0e81b)) (.fork (leaf 0x1722dc59837) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1e2344678c9)) (.fork (leaf 0xfe1ec3986b) (leaf 0x1288a0))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1da2f45688d) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1181df)) (.fork (leaf 0x1762744d81b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x1de39c678c7)) (leaf 0x17e2ec5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 91 [92, 89, 27] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ce33c63847)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ee39c718c7)) (.fork (leaf 0x14227c4e821) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1aa3144a855)) (.fork (leaf 0x15e27c4788b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x18620c21803)) (.fork (leaf 0x16e2d459893) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1de37c6784f)) (.fork (leaf 0xf21dc39857) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1762b45582b) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1b22644b889) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x14227c4e89b)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ba3346288d)) (.fork (leaf 0xee1d439863) (leaf 0x123896))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1e23b4728cd)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1f23646b859)) (.fork (leaf 0x16a2644a893) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xda19426845)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1ae354698c3)) (.fork (leaf 0x13224444809) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xae15429843) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x15e29c4782f) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1da394718c5)) (.fork (leaf 0x17a2844e81d) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xb4561234)) (leaf 0x1c631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 1 2 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x66c58d42a381f204140a142a18e062f34382429d96321b8c5e686e085372cac0d6829a84fb2c543e1827c825b04b4591429b895a1272149ca8916490a461668b20850f05a426d414982921a1c592428589322caa13fc811111109f658a89b30bba181a13dc3b3087909e614282810279099e144826684ef1a5c09f42758e4e1cb413542738c162c52138c3c509961252137caef04d909ae4b5826a84db26ac4d18b36825b04b44a4826b92de050a134c60f1629099e143813c84c72c6c3868bc90e0d09661e28b2707720f545928ac104b1098608981150281096640f8a5f1439094e47f8901027d094624a824f861a0c2c09e412d964625140968948849b0b4c16c814084973eb47de41a5834a3832124c1a51c15091e0d28e08848706947034241834a38120b8c1711a5108f60b88d26847305c4692423782e2348a119c1711a4105ce0b98d1a846305cc68c422f82e6345a115c1731a2908a60b98d1282ef05dc67f422782ee33f2112c17719f508860bb8cf8843f05dc67b4213801633ba108c1a3192d07b60d18c9483d7068c64941e9834632420f3c18f18e9065e0cb8c6483cb065c63141998332315a0d3c19918a905d662381a702ea30e20f1c1a718690786587859683bf2c4c2a741dd961a09420b0cb1102c1052e586814a83b709344138b24839b0a0c22041cb8d1e1c2a0e4cb2108c2099416241c78c8e192459b41c5964a206c52f8a1e8387206c52f8854837f387c71081b784ce2c820d2ce010002380a0cecb190dd22ea4373419598da31bc0c8c593164505de679815719e905ce6878d1102bf1a6c58d815f0d3a2c9a0b8cd1d02ba347a0b7c5df163903de66f8cdd19622d9465940f1998e03c4664400b801633646638cc902da002c0cf81a319b203dc6438c971952002c0d1818f19b203dc66d8cbf198232c46598ca5192a06dc642416d99362d8c64e40f79992331c63e8b5d18fd002e0df80f7034632640cf8c8b033a31ec0cb8c6b02e205bc0b98177032205b40058fbb1f722fea005c00b181105b60b68c1683230644610417782ee30ba0b9c173187d05be0b78c4e82e3065462e40f78346067c0c78197033232b46578c9b193a325c6438c8918fa31fc63b8c6518ae03dc0ba8171186e30e46198c270166309207bcc471882310c07b81a4837f068c0cf818f198633146588cb3035632a464b8c89036f31d46368b5518dd06ae6598cb119362d8464e41a7834e308c0a28c24834f05c461341a58c3e2c5a0d1cc8d02b6323a0cfc18f033a31e20c7c19f0346063c0ba81711892312c6218c37187230cc61380b11849068e0cc8c58833f065c633419d833a06640ca8c5a833b065c634419998a2000c629419798be0544630419582de063c626416f82e605bc61e417382ee05cc6164177832205dc60f4191832206547dc8fb717f106560058c06832305b460a418f82de05d461d416f82e605bc615417382ee05cc60e417782ee063c7db8fb517ed063e0058c0482ef05b4609417582de05c4614416f82e605bc60d417382e605d47da8fb317e905d60058c0282e705b4608417182de30640b881731f623ebc5f8417380162ffa0b8c16d181905be0b781711f663ec45f94171801630020b7cc0f02db2c44605400b961a2ff2004c009174e002a0b5c009174a002a0b4c0091746002a0b3c0091742002a0b2c009172e002a003c00916f6002a002c005168e001a0aec005168a001a0adc0051686001a001c0051682001a000c001167e000a0abc001167a000a0a8c0011676000a0a2c0011672000a0a1cb13161e2cca0a0cb11161a2cc209fcb0f16262cba09ecb0d16222cb209dcae5001504e64f1800a826f27840054135909e001a096c84b000d048e422800682432104003411f900a000a08ec801000504463fd8002821f1fd4005410b8fe2002a084c6b1000d041e3578006820b1aa400341038d4e001a080c6a5000d03fe351800681fb19a400140fb8b92001a07cc5c7000d03d62e2800681e7170400340ef8b7a001a075c5bb000d039e2dc800681bb15cc00140db8ae2000a06cc56d000d035e2b5800681ab15a400340d38ace001a067c563000d03362b080068193157c00340c78aba001a060c513000502d628780028167143400140b18a16000a057c0070a120012056c0070a0e0012055c0070a0a0012054c0070a060012053c0070a020012052c00709fe0012051c00309fa000204cc00309f6000204bc00309f20002049c00309ee0002048c00909e2002a046c00909de002a045c4e70011022623c8008810b11dc004408388ea002203fc3af001101f61d6800880f70eac004407784fa001203ac277000901ce13a800480e309b4002406f84660002035c231000101a6117800080cf08ac0044065844e0022031c225001101860bb800480bf05c4002405982de0012025c16b0009012609c8000808f04d4000403f816a001201ec0b1000900ee0578004806f02ac002403581520012019c0a7000900c60358004805f01a4002402d80c20012015c05f000900a601b8000804f00cc0004025805e0002011c029000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x12763868b1a893712745954495892a2caa24cc49f16550fee1fd8b26892f1c2458d44938e162c6a247c6eb1631123600088088917059c5554487943a2c92242ca4f164d120652b8b2688ff2944593416982d22ba223ec00510a911ee5268b2688f32954593416b82d613a223bc607162911d63048b1488e7252c5914471928e2c8a0b0c15f02c108d6000823488df05944f6446d91222c7a234c15d0d65037e06f8b1481d303a458a40e181c22c52071c0e3162911960a28038855b0ab458f43eb87d62c921f3c3e716490fa61f48b248807100c593419383262c6a036c00300d910e621c8b28887710ec594446382ae19ca116c00704590ad615a8b1e85630ac458f444188822ca222fca1f164911765108b2488b31b9c58c444d8dd22c6221fc887163d10f63718b18886f288c592443591122c7a218c88d163d0b3e1678b20885b0b14590442994322c92212c4971655107e3178b16883b05442be441b8c662c5a200c629162d08963188b1683d71ee458e41998c5a2c5a004c00909d901160228b1f0a562c620b6c22502da339c6748cdf19ba03dc0f5816d19ce03dc66e8cdf19d218fc6648ccd196e066464d816f193907ae58a811b162e331c6668cb70332326c2f58c9c82db10040f58cc9198e05b40f58cc7083a100420d81991972327c0f483a7032a07940d383db03c630c45a58c32883b07ac6638401162a32cc65b841b033105b66588cb702da066220dcc9b017a327220bc28b051a04f2209cd5f0e3235821dec3bd0279072e58d8711039510464c2898d166d1036017814087b70f6c62241eb83d6334218fc31f1f09102e18f8f82880307ac6694195832a31c21d3c3a719010ffe4458b1e87fb39d416d8e7687f336ac3c98dac87ef3b144b88ec687eb36ac3cc8dac87e72c6c3ef85390e190fc66f381e71bc90f966dc8dab16f236b21f1c987166d0ace1598b1e87c32c540708b5f01bd0abe4d789a9163e0a0c15742f388da2c82175c26508050ade58f82b716920aca165c463043b10fc5c48436842725b44b48b3681cb2c540748b4901c907b628f888883cf2c740f3821d0fc22c6a0f3c7e5162d06ae2d7862883470bcc595419f96361a64195418f81e2075a0bbc54902e70b2c5904171964a0ee422583e28293051428a40f182922c62076c907120604fa05fce7505d639da005c3e107ca05c40b981971a1a05dc0f681e70016063c0cf81a319de33746788c9b035603b464e8c9b19be33746368c6f017e17c458a40ed98ea32240788c9d1936337c66e8c7d18fe03b43098b1681e3325c6428c95195632fc0788cd483cf079c652821301ee32ea0f6c21301ee07b465f8cd7001633c21f2c3ab1a6d0f8669c8d48844f0eac69a4197844e0f840f58cd7032e07b466043e199da07ac6688cc7199233ac66f8b6719b907ae0cb8cbd197606ac0ccc1751941065e0ba81e7194d05d60f583e107ca065c0cc83db02e90f960ca8c7287c30e9c64143db96420f841ed8b171886152462043e19636310c02e8c4087b7310402d8c4287ab37cc0038df4878f38b40028e2e876f38ec1478e3c87633bcc17b8ef4875f2c641d78b251eaa2a347ab43af9eaa0cc47ab431f863e3e041c38f7e863f0c7c59543ad9f3a05ac7cf42119f4a00247d341ed83ce32ac10883a7033e321a0f3c1ed075a06540f343ad874e32120cacc6d032a2c540478c6e87572c646958b1d0d7e34b21d4c6990fb21e12103cdab040e36b21d3cc7d014231fa1d1ccdd19be196c32a81428743146c303439f963e217c4d9851d11110e660ad8140872f097c14582348723207c4a6438f8a421baa094c12902810e362e7851b0a290e2e5928a1f17ba28821c4cec51d8e263c59141cd965211840e64387895e0dbe1b78b24870b126c59543838fbe18a21c0c6e516310dfe590839d06f3014c1624373964a001453d842486e31afc58e436f956612cc595436d962e18b4075836b8c72050a1b4c447089e2cd21b3c60d16290d861e983d102790d7e59082cf05ed0d6e47888fb02850a3e594828f16410d66591894917ba252a075cb170c5a03ac3144355928a2c8a1a7ca1b164907ce0f98140869b195c32c8b368687298452e8a5b14be050c3288653166d0d0679c8a631e750cfe4c5899102850cde5e089a086671c8459b41d783a62d440eb4331889a2ca2195c7031635016e02d8b208653161430343278e621cb459b43258e5e1cd459b43238e8e1d14190c85d027d0c7e7bf8f81156a2c8a164c2c916410c766b28d78863736ac0fb8dac821b043458b4065963a1adc3dc406380c601940e7431996520f14230830881fb253459140dd81ba03f409f431796520f142318308862b20ec09f43138c761c9c3fb43118cf619ca187cb190de61be43724309886e2ca2183cf6902ce3daa073c0e701e618d2182cf391e7629bc5388142814302842d88b1686073a6475743019dfe059478042fb9f160bea17fc3c509290bf6590846b05910af615e8f9485f70af47c942f994ba296c59b42f7873e2c8217ac3b505350bce24f8b7509290bc65298b2685df2c6437281030dc50bb6590846105950b7e2e6857c859b1a040a142c7835a126a14dcb2b09960a6a15dcadb05750b0e389870a85831c4c38b8b36857f3ce42048f3a857b3e3c0b48f9085771a643be42a7962a1f0c2e886068337)) (q (ReplayFast.packedGroup 6 0x357c3958d608b333ce453e8f3a88df3b141be8ec686670ccc2378b368b2f3c7479740cd9636067c34c80cc8b2b360c6c545939b561e846d6433f9d8a0cfc76340ff8f0603fc3be458b81fa03d41aa41db83b6035204ac095016d16266af871f1ac1160e5938f2b057e140c7988f410ad9160670781db1c21033606684928ae713ec28584fd1dbe13fc12185728af71e2c2bd457f903211b409a80fc825f337c66e812b025e05022bec371163115ee3c88b368af33af476745779d9e3b7a2bac4610881034e21e80d3089915ce2818f130ada15c6790856f9e623d022b6c3b1074e0af425b822705f608422b5c78f028515a635a86b9027d10c66c58d9e877b0ef459443ff87fe2f6421845679042035621a80d508d915961358143103211ca2b1cb2310422b041aa4561963e149c54484348abf2c542c887cd08ed157622d8445088112ee34c85af15b61df21b7c4bb06dd036606c80d508e9156e3df80648ab3076c5914557903e10a2099cb2b099a068a098c13302622cd22aacaaf16560e1c0d683848aa7168c31b86348aa30ef458d854f8d8a10e22a6cb150686144c29082688a972c9459b82f91502117a2a3c7d50fc60be22a2c0eb0332036428945418dbe1b741c5453d8d7a1aec09f453b8b461e5c3bf45378a3e0522158c2b116fe0ad229ac0ef01f2107a298c6bb062114be591882109c914b658a858d0c6e09ca295c5e9162a26b42c686370f8609ca294c9f113e604fa291c8130919147658c87bf06e207aa28cc78717961e0a28ac20b1669144e52f8a6102850f3e2cf84a08323064458a43bd88722dc422043bb87760ef20dac20f042e2cd20d9cb2b099a12540da81b302790f361e783cd02791446020817b08c9143e2f0841c8a1b26bc59141db83b6208c58f450b9da23ae474e8ea689cb2c8c4d483548767112c59483b30399138e7518eba89af3a8c75a44b59cf63a420dfc1bf1cc912ce7278e6487ab393c73543b787aa0eda258cdb11b8912be6d88dca875f0ebc6cd44279b0e366a1f8cd871b410eae1d58d78878f34fc6ab421f843e3542120cd3f1aa108ae0f283f11cf907960df83c71ccd06fe0df81e50456090470b41bf837e39420f2c42703ca12d46ee442787b612cc6e343db879612c46d943cb875e12bc6ce43af875e0f6c6c443af87560f2c6bd43ab84660eac6b34233843e08cc6a9421f8452087c6a04039801e00340a2805304f200e2189c7cb000e0c4a1d6c2f713b50c7e3f6859c84471fb42ad414f8446053a12ac4d704a908c62728426829b138c0a6417582ea08c20d3c175199a069c1d78ce4845305d411483ad199d0c1e183831e89730c1c25c43b1876212e2284cf371e8d141e79a8f468a0b3cdc7a245039e6a3d12280cf151e4d13fe78a8f2489fb3b8c12344fb9d863b5227ccec11da913de7618ed289eb3b0476944f39d323ac2278ce9b1d5d13be7388e8689db39cc74344eb9ce23a22274ce731d11139e11c8e5a834b37440d244db9ba6069226ccda91b79134e6d38dbc89a336a46df423d9b02364a005c00b1ae108c6666822882eb08c40ba8ca28463327c65c42119f2e0842113cf971f3505b60b68d5a83c705b46ac400b82da002c6ae419783c6350a0b6c4d1044e08f4118816d032e342a268c1e31a8d133e0f18d4484233e6410842bd9f1a0af218fcf7d063d12e67bd831e88173de420544b79eee102a183cf53060d0ec67a88306874f3d341d342499e960922123cef1048d090e777824286033bb418083b11df10c061808f0487e3398c1e3c1bf1c9908e670e8238846f386c11b422f9c3208ba1dbce15045506fe12083b7078e384c0df8e22878f0f1c71843b7876e38fa0d2cde3034908866f0822083d3377c0f443d59bb60792120c4b504820f546ec83f11bd10f561ea8df6896b370c259cdaf09633664257cd8507b735dc1e5cd630757353c119c21f1a7908a667181a6843f0ebc1d5823304523414670821e87570eac69743af99960eb664f8cb4832b30cc0ca424b98620652108c24b04220eb47d1421184223eaa125c24b075e0eb47d043af84223ea2183c3071ece0ebc7ae4307860e3dc21d3c3a71eca0ebc7ad43a7860e3dba124c2491ec60ebc7ac4249860e3db2123c24707623bf2123c3011e11090e12183b11df5090e1808f06847308e412181bf1c55090e1e38e3884730edc7234237846e08e40df8e2884730f1c71b4237876e3912117c22f046e06fc7134237878e38d2117c3b71c8508ae115822f037e3892117c3c71c6508ae1db8e40834b069411583f11be108ae1ea8dfe8443092411083f11bdd08861ea8dfc83d3091c0f483f11bd907a61ea8dfa83cb090c0f283f11bd507961ea8df883c7078c11c816d1a1208ba0f1c3ab1a65069e0d382370456088468341a7875634c20cac1e9074e06540f281a703c60f6a022c529008a2c521dfc3cb164e0efc4fa8b2489573d7c1798f60894b3ba477389af16450cce4b68969066609aa128cb2b099209421f1cec51d8e0e241f144a182a216042be449f82a216242be43979646260c1c8407982a2020403c42eb964e1324175438f80020e5a1c6cb190e2a0e3a1a6c14507190c460ab83108687296c52e834d06850ca658a85d506510b7e0a882de838700140e1427184e22caa10ec21d165109a658a8609176e09a205bc15b016d) (ReplayFast.packedGroup 6 0x3cea33ecb250d0a2084322c42917da0d3a2abc5130aae050a2a7c54f1639074e322864b0285019e0e8806703a519de179846108f117862d785c28aeb0f142ba403b8bc2179409f40378b0a1072019c037007600cc05b46759d563d0475e8f311d9e0f0c3144673902203b42464671807e19be7658ecd07ee3acc26b466d96321c4402dc681089900d601a805b162d186e40f856c8a87150c216447f8d2211fa1b3c3671629067e58d87e7033d0d9e2c6863706cd151e6d582011b59151617b863289b32cac256864c89a313642688dab1b5a368c5bc8d9688eb11d407984768a7739d473b83fd11f22c7a280cb170a8e151227fca3105f2144c51a853a848f091c280422f848e13fa0f4c1e9045d078e0f18d6c8b0305b46b745018c361402180c61b1e4508e61808ec91db908de11b858104723972335c2371cb1187611b8e5686030c0430e42439dc2090a334cb23067e1c8c39083e2841b2c6410687cf16290b165908b2714aa294455081b70589196e417865a8b9f1ae42e7436d814e0db22a8c551165114463a185870a1d0a2614485108ccf0dbc562462b8a7e18aa204c4230811064e0c98b1a87ff0ffc58f42b185622c7a1d9c3b316510e1e3248387155a0e120f0c08f03c10f1e1ed83c68ccb0f14593466190422c7a21ccb2904ce112c21c43c39dbe090a086c0530219032606b80c9093905be1e083c3027902f605e816f1629195e4108560895712ac27f454986822c9a02ec6570cc22cd201ac05d0a922c6a019c033006a07520eec55903b90c96765803f8c3a3b6c180403d9abe0c946b0403b807600fc0ea4037806e00f40ea4273962a09cc5d483668b6b1c542da46638e8e1d1409f4107820e050a04ac01f003a005c0f980948aef3af42bb82428cc339d41748e768cb714a4407848c8cb3205424646579cee39d41728b2085d30ba45904655962e0e7402b810c8ca7242459146519c9621bc724432190be0c82326cb2b084a2e4c24d464995ea2c72323cd9707f2367c6da42b5962a32cc15a45718c3615c2321c9a9163d16fe2df8b22812b098404a41f383e207ca320cb250d020d3a31fcb1b0e221a34249463d9216243c09f463b921e16b420e43f59b5636b41fa87a3166d0f966dd83e51b2e367a319cb2105060722318cb2102e62e0c164462f8d72146c0a4462d8b4a164c0a1462b8d720d32302c0b9017604f2204c40908422c9c0a08a6f0c0918a630d8f208bdf16340a145ed8bde17b409f46278fb61df217ec05705f918963128b24890306dc1328191964e12045e4847e811f023c0c84625890e2f0c21b46239322144c001c00306ee05020acc15907f5181600181428bd720ec246452390ba148a173c2e71669179e10681d084fb0164130407d80fa021459a4135962a149c13e40bd817a17ac58b40d588da035409a814286d7038401b80e2844b18dc1b54119962e06645dc822480b3074402c81d4822f045c08c8b348b7b2c642258b250d0a2a3421e45b3951a2a2421d8283163d017602e8b208b0700f401b81ce856b03dc114811b198d0ab658f82ad17120ad22b9c15d028515b659185bd08e1092e2b6824b0b6515b6592824b1e661424302856c894b092c25285e71d0a3a5c73f857289fb092c2c144cf849615b2255c4a509f9092612582488603129418043db8956133a1dbc581076d08be2c0822e832b12ac0ca83db1b9508de2c0823689cf160427341e38956078a0cbc4ab032d05b6255816c83cb12ac2c0819503c906fe0ca84ab0b0206fa1d7c4ab032a0eba1e5c4ab032a0f2a115c195095616041158e90843f0654255821e8c3f065425583db1b8908ce2558195046508a62558195045103de255819501ed08f6005823c8763092c1d8430784960c1a25cc24b09710e9e12583a68a03179c28044ff8bce13fa121c4a50485091e2528ee5048d18762f38f108c37179c789438d8baa176409f436d962e02a429c836c83372c641c685210e2a066a30bc2f713962c84132835c8c2b2c64247819b97860e020c9c19316e2066a309cb2908d605ec18445bf935a16fa307cdab040a36b2306cb1f05b2010c15a42c796561334163460b99be18fc66e460981e21a140ec460796361f7c24e46059e823d0c1a08f2b1e5d180679c85c91e750eae0ca84ab04660c741d584131a9917fe16a82d7166917f6126825d059d14ce04783548a2f14cc28b81488bf339845908e831d0a17de1fe8e691c92394a2face7f1d020ff472484b28be71f6c3a381748833298c20c8b268be30bdc21645e386be06da005c4ab1a72178c00545e796523c2c1df8f0c895734040788d02849712ac594419596320654022824a8b03160459145e3832e05b22b2c5651645177e2f185a90839173e2f3853f0a6d173659382650b9711841fd45c994fa29ec0a145c7901620bc246411b99be046c66e45c58bc6179c09f457f964615fc58f41db963e26a40ed40b3816602c420045c3883e032420045c18c7618f459b45bf8b220d522decbb701f90b7e2d482de8b772a2c198c33116490a861508b1a8b732c6c388868d093915ce74a8ead1d7a15ca2dbc2e1028116d638881428b673ccc284856d1e823d0c15f8f291e5d16c6406848c8353357c0d48d608b4b36ac3ce8dac834f104c6a6824082eb16a43be40f782ea03dc0d3459f9cfe16767298e688b37))) (q (q (ReplayFast.packedGroup 6 0x1b2666f8cdd0e9204ba313c5af0c4d187e73a8e77017e1d447a043b78c3e0eda0f4c26b0a261b240a14195832a07a23abc26b12cd1d562d389668ea70f0c37ecf29164e2c9478b83410df915be281856e8ea323ec1cc474f92de11ca3a6c31d07e11d2e29f832a8dbf258c4b0847a8d9320d440f847c8d771aec36483e28a233a0436f44fd8c5213f2093c5a90a21049666e8125024d1cc601b813e884705742db44219cde1cc21cccf391e760c14211842107311d2600281d28e870c0479847419c962c7c5908e6107fa1bca39fce690e6d1cf6323831b1b691ce62b984e70e0d0dd67628ec706ea0dec59a43ef9b9a1a921f6cf2b07da0fbc1f3444386fa110a399cd690db11aae18686aa8b0f161c39947379cfe1b7a2d0c5a109411cd60e385128ac706bc0d8813c890b2c9441089a90ac62b043ac84850ce91cce39f85de85bf1d1c16f472d9d961cb2398c3d507551cbe18e8d8c8e5b00fc252472b863a109a394cd8b0e0d1c9673a8e770a7623d459b440b9d8a3b1c237844285f7102c17d47219caa39a2221c99108851c7e2c6899106b11c3e75c870d9cfe1b7c75342e19cea0b8473b45f58bea1b7a178c51305e11c2e590825b05a60a42384c6e1000a18b2383ceb31b461a7c6e686a50c3a367c6da84ed1cda372474181e90da6394c2798e690755191e6c686468d8f07a46c68dc90c8f365c3238d9f0d8d1c166e481e88e070c746c68d9e875f32c458a8b17198e182c1d747019d7a00fc27d850b0786091c2524127824e2cd211ac25f04691bfe25f84a70709167e2cf86de8dfb140c314856f8ade133a1c9c7110d021162144cea91d7219bc74e405180a202ec144438f871e04f201cc041007105ae105839302d51bee37984d6837f06fc11584b50df30ff472444c189821bde253849a8de712cc25a46f1902217aa090c123024203f2130c73d0e7e04fa072cb15163e0adc072807704c11bbe290863904d116c641785b088c71a4c23143e787ce2c92112c22504d11bae3a386ea82072c940a1851302060e2a2cfce6116422c7c72583fd0b3d1bae2d680368dd309ac2c683588dcf11bc0a083779d8a0ddc76345f59cc22c8472a8e690be9000e7628ec708de000c19f42df8b0a0b7a372cb25103e1ad2371c61b02591b866d582011b591afe0ad81428d773b141ba8ec68d47259415d45bf902a16fa1c7c24f071d12de25b82fa8cff26b447e85d313962682278c67f0d7e13c2252c6bf0d45069633f86bf0349092e35f824a875719fc35f84a4817b1aec05e83aa89fb1afc27e44cf8d7e133a25ac67f0969065605e86bb032913ce33f84f2860719fc18141e5817a1aec0f241bf817a1aec0df43af817a1aec1d743cb817a1aec1e5421f817a087a30fc0bd0d76187a119c0bd046503de05e80f6863b1aec18e423d8d7608f2005c6bb001636046ca42bd8d7e0af217dc6bf05f51b7e33f8e948db71aec6bf46d98d7635f2369c67f1d2d128e59584a3097e1262368cb2b09322ddc212456b8f1a15aa115c6bb0cfe02f4730822a8d9b0c6c6cb46cb9656068c0d7824e8d93001c59a46c79b6e360c21344af83fa2cd221bc4af03d10f761b783dd104210da1b9c37302851b0e1cd80088d83208433a46bf8d7e2c9c7c38add1f111afe7c384d51f110bf66d283e4840b0bf45904201840a08040a046bb9ae635d4353c74b16390fae35384d887cf0fac5b483e68d7318a479846b5964a297c21b44b189620eda359c2830bfe2cd422d82ce8d632c9452f86248d5f2c841ce8057056b2c842358283085908a605e8229056902f664d80bd1939041e6c68d9f020d1ab630e8e6c8d5702741ae46a987721362353c74b163907ee12681fb0bfd08a611480f70c16332233acb23135203f22e7c85f0b9d0f3608b81310331056659383cd04ca056225dc5130d020e2a159c7e7097500b6016802f0565110e1bb898b088516060f48db51b9108863ca846883d316040f441a58b0213446d281a51b72139c6e684ef04420c0c30e84f51cda12ac74185031d2e19d426743b78b020eda352c5810441136e2c084da8ae716040d241e58b0207920dfc581037d08ae2c0822a888715cc0a043bb8776112c22146a39e522c9c1808f310496142478e84cf1e320d047a0432390be0c8a2b8cb151372149c23b44f19ca639bc20384e91d2e13c475584f51d7a12ac7678503078615c426744079cde17e204dc1b1061a026c03c43e9964a051c20383e88d430fdc759469f9b720f941fc85948d3b03d4496892b01a90efe1df8b288d371a6c5f68484889b357c3998d60820f0c6c6da40d381a6041c226416b895205aa34dc92f125a10a2242c92f125a0d3a228c4510b762c7a23dcb2708f62fb4242455b8e762c743ec8bc10ab50fb679483ed1e55102679c8f3b14e210222dbce751cee02fc2db449d893a124c01a82f308591a565d6844c8d1f02a405685648d1b1eec3e28b36825b04b4591468b800a050a2e5cb270b961184025c04b08051a2623084048bdf2c940b8844b00be0faa2d5c5ab080104b62f7812c812b021c04a461b964625ac30d45cb8b962c9a0b9cb21059e2d3c0b946879cea0d6c73b452d8e2211a21b3cb1506ce2ea429645819bae08346ea416d8b0205b43418d5482db05b46b646839abe35846a68b731a9519fe7468e8b12122c8a204cf390812) (ReplayFast.packedGroup 6 0x10a42c385c905d500c6098815915ea08ac578861308d60c240bc824f0266365c38e8b2703462b747948d39032e05b40058dc11e921f6c76b85e91eea2c7c72489a913423984318832300e614740f58d830f86363c65984d11b4608a415e81a71b161a7c6cf83ef0c3a01ec5928f170a620d0419081510b5216842f987af01fe057c34c80690d0e064c216803106a21b8438342c983621eba115c46b15ea110414b863083f3065c0b6800b1b22134415e839d066a331c762815d817a1b1c278407b88d6110431880851cc2184c1848179049e068c262871d1e5237047a48f7509b211241eb83df03623ce478c87af00d23a74216807b06a212bc7598db50e0a05720f2c2970c61062e340842882b304c4578855908d60bdc2f882c9036e01a40e48b2715ea266c4c987af088205440d88451052e136458f8435164a147c298878a826311ac098837115ea0c22098c05515e211ac0ac87c90fb6365c02b8cc701ee0f6c0b6800b00aa013c01a8ed70bd22bc47ba846b02621a9c5ba81af036207ac6e0813d0f861efc57a806900d632cc6c18f490612110424c8d8f031606042688da31a7235346af81a704821a7c18e83ef020e08dc382866b03f203dc120831d084e3dd44e5835f1d6639843e58297010a1c7426284bf1cda1b8472484e90bf212c472984f30ce60f5437f81e50a1211243ac41f98f82100475985a90e3a131425f8f2903f20ff40b582a5088e0eec27687591c962c9478b8e9d0cb6394c1a08303084107e66cb80f707b605b46c78da3034e1a7c1f78241063a041c382866b1dae2c7c72487cd1ca614c42038b2504561124222875882631f243ed8d9700ae331c07b83db02da002c02a804f006a3b5c2f48af11eea11ac09887c91b2e015c66380f707b605b40058055009e3b5c5788f750ab211ac4e587cb0dc2134c57a84d90c9a2c9478b836f0682266c4c98f49061211041aa80fd1b8205e422885871a721c743428681034e3ca46c1869d1b22362c1528da307ca392c2738774826304643e084011d6616a457a84d90c9a2c9478b84a709520d042988e9d1e920c242208dc102f2062c0c08d39049e1c746a68d5f034e068c79482411b22131418e84d11b46041c34f86a50e0a08dc33587cd163e392c22384f102621b9c1ba820903f1056659384c902b22bd438e41f983f208b23e6c9a9064226823e5c07100e60d7a3e4caf115ea1f220b5c44f02d51f26099806b061a1eba0d3c3c70e66069c36c47c78cf60d3a3e0c7db03551ef6235824d0c611ee659384c902b11ede038807305a107c65468440828f07c40a347b586e20c223d7c46b0c261e9418447ad809e1eae16c86308f532c542ee87c30a561a6c28947a7964a02ac057868101a610a21ddc23f07761e960bc813c828f051c0eb47a3877211023cfcdb50d491d9e3ce868b04011cf675c873c876f18743b34105964a2984082838a82bb39b427483031ca639a41d583b709e239d473b815d11f60cfa1dbce6d09d20c0c72984f11cd211bc2db83aa845708a41e38733032e05b46c88da30d3e0fbc30e800b09a2139c73784e909e63c6459283b7045639823c7c2290f3d1d4e75c8e550f1d1c061b783848c3f392c38342f385e62ca2284cf171d663af427d8752899f2c9c59283411e2e3ca41d586fd1d6612d61e183f71d9d129674184f2851312c41fc865a84573ca41448b2683cb08ac0f285110e010a2633984b30dfe3af427d850b09560f0c2528629007e3cc41448509096a187c26747a196560ed426482848f3f0f1c39947998e4a001c02e46618cc210d23cbc821112510e61dc84388f2316dc0ad8686825b1e44096473f964239841fe873e8f2709ac39182128f2320642b6478f9cd21c32368cf750da212b437e4125824a337a3c6c58b01aa03f23a5cb1b0fbe1d2a37dc66b1cd9108e21186868473392437d82388f1714a4291813e88f3144c29484788e9f16343a742238446277a3c3cb1b0d320334249871b02851bc64f886f08f0739845908e550ce639a472483fd0e6d1e061b78aaf0c991c0637f82890e011dee40a85ea8ad71cec2b5875a8eef2c9c0d184d50d3211ea113c36f155e1092108c22704211d4e255850b0ea51dd65908e6107fa1c1a3b8c7d903d51dbe07b8229198e32c43b6c09b00a20d82355c4cd0d551c7626486cb04a1074e66f81d319b91c6e38d871d166d01fe03f8b348ed303dc12047679cda1d9674186da8ec33dd42788e9c8eb3337c0988cdc8def12f437b467189c619c239ececb1e6200fc180406d809a01b2375cd831b160fc439e46d39d7e3b3a339c3d50a223984259465b9b060f2c25886cd076d07ee0fd81f90bfd17562ea86ea895f36ac6d68207095d0566009800f02b1136e42e80a30ce5026604b80990cb508de26d82368ae715cc11b44e789b6139a15ec57309cd089e15e822689e71b4c27946ff8da63ab236dc6d31d55078e0f186da82db05b436d46a59b9e1a9236ccd6b0db1135626a8add164d1ace3598b208ddf1bfc595469b8dde2c521c9c393163113062608b2a87bb16ec1ee468f815e1a3a2c3c69b164915d62ba8b2887db241c2c340b987da3ca201cc0bb0071026e05c809a8ab7156c58e45318e8a27cc34b8530829703c40a541df806a077a144c2891645041e08386468ea31d1c2d687d905751d260d8808103a1)) (q (ReplayFast.packedGroup 6 0x2a2407f828f02b22bd409840ff80f600c40f3846b15ea0c240c385e9163e11ac184837115de2bac0bc8613164a2a244d48af10ab21c741278b270266068c2988add01fe11ac4cd85f1026201a416440ff93421f3419186310b52168428785f303d603fc137835b087e149436e85410286161c52181c280f72bc403d815915ea136203dc03103ce2bc42358af5061234e40c3817f0312065c6af8d4d1aaa1ccc69c819702da17a458f846b0612392476b84d907d606b46e0851d1b2e360c11e8d8f09a2368c15e869f1b160fbc6cf804f8c3a01ea018c5590062013c1e283b9164e041c141803111fa013c2ac8af1077e0ee45cf83c5164e041c3b783db02da002c1fe8dc1164a3c5c48389030a7a3acc76b85e91eea11ac3ed853104aa03b46c18d8f09a226740ccc5171e9239843d6840b1a72069c6c58da507ca0fbc11b84ef03320a640c041999c9618747368e8309e613d425586fd07863b3c75e86db1d39060629b8157806a18c2083cb25163e2a24298807d963e2f9c48380ed064207b2027c03117ce2bc42ac804f051e0a0c1468b1f00fa056457a84d880fb2c9454484350a3e03b40ab8531164e2bd438e404f8062241c481853d11fa242476b85e915e23dd42ac846b009e2c9478b805915ea26744cc8335034604cc0b584411e92132425f8d39054a0a5c2238dc1164e3ca43ed8e4b0eb214c41a080ed00e3065c0b6800b1b2e1eb4318803500ae0a4c1a68cc7033203ac0508cb301ee02f40d38d8d020e36446d283e50e0a13441f784e70cd601c43ba4059964a2f9c4848b1f15122bd44ce81a3086a132428f8b270a6203b2027c46b009e2dfc03e404f95e23b5c018890912062f9c47e8eb3120e14f44cc84ad00b21f6c6cb85e91eea15642358b1f1c922bd44ce83350346128c26c83eb1e920c2422084c909aa34e40d88dc103d61474228844907ae11145938f29032e1ebc10687c31b0610d479c875902da01a411d8e9d1966147c6c7822901da368c0d386970d3e1e143be83ef0142187402783df1e3207e203ecaf50881013e21682cf06ca00d4027818100fa0f34100822c80b306b4266828480633b5c2f48af11eea15642358031077e0f141dc8b9f07a62c9c7948b251e2e0d046e08059051e0a0c219828d02b2105c58f8e490b663d245758aef02a202044d4843503b611b419b85610a3e04dc4e58cb31cc208a419a824f07b61bbc0b6800b0776365c3ed853104aa1e2c09f8d83105e13fc6c7862d0c4a0e2c268836f01e20af43a480671a72082c02e81a70e510eee2668363870e19043c6426f963e2a2428980850a4a18d4067843e813b2c7c57583b9164a2a244d483c5164e0efc01a805700aa0d840a887cd0cf60e2c2898525087e23cc280405980622e7c6e083b9164a0f1459383bf1dae17a4578855908d60cd402c876f1a72069c3ed853104aa360c6c5826f0ede0f6c0b6846b173e34e40d38d911b4a0f9400584d107de08dc1fe8f4907722c941e28b2706823c5c79483d3077e3dd42ac89cb0f96264c4cd8e610f5a1b841b1846b0f961eb43708e610ede0f6c0b68b9f1a72069c6c88da507ca002c26883ef046e0ff47a483b9164a0f1459383411e2e3ca41e983bf1eea156401a805506c2093c0a881b1013a077412b43638c620a5c14c843b1c9605ec3838361049e365c0d8809c84df01d408cc76f08d62e7c69c81a71b06362c1ed816d1b22002c0b583fd1e922bbc57583b9164a0f1459383411e2e3ca41e983bf15e23dd42ac8e610f5a18c4039829705ae0a64370843b1c9605ec1b0824f0362020437785ff03f6001c10481d50c120dbc1a786251d3a2a0452e82f90d7609bc0d280fd12d23aca03ac76f07b605b40d38d910ab217a41df83b9173e1f6c12a8d831b1636941f2800b09a237041f78237078a2c9c59285311e922bbc57583411e2e3ca41e98ed715e23dd401a804f00ae015414987c1023203ac1b0824f014216a40d887cd1c961874042862506de0e1c1638d970eea01c67598dab1b5a1b843b3807500e2192c31c83651d3a337465981f884af365c30f4255964a11ac39d8ac10d0a14742d9834e83bb0a9414c843b0bc60dc429b878a813b0bdc59284cd03e602742aa836303de189407e837d02aa188a0a7c3cf164a143c2e189390a261892042ca5b14ba1cd202cc46b00622e7c19a806f07a60ee459283c5164e0efc2f48559163e26a454487db0a620d5419b87cd0646054409385a90b42127c1b0829302f618c421d8073010a077412b8255029e115c1dd8059035a1464082835b087e1494289854108be1b3c0f54059964a2c7c5448453041601640a581d088030cb4197842c87772c9458f8a890952114a1aac3c5164e0ee459285310fb62c7c54489a915de2bac1df8af10ab211ac4cd843503b611b428f82e900aa0d840d882e485d32c942988a890bd217c431881b711e2148c3c586630b42144c0a1868108bd0b964e289cb05ee0ee45928a89078a2c9c1e98b9f077e11ac1b0824f02a20204377878b036e178c17282e90d5613fc312845f06de2b04078874900ce145219ac4c50d850a4e01a80570801064e6cb8dad0ee900c6578846b00620a3c1418b1f15ea056426c8293026100c6235803106e22bd41844159835e06c420b413183b62c7c4d485590c9a13641b78b250cea14bc2c5878d0d02) (q (ReplayFast.packedGroup 6 0x9ca037c06300622c5c0ae8b1500a2026c1b0406382ba0f1459383bf164a156458f8a89030e03642ac815d077e0f145938b25163e2a240c383d300de00c458b805708d618144d48107073a026c031813d0a4605140bd84650a62198c02285ed027e1684080843e81b32c543e189b90a4e10fc19485dd023211d406c867b038a050a0aecb250ab2076c0ae82830c86060a0aec1db15e2068c78b8b250062332407b83db02da002c58b8f7508d6132425f84c502662c9c7948d97068214c40f18d390332069c0348357067636447598ec509a2368c34f8ed708820a94223844f1c9604942738f490f5e370404d83ef1962187474e815c83c70e7423580570ab22c7c4dc842d00d204640a887ae83bb0c9c1c041db95e2068c592855908d6076c147828302b22c7c54484c902622c9c298807c83b72c540188b1700ae0e7404d818c83330e7402b846b05a20a5c220418d88d61ebc034842c80f306c403c4085898612f41b44071810e03a2018caf508d62bc40188b1500e2021403583b909b20c340ac87ae810b12b41dc85d10f862bd421281590fb60212038caf5006201c42ac8b15164a26b40c1890900d611ac16f830d0f5e0f141b08b2702f60154298843b023207920c3cb250d02298422f4071964a00c458a8559135a060c57a807083070a3c141856080e32c94018846b15e2060c59387a91e523b5c58a85d10f861a6c2958601135a3c5c6588f750ab21f6c2988071077e189412a836f156e2af40848d83058e0b7c6cb811907fa061c4e589c513a21f2c3d686e1031a08a41ed816d1b1e398400584d10642392c7a48d39034e362c6e08738831b05fc0a186810332152a0c3c559162a2c944d685310f52189408482df02320ff4658822907b605b42e887db04aa360c6c78da30016134455e8ab71dae1f0c34d852b0c023c5c3e68f4915de392c69c8e61034e1a7c6c584e7030e1694340845f150217046e0826904e61c1c28d892f0b5e2b6c0c6418784520f6c0b6800b1b1e13446d1846b1a72069c34f84e71b161eb47a48143000a1b840c48dc10ee901c62358af10062060c5938b250a621f6c3d48f29162a17443e1869b0a5618044d68cb104520f6c0b6800b1eea15640f881a3010a04cc1138d970c4a10a44f886850d023d2418484411b06050c6e083711b1e34e40f584d11b46069c3a386630d3e362c08c851b07de0a5c1528269046e392c038899b030d01c63318559164a26b429887470232365c3ed8ed71e2e1744305846b03b623f44ce807083b7186c0fc877483331e54189417f962a17443e1817e831b0c544b341898b5e09ac41a8adb12cd061e30c834c83070f1426481a282ff026429e813f0a360d3430c826882132c544d680ed1246042208ccb1f06421582084c51b054d04061ad8630810b01d41b8830880eb1a9c0f54033810e00ca039c0350a6d018e0db842c809f0404084877e806315642f4804f173e0ee401881e700c60efc12a8d83047a23f457883c5164e041c3b783db02da363c2688b250a6203b414183fd1e2e240c483853d1d663b5c7ba846b1b8226740cc404f80c62bc44848af50266365c0188903120e14f40f38ed70bd211ac6e0807307d613640f581b102b21f0c3df87af061232cc6c1823f030e05fc0c48d39045208f458f8e491abe35340d381e31b22362c2688da307ca367c15e83ef009d01ce018806315ea2bc448481a309922c9c2ac8b250a6201cc2358283043a11040c382970c6101ce58f8a8900f9018e0ed806300623b5c2f480731396370423582830f5a1f2c370899b078a2c9c1dc8b250a6215645cf81e7077e09543b7816b1e2e3ca41fe8af100ea01541b0815107b605b46c18d8f1a72069c6c58da507ca002c26883ef046e39847598f4906823dd401a8187031a060c0ee843b1a9a357c725844704821c1c30e831d1b2e1bac10b820f0e0a0dd43b040758ede0f6c0b68d831b1e11ac5cf82831a72069c6c58da507ca002c26883ef046e39847a483b9164a0f1459383411e2e3ca41fe8af11eea046431882170532095a039c1db00c61dbc1ed816d0ab217a45cf83b90062079c1df82551b06363c23582831a72069c6c58da507ca3d245778aeb0016134459283c5164e0d0478b8f2907fa3b5c5788f751b8201d41f782371cc21eb408c8631098a085c10d839b00e60a5c14c8d97056a1b8421d8e4b036e1c1c0bd8adb0b5e03fc1b08967083e06c44b7808504570e1c31241f9850636b42a3860f0eba0a4c3de41db8062018c57a828308d608740c3822a83872c9c26485cc80f703c42f340638062079c76b85e915e23dd42ac8b1f1c9226a47a4807b077e0f141dc8b9f07a62c9c7948b251e2e0d0454481c3051e0a340ac8417066e158421a81db15d62bbc0a8808113962714659851f1cc208a412783db07761bbc0b68d97001609542988d83027e1e2c6c785c709fe13446d1862d08be18946dc80f106de0e1c27380630e9234e4262820b034e01746e0872883872c7c03d83b9164a2a241e28b27077e26a401881e70bd215642358aeb15de14c40e18b1f07722c9454483c5164e0f4c1df89a90ab211ac4cd8355086a076c23684c50a3e0ba402a8361049e06c41b141c393421f3419185a90b420a4c137863108be1a041ad843f0a821b3c0f540ff86960d1c216407b963e2bc4235807b164a) (ReplayFast.packedGroup 6 0x1cc07e852f0d02161a0bccb25151220844d4805915e22cac5e08af5006211ac3da84410c260c240bc838f0e3a05440d88b270f0214c43d3832100e60a7c0458b1700ae18c2092cb1f1c960ff4141821d0f6a083c22086131a7205e422784471b82055c0cb824f071e1c741a0816d034608d40d981b11e52002c26284bf1b2e1e0474e81e5133639843d6822309a609bc04d81250d5e32c41ab8229034e364439c8d8b1b1a360c05e8069199107966cb8d39032e05b40058f29164a14c41a08b1f088e113c1fe8e4b1e2e3d245788f751dae2bd412b8d971a72065c0b6800b1e2e2c947a48af11eea2f0476b8af511fa2f9c0768eb303ca23f47598d971a72065c0b6800b05063c5c7a48af11eea2cac5e08ed715ea11ac04d8b17198e01a428b80f71b06069c6c78d8b09a2368c1f28d9f057a0fbc30e8297162e145c6da8dab1b5a164c3b387ac852f1c142788ec7067e24543d341e5962a32c406b851b045216f423a838105de05240d38d8302860cfc37a8d911b1600146a684d11b460f946cf8241057a0fbc30e84f10e0a191c6da81e50639095e14b8d97032e05b40058f29164a0d0458f828307fa392c78b8f4915e23dd45958ed715ea11ac3ac809b162e331c03480f71b06069c6c78d8b09a2368c1f282bd07de1874276830304ae0cdc4d68cb3017a191c3828e531cde046214bcb15196226b41148337034e36442688da3057a1a7c1f7861d09da0c0c14b828308d601a42ca8256852f2c5c6648125017a191c3828e531cde046213ec1b102b206bc309838e84df065c0b6800b09a60af473083fd162e331c03487db01ee360c0d38d8f1b161c1c1ab83510b5e0a4c15a42239b5612bc37081fb072a088a12bc2f713961eb43ba8dab0dc207ec111c25b059d055e12b8b2a811714c419087db03d60604331852901da148c3e681b706bd01ce03e878c80b32c941378a89164a2bc45958af508d626a44108059051e0a0c14681590cc21e0436e8429069e2fb412b40598f862c545e7820d164a2bc45958bc115ea00c423584410c260c240bc824f071e1c740d18151010206c459384c5097e1934298808b06420164223829f05560aa406f80730f862c543d88bc113320f340ab40738f9a178c31880730f1501665928af515e22cac018861308d60c240bc838f03621e0438e8b2702a220844d480590262088c3c6426f8f7e360c11e87c3196608a41ed816d1b1e13446e08b151e922bc47ba8b2b1dae2bd4018846b163e392c1fe8283043a05ac15e84410c2634e40bc8447034e093c1c7871d1b16068c11a81b3013636941f284c5097e331c1f787591d3a187405e84ed0c8e0c0c3828e531cde046212bcb270f721c72129c8fd13961f3205fc7370f060b8405f86e1096108ee47e8ab712da1b02004c4c7074a00220d2ce4b034908260fd85ff04121822116c28f0506190c19b42278d1a123a112c567163d06364b6818c844714a40c3421b963e26e432b8b1e841f114422041f9964e2c543e1869b164a37043058cb106823c5c7948f7515ea07e40ff8eb306de2b0449189171b0615c47638e9d1a720b1c6c58e4b017a36941f282bd0c8e0fbc382861d1e9213c20fccb25041e19ec58a87c30ba21a6c0fc838b123a0d9c289420f962a1f0c2e8869b164a094c28d82690c6e144c1078625123e246c153420f9246247415341ed958207b2101c6630c4d07fe592851308ba1b9416641f9964a1b940fc868114c211720fccb150ba22c940fc81430a360d9c129891b0f8d07e658a87c3044907b65928a890cf9079e58f89a9151204c43c5403383e600cc0a041e583521b82018c03115e22caa0d0c1a10281077620a840f166906364b4826b0a4a07720c1c03f0e1e3b2a098cb1f10be07b208cce830db6398478b873f1cd23a9c75f84fb0956133a034c5e90e761f6c28e40638fb607aa018caf100c60ee4018815915ea1362018c031162e018c5788af5073a12b41dc80570c9a06c403440d182f61e92034c46b0f5e01a421640cb8f7e179a035c20303fe0502031caf108d62c940318909061a01ac1478283051a056458f836115122bd4098406b95ea018c0358031162e032c0688b1507fa11ac02b839d0f6e332407b8af11cc203fc3d686310dc20a6414b8e4b03c901ae031830d00d61eba068c30d00d61db43d740cb80622c5c1ce8b2500ae15642358b1f151226a42168265164e04642358031162e015c0318b25163e2a241ce842d06921edc186890900d606341df83d30922120c1b084850c0a05ec232865501a2032c13e415d878a1bda031caf500c504d669c81a682332c5409a839f0a4e16342c28631087e14a40c3835a80df3d241d34063964a00c458b855902ba0f4c0318283082e2c7c4d4818301362c52031c031162e0574031876d00de11ac02b839d0f6e0ff466480f715e2156473086af0f5a18c43708299052e392c0f285dd135a1f0c1ab88fd078a2c9c1df8b25087605ec1b8836101ae06c43a783850a2604620f2ceb30eda3b5c2ee87c3164a0f1459383411e523c5c1ed816d00163dd47a4843b1a720dc40d38dc101ae364420581db1b06362c0f1c1a51d39076e3e18ac10d0a09642c8856a838b088c1d64199935a2c94076851b08ea11dc28989230c4904661b78624820314c42ea813e81af148413480d70c2903662a683430b1a))))) (q (q (q (ReplayFast.packedGroup 6 0x2763e08035018201e203dc0a103dd01e63ed8b250a622b6c2d785c30c620b6c03c8111023a061c3ab4079827e198c2d084bb03d1018e4cb899b133a2bc4595805907722c941e28b270a620f4c1e883bf178211ac58f882106460c840c381510b420d84068809d0c620d6c21f80450a4a149c2328513162a0e2c2a086050d9e018c58b405195e22cac02c83b9164a0f145938531077e2f045778aeb1dae2bd4235807905ee26644c9805100f226645788b2b00b20ee459283c5164e14c41df8bc1138a01ec3ed8af1165601641dc8b25078a2c9c1df8bc115de2bac57a87bf0d0a2b0439d825907da09541c5881514b614f42bd80c501a501ee04f8af11656016403d876d15ea05ac3b783db02da002c2358d39034e364403c87ad07fa27144e587db132626641dc8b25078a2c9c29883411e2e3ca41df8f4917822bbc5758ed71b06362c0588151061a06c437780b303620c3417b8b2508d6205424681b70bc60ad435582d5006a040452e8a5b05f213fc0e3800708361acc05084c506b904061c5862506de0e1c0c784c503f502ce29e813f0a2e102c0598e4b01860d7c12d86e11b82022a04fcb150f5214ac3e182df07161a6c0bf82cc80a32c5c664805701ee0f6c0b6800b02020ff43b68d39162a069c3e18d9101b20e2c35782050e161eb43408685036e360c6c5805102a20c340d881070cb22c543e18b250a7a04fc06b809f0a362f7423a81fe813f1f0c2ee80d7135a0cdc2468aef027e146c0a482690c2a1bd409c81c503bd01466d283e50dc239842688b2b078a2c9c1dc8b2506823c5c79483d1077e3d247ba836101a210ec14f8e4b09ce370402887071b2e13340d681f3013e085404581ef02aa1b9a083cb150f862cac3bd83570a7a0e1c06b86e280a31dec028410187722c941e983d10436198458a8045013618141b080d108c903162c7875a8187392c23587ad07fa3d2416986e11b82022a059c1810a3e0b6c3cb40b1965605ac3b783db02da002c6c884d108d61eb41fe8e6113960bdc1e28b2707722c941a08f171e520f447a48f7506c2034402a843b0be218c438584471b820b5414f86e11c961ce46cb84cd035a07cc0458ec51d8e1b9c1bd833d02aa06d40f7407b80f227143ed899313322bc4595805907722c941e28b270a620f4c1e883bf15de2bac2358b1f043619841128821162a147c23682e900aa0d84127856302a20b941dd81e7098a13fc115407995e22cac02c83b9164a0f1459383bf17822bbc5758af500f20cdc4d489a3135a2c7c58a876d162e1f6c03d87bf0d0a2b0439d8255071624d452d80b280f701ec35e8af1165601641e8807b028a158c57a83d3049e1bbc03c8337135a2c541b08081135200c42868d39163e1dbc0d38d831b160f6c0b6800b1b221db458b816b07fa183472589a307722c941e28b2706823c5c79483bf1e922f045778aeb1dae11ac28b840b01862c5c28b87db164a2b6c3e085af006a02c431882d3018a2c9410687bb0f660be41c5860903e6080428c40c5887a0bbc1358967036e150c1cd82088187030c2d1851303fe0e2c1b78dc1031e022c3b38dac81872c5c3ed83fd1e9211ac149863105a61b846e0808a816715ec3ad408b9cc23acc7ba81e280f701e419b89a91c962bc45958059163e1dbc1ed816d001626b458a8d39034e36442688d831b1636941f284e70eda331c58b8af507fa32cc1e28b2707722c941a08f171e520efc7a48f7517823b5c0458b170fb62c94298877b0b5e04fc33184a10b8601ec31d408b9d66022c40a80991cc2061c0e984ef017a1bac352861d1cda3a0c27983ab1cd2394c6e0870481172c5c3ed8b250a6204fc33185a90bbe24d40a7407b927207fa03ccaf1165601641dc8b25078a2c9c29883bf17822bd4481890701da14f40a283610212026c58b87db0a2e01e412a87bf0d0a2b0412c891f0ad501e602c8af116560ee459283c5164e14c4076814506c2241c481853d077e2f0428b810701362bd45788059077e2cac1dc83c5164e0404235807b198e241c481853d17822bc4595805907722c941e28b270a6203b428b8d83047a2bd41df81010ede0f6c0b68d39034e3644268890907a205142b186ef06c22f9c47e83411e2e3ca47a48ed7006210ac6e080b30142168c28981ff07160dbc1c380f103f2063c262874902d601e40fd80c501860ae203dc43b089e241c481853d17822c9429880ed0a2e1dbc1ed816d1a72069c6c8890907a205142b186ef06c22f9c47e83411e2e3ca47a48ed70062022c02c8af116560ee459283c5164e14c4076814506c2020448389030a7a2f0428b8d8315ea0efc080876f07b605b469c81a71b220f442b18be711fa0d0478b8f291e923b5c6e080b30b46144c0ff838b06de01ea045c1250142168c03c851303fe0e2c1b7838701e2063c262874903f60314061808b055904966c18dc10165042648389030a7a03b45f38b25162a1f0c06b851b0332247c23b41078a5604240ff40b39b1608f43ed83fd1d663dd42358293016639843d6863108160b6c16986e10f2e392c0f14101964a2c7c410810680d701ac0fd4051828a01440808b1480b32bc45958af5006209f426c8f4915e23dd45958bc11dae2bd4018846b164a3c5c02c8125164a2bc45958af508d626a44108a8902f20a3c141828d02b21e040ab853100fa) (ReplayFast.packedGroup 6 0x1bbc37880991b2e39843ed816d0c5a095427f800b1b060e2c312813509a6363c078836f070e362c0e88067098a082c02e8dc10e7100c65788b2b00b20ee45928af508d600dc2d98d39032e05b40058dc115122c7c1fe83711c960f1459383411e2e3ca41df8f4917822bbc5758ed70ede069c6c8803d133a266c4cb87ad0062015c1ce876d0d5e08143858b15036e0b6c37087c301ae03640ed840b1b06362c0458adb08fe01e2018caf1165601641dc8b25006e2a247258af508d616cc6e08d39032e05b40058b1f0ede069c6c884d1057a0ff41e28b270a620f440688151007a3984277899b133a0f4c0bd824f0ac61bbc54084511e2e0efc7a48f7517822bbc5758ed700622c5c66380691b06362c6d283e507de18747368e8309e601542358b1f0f5a398472584d1057a0ff459383411e523dd4595816b056e0b5c16d82d30dc2011404587070d7601446cb4055962a32c430580bd0dd61c1472981191d39014610b8334808b2c5c3ed8b2715b61f042d780c10b8604fc08e807914c211fa01ecaf1165601641dc8b2515ea11ac01b85b31a72065c0b68a89163e1dbc0d38d9107a205ec2b1800b01a205446e083d3049e0ff41b88e4b15020f14593853106823c5c79483bf1e922f045778aeb1dae01445788b2b00b20ee459280371512392c57a846b0b66370469c819702da002c58f876f034e364426882bd07a605ec12783d10ac61bbc1fe8a8108a20f1459383411e2e3ca47a48f7515de2bac76b803102d61db415b8b1705ae0b5416c82d300d21b846c18d8b008a272c01e404595e22cac02c83b9164a2bd423580370b6634e45448b1f0ede069c3b68b1700d2360c6c5803108a20adc16982d90dc20b6c16a82d702d6392c6e0819702da002c6c884d1057a0f4c0bd824f07a2158c37783fd06e22a041e28b2706823c5c7948f491eea2f045778aeb1dae01145788b2b00b20ee45928af508d600dc2d98d3915122c7c3b781a70eda2c5c0348d831b1600c422882b705b2065c0b6800b1b220dc41e28b270a620d0478b8f2917823b5c47e80ed0a2e102c0614045866e0abc022803d13462c5c3ed8adb0b5e170c20f80550f76043c30a405585f209b41098ab702d214d43cd81e880a32c5408487c3135a035c06c833703b60bdc6c187ad1b16102c0288ed70cfe27141fa808a80a32c5c02b86af0e1606dc370808b15b611fc083403d8eea022c6cb86bb036a0cd201bc059077e2bc459583b9078a2c9c04f8b2506823c5c7948f491eea2f045778aeb1dae2bd4028899d132e018c3b78d3907b6069c0b68d910016134402a8b1719921db458a87c301b20e2c3428d831b1636941f2807b007a1d1c01b83290ca21b3c2738dc103d61de43b18192807b01641df8af116560ee41e28b27013e01440318055162e33245928aeb0eda2bbc58a899717821f0c06c838b0d0a01ec759876f07b605b457a8d39034e36446c18d8b1b4a0f941ce800b09a20ff42988f491dae0c847258e610d5e081427381b705b613bc0598b15164a03641c58cb1017a337c66e83a30cba197c40f86b508fa2adc4978b37007a11dc18e86d7016901ee5788b2b00b21dbc1ed816d08d62bd469c81a71b22360c6c58da507ca2bac3b68aef162a265c5e083c5164e0ee459287c301b232c41ce8057001613441fe899b133a14c41df8f491eea3b5c56d85d51cc21eb435782050e160c840db848105b61b847258d4d09ce09042778079015211341d1831d07961bac21b86a50cd6394c736840709e63a7408c407995b609ac3aa81e880ab2bc4595805900a2018c3b783db02da002c57a8d39034e364426883fd132e266c4ce83bf07720f14593809f164a14c47a48bc115de2bac76b80c50fb62bc4595805900a2018c3b7846b15ea266c4ce83bf07720f14593809f164a14c47948bc11dae1db402a809d02a20c8403c87bf0d0a095440a813f0a7a02c203cce6107fa392c1ed816d001634e40d38d9109a2360c6c58da507ca139c2778eb3198e2c941a08f171e923dd403c80a9089a074c6e083ef0c3a39b474184f3075639a472987050dd60c7405e824119660db46a640799c9613446d283e509ce11ac3d68b2b061a2c941a08f171e923dd420580c30c6200d407581ff02860dbc00282c70dc237046cb877480ab2bc4595805900a2018c3b687db0ede0f6c0b6800b08d62bd469c81a71b220ff44cd899d078a2c9c1dc8b2506823c5c79483d1077e3d247ba8bc11dae0d84068814500aa10ec6e0844700f23acc03d87470b42049c2d485df1b06170c6c581ff125e39843d686311d8e3a74169829f0dc2069203dcaf1165601643b68af502d61dbc1ed816d001611ac69c81a71b2213441fe899b07722c941e28b270a620d0478b8f29077e3d247ba8bc11dae0c8409f8e4b1cc21eb4318811105aa0b4c12a86e11b06362c39c8d97099a06b40f9808b1d8a3b1c20586e706f6170c0aa81b500f5031658a8cb10f5214ac3e182df0c160e2c34d83210d0a07fc0a18e4b1cc2360c5ee8ab70312362c7598da507ca139c27780b3017a331c1ce86af040a06dc16d847d125e260c1538273007a1b5c2e0831d016b122c1208a951a9902ce5938b2506823c5c7948f750dd61a9430e8e6d1d0613cc1d58e691ca6370438240b1816a10f204fcb25014e02ac057868114c21a44082810308d1)) (q (ReplayFast.packedGroup 6 0x71c5914127963a192409341f180f22c5a0c5c265073a0c5a093c9ef1656132c1df81a3035a0a6c24d836f16322c8c32989f113e617b45908b2917da049c1478283045a264c0c54127948e2c845948031147a2c6c3ec82a1006a1adc18989f1077e07c40e4807905ee2c5c09385290cc60c74124432987de0a2a193c4110b690c7658d87b10f66072c24984a10daa1c542ab43179642105c1bc813c82d305a44be897902850c56120872a83172c7c59188211512062c03943139652118459043099b2e1caa183c7d90ef90bfe340852c84432984393822085f7158c16940e381c61ccc36c86830ed10bbe1688d550db20a1c69d8768850b2c6469c84130f1d08f611e828485d73a1436d42e99d0a1bfa173ce8509e509be335826e85cb19ac73742e38c3a09ba170c61d1cdd0b766db86a485b736dc38241998332363a16bc1991b21002e0cc800a82db05b46c742d582da3642140c16d001502f605e83f084f302f42134261817a3632114c229078d03de11483da81c703dc1e340898112038a0e2c1c51641081613082048233046459441fb83f62c8a0b7c27902dd09ee13d8b2a8447088c58f41ef850207ba169c6a9165509f613e8b2a820b21744858104850b1344142857285a303dc1ed42cd9642370415e8199001613446c78d8316322ca41578b228477365c1fc823a859305b40058d9109a10a261e5828882a33c6427b84ab0aee0542163c615018e098a030c06103ad0ae6271866e856f0ef4220855105e6033215ac9cb066d081609f867904090abe1578b1c8563144473084b2855f00c42ad8b1a855b12c400dc01b089a1c22153c03116350a9659584ad0f410a6658b89cb03550a5e0af8699038719940e142719d8a261c76341939e922ca459581ad1eea09c437e83b903250a2e7308b2104de13bc37c861c818718a4061425f9642097c14542938fce154a145c28b08590a1e58d8d4b08260962142c0eb07dd042608481cc84ff23f4591427d870a2e7c14241418056050213dc4ad076a126a137c4e91cc239b2136c69304050906114824084bb360c0d68d8b1b82365c6cf825b8e0a1c246da42599aaa1cca12bcdc107dd03f62e98cb281c32c8c07e89af01c1077659a828714c6077459342558c8a2c92124cb1d0fbe019211fcb2311fa03f211dcda31b7106ae58b87e70355074e22681d2846b26ac4d182c08457241c16f41e796562ca40f389090455089e730866b1cda13a42fc83030db63af427d84ab0a063b3c1e186291e623d041d3830704220bec1248f3d1e5e3c7401f8ecb044e3ae2115cb29045a0c6210bc217163104d658b85af0fb6076c4e580f90269053e0a78b1883a304fc19081d081a71a0406942279ca61cfc7534223937209fa10bc5270879085658d87df0582124a105ca89085108262be8308840b15a423140c39e6214140614201889609ea0fec0d90c6907ee2c580fd1312050a0fccb2708c20f14175416f82de04f412781ef847e08d20f6c01f00422c84141824d04ba11840b941e789920bfa0f2c78501de1df203dc51f00f5078e594844b0f4506ce147828303662c7a0efcb1b0a721c54131414991ee1c8c0a441298b4e25bc4b3407f9652105c184402f805e01dc094807e83b72c5c2d789cb0fb617a420f41d38b361afc058408986d61034158407f811201fa0e8c63d0209071e58f89a90cc10386238856d011e03820e2c5fd028106d60188b1883671af429b411984ce04620d4c7d900c9069e594828d0c25069659480311631068659483c9061102f605e8b18833b17442c689b90c6e149c3e18610833305b469c8196832b2c7c2dd845280e701cc591418d831a2c620c9c6d1165504b659189b90259035e06b8b28817f02fc59041878f5e2ca20c2c71d165504164f8810480f301e4590415d82ba2caa0c0c7c1162d05fe3608b2282f308ec591416b920217520abc09709b5006e00d801701610076010801d016105560af8185092d05465928f1909f900ae167802b0859053e3e1811c82932a54245414781a20c5a09cc681033904de55b8abd166d04d62e18142824f2c5c29f85e50705049658c87c30d6e066a08ecb190d6e19b208ccb2908960ee41de41118882043e57a8b1c82132a3419841078d8a2c72025c04b07f5041640985ea82072c9c13285ca82033b3401f40eb9b16369434f40d9806a072206bc0311631030e7a083a70185034e2938a890dd9031658b8cc90236087a061c4b9096e2bd410840c196320b0435b80c10d1a1a52060cb190d6e0b0411340b58ca62414264849881670a3c2ba8b208163357c6b08b1908262c6c0d481a0813f10e4594409d99662c5458b8cc90236196a04cc22907b635543998241063a1bac6c183cb032a1b3421b408b8a4a1852040c5470d9101f60f68b2480f72c7c544866080f30e740e4406b8b0a15c2019c1470065011625782dd008901a6592881f0d61018e18184f480b313740b54055964a19ec4f9834e80a30b4c16c806a808b36ac6d682070dc207f417182e6807b19ec1904037964a1a04530838a80632bc45958059078a2c9c1dc8b2506823c5c79483d3077e3d247ba8bc115de2bac76b8af508d614c4018828f05060a342198417163e392410d824f0b6605444d48821162a32cc112813100fa11b404d80810452056409f878b045a0eec09b8b1707b6) (q (ReplayFast.packedGroup 6 0x1405a8363004e008c0148107163234e40cb82871636156c6c18d8b163a1f6459284ad163e112c1dc82d50692352c00584d11b820fbc11b8af515e22bac5e081111e920adc179863f005a193458c8d39032e0b541a4800b09a237041f782371c960b8c58f8b251d3a0c0c122833f1eea156c6c18b1d0fb212b478c84130d4e06b403a81471b2e0834659824102a21cac72982e500662c7c74e8559067e3dd434c8b190ab62c743ec8f190a1a0a5473a8ed70eca13dc255859f1d4e3afc76783c30c52092c78e803f1d963ae475988fd15b609ac3a8801103f62b3c09d83a88023079407084730cce00440f04033811200642a383e9073212c479483d505d61cfc27b8ea71d7e030c3a0402d964a2c7c22583b9163a2c6c3ec8af5056e0444179863f067e3d245e08af1095a392c78c8dc10bde05c41f380b91d3a00cc35381ad037a07040dc81471b2e03a46d580e51b3e00b476b8b170b020e641598eb3044d00ce256864c80230c7c564400d895a00ca002c0b506c605ec0138023020e2c9478c8b231d3a2c745788f751e922f045778aeb15ea0ee458c8b1b1a72065c14382d50692352c00584d11b820fbc11b84130022003c0068b211cc20a2c18180050156029419f87d90486360c26c83310b26362c35380751b2e051c3dd86991b3e32cc0f2858104822b6c56786fb0e563acc392829b09623b5c75e85f506be3b3c753823907863ae415f872c800b2c6c58e87d91d3a370458c8b1b1a72065c14382d506920fbc6a5800b09a208dc14583031cc22c845928f1916460da458e8af11eea2f045778aeb15ea0ee40028b231d3a2c9458e8af115ea0cc459284ad07ee370458c8b1b1a72065c14382d506920fbc6a5800b09a208dc14583031cc22c8478c8b1d15e23dd47a48bc115ea0ee417b8b1719921da40a886fb053613dc0898b1d15e22f0457a83b916362c641f5814682270d9472a85f51cd23a9c75f811315e22bd41f5411383d6083408984230812062c7948ed70685001675982431b06136419886a700ea051c10687bb196609040a886fb05363af427d8005014e077c0668355162e0d9454a81130bea0d7c1f184090a1608e2002cd971636104c6a58cb304821cac3538f19060a001458d83e3067e2a540e540059d9e08bc0028b21163604bc3928acf0f360ea2097cb1b0396169454a84b107c608e2002c3550286001411c84b11b56151c37081bb025e03a41448115198d08e62fa8ea70471090e2ad8b18847339845908f491e322c9475c8ecb048618a4125833b04723c721b4cb1d15e22f0457a8b19162a1f0c1dc8b1b0fb212b403a864c869303ac2ad8d8285ef2bc457a82b30d4e193214dc7650bee0baa0a8c4130e5e054205ac0b5164505462098dc10ab60d2205fc31b0b0102d658e8af502a234e40cb8b1902f60a1c16a8b1b0826352c1b58cb304821cbc17e800b09a237041f7823706d23dd45938363164a0ee458e8025005226a414d8d970ab6360c25682490e5602d41378e610df602fc0148363164a0da45908b2708c20ee401284c901fe068a05fceb3099207240d18ed705ee0cb419b8ec5017d0d266c1824885730ae401f4151964a2c7c59383b3164102fe7308b27164a02cc2258f491c92394c1a48e6902a202fc174429b86d22c94593836307720a6a1b5cb1d15ea177458c8369164a05ec58d82d30d4e1f640a3436995e22c721b2cb190826370469c855b01390d8e58e8af11655022e58c8a890cda16d404581428187138c15c8ed1048608bc0614113962a044c038433b9e920ecc19d435f9caa39842fa8e691d4e0ba475f84fb045e3b3c768835d87ee3acc75c418b964211840c5423b8476360c07542e19ca60b820d9c0350365082e1058b2486b72c944f8848686af39541ea42b985722c8a0bec7db0bc1041e0be81071635051e0a38b1c86ab1a1c58f83fd16410d462db8b2086930d24173434f84520a1c69d434d8ed21caa177cd4b05dd074e0e9872a86970bac1a4ce611cd10d0e25583ab0ade3acc25a8628867b0c842d8813e84472c7c29385cf04450cee794856e84472c7c1908223027d0cd61f786ac82132a240848b1e86632cac0d682d286572c8c0768358863b11e4593422984521ccc36c868304810c4e592881b0d610a8625880b10e5509263a6858105b607c618d8308824f2c5c663860b043d036e69c82788027004c590407b8d961e02009c127165227bc59589f3077e1924591801305062c7c41080db16462ca40098283163e26a4147807b1631036e29480ed01b613940ac87808367015c195407b80f62c7a009cb230c922ca42308013148e28f41df820916322c740188b1b0fb20cac01a8078828f1f0c032401592da1c6c3c94013962e004c29485a9024d004e3248a3d16522c5c0f88145163a27c44f985c5024e02844f78b2b148e0efc00986211642132430b824f028e06cc58c4013962e092458e80130d7a2c62009ca3d16420efc4f780151656291c58e8b2903e2051c009874b01a205640f38b22828f00540098b29028e08243a5424993de0efc0a2818483e3118459041c7871a1f0c1d041279632049c5948a47148228f44f88b1d038e2c8c590803116361f6418382a10cc600d429f81f0838f27c458e812716422ca45238a41038e1f6458d80311645071e1418b1f15120a3c3be86630a3e) (ReplayFast.packedGroup 6 0x32c407b8b150c16331c17582c905aa174c59283411e2e2ca401e89ad0132365c11d8b1908260d9c5908e610e060ff476b8e9d163a2bc41098513025a0efc1e280b11e52360c0f882370516370405e412d962a2c5c58e8b1904262c6c5788e9d1dae00f404b8b2107fa02646cb8d4b024e32c43058cc705d6104c3818e61135a174c1b380f705aa08ec1648b2506823c5c3c08d39075e0b7411b828b1b82156c05e8f29002604240ff40b1962a26b42e9812f0409026658a89ad1a96049c58b8b1b0fce025c34c8cb101ee182c66382eb05920b542e98b2506823c5c7598b29007a0c6c18f8e9d1632104c1b38b2105fa0a0c096830d12123b5c58e853115de084c35b82df0a2602c41df83c506c23ca40a2813f062220546c1862501c22af43cf8237051634e404c82f1060612ac2818261042209141a186b9078615e4762822f065a0cbc24e40b1962a26b458b85d316320d9c04b8b25163a084c2898ed7007a2c841fe8d4b024e32c43058cc705d603dc16a8b1b08260bf47308b29063e3a7416483411e2e3acc3268d391b820abc0a8865b07de1bec1788721046e13ac181870d09563ae415883c305960984108824506861ae415a8f290162004c1ee81cc825b2c544d68b170ba62c641b3831f099a025c58d8699164a12542aa83bf00d216d458e853104261adc0ff85130286181c5e186250a7e11a440a80ed0ebe1dac096431f95e22c72184c2b506850bc60728e6085cf1ae41a140bd9a963acc6588cc7024e02f407283030956140c1308211048a0d0c35c83c305b715e414482a10ea504e625583c30271027e04f8f18801709e400542d78332002a13cc2f705ad04e635c82cb027102fe07080bf06120b6a080c01f038e1b82058ceb3064a0404237837709ae02c419d41ab83562c5a125c62b0c7904ee1ab813a83df0f0418581ee836b0cf435082e683130afc794859682730d0c12582f0823f140c2bc82610786062410840978696025a08ecb190b6a04e40a14097836a2c54593827916520f143248b21007a2c7402b831f162e1f9c2e9828308c213240e181f903462c8c58c8125135a14ac0a387c30212172418c81e30d4e047402482510f02050c0a28025103e198c2a28625023e025a0dacb1b16462ca459081b516390ab607081f084eb198c13a420587da0ab4102434d8e3e2c8a0c4c6b906860912057c0a9015e06221a5caf1163901be7a1806e84973d0412543439e8201ba130cf4904c10a56252829485cf0b9c14a430386060a5219ec2e709ed0bf639782fc864f1cdc754430f9632176c28d830f0c5d0ab61568b14863f2c9c01e8b21073a09e43248b29078a18cc23081c300a60874024818515e22c720cdcb190f86066c08e86e2847f08fc591427584ea04fa188cb231582240c2df412d871a1cc2069cb23163204943e186b701a604b20d5c53f03550ab628d855e854f1c4c38b832684f32cac5788b1c84eb1a4c188401d803a16243c8409f813e3c5a124c4d50e01086e0188d3a81a71c44069407586322c82035c60f00e900f658e8b2900ae2c8c58a8b190f862c7c10d803d054e2c8201ecb1915122c54293806b007a0a720dfcd391632392458f81bf0de600742cd87908467360c69c8d9704f22c64156865a84272c542e887c30d35070613a8212817b360c69c82291b162c6405e82330b02183c6c182490b0201d62c981c080af2c9418f8b2100ae0cf45958649162a2c742e88b190f8601d41698b2880eb2c743ed8b2900ea11ac0ac83b904110cf65788b1c84bf3ae40e3870c80af0cf418f8b25162e2c841ce8b2b00ae1924594846b07720b4c12f81a70ac50cf65788b1c863f192418f433b8cb61d0218fcb1b16322ca4592831f16560ee458a8b1d0f8617741f581a880d72c542eb806a863f2bc458e42f585ea2caa14dc7650536007c0e386e10b010c066a583011635049e658812716290c5619287910e1d000e0018b228543360c23783770542000e0108547000508fe3748142802b005411f430581da16820f8c79f03e20b72180cb191a72104c18a412d84d604b204fc2bf0a910016002809e85f703dc1a74189939623f40c4416786ea059c1f142f79a7208a206bcb2301ae2c82178c245042107ae75c81eb0e190bae69c80e285d3141c16582bf1e510ad678e82b485cb0c0428242cb8c52141215ac6291e650ac675f8ed0852b3af427c42899d7a3b42140c28109a1002e00584d084c33dd41d8424b9eea12e2122cf75096d090e047841c84732bc4595402d877e00b200ac969002901ee557807a835306a458e403380662c52110c681044102f611c80bc81cb03945904239845209820dcc30309ed03464d481b8816b034405a41d383a612c2110c691044107062cd844d038108be1c482710e3619a2113cec51d8e071c0f58442804336b43ce8daa803f008400f835083d70294053835483c302b40578354838f005c00c835083831a2c05841bd819e031c21f417d82fa2c5a0ddc01d0d9106e647e82b482f72c6469c859b069905c6076833c82770ac4753412f964a2b0440a862482271cdc17440e58df60a6a061ce5301850386397874c81870b941a540b987fa0eda05acb29078a0b2a04bc6531341022617d8b2a807f17643e1851b0c2100ce0498097038d00b61dc83c505e22c92008cb1b0e2a0fca002cb2302f6)))) (q (q (ReplayFast.packedGroup 6 0x33245948b1d16422c8c01880d71b06370410941bf96422c640df820d163a2f041088b1b165200c459140db81b62c8a0dfc10f164a2ca41dc82508313365c1198e491b061bcc08081be817b2ca41dc810f04a101de0c48d830035012e201804b00ee0b3a010cd971b0602f4010412f964626a457788fd16322c944108a8902f205fc10f858b04aa25a404586810f8a1eec346812f04d5084e1228b188043331c58b84b1004208ca037cf19164a0ad4174806f02f5011606b8d971b82392476b8e611d66084c2ce8eb90ce2011419282270de5024e2f4809304a5084e6c180bf042504c658f89a910422a24298813103a106a610681a9163107660dc86a10529073e0e78b7503b10a4606181b885130c0c35081b8801b00346cb4275811e180c1f042618af20f0c06642299636352c1b240cd9e522c9c5928f170682098201dc03b162d006e69c8b190452090400d40b196361f6431f80cd0162050a11fc125047d00360d6800c83670e7414b81b30c6504fe5908283027d00165948b2504d202240d78004816b02d459442618a060b9c0bd401b8862006a034c2cb1d7201a40bdc26102f506fe0df8b20822b045458c408185ee020210cc6b704e901c60388b14840b1f9c10240b18bda02c2055c55d1651028e05280aa8127024c051400984320022107c10f041d01860d68061098105ce0b98b2080d7360c035427d81d608f4194420b8d0229f410542459a72049a0bdc17b00c209120ddc0610375060e030818284c30184130427b80c20bd213cc061066102260308088832701840c9427780c20a92139c06104f909b6030827a83cf01840f3426980c20b4a0aec06102b90616030818484cf0184377425f80c20faa128c06109b10936030864c8267018409941a380c2068a124c06104a108ee030849a845f1c342ce8e6080e3160c038402980520dfa10bc39304d504fe1268630807700ec2d5813e831b2c643e1821680b72c6402d818c843f2c8c4b58390812b02541be817e81fb2c6458d84131a72065c1438d4b024e02fc66480fd0481084e2ce8032808b360c02240f586de14bc07a817e802b005459140339b0600ca108c6a7035108164e585390b5e18d2101c3f70da61c3436f859d0f9a392a08ccb23163e2a2408c41fb8ea207ea100c28f07fd028e051826c80671c34019817283f72b6c13b8202837b1e5409b407396361c540de826280ab2c7c5928a8904aa0154340807283d733240ce8cb280d7038403541e182ca04da0e9c5cf03a100ae6c18b21024e160466386e1073a00aa093c0e31636352c20981268103331c58b8d83017e160410f802180420202035cd830f3e01ac0f840ad9b060b440b682ef01d6352c58d8b191a72104c3b482ac80c32bc458e405f80be0182055c0ab015a08fa0c4cb2116322ca41578b2280df0d0c0c4806e839b047c18e41bb8d72141c130817b048a0d0c0378f391e7616642cb84190629069647e87cc8013137c233800881af2c7406b8b190ab62c6a0c1cb271e560afc28186b904c20d0c122817b821e08420bac4ef1cc104b62ce8eb3025905ce390813b0df21c32096c12d014e01b208acb1b028616d41634043822a010a036ceb31d3a2c8c2bc828904be102a021c04305b201b20a0c719092504e63a18342825f0be40a4412d9d3a030c2ce8e9d164615e414481eb067d049e3b480be80eb0a3c03a407780ee0502091cb2908c201fa090c46104ca05ca08fc7e702e9046658f89a910ba20443c640fb96361f5c16140db8da60d7415840c984022ca205eccc71a721da40bd8cc7162e1cac0dd80da813f3a7416d8b2281332c6c7628ec7071209c41f1899113162a543c3400b80162cac5788b1c80d30c9418440458542060c019c01f03c204040e9402d868601bc04f859680171924594800b005a00cc1698af1163900ce01e81b1035e0462016cb19007a2ca4005844b07722c5458d802d0d4e06c40d78267163a153c2ee87c30ee100b6594800b05a62bc458e400b80162c8a00dc581003602fa005cb1d00160694590400b962a002c58e85dd0d4e2c6c3ec81471631002e5918b2916422c6400580311639002e04b8b1b0d322c645908b15135a2c945948b1d0bba14c43e187d90d6e00cc06480fb017a0bcc0e584930286002c1868909008a1e041df802d06c2048c417814506b2161413a4045964a025c29880330286207c34c8b15135a04840fd839708f62b6457582c080172c6458d8b1d0fb2025c34c86b7017a0bcc592853100662c542ee87c30192072c0a1833f01322c840d98b2908ce116c07d8f290a262bc474e8cb1001609e417d839d007a0a0c73083411e2e3acc03483bf0c9a04cc3bb84a91b2e08ec0db8dc1055e0a441f78d83008a08dc14584311dae018c2c084ab01ca047a034cb29012e19dc1248068817b2c8458c8b25163a025c298803316361a6458a85dd0f861f6435b80c901f63ca45788e9d1962352c005827908260bec01e8b2905060ff4730809906823c5c75980bd08163b5c69c8dc1069209041f7807d046e0a2c1818579027103ee5928b29012e004c1e281090f0207fa064cb150a420324134407d81ca1d9405f86ad1b0601f472540bd964201343d540b18cc60c1409f4033962a17744d6858d006609cc07d832a81332c8c04c8b21034a2c7204ccb231a96049c58b8b1b012e) (ReplayFast.packedGroup 6 0x1a9c3ec81471966365c6c182fb0862066407582571d3a2bbc35b82110f762bac59180991cc209f40318021052e06bc76b83fd002e006c26a84bf098a12240138b2100022c9c5948297060e02843ec81e5001601641ce810f000a02ac0b781e30896045c0a282f3056e073401940279e2e12ac06683c30af201f407280c503be097200dc0d7035a0004593800f163a2bbc35b8bc104221eec3ec8aeb164602647598e9d1b06352c0cc8dc10d4e051c65982fb04fa018c73080eb04ae2c8459482971b2e05640d7800506823ca40878ed7073a005c013824f00a60c0400d870b01ca1b842bc84b1078605cc1238eb90a060c9409c817a804f035c0d68d971b82360c76b81a307723c5c00d84ab01ca0982011ce490d5a0a6c2bc83c3048e140c0bd8d3900360d0c12080450e8500860028b2706823ca406b8ed7010203942bc83c3048e140c0bd8021068605cc39e400f96422ca458e80311645000658c800b00022c5c04d8cc90992043c002841300462ca41e281a306162c8c58e86b716420e740848057006239840c58077001e06bc3ec808900f60934013871504c600d406780c7039218cc1004027800a004c1e281090992035c0d18b23006e3c5c6a58e9d0ca60d047598d831dae07fc19f80f500c62c7c72584ab07fa34e40568dc10ed2049c036859d07861c3403440239642000458b800b013613240878b29078a07e40e181a306162c740c580118992043c59483c503462c8c1858653000a0424230800f035e01240d0808900f6093410e81e7051e2c7c4c982250afe208407a820b02850006264810f1d66001406b8d831dae2ca41e281a30ca60c341858b231d3a000435381ad035e158c58e8dc1028a2f045758aef0fbe06a40088001163a1f7c5778aeb1782132406b810f16520f140d1830b035a365c6e081af0d4e3a74591830d00163acc0028d831dae02d458c8d4b0826084435b814703321eec6598d3905f6006c12080eb047a01ac1378023068202645908e610316018c1fe83b301ca008404f8f1702e60f0c25580688047043c2648b29078a068c1858001035a06bc58e87df0d4e2f040058b19028e158c02081a916ea2c8426480d716520f140d1830b061a02d423081c3009a048c1d98161004e00940b1814d027e052c0384011963e39244d48b211cc2062c132846102b2048c0d382970aea331c1048b19004e008c0128057042602b40a385f10802066413e80c30b3a04b419b8ec505120f0c42e824700221f7c00982190b52047c20f824314922b3c074864f0429004679581f903760f6478b40018992043c59483c50346002c0ae824d0952004458c8b29078a043c12680050992068c3298001163e03d459189a91042004c3c0826d06262a2431280550b6a2c840ff8a63145e01d413285390d12041c0aa401180222c84132846103f2070c141804d043a01241248025039200bc176401196520f1412684a90992068c59180050f0205741368653163e03d458c8b21163e001454484c916520f140d1865302fe2c8c4d4882106160c3423081f9038601340af820b01aa0a3c05981870412020c0ca8b1d08aa004411883728003035c6c1810f09922ca41e281a306160c3405a8d4b03320014009834104da3c5c5918781049a3a743298eb31dae2c8473083fd08c20a0c104820f163234e458e8dc1082600dc0cb87df04b2077c075827d03fe0cfc1f7815b01ea018c72584ab0d5a1d942bc83c3059605ec1a182b5064a3ae4386859d02a2084c1208cc7196608ac4d6858d0c6e00fc000402f827e10041cd8345005e021c02880b6808701cc037400180161adc1ce8b290fb20a0c14b82650062127438c804301ae026c23084c9078a00140d9837f009607140098a2f0432000440a83170ac618940a9836f00be101205dc335053501de177801981ae360c0cc8dc104f9005e00c801680df2a24410869904e20cfc53086810c7e1c442348255152a2a6c0de406d8d5a360c07080bf053604b202bc2ef0436038a026cb270992040a00bcb21009a005c005813f00860bcc0a0403381760432006c1211641001658c8b29021e0034592826903622c840f78004801b2c745928b29001a043c13c400d9642087c65980f701ae360c0b68e491652370403b8b231d3a3b5c0188b1b1a960bec07583ef0186015c5918b290062352c10f8cb31a72090403b8e9d1c92370406b8d8301ee05b417d80eb07de030c58d82970d6e365c0068eb31dae004401983c30af201b4150835680af0d9409d80db078600ce5918b290062352c10f8cb31a72090406b8d831e323b5c07b816d050239246e082bd05f603ac1f782e31d3a01dc061828909562c6c209800d008a01ba006cb291b82035c6c1821f196603dc0b680771c922c7c74e8b2300ae3c6476b83f716423984018859d1636352c17d8413046603ac13e80e103e2030c14884ab001a036c1e1806f057200cc592810f04f100ce01987d91e322c9406885af03060c8c15d4033962e332408d8188801b3a740df8057164a035c3868033003e071c00642339a72090210fc5dd0f862c94594821f16522c8c0188b20843f2c6c108864904d101de5918b25043e01dc6598b1d1652089c58d80311641089e3e18b290ba60844270826880ef2c9403b8b29021e09e203bcd9716462c745948dc100ee352c0188b20843f)) (q (ReplayFast.packedGroup 6 0x43c58f8b2301a201d4008cb2716522c8423083c5021e07e40e18265005200440c240199782000414c80351cc22c840ed80251c92370406b8d83198e0b440b68281057a34e407180eb07de0b8c58b8b1f1632173c35b87df13962bbc575810f1652001476b8b231d3a05e41fb88fd01a208b4018885d0646084c03280c30b3a0a4408587250e1a036c1e182470032064c057853101620bcc07f4025802e2c8a011c001000a04140fd401f800a14c40e8401b8e86141c016817a802f000400b8b1900332c845948b2708c20f140fc81c30992043c00881a3030a0c341a3828d00fe00940e44017800200143a881311631003e0008b1f164200f447e800502f2003c1b780f5012a108a007c01f038e035c0f981ad163e39dc73a88f5164214ec01e818f15d60302003c00f000e2c9c6e08e491c962c841fe8e610006065c6a580d71b062c6410984130d6e0a1c03e8cc904821f9c00b40079cc21ab40038764801f2c8406d801900160ff45948297001d006600583fd0e1a2c9c6a58e610b3a05cc72580190bd208a200cc005104226a40008adb0fb22ca414b88fd01ae00642d687510e8e090c3c481ad035207dc0e781d501e20dbc12a817f10da255419b40198002001458c83650a62074a007c0db0e1a00140008e610b3a392c0b585dd164e23f458c87c3151214c41018321061e0742005c197164e352c00088fd1652001406b8d831b822c8400582970fb22c6410980fd0d6e0544664824103be02bc659862d135a051c2c084311b2e1d7c11f8a6105fd002e1438b18800f0ff4590400381ca3982000cb1900021f6458e40019646370473080d71b06003c6a581991a72065c14380eb07de3a740058003004e001c58e86b715de2bac76b810f00022c9c594801b04d23c5c00c84ab019a0f0c5908eb3013215e4072802102a2084c1208cc9002f32cc0ef801680432c7c72580b8802f08ac00285310d6e2a242e7852902e2067408e40039d3a2c7435b8aef15d6035c6c1800f033234e40cb828701d63b5c0878001164e2ca400d82691e2e006425580cd07862c8475980051b820fbc730800301ae360c00781991a72065c14380eb1b820fbc01780d71b06003c0cc8d39032e0a1c0758dc107de2c7435b8ed7021e00045938b29003609a478b8019095603341e18b211992331c0ef80230012365c01082970862005c12d40038af23b1476380031322262c01c80d71b06084c2c08cc7006610c201cc12d1c96022c3dd8098806700246cb402f84260392005cb1d0d6e035c6c1800f1a96066469c8197050e03ac76b810f00022c9c594801b04d23c5c00c84ab019a0f0c2098b2100163acc002805909522c7c724824d151226a441083bf006e01cc19f85791cc237041f7806d0d5a1d943b4824103d60d52013cb1d1dae043c0008b29003609a478b8019095603341e18eb3004e02341ba85790d6e2f047308b2100022c9c594829701ae006c0878267061a129c12683d3082e0d841df8653097e081c048808d1d3a360c0078d4b033234e40cb828701d600146e083ef01ca054410985810482332466384311966077c1ce80531b2e051c4d6877303ea0b14289834d03b9009e74e8b1d0d6e2bbc5758bc101ae360c00781991a72065c14380eb1dae043c0008b271652006c1348f17003212ac06683c31d66001402e8dc107de14c401380d71b06003c0cc8d39032e0a1c0758dc107de017474e8b1d0d6e2bbc5758bc11dae043c0008b271652006c1348f17003212ac06683c31d66001473080410f6600bc0028001164e14c459483d307a21adc577800b013604f40a280ed0cc600045938b2907a20f4c005809b027a2c8414b83bf001e001401982f308b610bc0e5849301f62cd401c81190e2e0782019c13d00a6105c1ce8631062e17fc0db8157163d00be0198b1d1cc2035c6c1800f1a96066469c8197050e03ac1f786b71dae043c0008b271652006c1348f17003212ac06683c308263acc0028cc7005e1da4725807d00de15e2013ce61049a01043d98747006600fc06b8d83033234e40cb828701d60fbc3b280e50d5a084c7258027199101066e086b7032e0a1c6a5841300ca051c3dd8cb30132090403e8578807f15e40b38221067d00be6c18213018608bc06d402786de001454485cf0a5203b407a81fe804703947304021800a2c7c5448e491b821adc06b8d83001e06645908001164e3acc6cb85310042008c2bc8e6101d610c405d40199b82009c58e800f00320a1c69c819680331adc06b8d83001e066407583ef047a00045938cc903be331c590801916520a2c14b8017005d009e06b8d83001e066417780eb07de08f42098b21042609bc0138e608067029c05280a9022900be7598b231d3a102c03140279a72360c6a5819901d60fbc75982130ed21bec0708e9d004d006600c8b1c804f0a6c1814019963e00045938b23000a2a2474e86b7001e3acc29880210046018c00c402385ee0bbc6598cc90456088a010c005163e2a240878001164e2ca400d8269001e2c8c4d488210085006e06b8d83001e352c0cc841316420004593800506823ca47598ed70d4e06b458e8dc11b2e2f045758aef0d6e1f6410881470f7632cc17d80eb0862095c5918e9d0132398413e806300463acc0058001164e2ca4209800f1a96035c0d681b1164205646e08b1d1782) (q (ReplayFast.packedGroup 6 0x844134400f8012392c00580d71b0606640068cb105f603ac6e083ef05c20b5c27382e3163a2c7c59083fd012e2c54002800f021e2c6469c812500222c8c4d68e610b3a044c011801c802309e4594400f9652138458c8b2300022c74006809705661d1458a87df002a1adc2e9800f0036272c5908005135a02f40578017004614fc010400d963a2c8c590810f00322c640068b2900122c7c14180110631003658c8aeb021e001400c8b29078a00343ef8009163e1adc590810903be0a0c1d9839d0046036413187130e2e001400980371652002458f828300022bbc2f487df1396268c11a813705f22b340b481ff073a03bc07c81fc80470004002801316520f14084803704d6002458f8283003623f42f487df13960e743c0835901b2039c0ff401980122c7c0068b2716322c841fe8e4b0016370406b8d83033234e40cb828701d60fbc17082cd05c61f7c35b81df000223f44e58005003214fc730859d022600740104019821e2ca40048b1f001a2c64590828307fa392c0058dc101ae360c0cc8d39032e0a1c07583ef05c20b341718e610b3a044c01182f303c6006474e4023964e1adc0cf4021964e0acc3a88adb0cc614a441d81910252144a00ec10f165209e474e80188037000435381ad056500366e080091a960074725800b01ae360c0cc8cc905de03ac1f782e1163e2c841fe8e610b3a044c16682e3003e002c0048e4b1cc2167458f8b2107fa035c76b8b191a72104c04e8741064e036c1e182471d3a002c0048e4b1cc2167458f8b2107fa0c9c594828301ae01640028ed70572006c7948f2b08c20d04172817b06860ad478b84ad0766032426f809b00f207bc00680530316158c028804703ad00765948001000a2c645908b1d0bba1f0c35b8211003a0f1459188fd135a19240848781033500760048e4b0016035c6c1819919920bbc07583ef05c22c7c59083fd1cc2167408982cd05c6007c58e85dd16321f0c1088b29003a001a00fc1b5164500763248268800f035c6c1819905de03ac1f78d391646001c74e400b9632002c6648b2901ae360c58e8dc104262c8c0188b2080170024725801d003e3a7401082e3001500860048e4b0599007e00083f71645007659480d71b062c746e083ef163234e40cb816d01d60a1c59080311645005e2dc82930285002e004800b002e2c847308021037206b458e8b290002001458c8d390d6e13841138b2304fe26b40188007078a04243c0819a802f2c6465980d71b822c745948d8308262c8469c8285017e09046a580311645002e6cb8b211652002458f8283163a2c6469c81971b82035c6c18b23004600c46638287001610c4230826503da00aa00ac99d0495003e31c820480132c745918001000a05e4594800916420a0c41089a911fa2c6435b8a89021e2f045758aef003a2684433885f10de217400a8b190d6e001454480091352000447e8bc1003a2684437839310ce2bbc5758179001e1c5c38a871303820ccc0f480f306b1003e4d4800111fa2f0400e89a110be2c6400f81ad002e1adc097836f001221bc0028a890c2a11643e180f1162a003c0654015964e025c230857505560a7c154802716520f1458c86b7000a0e4c00088fd0012035c38b871303820b04199801506b205941b7808f004a084414e823b01e2019c04240278c2a11643d8867b001a099458b8177007500962fd808f041a09d406f864f162d007600b80d71b0634e40cb816d00022c845948b190062352c209825901d60a0474e89cb199202b43b48237051600740008b211652272c58b810f00120a0c2ba829f0019007600e8d4b1632104c69c819704b2054200ec00300330a24003401796422ca4004844b07720a0c00b84610221005e58c8b2716520ee40008005020a14c42f68017021e09e200bc7510fb20694351810f04bd001e0048ed71e2e001a007c00516322a2435b800115de05e441089a911fa002404785330d1e0d6455e8969054e016c3dd868d05f22a54245814910fa085a003c4ab019a001c1e1400981ae0094087801704f63c5c76b8b231b062c7c6e0801d19922ca40008b2100ae0b440b68e6104fa3a7472480eb07de1ab45758aef000a05e400c8009078a01840d684cb047612a43cc876503b212ac1b788fd1632008c06986b7006216740078229025e1c341e186f31e560ae400d4017802e2c8a012cb230002001459380251646370406b8d83003a33245948b210046370406b8d83003a3324168816d16522c8c0008b2100ae03ac1f7827d07ee3a740878e491dae0a4400783c3048e09e406640258ea204c458c4023963200c4109400f9b82035c6c1801d19920b440b68b2916462c8402b80eb07de392474e80c31cc2167400c8aef01b6003c386401f80021d4400f401d804e000458f80251642001408287df17822ca458c8d390d6e2a242e78b23135200c46a581df003a0904659814f031a028c0a380dd0ac900766e080d71b0634e40cb816d1632000458f802516422ca45918031050e03ac1f7827d1a960fdc74e85cf004606b435b8019021e39240028ed702a2030c148802d00022c7c7308e490b3a2c8406b8aef1b0605cc3868101003a2b6c0078d970ea2024c66487690e563704258402d84f2036c09783c3048e1e041e280cc804f000458f8025121e2c642e7801e804b2c6459380010032) (ReplayFast.packedGroup 4 0x58e823916462c74594800116362c840188b1880032c8c5948009163e001404b80591642000c1e2804d04ca11840038b17163a17a41418001139606040ed803501b205dc09f839b06720d4c0288087025602da002c00309922c845948461000e2c5c58e85e90fbe002458f82830002272c002801b0016000c0008b1d16422ca423083c5000e2c5c2f48009163e0a0c4e58181006a03fc087813280170acc14b818103b605f42d78adb015e06ac33180350efe205407f8135054609dc139804f06de0d6a001cb21001a3a740078009163e0ff40058e4b1cc216743868f1701ae00040038d83198e0b440b6828105de03ac27383f71dae37041f781750522000c25580db07860332007c0050002001c58b89cb11fa2c742f4800f1652043c13c400f962e05f40d58020801b2c645948b2100622c72003cb231632001c5948b2100622c72003c007001a00245948b1f16420a0c3248318801b001c0068b2104ca13245948461078a041c0048b1f05062c540008005164623f44d680290c9215d403d845103362c72003c00d19620024725800b01ae360c0cc82fb01d637041f782e1163e2c841fe82d709ce05d458e800f199239842ce8113003e001c3248b29162a2c742ee8b190f86))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x800040008004000008000000000000000000000049000000420100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800040008004000008000000000000000000000049000000420100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x800040008004000008000000000000000000000049000000420100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 53, 58, 84, 87, 90, 183, 206, 219, 234, 251] 0x800040008004000008000000000000000000000049000000420100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) :=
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
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
