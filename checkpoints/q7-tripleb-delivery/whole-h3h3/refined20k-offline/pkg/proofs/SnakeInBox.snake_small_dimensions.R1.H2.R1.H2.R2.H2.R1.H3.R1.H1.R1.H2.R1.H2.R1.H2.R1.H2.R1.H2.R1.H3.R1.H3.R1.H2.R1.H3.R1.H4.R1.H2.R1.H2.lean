import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x15587a)) (leaf 0x16a2cc52895)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1111d9)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1da3346588d)) (.fork (leaf 0xfe1bc35867) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x2023c4768b1)) (.fork (leaf 0x1822844e891) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1161bf)) (.fork (leaf 0x1ca19431825) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1b62744d88b) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1b6354698c3)) (.fork (leaf 0x106a0b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x4f01e)) (.fork (leaf 0x1622b44682d) (leaf 0x15d6b3294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1f62fc5d83b)) (.fork (leaf 0x1be17c2b81f) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1be36c6789f)) (.fork (leaf 0x1aa2744c895) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x19e31c4784f)) (.fork (leaf 0xf21d439865) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xa213425845) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1161a7) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ae33c638c3)) (.fork (leaf 0x105169) (leaf 0x120890))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1f23a473869)) (.fork (leaf 0x17e2844f897) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x1b235c63857)) (.fork (leaf 0x19623445883) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xbe15c0f817)) (.fork (leaf 0x1e22c4578ad) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 60 0 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(bitC h 43 1 2 (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(bitC h 30 1 4 (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(bitC h 51 0 2 (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x2bb)) (leaf 0x1822e45a839)) (.fork (leaf 0x1b21642a849) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1a224446889) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1de344678cb)) (.fork (leaf 0x1021c434851) (leaf 0x12689c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x19a324628c3)) (.fork (leaf 0x1ce1bc33827) (leaf 0x11e88c))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ba2844e88d) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ea3646a855)) (.fork (leaf 0x20220430841) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xe214426849) (leaf 0x12620c09803)) (.fork (leaf 0x15e2ac4782f) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1822f45a8ad)) (.fork (leaf 0xe619431843) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1e6394718c3)) (.fork (leaf 0x1722644b889) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1a233c64851)) (.fork (leaf 0xea1942a835) (leaf 0x129822))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1762b45582b) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1d236464889)) (.fork (leaf 0xe21b43582d) (leaf 0xd159b244))) (.fork (.fork (leaf 0x9611421803) (leaf 0x10f1ed)) (.fork (leaf 0x14227c4e899) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1c23646b8c9)) (.fork (leaf 0x3183305609c1202344200c) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x620bc1682b)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(start h 5 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(low h 70 [72, 66, 78, 86, 102, 6] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1578fe)) (leaf 0x17a2d452835)) (.fork (leaf 0x1b21642b855) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1f636c698cb)) (.fork (leaf 0x11518f) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1da3446684d)) (.fork (leaf 0xde19c2782f) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1f63cc71873)) (.fork (leaf 0x15629c51883) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x19631461883)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1de39c71867)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1b635c69893)) (.fork (leaf 0x1021fc3b86f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x79072)) (.fork (leaf 0x1de2c4578ab) (leaf 0x14b8e6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1822f45d8ad)) (.fork (leaf 0xd619c32863) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x2023846e8d1)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1ea1d439865) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1d22c454889) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1a232463889)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xcd593242))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ae31c4b857)) (.fork (leaf 0x19a2744688b) (leaf 0x1308b0))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1422741081d)) (.fork (leaf 0x1622bc48831) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x17e2f45d83b)) (.fork (leaf 0x1ba1742a81d) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1fa3746689d)) (.fork (leaf 0x1a625c49883) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x19e32c6388f)) (.fork (leaf 0x1e61cc31853) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1161a5) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ca334648c5)) (.fork (leaf 0xd219c32829) (leaf 0x11f88e))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1d239c728c9)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x15224444809) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xba1340e80d)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x14d8ea)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1822fc5789f)) (.fork (leaf 0xe61ac31843) (leaf 0xb5563234))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1da3a4728c5)) (.fork (leaf 0x13e2744d893) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1c234466891)) (.fork (leaf 0xfe1dc39837) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x2023c470881)) (.fork (leaf 0x17a2b45582d) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1b633c6588b)) (.fork (leaf 0x1da1b43584d) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1de39c6786f)) (.fork (leaf 0x1822844f891) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1c23646a899)) (.fork (leaf 0x15e2444788b) (leaf 0x107607262))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x20230440841)) (.fork (leaf 0x1141b3) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(bitC h 24 1 3 (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1568fc)) (leaf 0x1ea2d459835)) (.fork (leaf 0xc21642b855) (leaf 0x1b235c2c857))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f63746d89b)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1a23346284d)) (.fork (leaf 0xfe1bc3584f) (leaf 0x12581a))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1f63d479873)) (.fork (leaf 0x1c22844e821) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x2023045c8a1)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1de3a4738a7)) (.fork (leaf 0x17627c4d893) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e6354698c3)) (.fork (leaf 0x104a07) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x6a054)) (.fork (leaf 0x1da2f45682d) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1f62ec5583b)) (.fork (leaf 0x1021842e859) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xfa1d439855) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1d22a453889) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ce33c63847)) (.fork (leaf 0xde1ac3184b) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1f23a472869)) (.fork (leaf 0x1be2844f81f) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1ae34c63897)) (.fork (leaf 0x13a2444688b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1622bc54831) (leaf 0x14f86e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 61 1 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1f22e45a839)) (.fork (leaf 0xfa1742a84d) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1c23746689d)) (.fork (leaf 0x340580a012223846010) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1a233c6384f)) (.fork (leaf 0x1e61d439863) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ca334628c3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x17a2744a81d) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1aa3144a855)) (.fork (leaf 0x14624c41803) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1322240c809)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xd619c31823) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1e639c718a3)) (.fork (leaf 0x1b22644a889) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1a233c48851)) (.fork (leaf 0xf21dc39857) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x2023f470881)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x19e3346588b)) (.fork (leaf 0x1da1b435865) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1e23bc678af)) (.fork (leaf 0x14227c4e821) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1f23646b899)) (.fork (leaf 0x11218d) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xde1ac1782b)) (.fork (leaf 0x1e62ec59893) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x2b3)) (leaf 0x16a2944a835)) (.fork (leaf 0x1b21642b849) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1c23746d8d5)) (.fork (leaf 0x16224447889) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x19a3144684d)) (.fork (leaf 0x1021c43786d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x109147) (leaf 0x1e634c59873)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1a631c61883)) (.fork (leaf 0x1ce1dc33863) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1e636c69893)) (.fork (leaf 0x2022043f879) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xc214427811) (leaf 0x640a813024043084)) (.fork (leaf 0x1de2c45788f) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xe61ac32863) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1e639c728e3)) (.fork (leaf 0x10d197) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1e2344678cd)) (.fork (leaf 0xf21d42a835) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1762bc568ab) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1b232462889)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1da3946686d)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x19a2b44888d) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x15a29416825)) (.fork (leaf 0x1822c456831) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(start h 1 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1f62f45d83b)) (.fork (leaf 0xfe17c2b84f) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x16a2744a893) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x19e32c4784f)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ce2bc53827) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ce324638c3)) (.fork (leaf 0xf21a432829) (leaf 0xc758730c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1e23a4738a9)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1922a444809) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xe615429813) (leaf 0x7a0d40e815)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xd219431825) (leaf 0x11b806))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x13e2744d81b) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ae354698c3)) (.fork (leaf 0x1ee1dc39837) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x85)) (.fork (leaf 0x1622b45288d) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1181cb)) (.fork (leaf 0x1da1b42682d) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xca15424845) (leaf 0x114a27)) (.fork (leaf 0x1c22844f821) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1f23646a899)) (.fork (leaf 0x19e2bc4888f) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xde19c27847)) (.fork (leaf 0x1722d459835) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(bitC h 36 1 5 (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 90 [89, 92, 26] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1857032aa)) (leaf 0x16a2cc52835)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f63746d8d3)) (.fork (leaf 0x19e27c4780f) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x19a32c4684d)) (.fork (leaf 0xde1ac3382f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x107145) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x14227448821) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x2023045f8b9)) (.fork (leaf 0x1ca1d432845) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1762744d81b) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1b635469893)) (.fork (leaf 0x1021e43a859) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x5d03a)) (.fork (leaf 0x1da2b45288d) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1762cc5583b)) (.fork (leaf 0x1021842f85d) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1be35c6789f)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1be33c4784f)) (.fork (leaf 0xf21d439835) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1622a453889) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ce35c638c3)) (.fork (leaf 0xda1ac3184b) (leaf 0xca58d240))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1d239c54869)) (.fork (leaf 0x17e2844f88f) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1ee3646b857)) (.fork (leaf 0x19623c45883) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xee15c1b817)) (.fork (leaf 0x1822c4578a9) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 60 7 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x2bf)) (leaf 0x1722d454839)) (.fork (leaf 0xc21742a81d) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1a228448889) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1a233c6584f)) (.fork (leaf 0xee1d439863) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ea3cc72875)) (.fork (leaf 0x16a2b4548a5) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ca324628c3)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x17a2844e81d) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ba35462895)) (.fork (leaf 0x14622c41803) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xc214426811) (leaf 0x18620c21803)) (.fork (leaf 0x17e2bc5382f) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1822f45689d)) (.fork (leaf 0xe61ac33863) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1e639471863)) (.fork (leaf 0x1422644a889) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1c234467851)) (.fork (leaf 0x1ea1d432835) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x2023fc70881)) (.fork (leaf 0x1762bc5588b) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x19e334658c3)) (.fork (leaf 0xda1ac3284d) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1822844f89d) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1c23646b859)) (.fork (leaf 0x10e18d) (leaf 0x131832))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xda1ac1682b)) (.fork (leaf 0x1e62d459893) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(start h 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x18c7112ae)) (leaf 0x17a2d44a835)) (.fork (leaf 0xc21642b819) (leaf 0x2023c440871))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f636c6589b)) (.fork (leaf 0x12223c46889) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1ba3346288d)) (.fork (leaf 0x10616f) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1f63cc69873)) (.fork (leaf 0x1662ac51883) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1c631461883)) (.fork (leaf 0xde1a433827) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1b627c4d81b) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e635c69893)) (.fork (leaf 0x1021fc3783f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x610a212422843084)) (.fork (leaf 0x1622bc5388f) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xce19431843) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x202384688a1)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1a233c668c9)) (.fork (leaf 0x1ea1d439835) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1fe3ec798db)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x1d232463889)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xce595242))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x15a2744888d) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x7a0d416825)) (.fork (leaf 0x1822c4568a9) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 62 7 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1f62f45d8ab)) (.fork (leaf 0xc217c2b84f) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1c237c6d89f)) (.fork (leaf 0x16a2644a893) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1de33c6588f)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12781e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ca354668c5)) (.fork (leaf 0x1d21a433849) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1d239c72869)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x15226444809) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xda1341680d)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1686c9590)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1c61cc35863) (leaf 0xb6565234))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1d2394628a5)) (.fork (leaf 0x17627c4e89b) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1a233448851)) (.fork (leaf 0xee1cc33837) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x20238460881)) (.fork (leaf 0x15a2ac4682d) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3943a8670cc1963084504a)) (.fork (leaf 0xda1942682d) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1de33c5786f)) (.fork (leaf 0x14227c48821) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1f23646a8c9)) (.fork (leaf 0x15e27c4888f) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xea1942a845)) (.fork (leaf 0x1722d4598a5) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 93 [94, 85, 125] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 101 [102, 103, 97, 117, 69, 37] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x188f0a2ac)) (leaf 0x1722d44a835)) (.fork (leaf 0xf21642b855) (leaf 0xd219c32863))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x10d18f) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1ba3446684d)) (.fork (leaf 0xde1ac2782f) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1f63dc79873)) (.fork (leaf 0x15629451883) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1d239c638a7)) (.fork (leaf 0x17627c4d88b) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1b635c698c3)) (.fork (leaf 0x1021f43685d) (leaf 0x12c828))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x72064)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x10218428821) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x116a2b)) (.fork (leaf 0x13e2644b893) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xea1cc32855) (leaf 0x1288a0))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x2023e4748d9)) (.fork (leaf 0x1d22a452889) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1151c7)) (.fork (leaf 0xde1ac2582b) (leaf 0x121812))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1d239454869)) (.fork (leaf 0x17e27c4b88f) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1be35c63857)) (.fork (leaf 0x19a2444688b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1822c457831) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 61 7 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1101b9)) (.fork (leaf 0x1ba1742a84d) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1ba3546685d)) (.fork (leaf 0x16625449883) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1be3446788f)) (.fork (leaf 0xee1cc31853) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ca31461845)) (.fork (leaf 0xf21a433865) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x18628c41803) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x19222424809)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1822fc5d8af)) (.fork (leaf 0xe619c31843) (leaf 0xb4561234))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ea394718a5)) (.fork (leaf 0x1b22844c889) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e2344668c9)) (.fork (leaf 0xf21dc2b837) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x2023e470881)) (.fork (leaf 0x15a2ac5282d) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1b63346588b)) (.fork (leaf 0xfa1b43582d) (leaf 0x123896))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1c22844f899) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1b235c4c859)) (.fork (leaf 0x11718d) (leaf 0x106605262))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1622bc1882f)) (.fork (leaf 0x3642e85b0b416628849032) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(bitC h 27 1 1 (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 89 [90, 91, 93, 81, 73, 25] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x2b7)) (leaf 0x1822e45a8a9)) (.fork (leaf 0x1b21e42c857) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x106131) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x14224446889) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1da3344684d)) (.fork (leaf 0x1021c437831) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1c634c61883)) (.fork (leaf 0x1ce1dc37867) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1ce31c53867)) (.fork (leaf 0x17a2744d81d) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1b235462895)) (.fork (leaf 0x2022043e841) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x15e2ac5388f) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xd619431823) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ce394718a3)) (.fork (leaf 0x13225c4a889) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1a233c66851)) (.fork (leaf 0xfa1d432835) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x110a1f)) (.fork (leaf 0x1762b4558a3) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1b234464889)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x122894))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x3d83f0780ed1d43305606c)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1b235c6a899)) (.fork (leaf 0x15a2744680d) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x7e0dc17827)) (.fork (leaf 0x1762d4598a3) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(start h 3 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(bitC h 23 0 2 (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(low h 118 [117, 120, 126, 102, 86, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x17e2ec5983b)) (.fork (leaf 0x1be17c2b84f) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1aa2d44a893) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1be33c6384f)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1d21a432829) (leaf 0xc8589310))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1f23a4738c9)) (.fork (leaf 0x14227c4d897) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1be3646b857)) (.fork (leaf 0x13623445883) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xea1541a815)) (.fork (leaf 0x1822c4578ad) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1ca1d432863) (leaf 0xb8569236))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1b62744d893) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1ae35469893)) (.fork (leaf 0xee19c2b837) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x87)) (.fork (leaf 0x17a2c45682d) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x19a32c6288d)) (.fork (leaf 0xe21bc3584f) (leaf 0x124898))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x2023c4778d1)) (.fork (leaf 0x1c22844e899) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1b23544c859)) (.fork (leaf 0x19e27c4788b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xde1ac2784b)) (.fork (leaf 0x17a2d459895) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 90 [89, 94, 74] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x184f022aa)) (leaf 0x1ea2d4598a5)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1f637c6e8db)) (.fork (leaf 0x15e27c4780f) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1da3346584d)) (.fork (leaf 0xde1ac3384f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x103145) (leaf 0x2023c4688b1)) (.fork (leaf 0x1c22844e891) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x118a2f)) (.fork (leaf 0x1ca1d436865) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1021e43a869) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x5702e)) (.fork (leaf 0x1da2c45682d) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1f62ec598ab)) (.fork (leaf 0x10aa13) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1aa2d44c895) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1de37c6788f)) (.fork (leaf 0xf21d439855) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x15229c52889) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ce33c638c3)) (.fork (leaf 0xde1b435863) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1d239c64869)) (.fork (leaf 0x1be2844f897) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1ee3646b897)) (.fork (leaf 0x15623c45883) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xea15429845) (leaf 0x13e25c0f817)) (.fork (leaf 0x1622bc56831) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 60 6 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 93 [89, 85, 125] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x2bd)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xc21742a84d) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x16228448889) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1a233c6588f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1aa324628c3)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1422744681d) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1b23544a855)) (.fork (leaf 0x12622c41803) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x14620c11803)) (.fork (leaf 0x1de2bc5582f) (leaf 0x1646c1298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1822f45a89d)) (.fork (leaf 0xe619431823) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1e6394718a3)) (.fork (leaf 0x1b22644b889) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1c234467891)) (.fork (leaf 0x1ea1d432855) (leaf 0x1298a2))) (.fork (.fork (leaf 0xde14427847) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1762bc558a3) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfa1b435865) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1161ed)) (.fork (leaf 0x14227c4e891) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1c23646b899)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1e62d4598a3) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(start h 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x18bf102ae)) (leaf 0x1ea2f45a895)) (.fork (leaf 0xc21642b849) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1f636c6989b)) (.fork (leaf 0x11718f) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1a23344684d)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1f63cc698b3)) (.fork (leaf 0x16629c51883) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1a631461883)) (.fork (leaf 0x1ce1a433863) (leaf 0x11d88a))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ee39c718a7)) (.fork (leaf 0x17627c4d81b) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1b635c69853)) (.fork (leaf 0x1021fc3785f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x2102202402803004)) (.fork (leaf 0x17e2c4578a7) (leaf 0x160eba296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1822f45d89d)) (.fork (leaf 0xe619c32863) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x2023846c8a1)) (.fork (leaf 0x1ae27c4b893) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xea1cc2a835) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1d22e454889) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c0700d812) (leaf 0x1b232463889)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ee35c4b857)) (.fork (leaf 0x19a2b44688b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x14227c1081f)) (.fork (leaf 0x1e22c457831) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 62 6 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 29, 45, 77] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1f62f45d8b3)) (.fork (leaf 0xfa1742681d) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x19e32c6384f)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ca354648c5)) (.fork (leaf 0x1d21a433865) (leaf 0xc658523e))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1d239c728a9)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x19224444809) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xae15429813) (leaf 0x13a2340e80d)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x17e2ec5789f)) (.fork (leaf 0xe61ac31823) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1ea3a472865)) (.fork (leaf 0x13e2744d88b) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e234466891)) (.fork (leaf 0xee1cc33857) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x2023c460881)) (.fork (leaf 0x1da2b45588d) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1b633c6584b)) (.fork (leaf 0xfa1b43284d) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1de39c5786f)) (.fork (leaf 0x1c22844f891) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1c23646a859)) (.fork (leaf 0x19e2444788b) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xba15426845)) (.fork (leaf 0x1161b3) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 93 [94, 89, 125] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(bitC h 24 1 4 (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1887092ac)) (leaf 0x17a2e45a835)) (.fork (leaf 0xb215c2a849) (leaf 0x20238440861))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1da374688cd)) (.fork (leaf 0xfe1bc3582f) (leaf 0x12589a))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1f63dc798d3)) (.fork (leaf 0x14e29451883) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x202304588a1)) (.fork (leaf 0x390360680ca18822024) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1b627c4d893) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e635469893)) (.fork (leaf 0x1021f43a83d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x6d05a)) (.fork (leaf 0x1da2b44682d) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x1021842e851) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1101df)) (.fork (leaf 0x115195) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfa1d439835) (leaf 0x128820))) (.fork (.fork (leaf 0xba14426845) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1622a452889) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0xde1ac3182b) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1d239464869)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ee35c69897)) (.fork (leaf 0x15a2444688b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1822c457891) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 61 6 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x3703e0600b916c2a04c038)) (.fork (leaf 0xba1542681d) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1ba3546689d)) (.fork (leaf 0x12e25449883) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1de37c688cf)) (.fork (leaf 0x1e61d439853) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ca354628c3)) (.fork (leaf 0xe21a433865) (leaf 0xc4581300))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x17a2744681d) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ea3544a855)) (.fork (leaf 0x18624c41803) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x15222414809)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1c61ac33863) (leaf 0x11a804))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1da394718c5)) (.fork (leaf 0x1722844c889) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1c2344668c9)) (.fork (leaf 0xf21dc39837) (leaf 0xeadce252))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x2023f460881)) (.fork (leaf 0x10f1ab) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1b6334658c3)) (.fork (leaf 0xfa1b43584d) (leaf 0x123816))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1822844f899) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1f23646b859)) (.fork (leaf 0x11518d) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1622b41882d)) (.fork (leaf 0x3643c85b0b416628849032) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 89 [90, 91, 81, 73, 121, 25] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x2b5)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xf21642b819) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1c23746d89d)) (.fork (leaf 0x1a224447889) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1da3746688d)) (.fork (leaf 0x1021c437851) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1c632c61883)) (.fork (leaf 0x1ce19c31827) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1422744d895) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ea35469895)) (.fork (leaf 0x2022043f871) (leaf 0x12d82a))) (.fork (.fork (leaf 0xe214427811) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x17e2bc558a7) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x17a2ec5689d)) (.fork (leaf 0xd619431843) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ce394718c3)) (.fork (leaf 0x110197) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1a233c66891)) (.fork (leaf 0xfa1d432855) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x10ea1b)) (.fork (leaf 0x15e2b45588b) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1d232462889)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x122814))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1da3945686d)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f23646b8d5)) (.fork (leaf 0x19a2b44e88d) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xea1941a825)) (.fork (leaf 0x1622b448831) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(start h 2 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0xbe15c2781f) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1aa2744a893) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1be33c6388f)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1f23dc798e7)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1d21a432849) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1e23a473869)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x11e23445883) (leaf 0x12f82e))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x13a2540e815)) (.fork (leaf 0x1622bc568a9) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x1ca1a432863) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1762744d893) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfe1dc2b837) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x7)) (.fork (leaf 0x1622b45282d) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1a23346584d)) (.fork (leaf 0xe21bc35867) (leaf 0x124818))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1181ef)) (.fork (leaf 0x1822844e899) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1f23646a859)) (.fork (leaf 0x15e27c4788b) (leaf 0x10960b414))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xda1ac2684b)) (.fork (leaf 0x17a2d4598a5) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(bitC h 54 1 5 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x15687c)) (leaf 0x16a2cc4a835)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1b23542c855))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1f63746d8cb)) (.fork (leaf 0x19e2bc4780f) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ba344668c5)) (.fork (leaf 0x1de1bc35867) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1ee3d479873)) (.fork (leaf 0x1822844e821) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x2023045f8a1)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1b62744d81b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1b635469853)) (.fork (leaf 0x1021e43a839) (leaf 0xf15db256))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x6704e)) (.fork (leaf 0x15a2944682d) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1f62ec5983b)) (.fork (leaf 0x1021842f851) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1aa2744a815) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfa1d439865) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x112a23)) (.fork (leaf 0x1722a453889) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ce35c678c7)) (.fork (leaf 0xda1ac3182b) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1e23a472869)) (.fork (leaf 0x1be2844f88f) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1b235c4b857)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x4207c0e81b)) (.fork (leaf 0x1e22c4578a9) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 61 0 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x63e)) (leaf 0x1722d44c839)) (.fork (leaf 0xc21742681d) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1a22c448889) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1be344678c7)) (.fork (leaf 0xea1cc31853) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1aa334628c3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1ba2844e81d) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ba35462855)) (.fork (leaf 0x18622c41803) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x12222408809)) (.fork (leaf 0x15e29c4782f) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x17a2d45689d)) (.fork (leaf 0xd619c31843) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1e639c718c3)) (.fork (leaf 0x1722644a889) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1e234467851)) (.fork (leaf 0xf21dc39867) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x2023fc60881)) (.fork (leaf 0x1762bc5582b) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1b633c668cb)) (.fork (leaf 0xda1ac3282d) (leaf 0xd259d338))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1e23bc738af)) (.fork (leaf 0x1c22844f89d) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1b235c64859)) (.fork (leaf 0x10f18d) (leaf 0x105603262))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(finish h)⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x18ff1862e)) (leaf 0x1ea2f45a835)) (.fork (leaf 0x1b21842c857) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x14224447889) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1da3346284d)) (.fork (leaf 0x108a0f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1f63cc59873)) (.fork (leaf 0x1c62cc51883) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x19631c61883)) (.fork (leaf 0x1ce1bc33863) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ce38c63867)) (.fork (leaf 0x1b62ec4d893) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e636c698c3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x2402803004003004)) (.fork (leaf 0x1de2fc588af) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xce19431823) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1c2344678cd)) (.fork (leaf 0xf21d432835) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x15e2b4558a3) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1a232462889)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xced96242))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1da394668ad)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1c23646b8d5)) (.fork (leaf 0x19a2744888d) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xda19416825)) (.fork (leaf 0x1e22c4568a9) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(prev h 63 7 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x17a2ec5583b)) (.fork (leaf 0xc217c2b81f) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1aa2644a893) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1de33c6584f)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12789e))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ca35462845)) (.fork (leaf 0x1d21a433829) (leaf 0xc758723e))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x19226444809) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xe615429843) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x17e2ec5783f)) (.fork (leaf 0xd219431845) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xee1cc2b837) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x5)) (.fork (leaf 0x1da2b45582d) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x10f1cb)) (.fork (leaf 0xfa1b42682d) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xca13424845) (leaf 0x3dc3f8780ef1d43385706e)) (.fork (leaf 0x1822844f821) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1b235464859)) (.fork (leaf 0x19e27c4888f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xbe15c27847)) (.fork (leaf 0x1722d459895) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(bitC h 36 1 1 (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(low h 119 [120, 117, 127, 103, 87, 55] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 90 [89, 92, 74] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x15787e)) (leaf 0x17a2d452895)) (.fork (leaf 0xb215c2a819) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f637c6d89b)) (.fork (leaf 0x11018f) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1da3446688d)) (.fork (leaf 0x1de1bc3584f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1f63cc718b3)) (.fork (leaf 0x16629451883) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x18e31461883)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1d239c63867)) (.fork (leaf 0x1b627c4d88b) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x73066)) (.fork (leaf 0x1622bc558a7) (leaf 0x14b866)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1822f45d8b5)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x2023846f8a1)) (.fork (leaf 0x1ae2644b893) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xea1cc32835) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1722c454889) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x19231c62889)) (.fork (leaf 0xd618c2582b) (leaf 0x121892))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1e23b4728cd)) (.fork (leaf 0x17e27c4b81f) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ee37c6b857)) (.fork (leaf 0x15a2744688b) (leaf 0x130830))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1e22c457891) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1f62fc5e8bb)) (.fork (leaf 0xfa1742a81d) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1ba3544e85d)) (.fork (leaf 0x16625c49883) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1de3446784f)) (.fork (leaf 0x1e61dc39863) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1131a5) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1aa334648c5)) (.fork (leaf 0xd219c32849) (leaf 0x11f80e))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x13224444809) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xae15429843) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1822fc5d89f)) (.fork (leaf 0xe619c31823) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1b22e44c889) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1a233464851)) (.fork (leaf 0xfe1dc39857) (leaf 0x12a824))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x2023e460881)) (.fork (leaf 0x1da2f4568ab) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1b633c658c3)) (.fork (leaf 0xda1ac2682d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1de39c678af)) (.fork (leaf 0x14227c4c821) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1c23646a8c9)) (.fork (leaf 0x13e2444788b) (leaf 0x106e06262))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x1722d41c835)) (.fork (leaf 0x10f1b3) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 93 [94, 95, 125] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(bitC h 24 1 1 (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x2b9)) (leaf 0x1822e45a899)) (.fork (leaf 0x1b21642b819) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x16224446889) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1021c436831) (leaf 0x12681c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1ce1bc33847) (leaf 0x11e80c))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x17a2844e895) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ea3646a895)) (.fork (leaf 0x2022043c841) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xc214426849) (leaf 0x11620c05803)) (.fork (leaf 0x15e2ac5382f) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1c61ac32863) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ce39471863)) (.fork (leaf 0x1422644b889) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1c2344678c9)) (.fork (leaf 0xfa1d42a835) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1762b45588b) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1d234464889)) (.fork (leaf 0xe21b43584d) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x10210418821) (leaf 0x10e1ed)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1b235c6a859)) (.fork (leaf 0x19a2744680d) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xee19c1b827)) (.fork (leaf 0x1762d459893) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(start h 4 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0xfe17c2b81f) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x16a2744c895) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1de33c6384f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1101a7) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ce35c648c7)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x120810))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1f23a4738a9)) (.fork (leaf 0x14227c4b88f) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1b235c63897)) (.fork (leaf 0x15623445883) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1622bc56891) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0x1ca19431845) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1762744d88b) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1ae35469853)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x12b826))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x4e01c)) (.fork (leaf 0x1da2c45688d) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ba3346584d)) (.fork (leaf 0xe21bc3582f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x2023c4768d1)) (.fork (leaf 0x1422744c821) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x19e2bc4788b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1a233c2884f)) (.fork (leaf 0x17a2d459835) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 90 [89, 94, 26] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x105e18b8e7c88270c5c73d4407862e39e216ec2dd1b310fe616e8d9687ef0b746ca43f185ba364a1f7c2dd1b2105e60bc8d8a87bf05e46c443bf82f2361a1dbc1791b090e760bc8d8285c30b846b6439b85c235aa1ccc2e11ad10e5e1708d6687170b846b2437b801635721bbc3071a090dd61838d0286e30c1c680436f860e33fa1b5c2e719c50bde17b8cd2869f0bdc66843018602331218cc30119850b8e65a831905c6329a1a6c31919450d2e5be88ca86932df439d434796f21cb21a2cb790c910d0e5118b8a85ff0bfc45b8b8c867b2e3c5a088c7153d0cb65c080a50876045a195c33309b50ca65c187b7184a1ed2193c7350f690c96003886110422232191c6f10de62e72190c8b11562238a03fc07f05010c7e156863d130a18ca18ece931d2a0c4e4648313170d0c5e73a80011ced0c0e4b8897317390bb60fb8b8285d30d54022835c85cb336c66e80918c8e02445c442e19ac20abc6b141799afe36040bbc1770e7205e45c7417782ee2e0a16fcd6f17b235c216ecd8d0582363a068c68501a22e1216dcd4d1a96347c5e88d20820f34d40808d368017002c6a38d351a6e05ec0058305060e351c0838cf51a0a345c005830705ce351c0838d491a5a34bc68f8d211a26340c18e8cf282f734245e78d0a820f34dc69a8ceb178633b2005c31f020e0c1c683830519f20c0c67482f719b205ec16e82df05c20b9416d800b204a408c634400b801631da16dc2db19090b961748c8e85c30b9464e42df85c232b216ec2dd197905ee1768cca820f0c1c18282e705ee0c0468d8d1d1a12342c6828cf519ee33ac6768ce519a6331408382e305be32946538ca1192a05ec6494107996a32bc6588107062d0c7e183830505ce34c46998d1f1a420c6c68b8d0519ee0c766718cdb1776337218dcd211a3e34245e58d0a86330c64648828d19250c6616f8c94862f1b2c5c0430799f60afc67e430585ce0c0c67342e7860a0c1c17382e305be32dc65c8cb1194a329c6508c9502e2324a183c301198d0c1617b8cd486070c0c18082ed19910c0e17b8cd6860332fc0018cc085ef33341568cce85db0b741738cba85bb0b8416e8caa85c30b941708c9a85cb0ba41728c8c85d30ba417690232042319a176c00b18e90ba616d8c8285cf0b741718ca885bb0b8416e8c9885c30b941708c8a85cb0b941739021203e3192173c00b18e50b9616d8c8085c70b7416f8c9685bb0b8416e8c8885c30b84171901f203a318a171c00b18e10b8616d8c7e85bf0b7464382df05c2406c80c8c5e85c3002c63642df85b631ea16ec2dd05be407480d8c6085bf002c63742dd98fa0b6e5bd8c7880172ddc63540098012306c00542d98012306400542d78012305c00542d38012305400542d18012302c005400780122fc40054005800a2eb400342c1800a2eac00342bf800a2ea40034003800a2e9c003400180022e9400142af80022e8c00142ad80022e84001428d80022e7c001428b96fa2de45cc428996f62ddc5cb428596f22df45ca428196ee2dec5c9426980162dcc004423980162dbc004423780162dac004423580162d9c004422996c2002a113cb4d00150896580800a84472384003422191be001a10ac8dd000d084646d8006841b2364003420b91ae001a103c8d5000d081646980068407234400341ff919e001a0fcc89b000507d644b800283e3225400141ef9126000a0f6c891000507a6447800283cf222c00541e18ea2001a0eec74f000d07563a58006839f1d2400341cd8e8e001a0e5c745000d07263a18006838f1c4c00141c38e22000a0e0c70f000506a63368006833f19a400341978cca001a0cac663000d064e32f800683231974003418f8c5a000a0c6c627000d062e31280068313188c00341878c42001a0c2c61d000d060e30d80068303170c001417f8b82000a0bec5bf000505ee2de800282e316ec0014169800e16e40024167800e16dc0024153800e16d4002414f800e16cc002414d800e16c4002414b800e16bc0024149800616b40004147800616ac0004145800616a400041438006169c000412f8006169400041218006168c000411b8012166c00541158012166400541138b260022088c585001104362c180088213148400441058a3a0022081c51b001103f6226800881df112c00440ed86560012075c329000903a6192800481cf0c8c00240e3863e0012070c31d0009037e18d800481bb0ba400040d585ce0002069c2e50001032e171800081770b8400040b985be002205bc2dd001102d616d80088167065400240b183260012057c191000902b60c680048157062c00240a98312001204fc1870009025e0c280048127060c002407f829e000203ec14d000101ee0a5800080ef051c000407581760012039c0b7000901c605a800480df02cc002406d81620012035c0af000901a6056800480cf02a4002406580ee0002031c07300010186038800080bf01bc002405580da0012025c06b0009011603480048073019c002403180ca0012016c061000900ae0168000805300ac0004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xa5a164c2c906360b5443b8b82863721ec5c042c985922e12183cb85054e16ea182cb85054e0a42173c1a70b750b8621089df17110b7e1c28b8685bb2e3422c84e5091105e62528b8e81ff0a342e340d7881a10245cd400b85be0e6c16e817905c635f4170837506d6002c1738305060e35746a58d5f1a120c6c07f8d0b1a1235346a58cdb19ba035c34d8b7e81ff338c67b837b1a1634246a68d4b19d633b407f86bd17010dee6828cf31a06346469681071a850dae1b58d1306f60b6c694437586f60b6c1ba8d2d1a8a002c6af439b835a369a16fcdb91b6e0e6c16f8da887370b8c6bc83df07f20dc60d68da485c70e6c1b883011a8a0b8c1ba8d2e86e3356c1808d3f1a6a34dc6ac8d4d17a6352a180c2e31a5634a418d82f780ba343a171c05d06d6345202ec37100ba180c17b830100b20b8a301c2e519c101763628cf080b3017402c8b81195e1814658405d970e017402c8b811962180c657405d970632c402e8cae80b332bc02c8cb08de3399c0038e688dbf3a840028ea28da32e2c757833f1d611b363668b811eb611047ac46cd9eb210f47ad46cb9f7e13e47e045638ac63fac5928fe88ac72e342b14377a00e0b648044009a01e0024808437586d634641bb86c5060a33d21b5c3750d960b941b546cb8d8a33ca172ccdb05ca2dfc0478cdc835b366c0d68d9c863b3a5418e8b8f062a3a4a364c261047e1b1e0458087171228845bf46c599d6029c67646c39a96353438286ff05151afe7708ef31dea3b9c7748edb17fe3b4235cc08500f11ade14586b5857e0a2219dc30d06760baa356c7350f651aae09b82888d532b0c55446a5971a08841058a7a8d4719cc2e785c68d3f262c31d86328d3b1b0428846978e822934466469382ee029c128468d9702196c344c6710ce60a120c6cb830f62072c0c6828a8d0b2e3453e8c4714fd06565c0819503521b52337c9ad1711072e5c1860f03961ec2336c3ad07460a22335c61d0cd30274144466782da187a195c503065519965928b8c81c70fec07184008cc7069c27781d28cc3261c5c5465f970607240ea87ae8cbb2e345318b1b038229ea32dcb810dae189c32cc6e30515195e26f84eb1735195635b8b7e8c9f2ef41204201833a057c10081d68c93097c0af82428ab31564131823e8c8f05cc128415584be0554121405b97062e1c4a38a9b0f5d016602d8059170512c65c684e708b61222257c4af09620a22318c0c701920a02317c47308e20a02316cb89116a28744c18b210c450cfe479833f170d18ae5c489b3188e26d2313cb810dae064c3694625887e0d5a311c9af171115362a684590a7d188653c8b8c8c3f097c12b461d84a2095404f861b84c20a2223ac47508b211945c68b8f0c2e2bbc55346198e021c0c5ce461795662abc5568ab105161bec37e8b9c8c2b3e7c55a8fa08c2727dc4fe828a8c232e2c61a8a168c1f1eb45c1460789b22ff4269405b80b6181c5c3460d861610641fe460b8aee14fa222c44509a518265ac8b8a84e338741388e1e83ef1c1c3848b9c81c32e0c5c3859b0a1a160c1c081f701c217ce04b82888a73266429c45f191d60a122f6cabf15722e722f5cff10afe3fca2f4c737050915565c2885b0aa9158e7f48feb0ac62ca45c445e78f6a30843d945e5971e140c26b45e393da279c1454555970a1d6433a88730aa917862b083e48bbf2adc55e8b9c87070e0c5c345d99baa37a22e6ce1d04ca387a2e4c7570a49171637286e70b29047e08f8b808b87119428184d08b8326dc5c445bf95e616d22dec18f03820a122ddc291170916e62ab82408b6f2a8c6248aa68b6b134460784d48b673f4c1698fd48b631cd4145459d971628942ce45af970a0b0c14745ad91ce285a2d5cf2b08223cb22d4cf9f1f42169e5618ac5051516966208b1a8b473c1478b45a19eca0b447b345999fea16620f8cb8f118607c42c9459f917a0a2a2cecb8b0cee239c62b8a168b372e1c28683828ad715ac7ff45998ad63ff22cbcaaf155a2e7221eca47087a2e1a293c7570e6e149a2cacb3f16762e722c9caa5171d164636c8c210db516365c78aa118ba2a922c5c6710c651626393828a8b0f1f7438c458596b22e2a2c1cb830a1a07ea2b8c7bd0f822e722b7cf9f09663e822b1cfe90ac63faa2b5cff905ae3fea2b4c8eb132e228444f45678a062e3a2aacc411099150e2a18b7e8aa319f435845478f5a30f43d745438d6230bc357431386262e3a2a0c48b17ea123229ec223051509ae70e826b1c3d14ee45a8b2114f10a4e1498b84898b13145c4428f851e2e1229cc99705090e1e1c38b868a6f0a645c2453588be0cf2299c33506620a02296cb8302ea1414176448586721212293c2af0fc61c7c38c452597061cdc3d64521881e102c144451f881a15b41ff41fb83f62e0a28ecb1d1676145a28dc81f0fb2223228cc94b1892253a28bcc57163514565338a690509144e4ad89550515144635a8b7e893f276424f44e9943e28645ce44c5841a26cc24fc9dd0515125e35c8b7e890b0cdc140448397061edc61d87b088ef11945c7845908ea2e3459b844c824f0494093828888a72fbc40d444d9166112e5588a7a889325e44be8284888f0ef41dd8280888b117c5328b8c888725345c3420d971226bc10689b2887f0e341c98288886f405c8134317862e3a0220ec3171cfd) (ReplayFast.packedGroup 6 0x203e7948f3a90133c9c79d48039e523ce23fccf271e711fce7828f188fe33c1c78c47ef9e0e3c5a3f6cee31ded1fae7728ef68fd33b9477c47e787e23b3218bce45062d1f6e72383168fb3386471747d79c3638c23eacdf11c091f3e6f98e068017002c6f143f9801637821efcd3b071501761ef805d1a210f7e6868d26801340040044371a00240120bdc17b1b950c660bd8dc8801705ec0058dcc85c70c646d8417b8f9e0dc41fc83df02f60b8c6bd47cf863236d23e2c3191b65002680180088ad73fdc2b545639fce158a3dccfe50ac51c4e7f187128f6f3f8438945b39f7a16ca3dacfbb0b6511ae7dc846a8f673edc235441d9f6a1072366cfb30839105e7ab841688273d5420945a19ea616843668f5e8b4316847b546f19daa1b7e18e8ebe87e33a441f843bf9d1e0efa1dbce8d076d1b467448396863b101c36886df1d0e0c7474b46df8dbe3a92368c6d11d650c5e72b831686df39541b7434f9ca60d3a2e3ce4f0699101e3d884070de239342e38e5c8de31bc473547b19c6e1ebe71086d79c161b2e6fb86c59bce1a5e6e983ef9b7e0e760d68daa8717354417241ad8bba06b41f7839d1ae6353c1c541ad835a367a2eecd39086f34346914059994201621bbcc9f00b1002621b800906ee4032004c009202910de21b85dd06ee402a2eec009202516ce2d98fd10d963f1a2d9c5b31fb511ae2358fcf0d963f12235c5b31fb1107620e8fcd0d963f0a20ec5b31fad105e20b86cd1ec5105e2d08f6e8827104c3668f60882716847b643f787ee1b347ae43f78b423da21f8c3f107ee0c7474f43f78dbe3ab21f8c6d11d750efe1df83f1063a3a721f8c6df1d550efe3688eb8876f0edc1df831d1d350efe36f8ea8876f1b4475b4397872e0edc18e8e98876f1b7c75343978da23ad218bc317072e171c73243978de239ca1b7c41d06de171c731436f8de239c21a7c417069e171c730434f8de239ba1a6c413069a171c72f434d8de239b218cc31907ee05ec6bb83be863306b46d142e585ca0fc41db83971ae90b960d68da080b30dbc36282e5069e0c641a68058808317740208b7e88bf11ac5c7845f14be2e32314cfc9094a3f2a220cf4f1e9a11047a6842d1e9d11061a18b88887b10f42208b808697000c3e883230bea18a21a4c177153a0c541a486970695079e5c08b8310e21b5c0f387ae80ff2d645c284d509b606f403f4151855e06c40b781508f5b0a840b182408d532e3c45e86a88f57000447788c3113d18de5c281a7060d18ce15686370c651ab65c187bb0d591ea6156808100f10cee000833a8f4b0abc22b815902a11a7e15686710d3d193e12f815f0c9e1922351c28d0d45187e15680a300f118660b5861e8c2f2ab455786190c2d17262e48b828ad300042b447a1855a162a29ac4510a69127624e84a104a10c8600283208d73033415680a107661ae2359cb7f0d6630a424b45418a822e32293ca690a4d02f615f80bc8f1b1ec45c147878f6e2e0a251c4a3171d1e06003888c8eff1ecc5c1477d8f6a2e0a1f2c3e517111de6000889e8ed729ec5c6476995422e3a3b2caa9171d1d865518b8e8ebf0b5c5a7475d800a238a3aaca9f171d1d4e5538b8e8ea3251c5c3458f85b2163a358c6b116fd1abe3578b7e8e9f1acc5bf474d936a2e223a5c9b117110bae00082ea8e9326cc5c44747800618a2168c2d114ad146628c8b868e8b25445c3474392922e1a3a0c94b170d12262448b8c8e7f0abc0a843e387c62e221f3c3e717110fa61f48b8887db0fb45c4444f85a2113a1f5c3eb17111cf616087548e770ab403c40f181e22dfa07dc0fb16fd03ce0798b7e81eb03d45bf40f981f22dfa39cc28d005d148e50b8b8a865f0014197448f891e2e32243c4871719122e2458b8c891b12345c644a7894e2e3a169c2d30a451cce53e8b8c8e5f29fc5c6472d95022e321c4c389170d0e061c08b868e4329dc5c6411982322e0208bc11717010a5614a8b84852f0a5c5c246d98db22e0238fc2ad0c651b7636e8b808da71b4c5c046db8db62e0236ac6d517010e664268b8485ef1b5c5c0417b873205ec6aa8d571a9a352c16d871f02f6355416d8d4b1a9a355c3748b811a6e34ec69282f71a120344685471f96fe04b45c08d351a76349417b87119a12342c180c695171505ee38883011a6e34d40bd83011a6a1c84388871f05ee349c686836f0d8a0b941a7831900b20d3464f8bb319411c861808d350e222dfc6908d250e3e0bda0bdcd1f1a4a05ec17b471f9a120314685471d858a0a6a2f1cf2b0bc63cb238dcdcf0f86374229dc53b17191c6622e8280823b04745c0432797061eec19347179706120c0e587bf05151c564f889f91739016602c8cb286030c0469f45638ac63fba389c5631fd91c461808d4085cb0b9466f46c58d8a33ba387c03d00be0d5a386c0a5059e0942385c7af17051c2611f8bdb04851c1e0b080b304811bce77383951dd11af627384a508a2136234dcf2b13be3cb2073c35501ce0d5a302c7d1042e0a2c301c0050511171e72d82c91cb1143e7168e091c21141e773895d1dd112a65118a1d06660d52252c50f170e2bc42838b8e88430c44254439b86ba2ec41ac438588d20dee282836a83fb07f45c14375963e2c745ce436b89b22fec268431b971a0bec2b0848881ef2dfc07d8bb101ed0b565c281a70542))) (q (ReplayFast.packedGroup 6 0x6f414049c389ea074401f80430a8527062e68e2a937f2e040a785f50cb520964138825051526f65c7828b109a22f42c94315854e069c0e84313862a0c4a453c8c3114d26ee3a58c430e9124d659089348b173b9c2c58ee8929328844a449b7970e1804577875088370b2412a4415882a106c5cd49b59a9a1ba46a542db97123c2c2d582da9367213452c85b69363029c2bf8254935f2964426872e87f320dc1fc8284935b2e140da89ab85860a5a4d3cfa91f5618547c88f94934722cc14549a19f3e258c7d0499b970a0b140618294932b13bc0d3899389a6304426a4987906a148a29bcb85054e069c29b497f86ae17be1c78391173503e6046808f0c4503d65bf80f5177203e22e5c5ef0b9603fa4bec08704c2090a4bccb83058625d60ba81fc92e72e1c3798ef292e31bcc777496f956a12dc5c743f9971a2c84455862080170ddc1fc800b041236ea005c319001525b67b8845f1ee50dde6b781651ae101661bb804300b11a3e0d3850309b9174e34785fb0ba525ae38d8da892cf2e3c18885030945259601984e702c607424b1cacd15960a2a4afc43d147a10124adc68f0bf603fa4accd4d025a352a49fc93f0ea5255e345868f05090146028895180661ce20c3cb7f0dc6061c32a494f96fe1b8c2eb88c9129b309c3a7494b8dca1b9c5ce48c991922dfa17fcb8905fe25263228622928f30a42e04945842a082c3a5494397020a2c2fb865a92832e140da82cb051d10b62168a2f1711151e2a38b828f772e0c3dd87350e1507360e6870a927f081c3aa46ed8dda1bac5ce48fb832e23ea49ecb85054e069c149493b834e24e627384d28617128c253830b01620a2249aca591635238e5c282c311c524c63dd828a925f1ef43c646d59f3220ac46b84f39f523eac2b78f8f1f29065e0cb81910da90b96279855b0b1d0b6e7878f1f1e61017602e82db05c924b67628eda92573e7c5668fa08413373c1048dd092533cac20f8f2c83c32e0c39a875303c21df2493cf831f29248e1b880089243373c3e88dd09237153c29f46139e56184c796419f8b82067c3114915861e128a453c8a70ef1244e7858f0e895b373c3e48dd0895712b4255490f8c022e0247dc1950e9105066a68d4b0276050414448bb8516127c45d89d491f33c8c79a48f79e6a3d1247ace8305fa3a12479cb850596238e0da828e91c3140c26d48df858a0a3a46ec7230509236e7c388d99f2e3ea2170c2e10511235e3da87b30ad61edc1b88599001112ae2558b9a859b0b345cd48d5858a2e02469c7570eb60a12468cdfd1c21227e282889e919f190c4dc48cd8c721c7a465cb85051e2f8c14a48c98bae1b8c32a48c5834e22de2738606915f2e0437086510db122b65c488b5166e188a452c6530e3d228e5bf8a2b0bb622865bf864510ce1ac244fc1b509a106262fa878d03120bda332c1b50a1a13422b2c5650cc922762be81750e1921865c4864310c1226e4b38965173921665c6884d10b1226644183fa85fb0bfc17e8b88912f286c5138596912b12942868750912722b43d5489189de00fc1aa488f84a62f7412a488d894a13523d0c4a50a061d4234ecb7f0c761a743d0488b8ba203fa444c8411706221e3b384d2910b068c1404883814e02943694881971a2e742cb8ad10e6521fe5c18ae90f821e3243dc62705ee062c42645b78b6e2e3a43cc2c3053506363a88741040606322e9c5d301fd115622b8455050121de16480a70da521d6130809d04a521be5c4863d166e2182436cb8d166e22d43b54861971222d4418485f96fe1904370851090bb0a2c28988bd0e8921665c6872d0e5e22c442ac7290515214e39782110c41214652d8a5d0509213e45487789087296c421484d95622acc145409181222dfa422c257178a0962421c8ab0f5521062698be909b51c6622d8718907f2e340b184f505f60c6c6068486907b0bbc175446f9712154c04283e488db11bc236828090770bec27a835490730ac40ab81d0888b296422284e5171910c62188a2d171120de5308a63050920d6511842d171107e65118a1d14422dfc277803f06ad07d60fa81f90ea920ce79a8f370b563c7c7848f0e90632e2450e8622905f1394228832a89af139419984d6905b2e3c2be8173094510767d1841c8f633e047c943f79eea3d441fb47af9e5e3cfa3b1cf0d1e411bc67868f1c8dbf3bac77f46d7863a3b5a368cec11dad1b2e7608edc8b8f171c36846c59c4638e235bce231c7d146e28d8e0c8d2f37e4706464b9bf2384a1f7c3ef1bd106b60d68dc68c0b36b46e345dd835a3702203cdad1b810e5e1a686f11dd90d3618e86df1db10c7618e834d072e101c745431d863a3b0a1a6c5b3069a1ec472845b38b661ebc71d45b38a661b5c71245338a361b2c707451b8a361b146fd451b87de1a5c6f543ef873a0fbc6eb439d835a0e746e141ad871606b46d7402f801e003414680510a6600ba03cc2ad018e020c03c400790c2001c28d458b875a25844b483a30d6d161e3e4820f0c0916063b18a5d055e1cdc39185868983265431c82ad0fca194c2c54437949a192a1efc5810981017602e83de85cb017469d82e50bba354a1c5c05d071610dc69e45638b66158a3dcc5b30f711ed63da87b890573e747d748299f363eba410cf9d1f59207e7cd8fac903b3dec7c648179ef63e2a409cf49082d) (q (ReplayFast.packedGroup 6 0xa445c2434397120d0c3a448df91be2e1257ccb85054216ea57bc15f041e075a57acf311e661a6c78d86f095e72e1415186310b752bc602180fe95d70ed45c4898317152ba645986d495cf2dfc32086e10ca9268e5c68b21109a26bc500872713452b961208bbd04850806150820095c72e241f58bbd07d92b862af858e95bf2e142dd8bcd052d2b7625285b48faf1f5c7048e1495b72e34591862095b30a8c14d4ac797062bbc2e4497f96b216ea47ac18b03061b6a44cc65712fd205e5c68597173a2cb43b5467f8aee2262220c4410cfd105e20b867e876f105c40b434f869e0eda18cc3191bb920760bd8dde8cff19fc40e45a18cfe3e221f8c5a11e5e3d0a1dfc3bf11ea0fc476749cd877e3b2a42ec3bf1d9116862d089cc88273d1c2094679818a19e45c04695818a1a545c0430b86162e3a070c85d170d013602680e08e73053439c49b393662e3a4d7c9af17190fe61fc8b8c83c307845c748a592ee18f44524a9994562a621cccb8510e60e622e9c75b0ba526fe0a689be80a3030402849c995ea2bbc4e484da914f2394453489394b6224a226c44d1719066e027819a907b0cdc233883c8d4717ec3514aa992c219b44b487c48e1f12f43874aa788b60ebc179833a949f293c5c249bb93762e22172c42905c9210e4c08842868b023c1a2460586ee181230bc5970c2e218c2884aa582ee0b1412c4aa382062e6a550c46708d20a0254fc4fd0a122a2254ecb270fc6145a54cc645116a2cdc4dc4a979682145a549c485152313942694a819e8a104a307c6010c1d1ce65408b8c80a7014c39c4a8f89ee163a544c2a5053a2e6a020c5db00820d52540c84d0e521daa53fc2a3047d29f6150823e81a303340678280818b03140688b7e94f7110440b49519d7a3b120cdc0c103362542532c615171d0eae53283ab173529e61ce83ef0bb208246dd406780ce01a411f4a779e6229d64e68f410b4129ce5638fa080e701c403a823e80db01b4039823e94e3008400c82c50c3929be5bf8511183a1952498c7bf126104c6010801f1a9a352c0a0813116fe26d45c049a7934e1eca536cf2311ef23dc2094a6b8ade16a45c743ab9dce0eac7744a659dd20e9c77347af9dce2ffc77443f78f5e0fda2f8c8ed0be1298e5c38a410c021d0246bcb8114821b4a0ecc1d9176a075a096c12d0dfe2dfa343c8d70d0e342c02e8d371a6a26d40618d1f0715235e5bf8d21018a342c46b411d97020b1408e4a61834206941404a5f895604e409f84ae94bb08ec037824094af3844713497396fe348446b48db8cfe236a35fc6bf12e529565208b8092932c9c4a4427192922e22135c27104d62e6a30dc25f0c35294e2a9853e94a32e0c39a8aef0e1630fc3bf4991971a1c9c310498d931a2644142454d876215dc2a64a4f852e2f241474a4d971e29641c1c84d0ea50b7e5c382df17ee0e0a2c8c5911701292e177835e94930a043188738948f17fc3ad85cf01fd1a8e3ad86a28c8f15f43234a33819a28ca51fce1d104a387a51dc2a703a528de1ac8bf306ad189627286249467028439d470f896612ec5c78289158627c2073c0e70e1e0a22518c67f1f0d28be046862c945b0bd414443e997e60fa2514c6410515135e28684d689472e3c28284a2944f12d455a8b8e906302340478830822f045c5e38118944712942818b8f16821d9250fc63b11560a1250bc40117ee0ffa0adc15902b61daa507c43f170d282e17c828893f727ec5c64a0586260c443b0cb8f0eca30ec3b04583814a1002026cb8717060134286838300be160a500cb8d164229644fd4091814a2e02047c08f012127ce27789f293ff000c14449fb8ed630dc39649f993fa21344fac00308320a224f9c03f03a11896199862493e3000c14540eb81d203ac1cd49ef84ae2efc12949ed82ae0ac411d49eb885622424f4c15d0911279e17e88ab07c92796475884e867b2bbc19e4301906a28741f240c5818a0c045c049e39da22e1c7778ef10a0e3af436848a58d162292497cb8310e224ba4f0cdcf1ba2083c10b82888cb31b8432c49df85f613941aa49db83a202ac0e949d785ea0d72095c60105ed04a6094812b173520f61d7830f1079274e5bf86790a21273e5c684e5063525b60b18947806e06940e848d780ba0e2c4ac8d3490270d4c5fd835a87c72e241f18c0107c91f16160828a85ff2e2459382fe8dab2e244a3874a8ceb2d645c246298cea18a436a4675971a18a47cc882b134e235a1ccc67507311b3631488d68883110440943f792da11041fb441d8c5210722e3c6290d99168622085a086ef0ddc3e2431d91ea171a02cc37711ea016418e8edc876f23d41db43bf91ea0efa3f3c8f50fcd0c661bb831885c70ddc17141ad80b20ddc0d6417b86ee05ea1a6c37711ea01641a646d780b20ddc47a86d68a370ddc02c851a8a670ddc02c8532872f01641bb88f5072e3bfa2eec05906ee17722d9c37700b216ca1f7c37700b20fba1cec37700b20e721c5c37700b20e2a02ec37700b201723eac00b0fa91f3e00587ce8f6b18a43da45638c52158a3dcc6290f7111ae314846a8f6718a43d9481d92da207240bc96d102d104e2208412882f11047a58416939b25b47bb467f92da3de233dc67b0cfe0a124e5c1730e7d06ce18783fa8073074401c81d6835f06bc0d98280939311445c749c58376) (ReplayFast.packedGroup 6 0x2e320e2c78f1ba217642038dbb0f461e7c49f410b9c3a09b470f40b79bea17346fe8a5680d703146f2800500d60e2c2038dbb016e2dfc1c0406b8bb2373c6e88bed1b76278409883ef1a6e01ac69a407195621d82035c213043201ac10982170432083c0e2406b813208445c78b8d15621d843b58313117e22f41028165170e10ec0388b870876026440086f70fc22e14154806b170a0b145c3843b15d61d2c07d88cb0af615b408585ef06660e1a035c06b080615ec20a407184c21be41508a5d0486023c5de80710b361d2a3c7c7910f1e24fa14dc2c5034e0a9c061829a838b071437c470d840a088c3b041c5834e2e2c0e282a7018625fa0e2cb7f17160b141088b8f02ce00140a7870d0ec221341118ac3038a2d8c3d387e10542158403347a7834e0b1407c84e7019a033c38c81630a811c4652088f112a507160d384e70daa31044658297019a033c0e287190a811c360d382c5062622fc45e8205170e10ec3868aeb0daa310455388cb01a2117445b470d813201ac201857b00ea01c420a82a90dee1c2237ccc4117091bde3f08b85058a069c14b459b95d6100a1c0cc4116b90cb60b3814f02ca05843b5884d171904d60b2876a820f35346a586f90dee2e7205bc9730716101c6dd8b8f016e0c4c45e8b870876015c0834119850a26343bc4107970e14341998380816f2e2c4b9838b080e36ec0b3814f171e1d844268b8d0e2202dc083833318822e140da8adc820f1c44002893f02ee10ec167884500ae0ccc2cd83930c3502de062838b080e36ec4b98b8b0e22015c0b38b8f029e1d844268b8d156e2b0c1108223157a0b3c108800515de24fc0bb81c70f4e2d545e4843d148234dc05288450e1a15ec2b6832d073a143427281191a9a04c408380b7026a07dc14482d9015e17bc5e14bc992a60cfc47888ef09ca14e414286d5055a1434553807e8e231d841108b8f170e1c445778c51127e1e9c3a14107818a041c0998d4d07392f1e0ae815097870b4c5cd4973818a2e0469a89b50739096630d82588e231d841108b8f170e2bbc49f87a708850e2e062838b12e503166848d0b0e2203145c04bc19bfe38444cf421183fe08443b04bbf8c0229144a94b2d814a2cb25ddc85d1dbd211e71a88471c651f7e05183fa8fbb1f743ef828484eb10fc13a85ee97732e243378c550e952ede0b0823c87170e2c02e89b51a6d2ece22c88c497632e2450e85c08ba723b42e9448d971a1584273816316d61c642464baf971e2af43b082050ebd2eb6272845909b52eae0d38ba989de13525d3c08f011a1d2a50fcb890daa287c3154ba58b26312c3a94ba382ca058c3104ba1970a0a841738b84973f0bf417d8948973319542888a6f00860ad40e847c5883227dc3e24b979dce19b47744b95869e389c71e4b939dce2aa47744b91875e0a0214cc87105ed03ee1fd8c0107f903e65c282a1053103d65bf80f501f620d407c47cb85b629d23c0c7cb0f012bfe5108afe929325245c44b7d82b212225bdc3e500e20fb257fc64513711e963e4870a86df05cc3d2434f903a0d3a18bc81d0fae385c18b8e2b0fce39043f6836f0b4621743fc8edf14f63bcc40f8f0315fe1b3218ec81d06392de640e836e8fb720743ed482b903a0c5a1a6c81d06991b5e40e86d6872f20741cb482597122c9c31147c58f8a0a2204bc8251089024e04b809303ad18a67c78b8f0b423e5c314882b1f061b347bf86151f512dde5c282c3051d2dd65c38a41031915262a4858e96e7018c128406b880a01ac1fd4b7198ae148a2cecb8b148216725b7cb2712f62c6a46dc50d0b691fbe7628ee10d7e1fa478187ef1e261fe47918a7b1e6a207c54088db0d991afe77086be96db20d451289de96d7058c150808504752da601f83148f530ef405087a896cf1a6c78d4b658ac208ea513ca2712de0a225b1c983171115e62bc85750ed12d8627884e50d092d7e27781a709a52d765c289ad1792238a4cec99d18b22d3a5adcee712d23ba24cfc5cd1c4d22262778888933b267c4ce872096a723c42ff8750969f267c4ce8620969b2e3c3aa8c590ed12d2e5c58a1d11ce18422fcc5f912d21d0a470cfa51f4e18547bf87b08e1f3e7c7d08ac50e1d170e4708be50b852d265c58957050a23b42914b47971628745944b458bf21efc3c64b43906a28744484b3d96b22e2a514ca291711027e1628255013e094259dc25f04812ce604786b0966b1bd43034ae9856a0b2414b4a29945213124eccb8913b22ba2597c4ef034e181a596c2c504a129c604c8a7089472e3c0ba84a296532e2c51c85ac84bb098c12e8b9a863f1f9418f49ef84be05b44f74b258fc61f9414248d591aa232a58fcb83058606d42964b1d908a097c335470196fe2b9c60e885e8df71bec38085a8903b392c15a8e4882f720740bd86611b8905ee0bd8ddc8cc3373c6e88dbd17da36ea1dacefd1df60ed43308b888e1f3e7c3878fa096332e3439588b5110f1c8462c86208deb069c4438b848ddf1bbc37a828a962b11a44e54b0b811a0ac411d4b05894a140c3a948e188ca2382581cb8d0ed63114397446d8c761c7a036c013001e2e3c236857502e605e2033c2890c36022c036807300ce02f2580cdd90e362bf257fcf131f523c8c7cb8f35150228c257ecda90c0a37646ed82091b76101a57dcb8305920b14487878c8523)))) (q (q (ReplayFast.packedGroup 6 0x1c2059cb870dee2bbc45e87ab0d5224fc3b081c7109a0a140c78bb905f6158416c8486812b1b545dc8b7f011e0a8c384403b96b22e140358b130e1a084400280950ac22f6c36a85c116fe20d4151897d007502565ac8b8500d62c4c3868211000a02cc1998b59170a001404a80b500ce0a2404580b708462d645c28aa70ada2a7c2da807f05060ecc30f40b785f60ccc1ae838f072215ec2b68a88812b0ccc00280b500ce0a2405b808b094a2b7426d81bd05061c6404a83b30e7502de49f817710e902ce36a85c116fe20d4151811c80e33af4423806b0b9a37946fa87d50fb220ac3f38333162e3f747d88b59170a2c4c77e82131dd21c347968211154e01fc3c780b30a1a2dfc68f8dbb07163cf41bb817b1b8a37bc5808e011bda385405b8e2b1c8638f45bc834f10ba3b143f586bf1e061fc40be8f0b1e26200c0388f0f1e023bbc76d8ed306da00dc51b417d944226e20b8c6d102b71b1418e411d8d9200ea05ac333072600f451b4091800a186c033832d048100ee144803b0c4901ae5c7806b164a22e42b48b130422059c0a78761109a2e342728ab7157a1eac5c38779067e00043f08b850e1a2d445aa8a0d140e28542e080b316fe02d44a5809103ee252c5c0843b023a033c066878e816b2dfc109870d171e0b442ef8863100e1442059c4e50856277c01a879e80d71f841098b8f0dee01ac0598629051a2e14553833309ca1e7a059c211171e20141c0406b971e084c37b87e1170a2cbc108870d16262dfc57f8f0b0fc22d4420a868104262c5c7ee8fb116aa2e3c37b828d1c6a2e1477e82990ec2281445f88bd00d62e3c108821316fe1bdc3868415154e20141c0406b82b610f45018a0d1e7a02d45c78761117e3c6c50284ef1a3e0e2c1bb817b1bca37bc3e7833316fe3ec41468e090e1a3cb41088ff302ce053c2d48f8f0b9e05f40b885d11b522bf45788ebd175637b451b8509160a380c03581770fae38545e081c5081e069c2778391087e02cc42282bb01ae0aa417289db0702010c3fd88010d61071641589c11c8638f43f38b79069e21743f78f7d0e32028c1d98402816b0714047880107021c6405183b31466147c07d8403170215ec20784090d4602d43888266838b2dfc32a86b10ff60e0422e87190896028c1d9851e82b72e3c108815b08ba20141c0415b971e2c4c77e87e116a22d5458b8fb116fe0844386841505321d8445e8ed3117e3c6c57f8f0b1a3e0e2c1bb817b1bca37bc3e782130dee0ccc3408fdd051a38d47748f2d1fe6059c0a785a91f1e0a0479e83b3038a2e3c10986f716261f845a88b7f04221c3420a8efd16aa2c5c7d88299140a0a3414083b30ec222fc051851f0d02112c1078b7f144a20d450386a102b5083e40385fa838b07145128835140e3af40ad85cf02fa05c46d48afd15e21e644b98ded16da2e0410785d91c063df41c08dff0fea387c18b46298e1a08444038bb880e31c347968ff302ce053c5c785a91f1e3c9479a8a81082e207c31486cd14ea3ea47988f971e3e28c478d8f7f117e01c23cfc78f00f3028c1d980788e230aa417241c58a4605fc3a787fd0ca9056e0628ebd16261f845a88b7f04221c3420a828d05020ecc5c782130dee2e141998f3d1dfa38245aa8b171f620a643b088bf1e362bfc7858d1f07160ddc0bd8de51bde1f3c7ee8e351e5a3fcc0b3814f0b523e3c5d58799094a2e0469a815b136a1a8c4ad81ad1bb236a40e28ded1bfe2f047018e170a1e390c71e87d70fb62de41a787e710ba1fbc7be8f7f173e11f404283e48bf7148c0bf86b088970ccc5c282b50ff60e040d38bab0f320b9414b84fd0a122e0415d8b9b0dd217bc06b84350846113a14ccb8f04261bdc1088b7f0e1a10540b3814f109a2e34553845d1e7a0a643868b7f02ce2e3c0a7884d1efe2adc55e8d1f07160ddc0bd8de51bde1f3c3408fdd042638d47748f2d1fe616a47c78a03141a17ec35187110896252c51e8da915fa3b4c431874f0a223c6c6f685d10c8a1fdc701806b1d7a3c2c70f8dff062d17ee5c28b81058a034446542998f322adc55e8681170217ec225894b05311e665c282c501a2232a3cbc2810c62111c30f40b5834e13bc1998005053e02d40bb8093127e10fc252838884cf0ccc2f78b9b09fa0e2205ac2bb053e211413380b5051200f40e947118bf62bbc45e8710816702b4057826703ae0aa406b40a9815202cc422479585f60d723c9c03b06bd1e4634088f1148d1e3e38c89c509a51be65c383330ac2001416c82a10f5a193c5b28a5d0c36021421f8719008e0b7a37bcb8715de22f447885ff0885166e30d82890116090a21ccb8d156227ea16cc16502c60e0210cc403178a1012109c20304421d82107cb8f02b62bbc5c38dd10f321e5c108870d082a2d5433b8a05041d056e38d82110e1a10543f08b85034e2e3c5aa86771b9e37443e987cd127e05dc3c9879504260c4c45f88bd040e22e45c38b25051a13bc10783af07660a045a8815b0e7e2da422e838110021fd43fd8baf12962e7450d8510842737446e78b8f16aa1f4c3e6870d0ec22d44225420f9b9e374410b820f0a4200144f0809d0fc22e1410c82130fa61f341088b8f0a3e100c21e843508720bdc5cd86e705b20aa45ce82e5175e1fd41c0444b84422af42ef894b143628d41684415971219145dc43818896) (q (ReplayFast.packedGroup 6 0x2ac445e8764976b26fc145485590aa1a12137c03706b109b670e8e1f147e09bc1368602975f16847cb46b180861ac25d3c96107460c745148b6d8e261b125b1cebd170e3b4c3798962969f12b42c546c99dce3ba45ad86c8968b230c4db4ab99572252a0c2c1850d611e4e5bf86450dca218c3c94307970a18c418349e38af61ebc4f14a099db62bc207cc2c501f11f3e2e68e26862f00fc18b41f39b7a07cc6dd422184421f3a09ec13d14bd23ee7208b788f8b282447d441f883e1f124f7c8b3137105b64f7816c836715cc140844703652cd66ec856886c30d841aa4495892a1242589c1a106dd275e1c689d69603055c4e54aff8b0e37423efc3bd0fbd2bd604e825a95e33bbc2bd4aeb807e28ea56ec2c10ddd0d861b08352958f0c8c426437386da0dcc1cd439f873e097255ecb8d116a28744568b3710322d3c5d8433f867e2e2a55dc38d06b10cbe1c6832e938327047d0423f847a2f5411f4ab78b8237fa071c88f01c6186a389c5c10d2d16667958f2d12521f121dac7130b3105c60b883b495473b1c76d47c593fa1f1254fc64113fa18aa544cf1f14f33bbc2bd8f0e8fe71fcc2bd4a478e6a26ca519c5f50e15164e42685929453373c6e889e1057e1f224b6c2a112d9289e164866a942b3c7c53b4669880a10041848668869f38f41a74a11851210fc1974a0d8b8237fc70849f58c3609124f4c03d07260d6204fc0a5013d1eb668f8b7f170234d44da851a8aaf155c13187ac91b30c34175435b86ba2ed41ad45b38b660c722efc81f146223642ef49c1897612f4144419f916a2c840cf44039f3e100c7d0498d968a2e0a354cf111e3e2bd43548f3086770cec1404117814a045a4bec0c305461c724b8cb8d0a9e27a22ecc5d90de60ed21a6c34d1719258e36883b492b722cc541493f9c3a09bc70f4923839e1d9204cc0990511247e5c18601158d23860bb85468e7f057439f489b9dce226c77446b38baa1b8c35948b9864e2e0c14585f50e2d222e45e89610e8519be105866e910b2e3c39a8ac5174921de561875c84472e3459b88b304462bfa423c6830cee237c5c047f59b761fd45c1481d82ca1a12400ca410a4506160c285108ffb288435847f58b9e1fd2251c64509451fee43982d48447088c39646a38ac61c4c35147f792520a2420ccf2b08323cb23fac5c112d603123f9ced3170e3b1c76d89708fe3053c4a147ef9e563cb449489f50c251f5639f8247048102465c688b301211de645588c30ef11f4e4ec8a288f9f081c36f47c98f921f4414547cd82ae2c520e3ce1d038e387a3dbc659137e17d461686dc8f4f055c39f47a38cb214423cfcb99041a19620e6c1dd03991e4e3598043082b07dc20a8510853f2e1414f82bb052d1cc62ec83b48df303445c046f795762b045ce46df970e110c61187448daf17f444546cd915609c2364c96105151ade5c589771472148a354c5ab1e111a8e2b5859912450cee223833a8d432e3c7c78f9511c1199e3db859881df0d541ac80ef154518a651089770bf518962b28b37091117ee33b85eb947a148a062cde5018a29e22efc5eb0d990ed61da86de80b33794062881d00b117761da87f28b470ed42d141ad818a06b22ecc0c51bca1b5a28dc0c51bca146a299c0c51bca14ca2e7c0c50bb916ce0628de50b650fbe0628de507dd0e76062839c80bb031402e45c19bca17622decde50fa9002e6f2800b1be2381a2b5c5eb0ad516662f585988af70ed4780456d9bca37ba2b4cde51bd913e61da8f02894728ac456448b970e29142fe87508897231c3b24437971e1cd45598ba4805f00dc0174415885a0d521cbc1590e7d0d360b1854f09110436244810d091501166f283b5018a0d3436f8267072d00c60228031089d07660af81d9015e0902201ca27057e258a0b6c16d04be199c43b8252870f2c840468b88870315f425143478c02189c0c643458d6e0d3a196c03f02b20c5e27a81d085b305745b242d197022904095429982ea2112141c8b5176109f627a835284f3058c5b242679da21ebc769420f9c2e143a0fbc511183e125a0e3c27d04f20a220e2ce091c2a27020e0c45f166900ee01d8b8a82fb186c384411d807a0e4c51b40b79422281c2e040b594623e5a059c8ef11e20a12048cb8d15621cb201dcb8f04220b6401d406b970a0b140688294808f10ac3c9403b971e08443868213162601ac01d8bb1016610e4272856105f602d40488ab106422b5c18988b9150610e45d88b59170a011c5d382a316c9011e5ac8b85170e10e455381c1066613945bf8a250bb6247c4768a15050a16f415686b1138a0ad402384d2812300ec386821116262ec45c7806b016610e417d856109ca02d4243848915862d643b08313117e2e145c385610df20b5415087ad0a1213f4125824905ca097421a80fa808f116c5c3833309ca1584048823b04820b941c980850e3201fc023850909fa0e1c21a825c816b084c3868b8f15de22f43548321090d02ce00282d909de02cc6208b8480e306ac442403b80d62c4c3868211171e059c002816900762e341c08439156205940e083470e5a1cc427c843700e22d645c280b3834e0a8401c80958c9e166a038c6d51772063c1a2403b89ca2c4c109870d04222e3c0b3814f016601ac108870d16262d645c2803b04be02545c7832d0ac208f4042808f1c12) (ReplayFast.packedGroup 6 0x17646e78dd11242085c334841f0a420a0a24fc5770b05112e5d0835b04e31a54138435b970a069c5d08bcd17a90d4e33b8800860b1a54068827194aa148a0f1c47308e22e1406886c4805f00bc140413b84760184317407393b60a2201ecb8b007a2d62037c2a10b6100f601e84ef170a069c039803f16d228ec09d806f171501ce5c58073007a2dfc5108b85034e09c42918a4117020a8456f413b970a069c2388473060d01be5c282a7007e069c27784a516be2cbc19b8b87060a0c1c5278695018601dc16481e317022e0c520860105a2298c291898711ae189c3a8818b0d4e0d4c053820305162aa43e4813b0e1603c439a806f171e15d412942718d2a2e82039cb8b170e14345c28b2f08e611c422f8b830a062e3c199807316fe069c01e84ef094a28841ad8523087a08a45a88b17161a14bc298849f04e22e140688ba084e32e043c98a350b2e281458283fb04e21cdc053869f01460a14146862e86b71a545d04073970a069c2778ba100e600fc41c8631018e12142388b5e80e72e145d08b8b034e2f545e68b81007a2dfc33c807314422002039c6790542069c01e8b8706662cbc5c584a31442148c21e85290a5e14c4039403d807a2e2a135cb8f1682112a01ecb59170a27bc01e88e908be11c4608847309961d941838b7f144219145c78615166e12941358c510f521e645868b810c022dfc5c78bbd06b60ad414b82c9137e196c3138a4686b72dfc5c7851110be1b8c523865884d73c6c6d4847108e6132c1838d1f071618145bf8a210c8a38d4298852f08b23df46088f8f067e3ec475e82e302f6002c5c38ed309fa143428486f31b76101c2b48e0314fa1f5c70b850f0ad623ec3f6885d1dbe3bcc27c87a91c121e645e18bd7069e3b1476d8af115f63c8c407883306b60edc40f8b5b170213bc5c389e91e3606945b1879f09de36a421183cd0852285c13580a3013a056c31787ad006e2aec4f0479f96fe3c247878f1f1e621fdc160815f0f3d2d6e2098a311f2e3ea43d9856306e200241da85c71f4a3e547c18f3d14e927be5c182a113591f7e1b8800886b713bc1ad835506ce0d8c3ef4765860e2dfc5108645171e12945a0849f170614345c388c70eca1e643d489ad155e2ab45a88b5517020ad44a58510893f0c1c5bf8a210c8a2cdc21b87990f522e0451e849f05922f5224fc8af0f6e127c4f7828a94fb2e1423984711bfe2f0c0688ba091d32e2c19f8b5f16b22e123b4c7350ed100f601e8b59171501ce27789e903b219a40398289087e0c241ac87df8fbe1d7601b862e8e3b3af4578832d1dce3ba45d386d08cff15dc3ef45b181a21c7223ac63b0c4500f66d482e302f6002c6fa8e010fae0cfc7d884ef1d7a12945c28e35174223a40d382a1132a2d7c2b58dc515be2f545c78f8f08be11c42398459170234d416486150c623df402e8b7f17862e2c79e84070cf215a46fe874d1c2e143c4ce834f10ba3b1477086bf0fd213e423a8a21174219e45c281a717aa0b241508adf17022e3c2778a3d115e26b45c18437137e1d7401e8a7c88eb14a429881d91c1226b42e686971706056c365867f170e31441688b5516a22c344df86e108ea2ef42d8467f9e360cfc37989e915e21fdc57d87f91e4629ec79a881f150228c47cb8fa90f66158c1b88009076a171c7d28f951f0629d40d28b6318a218041d6c37d06f219fa01ec03d075a0d62377cd4d0dde352a07ec0fd17352d4e02e840693573bcc2b64545970a06644d541298a8a04a257fcaf1065a2d6c3688a3f02b523a65c28dbb03e620ae0cc8bd48f9f2e2c51c8b4a8e9b37d46fe864b0f9d17be7928f34874b37d429985cd02b50e7e50e8bb118561d3213ac25d074a0e7a139c27504e617ba3edcaff1b9d1b5e394873c8ce723a433986d6877f1f6c1df47e790560efa2eec7db0fcd15ae41587e686e315ac1b844f989f2177257dc4f91e2915b627c8f1286330c642b6417b82f615b24cece4316f115a66ed85688d131a245bf484797962e1a359c6b316fd1de652d8778833f067c5c445fb8bf62e2a3d4c695108d0e061c08b8e8bf317e45c34739933a2e32354cb53170d18a60a987388a370b0c57d44a38c522e2a16dc4a3171107de0fb8b7e817f02fc3d441a58d520b6a017c1a5005d0c7628d831c97bb17d417b4bcf9a9a352c5e781408def1bdc7d049c1811602f212bc9c11f3d01a6128806904ad2f6e713834491ef3c9447b4bd79c122f021cfc39f0c351d7624f884d0eba0a2a53ec43714fa0a2c0028bd697b3059411d47b79702053c3db4a7d893e18ac3e9808f0c82159453e828b000a186a5ebc64f0aa6019a5eacb8505420a5a2efcf8f171e2e347be86150bbd232e2e0864a8d8b2e1416288ca8a37146c2e686c48c2f185c5bf4ba5964a2dba2f6c6e50cb21b9c39a85ed17492f4e7ca8fa91f4a1a8e3d985c70d452bf632985908ebb22fc459875c8af72bf42b4432d9de215ea0d0c2a703420cb2344c6590d12195256ec51314c52a662fa86dc9373128c6038a98826735340998d4a880b35346a58add028109c65108645166e22ac13889b907621012017c0cf005d2f46236828496db2db418e46b59f3e3e842d484bd09761ad2202cc0708092f3e00286ee822f045c5c04bcb971e22f41108764979329842dd4bc39a3e2dfc6d48b811a6a26d40624bbd971e))) (q (q (ReplayFast.packedGroup 6 0x21462778aea909f2e343958b2310a520c61c28467050120665ac8b8a902b2e1406888f2836306c4239836a901b139422c884090032d645c547958e562c8c397421589ca1e52102c205042a1d0a3fbcb8b067e0ccc1a98b868a7b264429e872c8f9f10fc13987cd811608fa3dbc5ab1e69193e150864e8f63005c00884470aee0fea3d5c39512d22e1a3d3c4f109a51e7e59a871b0af51d9e0d3876717091bd637a84d28f272e1c4738adc8f0311c423983068ecb10ac4f3475f8ba61d3629382848e732dfc512894e8be72bbc5df43ff8626231c1ff41fd8a5a07f4016830a887b2e3c5778b4c883b1ec420e438187020d3a200c43d147210021d4cf3314e90e8617a835e80bf017c2f9427584be098413a83a107520a22363c835171214841f483ed0d8e28b2393c40b0612257a37bc72b15b503a628a82850a721eaa06fc0e901be257a362cb89130625222d3cb8d09ce14465be8b8c89632e340b184b087b30f641f080f082732dfc0448425027203c2029c1af00a50fa65c483e907cd132e1bb8b831b7a371426544bf82ee094208dcb7f0c8a28842884115971e045408d80b1051212fc15f85a687030e2c1bb8dc5166a2f5a187cb8f061e119c1c046af9702213420f85f705ed138627084d48d4f1bdc7cf469f948a19444ea463388be116458d4193832618ca347cb89130a21ba344c8c3109d1a16042873a86eb0ac44b2422f845e2b7a13dc37504f514ce5c282a313350d161c583771b8a2cd420385c10e9a37d429985cd068919a6277868e8b8f171c5c6460d96fe28ac2ed86ae8baf2e3445984388b972b44166444b8cb229ba1c4c38d07110e7e2d187f884e70e341c98272859b2e343938ab30d090af65c6844b16560e7a13bc2bd059909ce13b827287130c241c44413971625dc51e84128b8f2cdc2e34589971a213439780910b11171e5c68ad7163116c617b8627083d160e30d813f04b9152e09f828889f729d45448f30873f2e344fd8aaf089509ee3af8b9c836f06dc1cf427784f609dc14444cb84122cd2264cfb10f65127e5398f9e8923172c142444b971a220456a8b8d11022cc4310441f955a2abc563419d833a2ea2209ca1d0be2148a1eacdfd14ae0d3a169c65705a50e7e0d8828086e3299c453434d9c4e267219dcb7f0bae1b8c3a7429b9de613e2138c5071d79091627382a1048909be22c8a92848b058c0eb4243866a09ba111c48516bd06ce3db828a83572e1c76986f31411069619f899483372e141508ade82a3243c46b41299716030c138412789ce058c2b08490822f15dc223853e801300245c6845909ce0d32071ca2106a5038616482d4817f2e1c4638a45136d00f63008626806701c4269400980122e2a014c14d0f6d002601e8009006600a428684c9170e239c50e844b169629045c080bf033618ba024cb870a2603842fb8518805300cc01e80090a1a2e1c4738a1d089600a4024404f9e62104a024c7cf169610f4520857717020b3c0528117009e012422380e280a30694209403396fe00f4004850d170e239c50e835317020d6c5ac402982ae0542004c009007a28740148b8711ce06ac5ac4029807a2e0c004802900a200ca08fca8d0e1501465c78051005e11c423984cb16b22bca028cbfd166e287445a839f10de22b44308819102a203408f845f08e211cc22c84cb08ee18a455e886d00a22bcc1458acf15a62abc5c0858110e617c43088b57146a165c1918780823f047c0d38b591709047e30388b709e21ce2019c009007a287408f8009007a00cc5ac411f970e239c0d58b5881eb273476f40c19e66104a019c2b1116a2e145d082d5034e0324063862f06762c840ab87a71062091c1214029807a28740048503170e239c0d581270aea30445a5843d14822e0401483b1093e0f5429f4029807a140c5c38009143a047c45682db182213ec2808b37024e023c50e88e703562d2c5208b81014a10f445a82b1027602fc01481b302be097c0608033048a04a407a41ab970a069c153829b04e20a42093c3710079047e01e8503170e304400488b505620dc459088310c9200a6590802f05062874473844b027615d45a5843d14822e0405280bf0c1a06cc09381ab0182047c014822286e328742818b8711ce1f3c225422993ba233a028c051017e0a02094c54b0251088e27784d2842f068c3d341e390a22794142400980122d6209dc1a30f9900be2a983b10c15002601e8a1d00120cfc5fe844b170d00265c2803d143a2d7c23884730012239c1828ba080132dfc5c28b5f132a2e3c22c847308e2117c7d88b83007a287445a8b8700122cdc16d89b90c8a18a409d8b7f0c8a2cdc50e88b511da23ac48189050446188439182850d120ab40178b808277078c5c086770946148c114843d146a0ec410c8b51161a185c50240099b520b8c0bd800b1b76371468f838b080e15a470187d71c6a29f470b850f11f61f9c7698b870de61fb45c7861508b23df47c7847308e23cf45c281a716fe2e0c50e8df517420a8434a80d1170234d45e189b50e9a0d3c4e68edf1de613e40048b8517420a8422f84ef116a240c59085291746251c09d40098a46128c21e8f1b0aee1734704869702b63b1c76d8af115f62c8429485311e460764407883314f62a0440f8a311f2e3ea43d9856306e200241da85c71f4a3e547c18a75034a) (ReplayFast.packedGroup 6 0x21c443e8b9c904f2e1c76885071411206e5c5869512ee2d1a407cb5917151fc622f84d28f6f18bc017479b97120ec42a983e88f0b2e4c57847699bea17342d9472d82961cb23a7cb5917151d160638631090a0bbc448452d9542009c2964733867e0ccc4db472d829a1fc2049c0ad0126211237bc5ab17110d166de8b831b520d12375c33317551afe286833303391af61998baa8d5710a457046998aee2cb211bc2370dd6107a2d8c5b117010cbe29082f5065d1a062b98a528b1b2acc39a858c81f70de41be80fa8c1f2e04426841f17b9075e5c38b81029e17dc0c58742815f2d645c540ad815a02bc0eb418383061d12306cb8f14b22ef22ffc55f151d179621b8b828bc7251c31745df8e5a30e439945c18d5e09aa2c7c38d0726019a1a2c2090689144e23e8481047500e60b1803881ab058459d402b81aa00ac140431782c60c5a287cb591715142e5c4852107d113b65c58b5880a72e3c0298735087a123a24bc60f17050d761ae842d09d9105624b841489ff010c3c281d089db0d64021839b0e9d135e32289d289330ccc444448b85fa0bec39643e582ba272a0eec0b314721d420eac1d503ba206a1cbcdd11b9e387470f893f104e161a08ec4ef066604720c5c62705ee062c14542e1922a2e3a155c2fd05f62e344268a590ed50a3676d8af10a263ba20fec33311b503f649f80fc836f2e0c5c781750a0a0c3c04e81b703f907e622f8a590bc9039e01b895901ce074a0e4c42f09d9070617888d8837f2e043488a410c4d06a60d386bc832b2e0430081948217260c5c5410996fe228c4338645185e183207eca3f0006042c14440ed970617d43df848280a72b143b44035819200d4029405580aa03b4355810901f90606155858e82330a14460811882d7178c00182e0827b2b5c2fe412f89fe142c5cd40ff85021c641cb4075931e28e4478812f0a4604bc0e488f1118e28e441a807514b22e3427280ff16b201d422f8a59171a2e140da84d7118e0dac25288f109162e042728841066e04f425288f109162e145c081b5171a139439f8b85059601dc5278b7f14420c6c5c4413d81a2250207fcb830bfe2bbc3a88333038203fa03acb59027a2e140df819b00e904863bf858a80eb2d645c2813d037e060447888c7147213bc0fc8d3500ba04842bd8da909de2e045ac8b85027a06fc0c08f3d16a22d5409781c91d7a23c44638a39051a01d40b580bf0ea22e0c252868109b101d64c78b411472231c0d48b81170a06fc5c683e5131e2d0451c88c7035234d45c08b85112a0b0c10484d909aa0ccc76880bf1b7a01d21f2cb83017e0ccc26a8995144610f43cd86ae83f3254c28c8333111905ae41a8333072a08540fc8b88824304f40a1812111a62e0c5ac8b8505862d6416a40759c6a01741bb817b0016380c3eb856b080e17046ff8e170a1e23ec42e8edf0fd23df47d888351c122d744718bc116fe347c1a78a21136a3b145c48f0b063a1afc76d85a30da215b41968f0f1e4a203c53d87b7150212645c48b8d0bbe3f7431785310a5214bc030806304a209541f283e902ee05ac03a82f513fe26ca340cb59106a1c645ae88e316fe01940308a2111d912660ba883109322dca09ec835025e072447888c7147204f45ac8b8505862d645c281b505420a5a09ecb830bfe2bbc3a8833309de03fe3a8895301fe0e5409e45fd8dee2e32289caf115fe2584773412f825e050c4ab8b810d022dfc34c85328393263c2898b7f167a14cc0e44513944a1a0459441c9967a23c44638a391682263c0a18121025e2e044ab859d169217f45bf81a913722e042fe8b85118e122c4a989071216144c4638b410db607244628451124614d24e0ca750b563cc24dccaef16ba2e0a0e4cb8d15662aac0e487328db7117c52c88c5171906a65c0869f0ca206a436d499d813a27024bac66b01262c72072cd2101ca347a467c6fb0d4d134623484d088ab115439f469d93161a72416cb830a0a25d2326c313118e086224bc043092d18d65bf8a210c76112a280c6350c9a1c7a188cb8f062220b2255c561119d0d5628084aa86870d0c17e835492b300dc4ed48ad82ce054c4ac86ef17010f465c08677147a16421abc64f06ad0c6618c8dcf02f60b8c6d48beb1ba10f3e1e883ce860b0c145c54415882a2dfa1f7c8ad1709014e008805287030fbc1c047958f2a2e32344ca5b0d110e261c48b8686a70d4c5c5488b91162e1a141c2831711262622e8bc686e326241b842e185c23caa4c8c08b07d1261e00e801913c11dfe011801f13c107ae0bb81eb0efd20e601f8838919b2e2417a840b15c515964cc88cc870f1594591838713d91af657786bd171d25a6426828b117e1d824b2cb8d02c613d418d495f89a22f9426d494f971a296459188589293139426d490f95da252a482c4e50f1d1e7e1bb84cb0f3e37146dd850d03391f563708a6e84ff09fc14387d491e7271426847a7850a1cdc3bf4621867e1e9a1e7c2fd079e2f6431048ed97120bec2f0419197021b840c886da91d7116c54944b1867e139442042f3971a15845c682f3096113b62768ae085f3114414484af05f2049a170cf2d12520b82474c1771499235e5c086590516194436d435785420474033413d80860d5a09bca5f027a04dc25748cf811608f2456c2c5051d229e2778a3690df2dfc2ed886b0e9d)) (q (ReplayFast.packedGroup 6 0x101c5c5409f970e2e0c5778147013e2e0430084071715027e23980011716027c0688b591709027e22c8b8d0292050c23989e5171614e45c3852f0a62210c5c48961112614a404f8b8f10862e240a481430a72230c4f1800105d220d4050873b079610043088b0d170a20545c189e708790ba65ac8b85138a237a04fc3ed16b214bc5c2809f11be148426382e893cf05dc34c49e59716133c239800116b22e1406883ee93c7051c0a480b31715276e1d98b908ecf20d429141318a6a1c4c09887da8133026412c41b983721d9c5c149d39f3e2b247d046c98d921bcc5c349cd8536263427c47e987161fa46d4431b82ba0c6a4e5c25f176d1f3613087cc8d5336ec35449b9935615b44c6c2671db500e615080388d63139410a8a37106a1ac24c5cb8b16b125e60d3806e8d0b028c1d9868488eb2e244c584748eb32e0c43987591171256e5c58677144a2dc22fdca250bf52526228850306662522486cab712d61402330c45909b900b65c181b512f200b458f4569971a1cac5998ad5110d0e2e1c58b350ad2198409148e58e262f6a458c28b109a256a44fcb8d116210e244ac15b13c21c4a43cc8cb0b9a2e520b5ca7502d63cc242ecb811a6a26d42e747e784122cd23beca8515161df2055c851015627ca3d8cb89166e1d2a3cfc3b10da11c5638a89308da315d4368474182461c4a236c67d08d900ce27780328b732e6c12e85b88dbb38242e68e110699017602e8b350ad219845a946a992e237142b487e91b522d4a2b5c5bd0ad51a7e005858d0fae0714354418983122e0a0d6c971035915b677a856c8d2f3bd457d44f99dea13e2344cef315f51a1e4e687b08cab2734770464b90ba1ec231ac85d1dc10c6618c8e008c0b0c64701417b82f638022c6c17b1c05002e0bd800a818b03143254535818a1a5a280c0c51bfd0e2e1c5860486ef0e2c1bb405d80ba181227fc4f1094a136a27bc4f7171106de05181b68997117c29a41af835e2e121b7ca6106dd12ce34f8b84880f052420341d7829a075a08cc0b302311156009845488771a2c31a406794d212ca00fc01f00cd0cf634585008663059427f42b78b1a2e3a0e0c331038104f609e8b8c83930adc0e44335867a2e3a01ac3350069043e16480a7021e1b72197c65516fd0aa621482a885c70c2419742cb91ca1a2202bc1b508be111444f8b8e809b01345ac8b8a809b2e2c1718b8303323af45c281b500ae132c02e88950d0e34d45c382cb0666013202bc2e31c6a36f418c80570fce10ec47d42e385c619d45c5456b8fae15aa171cb8b131a2e2c1718b810f3e2e1c52081991d7a239c30080c9018e21e448687410a3212945c78aa1034e0daa4c6cb590fe921e64738c5702511e7e1718d3500ba0ddc0bd83330f3e015c1808e350fce10ec47d47f5854e1fd2354c8fb0fcd15ee38c8a928ad71aa43f342e385c614ca21dce0303890b8e5ac8b8a833306646d482e302f610ec2b585dd038a38cc6d482e302f6380c2bd805d1a6a069c4be4199931a05ec18c83771b7a01741c58d371a4215544c6817b06ee017469a80c3063236ec0cc82a710f1263621d856b1c6a1d3a4b8c05d06ed210670485cd108110ee704800b0b9a1f6204dc17b00af002c70187d6809b2e1c02e8d351706015c21d809b00990d461a88ebc8c07260c5c5453588a214d40e7826a89671cdc19e4257857e095a247cb8315de2634193828a88c7118c4b84133826204cc30186c2883b12cc24740ff80e203fa1dac41d07691d964cf884317120ec40468764933f154c2a78b8911562e32043c02100320a8c30d80870e1126765a88b8a85eb0cfc2914237846e165a039c2f509de01ca4a7cb8d164629644a7828b188a18a20c1c1830ea1266622f836a932f373c6e8898708061f441048b82835706ac4f18af093230984207899c87070e0c5c7496191ce265c344495996b226b2368c55308ca14fa196caf1065a099c36842b988660ae454741e1971225ec17f4189970207840c4828a91ff0a8433145e1971202142f045ad971629042d6474191fe24343a0464988ca1a02158c2b10c9122de38c88b692a72bf45c0436f86de0a0208fca87023d253604685588cab253432a44d796fe1b9443184d6859b2e3456b82cc825b35346a58131025a2e4a340c3b10d0124fe13a8a368b870ccc2e149239da62e1c37987ec89fb139c0b1823b011e2e62270c4fd09c1236e5c488db0011245616482d0921717d43a348db85fa188a04dc38b1a3e017404d8d348feb069c14847eb9716315c1a947e9970636ec38d88da8d53071447d4135971a276c0e889f902691a7e1508bc8835f06bc5bb454993ba1a7a280c9990a0102b60af80ad0481019e00c802100cd13de2908991051111be3fa8696861b0c3406e8218879315fc59643c787920f1c11d430196b22e2a069cb87118e2bbc35440bb81a602ec18042a9855213dc2a443b997120ee423747b18fd21fac1338ede825704ac5c045f3918e17ca203cb871482230c0598750824b10ec052830d0f61048e1c584068137049404d8122920f2e344588ab10bbd0d3e4cf834e91db2d145c348db9b8a2cd22efc5df17190bae19b82ea91b312944af432f8046007419748c1811e28ba3fec7fd16fd228e15d82c71735221e4438b8c912b01741c58d370b3a3482446c4a51755210670a8e2a9063) (ReplayFast.packedGroup 6 0x1963b380650bc1014e5c78b41118e2bbc265805285cf2e1415082e687d313b45c68b890a9a224c5c28f3d1e16347c1bb8df502f61fa471a856b038a23ec39d85a31efe2e345c48ed1170e37f45bf86111706224c5c28b8d09ca2e1c5bf8b8b0cf22e242b08a39131e1c1c30083e9171a2e242b0883e87d32e3c0338aef017e2d04463833f0166110c15686530aca2754208820507d20ebc4e2878f1522033c26588f511ad184678d85ab0ff229ec7d887d5171e3e3c466859d1d7a38242e68e11172a131c76288f91db62a0439087651f3e18447d048cd97122e345c080cd019e1c644b2461194ee2b1425e86108fab2e245c68561107d1c1e4498b85171a2e245c080cd019e1c644b2448d971a15842738163034e0a845b5803903a2009438c848d09121c1c52e8a0a8ecb3dfc3b28b8c83232e045bf81910fa91d967c186fd09e61ecc31a87650fbd230e272856112da2dac38c489397122e3417984b316b22e2a42ac2530836238218dc339090a1c6418d44b38ac22e145b584b2908f16ac3da47e986ee1fa2419ca81082e16845d788218cce3ea4302c7030fbd103e30281c481132e24044840f07d5205607a85068f0b200c7878784808f0e4c02348138c6a1f7a1dcc3b91e3d202676285930b5e1c821c0c3811db51f9e3648962863f1a2c18f47d9871e109c1af449192ae12423ebc59911f11a260da8304896f1a2425b85748a0f0a6c4e684b78a0e25420b5cf91171e3ea47d58f9f1f4224ac7ca84b702d51ee65c58b588f6b200c3c2c5ef0e4109a633e86f1076e030438f400784d21bb400347799e3e05a453c41ad841206b2382c8290e091d962b1875590521bec2b78f8e8e8729dc3d98f8309e51a9e7c186a68e773b445c387ed04e2192a398c8f90e4329ec540871f903e02d4382c6671f521f7c381c7b30c690fc679883f08b43168441046fd8b423e6237dca3110411a9e5188f988d333c9479b467d9e462022337cf231e6d002e00587d88b7b16f43ec466b80161f5a333cfdd0f6919367ee87b88c6b3f743334565811e1c7a0b8c45f02e106de5e281b688db18d45c644638cfa1592203c147080d1156007845488af261423643e588c62e32062c5010189019e0338b8e837306e44cc433d8fca0cf201ac45707c90036006803483db07b42634501871614020c1c183108e0a2a0bcc31302f106b60d68b3489eb168c40144b58f0a3c3a0a4c4f5029103f625a8acb12de03f231ac8b315961c820eec1dd170d0e861c683a087730ee478741ef919e1bf40f7461996b22e2a2adc743040a19ba271c64d08872e1c3a18c5108850b6e5c4898305b5127e271855b085f10bc0c0438187023b12190c8bd12aa0c82191c49f13a60c8c261404991ce0122308c58b151102465c68b370122213442a45af9e3620cc2ba8f228b273c6c40487f91e4616ac784837a8aeb1a244c686968a7335343828d4a8a5f29d47cf8fa11e622b1425e87ee898f3b445c380f5098d14ae04e840f142d113e7088501089e2ada275cec71db606aa26fc2710e61100e75e896284cb2bc400c84028047387c1328e1c8043008c0108b9682d3052c0a686c88037059c0b486c88033006400d8b96898f26ac138837a89873e7c7d0849f13422b24376419d86660672227c77f179d10765a08b6e82df05bc07f440d9196068a204ca25171510061968f0e87db37143f341b19c1206c21e5cab70db90f26578869687732e5c57840fd8b1603f20f6c0f503d90dee762837483632adc0d8419d8a1a06721bac65513710d4e78d8a6c860b11941bd42ed88b224e2174c435089d054e0a6815305bb05a44a742cb9c6a0c02152c57f0c3219aa038c28100e20dd2090c53502b63af44b1812100890a766dd8b830d52173c486417188b211942c98b8c81fb03f40b84277837a2e145ac41fb9c1217345b6416b82d63e0a0f7c6fb14d61c0c35341ed8de626aa0d8ce11034717345ca414985f60d7a0a1c013001e068c45b412f85920952050cec50c6901de76386ca80bf2e2c5c381ef171a210c0a481430a7201dc0d8814701d20bf4477800100be2e241d88b85036a16bc34a89ad054a0a74017847301421d9c57183b9081a1024242812f00fd017e5c38b8b03de2e344218b890292050c29c814701d201dc0d888ef0002267c0178473098602840f68b8111da017a0f7cb8700ee06c45c281b5000205240a18b8b0a7223bc0a380e905fa16bc1618a4f16fe11640da8b8b13120c1441a8a2107722a4a0d8cb591715017e0a48143171614e41658b89170a06d40a380e905fa23bc00083b10eca2dfc1a9883506d606c41dc8ae316f623343178485081a102403f84df09d609dc1478027004a0bb40fd805f102507b65c280d1128102865c28a4114062e041828940813f06d45c2407780ee2e145ac8b8a80ef2e1c5c18aef028e01dc5c08601080e2e2a03bcb0d00ee07b403b8575058a027c5c380a51706119425f88c315de299c55582fd1156267c05041ed8c922e22050cb8d09ca107204fcb870286051c0a480e9171501de0f7809f03da02845c388c314ce2e0c57782e9013e0bf434c857702ee1d5448d8b8b0a9a2e2442180010a560ef416e89c5152601dc1e441ef970e050c0a3814901d22e2a0f6c1ef03da2e1c5c68779005e2e22174cb8b16b22e12050c147170e2e0c5778b810c02))))) (q (q (q (ReplayFast.packedGroup 6 0x2e04300891f0aca081450f42698d82159212ccb8315de1eea0e5c1bb09a1061e0dd803482430b245bf89b517062e1c3008051171e1854577802b1642014c7848e35170a347c28d85250396048451588b506e219cc12c41219b522e0c6fa8dbb0b9e173470487e91bfa38445ca812102b63b1c24e8f0f1e3e069c1508f8f008a13bc3788af707521fbc7c183f70d42061a12cc4750509061e2358563076a1f7a037ca7b150202d441487210cce3e7c7d087df097a2b1431a87ef0e8501465c68b8716fe09642ce8b8b00562e144c180e3067e2d7c22e845b034e0bb468f83771bea05ec3f481c51c6a23ec7688ebd177623c47d88a410cee2e0c1e089b50c023cf45c78aef1f1e15ac39d80531e12168c6fe8dbb1c1217340378e11172a0b5469a84c70592173c090862702b60144265818684b32e1415081a715be2e020c3cec71db606ac787825880a33b1c7688edb03562dfc5c38fb1171e2bbc3008407148219dc2638f8f1442260c3c986c91d7a258c0288067118e2d0414284430c76194c0c388ba80a33c3c3b186991efe2e3478d85930de2014413483b70e1e1d9449483f0878300ac5bf8b8b1442260c5c28b87078219dc52081a50a450f065c282a1034e2b7c5c040f981f22e1217cca811efe200c53b83b70ec909667bf8b8d1e3616bc33e8f1f150229ec390852f0ec908f65c187350f49044e7c186fd0e0e199c3ef89a70c69011675e8ed1170e36ec0228b8280a73b4468f83771bea05ec3f481c51c6a23ec6fe8b8700560be40298e091c2217345ca80f50ad61cec2838b85171e185452c8b8315de3e3c2d58dbb16fe044c6d481a705420b9c16a812315be19e41648b811a6a26d40b584eb1d8e12dc4018b8b1306288416887f70dc21b8c3748fb116be21344c888c304d61f6c7be8f1b0b5e137c1db8f1100a23c7c38f83b1081a3cf453b411385f22e3c0298a5900562c845c18b8715de2dfc5c58a210f22210c12c8b810322180433b840305ce2e1c01582f900a62e0c5bf825917022e2c51089830fee18045c2859d034e15845c78b8717062bbc54885b50902044c0128b6b0e31044e2728561170e28dc4ef842907b60f041e689cb047a098413a866d0226138a201c5d71262100c0a6843b11a61e9a201cb21171e29642eb8b7f109a0a2c4d189fb0e6a2b5456889a9136617145374259970a0b1416a4053971a2e145bf8b8700560be4201854d17061c6c17d84e50ac23dfc5c78aef0b56347c1bb8df502f61fa471a856b038a23ec39d8ed11bfa36ec22a8b811a6a18044da85cf03f621e427580f50a0e2e2c4c18a21032219dc3fb8fb11e7a167475e8b5116aa014c7cf8fa103de16a4387847909760b4400187bf013a2a4437a82c903d60962029cb871da203d425b8f8f0f6a202478880530fcd123603380b288f33e7c387847904c212aa22acb85058a0b52201cb8d118625921d5cb8d170a123417984b285f32e140158b7f05f22e045c5898314421fdc4ca42f9907a2e1435c89c50afa02940b9cb85058a05ca015c02b16b22e2a12dced11d7a3b1476d85cd1c122e1c6fa871c82d717347048df51a3e2dfc0fd815b095a14d409881670d850486389896b0a6902b60d382a10ac2139c05682f880573c2c68f83771bea05ec3f48e350ad6071447d873b0b462e242d58b831bfa2dfc12d8b81136a34d46dd85cf0346131c4018b8b170e290433b8601170a00ac7688121171e2bbc52c864f16a22d5416a82c905a2189c35786e904d6264478d8b970fb623e40fd84eb1e1e3c7c79e859d080605aa090c4ef170a069c7858d1f06ee37d40bd87e91c6a15ac0e288fb0e76168c5c485ab170637f45bf825b170226d469a8dbb0b9e068c263880317162e1c52086770c020a840158ed10c9238242e6813b1e7a167475e8ec5093a3c3c2f78a81082e1aac4ca829f05aa11547d8848505920b1c7be808505a2189c30885590dd229dc1d589910ec61f6c0fd8962808b0114256812088ab15845b584548943167475e449d9da23b6c5c388270e3912565c282a1058a04ec068829485f3069c15081630072297417c425b970a0a840d38ade843f2e1416282d483bb2e140d3819a82d72a0420b8b890b5629dc7d88f0b04b62e1c5c08a410cee18040ee8a81082e2e242d58a7714823ec432484a10c2205ac34280a31efa3e442728451118e1ccc4c984db050e12720eecb8f00ce2bbc52c8b41118e10dc306821f03b9096e78d86f107ee3e1437e86050c2a16847d487b30d46158c35087df0c9218d210fc65912a505ce56f828f01a22c540b9821f04b511562b082fb09ca114454984d902ba125422a44a19502105c41e89c50c9216ac7d88a7702d618447c88f7d09ca114454984d9094211520b5ca81082e29dc5d78833105215bc3338f7d0fbe1c0c7d4861502d51d9e01a8a92881b3ec43088f830da21bf45c78f8f0e0e18545e941a3834610344b580c489bf3b445c384df00890d1e5c18b87068e2e02383c6fb105218547c846119f061bf430286150df62082302cb8f1f2219244148f950cce3eac30241f78dc207da0c8cb7f1702180433b8a4103210fa62b78a6480570fa46208b8517122e342b08b8717062dfc0d482a116d6069c4b2883f05aa0b9c56f88c308ba1c640158b8f059219e45c08025171618042ce8a41114e222c2b2c7bb0cb5) (q (ReplayFast.packedGroup 6 0x1145aa8b5100de0ad403581ef1d8e1fcc2ba811d0ac22dfc5c5802b1316035400f898f0bf60cfc51286771e1e3c2c21f82e50ac22dfc0d3855705aa09e427084fd11460f6c1eb86e905d101be04e8b8d00462dfc0628b831bea347c3f48dfd171617346dd817d08b611740d58121004a176c0808b7f144a150c0478b8d02c60a845b24045805637d468f837702f61fa40e28b8316fe008c04e80c50e3637f46dd8b8d02fa116c22e81ab1196087c33583bf171617340908687020200942ce8ed301ea0f344c58b8f1f62289422c86771e7a3e3c7bf8f1b0b561fe40f78ec70fe615d42d7804500de11e478f8701122507be71a827e82431c6c4658bdb1c121c4a012cb7f170600ac011809d171e04040be80251f622e2c68f83771bea05ec3f481c50cd63af42ee80c50e3637f46dd8b8d08b611740d588cb043e192c1998c0f08b23cf47c78f7f1d8a19544e68121056a216c435806b1c6a08442ba8b55023a00ac78783571e150486090898b1c6904865bf802b171a008c5c7809d02022e2c33b817d181e0ccc0908d1f06ee37d40bd87e9038a19ac75e85dd1706031438d8dfd1b76116c22e81ab1196087c3258ec50caa27347d884591e7a3e3c7bf82110aea211c78783571e150476423847903de19441e840259a3e0ddc6fa817b0fd207143358ebd0bba2e0c0158023013a031438d8dfd1b762e340be845b08ba06ac465821f0c96116479e8f8f171e3dfc4c58e3510f23b1432a89cd1f620844404811d0049084675e8ec500561bcc5c1871b15e209fc36541ab92f20fda090c2fb1f3e3e8423c84bd15862b140a5812082fb2594011415d8e1a084410941218516196415f843f06b9040604e8b81058a00ac0118b8d154e262c35c89c5051e033c068871902ba273a062c98b075502f63288590813b2e145ac8b8a804b095c23c4023971a008c417802a80472e0c5bf8025018a15540118b89171a02742a78b8b09460cfc5c6845904ee2a4204ecf091bea347c3f48dfd06ee05ec0e286dd0cd60efc2e68e091c2200ac09082cb172a1a1c2d18b7f0cf22e0c01280c50aaa2e24011869b1f1e2e3c38d8f7f171a2e2c79e84a314422d545a88fb10e0209fc0d58ec710360dd43f98f0f0f6a16a4387817d1192098404e8a710202023c1fa80bc83573dfc5c68ebd06f63b1436582f903561efc7878a6b0f690be675e8f7f171a1b2c0d58f0f0bde1ed417c85a903de1d8c2ea85f50e8e24945b1427f805637d46dd81fb08760fda0becb7f14561c042ed8f9f1f4216a456087bf0dc617d4359802910de1d1c432887d060504865c58b5905cd03160628b81171a10ec01540c5970a2d645c5402396fe2e2c68f83771bea05ec3f481c500560094062898b1c6a23ec2b58f1b17061c6c7848dfd1b7638242e68e11172a1a1c2d1817d0046262c0e1402387ee07ec763865506ea19f47d88b8d0de60ccc011854f08b209dc54840239d8e3cf47848b890242008c25087f284ef2e3422c82770376045a0bec1c3170103165c28b59171500965c6802b004a031422888c4818b203c5c2405997061f4451940259f1e2e3c2018d351a3e37d46d48b7f170226d40628dbb02462e3427381631e122e247bf802b0fd237f41bb817b038a19ac5c18e090dba173412d83bf17b61a1c2d18b8b144219dc22a8b851c6a069c150803902d60a440e882d51d8e009402182c906ea2b9c02c869b005229ac7d888c5116e01840be8f3d0946001419f828b0b7e132c3f98bb30f0901665c684e708aa2e141508163034e0744148802505aa01642a7845904fe045a02ccb8d09ce11545c282a102c6069c0e88291004a00e471a85cd1c122dfc2018b81136a34d46d48f09171200ac6fa8d1f1f6222dc030817d1e7a008402c445596b22e2a109cb8f117e084c43b443b8286231422d89788807070c5ac8b8a83872e1416282d48047382478d8f8f171e3c245c48f7f171a37d40908af10d9607ec01189871242070a12dcd1f04b62dfa1fbcd1f10ba2dfa1abc561054209e41ab83db13ad0fc65c68561107d008e6fa89290832008c44a43cd8de60a6a037cf7f171a3e3c54080b5082e20a433387df0c6a1ecc2798f83171e01bc37b8a76838f37d401080190036071c51488e480b30ddc0bd87e9038a23ec2b58dfd1c222e54343846f02b63b1c32a89cd1f1e2e3c78d8f7f171a36ec5c183750cfa04845788059130e1dfc49084ad0fde070a090cf8f171e3c6c7bf8121171905ce4e280a502e50f062f48170876b008400d8a2884b72e0469a89b508dd00ae40c802a843f17341a641c38d6a1cc2028cdf511f219bc7958f2d12523c7c4fe87db00a23c3a090c5af1e1e3c7c037405389d63c3a028c1fb09d5011678d85af0cfa1c82015c02b16fe2e2c5108b85170e2e0c02282e705aa087c33c82c917021adc0a881a50ca61232022c0531e12347c1bb8df502f61fa40e28e3511f637f47048e110b9a2e542638ed101ea2e145c58fb116aa2d440158b7f1442260c79e8051164215ac39d85a3170e36ec5c18f1b0cfa0a840d382e705aa2b7c33c82c9170234d41688601136a038c2ce8a410dc21b8c26185cf067e23c447781a51d7a096c5d58b8f1f1e3b1478785af094a3c7c5408417103e0ed46d480450de20ea44198baf161a0bb47d489b30c1a3df4090873503861a321dacb83170e) (ReplayFast.packedGroup 6 0x9943c588a0824b04943cc40539da2014a259cb7f0ce21f9434e44ab970e22f42ad44a196fe08343d1449d8dc62a62246ca79090224b2089c6ad18420c9a016cb8f005a1e7c08941dd8c060772089cb8f02262e045c48603171606dc33a4481873a06b40d88e350c310e5e1bb81ad0b1a0714704839d07ae0f2c1cb834c88f32dfc43386b286530f241388328844316ac1a041ff84421a943b581ff0dbd08e611c8b8887d30fa45bf43a5953e2e2211cc8b313ee1b5211acb831b7a08241d24007846a08e400342b388520acc2ff43ed8d5225c41f644639f561322224cfa90c9910ee7d484c8885b3b1c32a43ef9f62199a14dc29b0cf90ed627c867c86eb168c33e434585361fe21a1c4f90ff10d0627c8802841f1404107432d956e083a194c32d0d2d0c2e5788f1086070d143a9429d8bb2137a146c303171d04c6098843a84e726ec14642658d060dd20d5c5030355038e0718b8a84af1f942314241877e1cea109c8fb0ad61cea0eec3dd0011057e13987cf02be09020d1cb8916fe28844bb8683030a1f4a0bac465034504be5c48b3713021b3208cc77f0265044e0ee881881fb112433d8bd081a322ac3d8402d805a2d645c540a5825e0ca2034cb0f0fca1f8c59288ab0231019616280a5107a191c068402d83ba2e140168b8f170201944bd81b680cb0d045c2806500560a842a2406596fe2e041a0802d170e29145c28b8f1716263c33b806916260192034c3411da22e1c5c08b7f0b3a3af403481131b5226d471a82e51d8a382468f8d35035a0ddc2c68501041e23ec5dd89731e16006c7d88f3d0cd60efc39d85a317123e445c68f7d02ea36ec1328f0f01fa211c4cb87ac81fb087c1098f9101fa2e3a0bacb8f170a06d41c281750afa11e4277899282272e040168b85171e044c4bd81b682272e3c5c483f1170a2dfc5c0802d06822e1c5228b8f02263df40c38b8b131e19dc032411396fe2e044da8d351a3e0d0c14e81ad005a0d045c38b831b76103c36e8e3506ee1a7c39d83f70e3606c41858f0b098e3b447d88a451f222e2c79e859d16a22d5475e8ec51db6044c16482d482272dfc5c086770c023c2c5c482d10c4e1ba41918991096a211a032c45117120bec5c282e7034a019411140fd908e044c07e825686872e1416182d486832e145c7833313290a361a1874a84db1ef43e0871484cb3b6c132828c81fb3e7c7d0892b01f906b60d687e884cb2bc41da87ac805b00b433a8b8a805b2e3c01680a5058a191c40c81a7132a0cdc06883ee805b2e3c5c08b8b005a260c0db41a3866619a20b9c333132900b65c4802d171e20f423a857d170a1ae40b9402d805a2d645c5402d96fe2e044da8d35171216ac785802d1e363e445c78d1f06ee38d42408dbb0fd20a741fb858d041e19ac47d83bf04ca2e347bf856f04da1cec2d187f91e7a29ec40f8fb10cce1f7c31a87b31f5202d454088f90346131a136cb8f04ca25245c642659716315c79e8fb11a3e0ddc24087e90b1a34d45bf8b81136a0a74107866b1c6a23ec1df8dbb07ee2e145c485ab1e1600b478d8f91171e068c343830f0b4611543fc81130f96265419983390fee3b442168a251d7a3b1476d8af11dce05a41a0826502763df424289db0bc1068e7048e1103622e540d18987124209b20d1cdf516fe2e044da8d351a3e068a240cb85171e15f40ba8505036a0e145d58479970a0b0c2428b7311c50c3e0f6830f06f511d65ac8b8a805b00b45ac8b8a861f128476942659e36044c39082650f950c2e5c38ed1102906de5bf8995171628843fb4069971e15f45c18b85058605d412880a3036a06dc2968b76805b2e145c18b8f0a0a06d42be8175058600b4187882d04a201a418580a30a5a06ba13fcb7f10ce176c512827e88772e0c6de843a87eb07fc22141139502105c089827707e911ae52c8a9688ab3c6c2d588f8887b347c5bf8b811a6a26d429a443b84121d0220ec4c10a2a1072201c45111890fd65408417175e1c121f4c6450ff9006e4d5837b0042006c51481b087cf260c59386db16350b967048d1f1a6a140417243d78a0238421e6c9e106390eae7c78bae8707219c395845286bb00ec28b42e98e722e345918b7f10b20d74174895a86bb28d4521873902a62dfc5128b8d1646241c42c865903ee0cf4197886310d217442cb8b0306ba177a1bacb850cf219dc46a41f783ee2dfa14cc2c305310d7645488dc86af0d6c5c041f78c7e07da1a2cb8f16fe185c31f83828607231c39a8b4108790be646d866085d32dfc512833d0dc217c41978723120223f456d42e59c220d3a165c21f150109fe5bf86390aa109de1f48f7c84af1d8c4e0421f8b5617ba109c5ab100508462e68bda83fb36a42808df503460d120f7cb81147a22ba0e3c57f0b6d06ae252850d0bc905f62388473138a2e1406888de823b196455f811c8243116c548411d9572196200fcb8b16b2007c5c282a112b10406042850a818b2e2429083e70d8e2ce204fc57d10e902762be82c302ea098457a406f96b2027c0fe406b90562e12022c0cf051d00963eb8a80804707b40e389aa803f2e34015882f1e7a2e2c7c78b8f013a2e340118f7f005637d468f87e91bfa0ddc0bd81c50cd636ec5c18b7f0b9a031438d810102fa116422d845d0356232c10f8121077e1a1c012898b0b3a3ec476980f5079a))) (q (ReplayFast.packedGroup 6 0x18d201bc719152100ce5c5803700662e1c09284590a9e182c1de84e503822714303412596b22e12019c03708b2049401b8459006612c430184590a9e2dfc30589891032038c1de83bb170a1be40d74125805e2e22019c033006e11645c58125005e2e22092c60316fe28845c184e508b2153c2a6860b10320ef41dd8b85138a1ea458b8b0d0ece181c137802b0e7e1914154886705fe05dc5378185032626cc1f24033806e1164019802f171100ce019803717162dfc5108191101900ce01b8459006600bc5c4403396fe2e2c510803708b20644017803702c62e2c092802b038200dc22c854f0c160ef401941918c062dfc3fb881906ad04963018b7f1442139422c86750c8a0bfc31281a705f1042e53c85b3154500de01b81c316b22e2a070c3a504720a2a060c819038500de5c5803716b22e12048c04f018224a420c86f113c20a7201bc03700e70b0c16a874e806f347c1bb8b7f170226d469a81ad0b1a071400585cd1c1202446fa88d1069a0efc5c58b8d1efa3c6c015825b0de62f6c3438073076216ac79e80e1012200ac0168b8d14b200dc5bf8b8106662e2c33b8a2116421c042eb80de81c33c2c1cf830f14f61154540840d14ee3c7c53c80e11da62a8c0ad8b591c6903862ce8ebd0802056c5ac8e3480e701cc22f8b8b17020244015803717122dfc33b8a210e020ccc0168b8d1642175c06fcb83005a223406f88b905921fea06fcb8d164200b43b8876d0eee1acc4d7407381222cbc01540379a3e0ddc5bf8b81136a34d40d6858d038a002c2e68e09012237d4468834d077e096c5ed868700560ccc3798dbb07ee2e0c5c586770aee3df45c68f1b1b5213bc0d382a101be154c01783b10b561f3432782b30b1e3cf45d584e10a12038406b8a17014e028c3178037128e229c0b284090b3a3b4c07a809914f6042c0168b8d14b22c8430188b50a7611343b58009123a2acc0398ae713e1042e785830f08aa2a042068a771e3e29e4551816b0ed238d43ed89e110e61b8439386d881bf024401583330542069c5978bab08be2dfc5c58b89144200ac5c18b810cee15dc5c6802d0a6214a4590860303b2236c004808f0c820bf411f823b0daa09840b2844d0ed62acc42689f90cb2000c50b861b014e037c2c840e794ee0ea47958f2d12521bc44fe87db0539038614f83008123024430c82c305a902460488d1f06ee2dfc5c089b51a6a06b42c681c5171619dc2e6800b1c123df45c68f1b005a2e0c6dd871b07ee0f2c50683bf01c200bc1d885ab16b2296471a8b950d0e039c785839f02162e2c5c08091170603845bf8b59076219dc2bb8b8d14821804092833305aa2eac16483ac824b2dfc5c18791005a2bbc3008b230552077431c82570706029c42a410b970e3b4c37981ed1e7a115453d8a81081a29dc78f8a79125a3af456b82e881cf00b45c68a590e562dfc4338b810cee28842e386b302360fa408584770e02213437480430fee19640c88b61132228dc1608a0e81c32e0c5c6872b16fe219c33b802d1712288459b86b302360fa4380884d01c2117c23b85890cb224c456a8ad10ee61cd436b81131046243a070cb8916fe28844c187f716bd024615080910c321512048cd1f06ee2dfc5c089b51a6a06b42c681c5001617347048da907ae0d341df82a1034e2e0c070802f0566039c0178b8309de2e045c58b7f0122049419986eb06f20df41b6859d0cfe1d7451b41259e162e043008b8b0b563c6c768873b073e2d647858b81171629042d583b10aa62dfc33b85cd1efa2e3478d8e3505aa2e541648f3d0b3a0c3c3138a7b1d7a115425d892d150229e450a840c81cf2e1c19986eb09c2142409283b10a1e039a092c125054213bc11980850bc504963cd80d706020a7a070cb7f034e13bc5c68b8b171228843228b37024a02445c386eb11b6260a048c45f171a2cdc5bf864514422e0c15081a709de2e0433b802d0c022bbc0708b83005a2e043008a4108ca117c5c68b3716fe19dc408880b10d2215c22682d505920b444df86270cb6213404887350e7a08942db85c481c3046c1f4885f030a010c04888ff0662113432c87c914a2038411e42a996fe2e1c3c882a8855702d421d42a9805a017c3a641dd805a017c592419196fe19145108b83005a2bbc4338b81032219dc2a18479089602443b98112824b2e2426c898311b5039e5c281a7052e0b242848b8b09de2dfc51086450666077422c8b8d166e11cc0928b8108e2117c3d4829f0aee00b430188db001214ac15480d717e6285c05380a3093a0a044a380e702ca0ba4155891d15cd07760d38577164e13744c1853f03ba236a13bc2771efd0b3e3bd878310a50afe47c866f1e563cb44948f1f13fa12d2152c58b09f5026678d85ab06861bcc1a24021859e008400c8169172e0a9404c82bf11d113162fa811e81a303445c4400b9c12173400544c397122cdc21b84c4897b1cd439e40d3970e28e406944bb8042006436482c109ed04b67688b871a3e0ddc1c5858d0e761fb447d812d041d0d0e7688b8706860d14138c27112590ca67688b8715460ca20aec88502ba0a2a230c5e7170504666dd8d1f02461fa45c181b1095a36ec68f81230fd238245bf834f036204641eb40bd97021b8405e440180ee10020e0c46107760702225cb7f0cee112a25bc34116ce0ed2132cb7f1442) (q (ReplayFast.packedGroup 6 0x2d454088f90cde24a420c8f1f13c2123201bcb7f10ce19dc5c48a2113062c9c32287fd041a1dd402b4021800a1afc5c34005800a2e2c5ac8b84800b262c0028333006e13940108aa700ca1ae44e282c5008a1e3a032cb81004200dc0028b7f0d7a16741bc836d0145008601b8005004201bc5c540218386008202bcb83005a044c2254021805a2e0c5778b89006e00145bf8b810c02008400f8645164e015c4338b8b1442260c520867716aa2d44362811b041a25242508565023a1ab439a84b303e2234a02bcb89164e2dfc3228b83170218040168aef006e069c16a8245059208f45c58a211306290433b820d0cb500860108b82806f11d40e18801006e0b0c16a402180422e2a01bc81917062e340028333171600dc2bf8056806f265416a82c9005a2bbc3068b8114822dfc33b86010c4e1cb401b40579702001402b8b8b14822dfc33b8b830c020b54164888301f61af202bcb83171a2e2c010cb7f170219dc5208601005a2bbc0028333132a0b5435e82c906fa0de444186270e5a00842bf860d006d00865c4898314422c841fe80e10042038a01bca4d0e6a196a010c933056d00160028b8300e5002e2d481af0fbd0016002802b17160a844ac4005834e00140058b8b16b20192005c0331716015c005802105422562010cb7f005a149c3c88aef1702180420382850c7209fc12b82ad1482219c272802106362dfc5c0867705f6139401686b1082a222c134400580162e2c02b8005047e2e0412281df03ca1394100803912da158401b816f108a08ac2854005971600145ac81c2800b2e04005816309ca00e4122896d00ae158417d8b8b006e040401980571716002c5c080371e16347c1bb8da90716026c69a858d16fe26d41078397048238241eb85cd005a2bbc300840709ca00e4122896d0ac20bec2d58ed11e362d6471a8b9501ea0d0c26384551e7a16745408ebd082e24b400288f10fd620d41f1808b010a1c6409384af01623e3c5cb8a791e3e0762002c02d00662dfc27282a102c607440218b8116b22c8c52c803715de2d5452086770c0200e4122896d0ac20bec59285170afe0464157873713b6048c164809312ea03143638005184e21a412d412397021804313812b0e161ba44c88586823300b452c8b8114822dfc33b824509ca25b414282ad067a1c640e082d50ece03fc16481770e5a08f44de410192ca121c22e87190162276c080403796aa2dfc33b81630542139401c896d0ac2191451089830fee2d4401b825b013b021400289f48017069c5c58b8d00162d6408c82c3013a01945c0411980662e2c5c6800b004201945c0409d96fe1e4401680330a4e2c8c52c8aef0c02101c1428b2504ae18e428b83831361019616282d480432dfc3c8802d0a4e2c8c52c8aef0c02101c1428b2504ae18e428b80a7070615fc42a400b971600b40198b8d0c2a3df402b85ab15de3b4478d8d1f06ee2dfc6d484ef05420e2c2c681c5036e3c2c79e800b170234dc162809316b238d407c809d0d3e23ec0968065041200841cf8f8f14f6207c1f787df0c6a10ec05a8a8111f2131c4d58481177635346a5853902663af437f82dc813b347c1bb838b0b1a07142d580331e3638d407c869f11f604b408c8065073e131c7c78a7b0465006e40f812480173cf40db8f0b171600b40198b8d1a3e0ddc6d4838b0b1a0714277800b0c2a3df402b85ab15de3b4478d8b7f136a180433b8a410b3a3af45ac8e3511f609045dd839f14f6048c6dd8201003622740108f8f0471006e68f8377071616340e288fb177616ac0198f1b16fe25cc172801b125a115454086fb0139048e7be80570b563c6c68f8377005a00cc5c6800b071616340e28e3511f609041cf8a7b1da22eec70486150246006c22a8a810df60fbc3ef8635087602d43538f8f14ee20f42be816d1e3e125469a82e5125a071c029409d87de1f7c31a843b016a1a9c7c78a77013a0ee20e3ca79169e0c720dbcb8b005a00cc5c68d1f06ee36a41c5858d038a0a840058e090c2a3df402b85ab1da23c6c5bf898316b2070c71a8b811a6a23ec4da86010cee290412082e512b203d41a18297036e36ec1648f8f0c4e04ac37489910fb60c741948455076e207c1f787df0c6a10ec05a8f3d1501015e02b8b810181033e147822f052e033406782310e32122202bc2770c0207345c4802d15de2dfc3228b27171628844c1867716aa101c3fb820d0e922d4412d88670a4e1e442258a6f04da0a1459287250e6a047422b84b308a61c2c0538299111e015c0e34277805601ca12dc4e5005a2dfc0d382a102c609144e18b991022202c3708659023a1f2425e41cd839a2e0411fc819038507360e6802b00e5073606082a1034e18045bf802d171a29645c48aef17161b14510898316b219dc5208b5512fe22cc26b87f716a225644ca82d505920b442d8872d0cb61b9c39a865f039a1cf43e38595060508ee290830c847326ac119c81f08aa04961f78a81024a1f7a112cf1f14ee064a10ac5a103bb10ec224881282df0ebc1d9816f13b5028e35e85090666069c270814313161c4417d84ef0486085445b89db0846028c14f851f1735076653b81928383005c47541af887618d20c9cbaf10520fbc3ef86350876118c13b892683233b445dd892d098e0ed453d881f07de1f7c31a843b016a0afc54041258556) (ReplayFast.packedGroup 6 0x130c5c64041800a00b401bc075164e01a4235403388b22a42011cb89170e00140168b7f1716128c03a88ef164a1072010c15715c9002e5c282a1034e2b7a002c0c10016008c5c68005170e01bc5c5400b9e7a008c7bf8b83008600dc2d58f1b00421c6c68f8d3516fe2e044da81ad06ee16346dd83f7065a026c71a88fb077e001449180411e160e7c53d8033170e2e2c33b801f10ce2e343798ed3005a06c407a81ed08aa2a044a48f8f00ae02d449687551d7a0fbc51281f70676002a020cb7f170200845c18555000a2e1c0218037171619dc0118b8d05f6007c43384e50666042432283e902361ac402086e907260e341c7839108522e342b089910512058424380a90972228a021cb59171500de0028ed3170e1bcc0108b830e36347c69a8b7f170226d40d683770b1a36ec1fb832d0136008c00f8b8902123af42ee87ed00663c240168867171a13947bf83331e3638d447d8bbb13560dd45c58f3d0cee1b141f4811b14f611e417e80430dc206c41ac85a9125a0e4c53c85991e3e23e40278a770d4e0852018c9c50521008e4008023008a2e12011c02316b22e2a011c005170e008c01b8b7f170200cc0108b830aaa2e2c33b871b1a3e34d44da81ad06ee16346dd83f7065a026c71a88fb077e248c0168a590de63b4c0d880f501322d545a88c5708063e3c79e8061004600145c3803716fe00845c08b830aaa2e2c597847b05c60b5416486bd0a12069c19984e105660a7c06b802d0b7e15840b182a114b22c8402882790c9e057c2dc859b07b6052421a803080c33c2c02b892d15463af40fd8a250bb6174c56b8df5065e2c8c395852704fe1b8420f875f03c607a4541405196fe19dc5108701005a1cac23c88a104ca22c43ba8326806f00845c1871b1a3e34d45bf8b81136a06b41bb858d1b760fdc196809b1c6a23ec1df800512463c6c01185ab006e3c2c1cf8f7d1da606c40f68455076e00cc5c38b8b0cee00b452c86150de63cf454086fb07de1f7c31a843b0d4e29dc78f8a79125a2a8c75e81fb15ae0ba46fa403796fe2e040108b830aaa00145c38b8b0cee2884380802d14b22c842eb833301bd008e5c080211716008c5bf8b830aaa058c0d382a109de00145c38333005a04842df8291165e00dc23f847d0a26035452e808f00c210fc31682430f1d008e5c58b83004200b452c8b891642175c5c08b7f0cee28843808005170e155419980de804300840114045854225645c54039816a1bec0ee4023804620045c2402396fe2e044da8d351a3e0ddc0d6858d1b52083c04d85cd1c120f5c1a683bf000a248c76980451bea10f410880f500a202645c58b8312e62e1c37980331e7a00e4785802308aa2a0420b8085131602b471a8f8f02d60192042c02d003e18540028b87066600cc7be86fb07de1f7c31a843b016a26547c740659546015a01ccf3d0c9e069c150802d0066007c30a85cd09de00145c386f31da601947c78085079211545408417103e0fbc3ef8635087602d47be81630ac22a9c4b68039078e2b945b580ff0a4209341278a16810b2a8c0ad8b591c6901960028b8706662652028c0851e36001476985cd16fe2e044da8d351a3e0ddc0d6858d1b52083c70483d7069a01146fa843d042203d404d83bf12462e1c379897317063c24011829b171200b400f86150066262c71a8f3d02d601442208aa314f23c7c032894907560852042cb8b01163c6c0028ed30b9a2dfc5c089b51a6a347c1bb81ad0b1a36a41078e0907ae0d340228df5087a084407a809b077e248c5c386f312e62e0c784802305363df46dd8085076e00cc016801f0c2a0ccc79e8a810df60fbc3ef8635087602d44ca8f8e81172d645c2408591f219bc49484191e3e2784085405196fe347c6d48973000a3b4c70485cd170226d469a8377035a163410783d7069a01145c18df5087a084407a8f0900462e246dd8b870de63c6c0b58051154629e478f809080cb36ec5c18da901cd01165bf8b81136a34d468f8377035a16346d4820f0136173470483d7069a0efc00289231b762e0c2778b870de63b4c0198b8b0cea19dc15081a7008a01940b1856105f6262c4a481d11e7a38d47c7804305ca03d404c808516fe13bc0198675034e0a840b181d1008600e44b68561170219dc0028b87005a288432283e90ffe21a41f38b3f04b6027445b40859e16015c4968aa31d7a0d4418e8a2507c60cbc04586e10fb501965c18b8b008a2dfc5c08677006636ec6d489b5005a2e347be861514b22d6471a82e51e7a019451282e9122e2b4c5678903123a256c1978a3514861b944a58817100a1472032cb7f170226d469a8d1f06ee06b42c68da9041e026c2e68e0907ae0d341df800512463b4c07a809914f616ac2778b8706661bcc0198f1b005a3af449683c908aa2a0437d83ef0fbe18d421d80b50d4e3e3c53b85031e3e136c185849309362d8c171809f0799015e2d58f1b07921154540841714f20892022cb7f006619d40d382a1170219dc0028b87005a2e245108983164e1914106804502c6270c3ff886907ce2cfc12d404596fe19d47848da9000a2e1c5c682db1d7a3cf402281731f1d01160168b8d0c2a3df45bf8b81136a34d468f8377035a1634107809b0b9a38241eb834d077e00144918b870de63b4c0198f1b177626ac14d8a7b103e0fbc3ef86350876)))) (q (q (ReplayFast.packedGroup 6 0xdca03ac03501162e3202dc0350666016c5c7850308ca257a02ecb8f0666265202dcb89018a00d402d80851706149c5c5805d01660ab415181a70b7603243178b2e80bb15dc0428b830a4e2e2c5c48b8d1086255c52089830a462d4458b805d171a1cac5c48b2714b211345c185271086255c5778b55148218044c182c9058a220c2a385b101a205dc3ca8a010e2e094c4d2876f08a501760d38a4e80b70ccc5c58983010a2e0c272894908b22eb45c7860706f20db41be8527008a06f404b839b0f1e0bf4156867f00ea03a201ac0d701ce02145c58f3d009a38d4062803500b61f9419e868b171218f4452831f014e2e343478ebd01ae01f402e8b8714822e244c182c9058a02a45c689350afe0382054c1a5171d017619f8b2705461cac7be8b8714822e0c3008ed10e36260c6dd8b5514b224d428e844d16a2281c02e862305fa03ec43886cf113634d43f686a9081e23ec05480ad034e019a07dc08517062e1c57782590a8e069c1458a9b0526030c0eb40e7834a2e3a054c6a91c6a36ec0d885cf127a0394448407d9716016c0628b8905460c7c05382ad0aee01f40428b8900b61f9401a8b8d0c7a0a8c4cd80c5171622942bb80d7067e0c7c053868b067a051c15681450e562e1c5208b830c020b240708b8f08ca2c44054893101ce236437a854716c2073c07d828a80fb0a5412a807d0192111c317822d0a7d03ee1a481d681cf2e3c23282c90aee146c3c384a502ee0b8447940e1971a1cac5c18b870c022c9c5778a5904b2151c226828b02ee24c445c81d704a6047c070845281af00d45c5805b018a1a2c15680d7010a2e2c5c48b87171a1cac5208b2705920b140738b8d17062e1c3008aef14b207fc06f40e7971e265409d848481c31dbc3ca40df970e146412c818a80b72e1c0428b831716016c0598527034a2e3a054cb8d0e562c9c45986a5109e27ec27f82070885016e5c38085170603145c5805b01ae29043008b89164e0b2416280a880b7016c06bc1a7149d016e0d380c5171602145c18035170e016c06b860105922dd42528b8f06d6119c2348af281af2e343958b890eb61d5c3bb83f8815b035404ec92b0139016e5c38a411706016c47688d2806b00d416481a7149d025e1dd82f105d5016e5c38a41170618042938aef0d5a02cc20387510922167a01ac05b09ca2e2c0628b87148202145c186011712260c5938035055a0cf431e80ad171e114406b81bb090a27243c68931040a25141fa8bb8806b069c04280df018a016c04b8b8f08a22a4419b8034815b2e1c5c18aef091e063450384aa812f059c0a58b83170e180443f8b8b14822e244c18b270a4e2bbc5aa84830166101c24b892f0ea2255c0bb8a9b151a2d44056852304da0b1450c809704f5037e04280c517062e1c300805b1716290406f8b8f08a2069c06b40df970e2e0c2938aef0166063206bc36b1522129419f818c80b7069c02d82c9149d016e0628b8b1712035c3f2863d067a0ab40428b83187a1d5c0d38b870c02016c0d3845904de0dac252854702ee1cfa02dc0e109ca2e2c5c38a41170618045c48983164e2bbc02282590a8e016c19f8a07152212ac412863305160bf454d85f90735016e5c18b8715de290430089b700b6037a070cb8f08a21d9a06fca950a2d035e0428b830eae069c5c580c5170e290446980b3000223b401a8b8e81a329043008197007a06540688956813b3b444968f09098e2e1c5c48f1b032202741ba8f9f1f422a0420b896f03261fbc15240d59da22eec7848b89098e24b400c40c58a662e02060c0c3058a14da05ac46d126101f6527807d04a102a6054803c815b0d1c0c680a994261f12051cb8717021804520833f0e66298c45e818a813f17d42a34019803205a4047409d9e120dec4968f09171223e433787790c25026e02b834e813336ec5a9846f115a04c202bc057095a283201ecb81148200f2049cb8f0a061082012c33d0ebd006625b8f1b011e00e400c8024808b2e2c50e8371008a2e2a048c6a911a1023e78d83c9053600e454084550cde3c245444035806a2bca045c2a7034e23140a1829108b618c2042c7b916b901be540803994f600e2034cb8b01861a542f58b8080cf3e3c277899280bb2e3437785cb020d015e69a805d089e2e02027cb2308d501164ab85ac80872e2c0218b8900ca0112021cb8b1706015c0338333000a2e244bb8b7f144219140d3888d06b6010c02786830309019e5c18b8b00ae2e1c0168aef000a28e45c4897716fe288432281a706b6013c341818505ea010a02bc00517122e2c4bb8b7f14422e0c5c0867716fe2e043fb8005111a018402b804396fe2e243228005034e2d7c176899508be010a032c4ed0015018618082d480af0b240144053844229ec53c82cb007101465c38005005a019c05980be80373b440298aa3043e088400d404f856a215c56f4045800a2e045bf84c1164e00b45a0897714421fdc33b8a3d034e2d7c5d58995088a129454e8b5916aa2d44022802d000a2dfc4bb8a2117021fdc2228b59164e2d0433b8a3d0c8a01045c386bf03562e0c1ae80bd051600a45748184808b2e34027806f17060d7405e804502360cbc15a829709460b240bf818905ee2e943ce81f4809f00b40028b41147a25dc5c388c70166132c2a48182808b001401685ed16fd006e53d801a8087) (q (ReplayFast.packedGroup 6 0xde5c58b870fea030c5c08a41010a1a5402281a709de00fc1538009171e011c26980370592293a01bc08517062e2c215803f170e2bbc0618b81006e2d5452c8a410c021a5459181a7054e0b443138057170e29040a9804880af1d144f5807b05fa27cc4fd8569083d015609e88a912120096591872b004a227c09e8b511606253c4988919083e242a023cb8717062e04300833f0e6622f414b80a90592037c3314045971a022c5c681a709de00fc153800908562e2c0428b83170e06a40228601148200dc19f8339066e298c3a882030fea030c063869500b605640ed8047170e2e0c30080a8808f0dbc5c740459702030c3fa40359716011401a81a709de0ccc0fc8983164e00fc1538009085602145c186070d7a022c4ca87f50a122e3c061869517022d545a88055034e13bc19981f91716260c01f82a70856287445a85c701560c540b2807b15b618c448182ef149601a402383670475015645389eb0e8a0e3c1b3836305fa0f741e983c500f60a5c14f82b9043227cc0ed82c9113228f42fe8a010c1e0b5c568800709d208a2022cb8b170e011452080851706180401a8983034e13bc01f80090856015c0d3806d0276015202bc99509a62eac5c784a50fea2d5401b80c30d2a2d4402b81a7054e171c4f582fd052e280416485b080af0c5403d8745143a16b202ac2a7034e2e2c0228b87067e01b41578a41010a2e0c3008035007e2e3c421873312ae22f43fa80c30152198c14b82c901bd01162998b80806b00240428b8d008a022c5c58983170e2e340d3803f08562e2c5c181a9006e015c5c38b8d170606a424f82fb034e13bc01f82a708562e2c19f80e314c601b422e81590b4e0dac01a854103b604341ec810501e602c43e1804b017204a410d8a1d043a09f41ef83a30f560e9c02a83550229015e0d0806c808b03045c04037970e20ec0a488e712ba298a01acb8d05f613bc04183e10a221212004ce35009a3cf45c580851b762e0c5c48b271306031401a8da9054e00fc27781a70156074c18a816500ba2d445aa80931efa0024379833303f2025c30386bd132a01ec5c78f8f0c2a11343fa80c30d2a18c469a80cb0d5212a420788fb006e16b41b940379da6248c01b8b89164e11344c188610a760a0c436894f159e244448e8227069500de75e839b11222eec1c680e500ea050451483808013069c02282af00ae00245c58b8900fa01143f182af018a2e1c520808517061804768803500ba024c7be8b5516a2069c6d489831c6a013479e8dbb006e2bbc39b851d1c121fd406180c70d2a18c469a84850446079c06586a916a6019c44d8b43081e1fb42d688fb1d7a224405680e50135015e5c78995066e18c457c4045806a13bc0d38839008a2e3c4ca8337034e18c457c404580fa00245c580c5170e29040428b830c022e2401a805d01263df4277803f062a05940d382a703a636a44c18b271c6a013479e8dbb0c2a113401b80451086382475e89570fea030c69a86a916a6103c47d873b0152134c4ca807b1f1e18c406a80cb069e2244072805681532e0c5c38aef067e146414b82c9047a062a049c1a70342016c3fa407d806a13bc0d387f1107201b619b830680132e2c0628b87148202145c1860100ba00d4277803f062a05940d38b8913062c9c31b87811622030c063869516be0dac111833f094a00240d08a4f03fe298c3a882fd0592062c189876b0c522b34036405d806a2e3415381a7062d016e06380c90af500d601a833300b626545c7405b89de01745c48b27171601f452c80a90126171c75e872b089a3df430a80350de6013402d8ed30fda0ccc0428b83018a260c7848e351e7a36ec01f81a7132a22343fa8f8f0226030c69a86a9081e23ec5dd89ab149e0b2445c80ed0c86184c13984f513ba0d4c01c40759e1226ac03a8b8880bb13bc0428b830eb6024c293807d0e5600d40628b8917161ddc02e833d07f101760428b8317160ccc5aa8c3d0b8e29643958b270eee1dd4443872f0b120bf42fa8b510736107c02e40a9806a025e0d38781165d024e045803480fb00d40458b8c80eb12dc53c808f00721a6c47b405d872a1d1a02dc035018a2e2c5c48b2700b601d43958097126e23bc4788b2501ae017406b84f1171200d403a809700fa2e2c47889370e5603140428b830c022c9c22f8a59106e2e3c19e8503015206e42be8967012602d40f5405d96c2145c02e808517061804545854705920a8c0d3829681af2e2401a805b00ea025c5c588ef11e22c94062808517060ccc59380d70a2e15fc0708a0711ce2e244c18527006e02cc156831f0c7a029c41282fd06e60e6c26d807f06ca0da406e83fa81c32e3c0d380a881af117c52c832b171d01f65c588e7066602145c184e5129201f45c781bd0a4e02cc1568719138a136c1788372812f00d41998097132a2e3a068c5ef00dd02a601a83330a06072c1b584670c620a8c148409780ea2e2c0628a41010a2e0c01a8b891306149c0228b55108629644ab852316a2286404b81a700f9025e04b8a1917062bbc3958a410c022d845578aad0b2e08dc2b88831064a151c4418aa505a1025e0d380851706149c0628b8b171201d4421895714b22bbc5aa8983008a1cac3008035066613541b982fd14020af411b87bd10e20c94527810f0a8e2a94168407d89ca0ccc54885b508fe) (ReplayFast.packedGroup 6 0x107c5778259128609ac5e78d21011e173c034405d9702030c4bf40558a061342026cb8b009a210c09d8b8e809b2e2c1578957009a000429981bb00a62e2c5208b210032023415182d9001e004c5aa8b5112b2293c5c182c90c0200f402a8f8f1f222a8458a85d701be183c310881c80ab06ec00080491d7a3b4471a85cd1bea38242998d3517160a8c4ac86a911a22e544968b83149e0b2401e8601006e2d445aa804d12e205ec42088fb17760664325805314823cf400c808d02aa0b647be813b171e183c577825904d6019a026ca5902762e3a00cc4ef003100de5c082a316aa2d444ac8a4f064624545c14019837600645c3805d0a662e040298b8b1482003c00982a312fe293c34a82c9009a129403881bb00ba293c16480190a662e040298b8b055e00dc4c98385067e001a01bc05d1c6a00046fa81bb171214cc69a897102f6293c00c8b87170201245c582a312fe1a5402681f307da071447d82130592014c79e8017001e004c1578f8f00ea0cfc059878f1efa38242e68b5d11a22e545c18055006d01d65c082af16ba001a038cb8f1542264c1c2833f17060d1c3008c3d0e1605dc10b40558ca60542026ca4f0592014c5c58b81002e004c157807f06d60cfc0268b5d000d006600c84ef00a901a60fd8076803313bc02e8e35000237d42868dbb063214cc69a86a9038a23ec2b58b83094a06ec5c58503171e2e045aa85cd0c2a29647c78f3d17122c840078013055e0a8c70488d1172a1a1c03487191efa16ec5278695059200642358a3d16a201b475e86f3014201d44968ed3007a170200cc1bb00ba01a452782c917160a8c2dd86950026003c38c8e350a6638241578053000237d42868dbb063234d435481c511f615ac2e688d1172a1a1c5c08503171e29645c18f8f094a2e245c589831e7a2c84784807117122c842818b8f14b2175c0008df50a1a36ec18c8d350d52071447d856b0b9a23445ca868717062e2c5c08b551f1e260c79e8f0916a2006445a8a1d0c5a0a0c2e98ad713f6067c0c7826d0a7a13140f14071926a2d4400c88b5143a0a0c56b89fb033e14f4545809e80db2e2c5c48413031e18b200ccf7d17022d5430a8ebd06f6028400c892d1da6290401e83730d5e0bf4500406997fa06ec26940678b16023a02ecb591715015e059800680ab0ccc00b801300fe2e2a029c4ef1071014622f8333088a159c1b5404f87da0f52026c02d171e11a42678af280932e2c151897f0087239c4c18a1d025101065ac8b8a80772e341798070803f007c011cb8b16fe01240118683009a010c5c24023800a01245c48b7f144200ec5c38023000a01245c4897700762e1c51c8b7f1442013c5c682f5101a010c33a4023808207845ac8b8d170a139402182c3036a008c0678b80809f01240278b8500860a844d6404f800a01245c48b7f0c8a25dc510862b13ba2cdc097803b170e00b40278aef01a628e417a88c710ae068c3ee8581030a1ca439a8ab303aa114c07e81710af2029c444888f0149013e5c18819170a06d41618bd480932dfc02486790d0619dc5c28b81034e03e2024c005005a0144024803b170e00b40288aef000a034c51c88c716fe19d40d384ed06b62f545c080bd059226dc3998151005223bc5af86530781012633a81a705422d64024802d000a00ec0698b87164a2b7c47780bf1701012602783f1009201945c040519706014415084ed135901465ac8b84809b2dfc3418677170219e44a04049807600145bf84c100a1011e0be8b84807700145bf803b008e2e140d3835b17422f5433c82c903de2e2a023cb8b16b100ee5c5803b16b20d6a01dc03b0d7e170c5c18333000a2dfc5c0867716b22e145d98b5f111a01845c6845f086e0b240148b0d008b00144b4802c807701944008005170201145c28b8b147a263c5bf8677005a2d0419986bf170602f4023894909ca2e7c2b0803b029a1cd40b18049005a00145a0888d149901262438965158a117c5828baa80772e144a48b81008a15845bf8005131e2e7c2728163000a2dfc5c08677147a02f40168b4106661b6c4468061059200a4145815d090e00b40028b41009e2964591803a808f00145bf8b810cee28f45c180bd005a2d041998b8d009e2964591888d00c2265421b82c9007606ca022c02d000a2d045bf8b8912f62c9c02288570fc2169422f819d09322e0c0218398808b2e1435f8042806f3c6c5c38f091d7a02740c8400197162d640004035970624c445c846105921a4a012cb8f0a0620f403c83110501001e5c38a411706180447689b7117a001a004c1790f41001e4ab80de800300d40d384ef001238d402280370666025c30386bd011626545c78f8f0fea00041648a4e800301345c580851b76030c69a86a9081e23ec0d384ef066607e406380010666069c277803f054e10ac1b6837f114e292c1af8a4905fa01ec09e89f28003248c7698b83094a2e045aa86950c2a3df43798b231e1600fc153842b1e7a000403d89f303b61c6c39587c300aa3af41b08bbb05fa26ac31489fb0ad217f421c8053155e2ab43bb878b0f121bbc496877d117206c428b80070dda173c4408d21100e286c35d400181862e045c581a709de0ccc0fc803f054e10ac0428b830e8a18c400082ef01ba292c1ca80250156022421f4037834e1fd406380c9006e26545508b010909))) (q (q (ReplayFast.packedGroup 6 0xb52020c43f05bd00e60398b82806300c40248b82806300ac03180cd0aee00345c78015003e29645c58005147a2d044c78b7f0cee2d5405e8031171e296439a8437066a129435e8b868063011400180290dc60b24438841b07a2187425f825f04c227444e38335169a1ccc3b08b87094a0e2455a889706120fcc1718a110a460bf458480b680570b9c5ac8b8a802b2e2c5ac863701860c045ae803900c100365c584650d022e240068b59170900360d28015001a2e045c58b590a65005600a8175005500560da8304801b00c423285730082246c5c6800d02ea00cc040861e801b11942b9804112362e3401880c70066030c0068014808300c41518b8b07760ef44e28b5915be25fc0128689007100565c08031034e11941b58503002a00cc0638ad880632dfc2518004802b0a8c01880390b7606f402080150c5d01061518039006216ec0dd81bd002a01045c6854f022d00560188039054616ec0dd81bd002a02043cb4043970e2e0448f805680732e0c5c0803900620b2414380c9018e18bc0218b87008218045c6804d0a8e05dc39f805a809b12941b540438062025a01cc0310c6e069c3c080c700a6088a018cb591715009614a8a4f037618c200dcb85054600c200bcb8916422762008cb59170a01a45ac8b8500aa3df45c681a71c6a315c5aa8b510022005400082a71bea006c5c48f090b9a25f44d68291053e3cf45c08d35170636ec35482d5009a017418c81c50ad60b1c47d805f1c1223445ca8687002e117c23880cb15422e3c7c7861500d62e3430a8f3d170a00045c48b211e120a9c7be81a7118222d4141819f00860ac4769802500722e245c688b517022c8451e846b00da2d04307865c80733c6c1ba8039150213bc01f88f91e5624a43f782cd026901ae75e889109de00fc5d580a106f6109c21980db01ca03641cd810301de09746a58a7f08de04440ad8f2b00ee10041a080d0802f2d645c28017002a088a034c2a100d22e145d584a5005a001402a8b8d14b2265421b806500cd01a64d68b8280cf00b40028b4114b22dfc5c08677147a02f402280290592018202fc017002a2d0c065822280b3109409c854b01e100ee0f78bb48037006c5ac8b85002e0054111401b8196006c5ac8b85034e13840e48001011a0a9c01d84ef007e1f6200dc011002a2a845c780cb13d611c45ac8b85054e069c62b8017170e01644738a4112fa26b45c1801b00ba017a00dcb8b170a069c151804d0c6e006c291405f923e001a02ccb85034e2e0406180f880ab116c49d403b970a156445182d4806f0054579401b811a18c402a8f7d018e00ec5128d2116b238d40648a1d189e10c44ed8223018634d46d480011bea0ddc0bd81c504263b445c388fb1e7a2e0406380c91e16023455080cb171e3e3c1f58615081610441908405073a07f426380f5003600dc05f823480ab116c50e8b890ac202ec49d404f8d2a1a442dd404d8d2a212c2dd400d866600343178664806700cc03240418a6600ce01984650276088a019c04d009e01045c7805f009a2e045c38b8b1706180457781a700ba00cc02a823d10a101565c58b87009a0a8c5c08b830c02069c02e805500820a2c5c78b83170e2bbc586860c80ab2e0452081bf0c4e1a542dd4033970e2e3c5c18aef1702180452c8a4104b217244ab80070c4e0cfc426828b117a18340198443160e082c4fd4041834e2e1c5c7805517062bbc5c08b8b029a01340a785f700be0a8c02e80590b9201044ab85bb014603243178b5e80b32e1c5c18aef02962e045c5814d0f26014c24284ef054602ac42885770bee000c02f8a4100b205dc39b887512ae0a2444181d701d6088c29883fe80bb0b244398a4e80ab0134027c74f16b901360158585058601aa024c819058601aa020cb8315de2e043008873037e1d62015c023005500f627689ac806b1b4414640258b9a37d471a853311f634d402781ec801f015400081bb12fa009415180190e9e01246fa8d3512e205ec42085cd1c1216f41df804d0d0e003c785808d05b200d40dd804912fa2e04020805d0b3a3484216806717162e0452082af12c2255c4ce8a590c12293c5ae82c917062d5401e860f070e1db458140679a6a00042e68e091bea36a4039809902b6212471a405d800237d40dd897d1a6a25c40bd88411d7a0dec47d8e350e9d00d609d8f8f0c2a2e2c00081bb12fa2e045208f3d0032023415182d91efa00d400081bb12fa2e0404682a305b23df415780b30d1616ac27a8039150211543298b59149e2d741648151170500d601b80af0b76293c5ae8695059200d45c1405582762e3a026ce3516ba02445ca4049800237d44be8d3512e205ec42088fb1c6a1d3a020c9ab0ada099c13840379e3611542d5839f00dd00d65778b810c0229642f9887b04d500960dd8053171600040dd897d170229041518019011a0b641c38157027601cc5728b8f1706296457780250c021d3c34a8a4f0592092c28d86d30c4e0b3c01a402597160a8c4bf400f854606ec5c5805d00820064007804d006e117c52c8024806f06ec0008049009a0ccc3d78ebd033238d46fa85331a6a25c40bd884111f6192c0298b8b14823cf459082a3003202340aa85cd1c120b647be897f16aa2d444ac8a4f0d2a2e0c6dd86a9059200dc300871b11a200f41688b95014201545c78f8f0bae) (ReplayFast.packedGroup 4 0x2c3188485002100260028b8f0546000400b8709095e1144123824b0012129a016c00505760a8c000894d0cae228c2af842f0009007e0028433003d009e00282a3004d007e2ae8180803b0014131801d027e012c1698582801f00145ac8532800b003c5c280051702069c0cd400f96b22e2a002c005001e2e0c150803c801f2e145ac8b8a800b00145c28b591715001601780048017002c007401980160062002c02d003e2964002888d00ca265421b801f1716019a017c005005a0cfc19980be80572e0451e80bc80532e140d38af2804f069c18b400d80020032009c013006d001e0038b80804b01645bf4023804a2e12010c7f51709005e0008086802b0004327400d85420082000c0010045002e0058b8516b22e2a005c00b17020b14030400b801a2e3c00a801f14b22e2c002898f16fe13b401880330072002c01c8015003e00c40198005005613b42bb800d171e29645c58a3d16822dfc33b802f0f6e011c01380bd002e2e2c00a8005007213b4018802f008e007c1d8800d006a019a00bc0170582097c02280290dc6106c05383d0802f28f433b80bd171e005c19988bf13a2164432c86e90356264402040178ec22ac45598ab5109a00ec1718003144d002e00b804d00160122026c333111a10da024c005147a2dfc33b803b0592)) (q (ReplayFast.packedGroup 3 0xf3c04a80250916285c001802b109900260028007170e2d645c281a700aa050c1834007800a2d6401080050012001c0058b59170a032406389048013001c5ac8b8500aa002a003c005067e002c5ac8b85001e0a8c4d68027066e0ccc01182c9001218c41578187000e2e3a004c00516b22e14151833700460b1c15d82c918ae004c5c4833f0002003c5c080e30016139400f8333004e26b45c18601148225fc00d84cd055a0204021870901ee2e3c0048275026e0072009c00516b22e141518001011a09e4005400d800a10ac5ac8b850c6e0b543a284ef007e0724163893f0019002e0028b8d16b22e140d380130c6e) (ReplayFast.packedGroup 2 0xb8b000e2e1c0008b8d06660022000c005000e2e1c1998b59170a00040078b81054626b45c181a705aa00444ca84ef007e1384004802902ae0e1c0278051058e2e3c5b4801915ca2c2c046802d08560054006824904961f641d08ad70786))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8080400000000000040000000000000040008000480200000a4200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8080400000000000040000000000000040008000480200000a4200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8080400000000000040000000000000040008000480200000a4200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 50, 53, 55, 77, 87, 90, 107, 122, 182, 234, 243, 251] 0x8080400000000000040000000000000040008000480200000a4200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 25 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 = (z 0).1) :=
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
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j10.mp hpred)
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
    exact (j4.mp hpred)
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
