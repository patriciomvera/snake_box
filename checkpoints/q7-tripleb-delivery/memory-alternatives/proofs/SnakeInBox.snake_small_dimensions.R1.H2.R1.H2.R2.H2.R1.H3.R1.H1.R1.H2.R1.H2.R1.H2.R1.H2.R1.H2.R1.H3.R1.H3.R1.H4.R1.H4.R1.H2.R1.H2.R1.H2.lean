import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x19a2744688b) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xe65c5250)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1a233c668cb)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0xd619431823) (leaf 0x11ae2e26e)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0xda1341680d)) (leaf 0x1722644a889)) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x101dfc260)) (leaf 0x1be33c6388f))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xcbd9031e)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xf61d439853) (leaf 0x13be70280)) (leaf 0x1e6394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x2023fc7d8df)) (.fork (leaf 0x13625c49883) (leaf 0x154878))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xf45e1258)) (leaf 0x3943a8670cc1963084504a))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xbcd722e2)) (leaf 0x1822c457831)) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x12d653278)) (leaf 0x1ba36c6a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x20238440861)) (leaf 0x15629c51883)) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x10de14266)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x12589a)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x14d693524)) (leaf 0x3d8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 15 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 30 4 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,(up h 76 [74, 68, 92] (by decide))⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 23 3 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(prev h 7 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 57 [58, 61, 41] (by decide)),(inc h 39 7 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 19 4 (by decide))⟩,(low h 101 [102, 103, 97, 117, 69, 37] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(prev h 3 5 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 35 6 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 26 6 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 44 7 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x19e2bc4788b) (leaf 0x150870))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0xecdd2254)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x11a804)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x13a844)) (leaf 0x1f63746d8d3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xf61ac1d82b)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0x1a214426849) (leaf 0x107607262)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x123816)) (leaf 0x1f62fc5e8bb)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x145e84286)) (leaf 0x3d0760e81ca38862064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x2102202402803004)) (.fork (leaf 0x10e195) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xfbdf03de)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xc4581300)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x134e624c2)) (leaf 0x10d1df)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1da394568a5)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x113e2026a)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xdfdb836e)) (leaf 0x2023045c8b1)) (.fork (.fork (leaf 0x19224444809) (leaf 0x149862)) (leaf 0x1da3945686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(inc h 17 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 24 7 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(inc h 42 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(prev h 21 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(prev h 37 7 (by decide))⟩,(bitC h 46 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 28 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 13 5 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x14e86c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1298a2)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ea3cc728e3)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x11f637270)) (leaf 0x1b235464859)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x13a26c0e81b)) (leaf 0x1b62744d88b)) (.fork (.fork (leaf 0xe21442784d) (leaf 0x103e003fe)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x122814)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x142854)) (leaf 0x1ea3a4728a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x87)) (.fork (leaf 0x1aa2744a893) (leaf 0x185703604))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0xf85e925a)) (leaf 0x1da3446684d))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0xc0d7a2f2)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x13e84c)) (leaf 0x1ba3546685d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x17a2b44e88d)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x110619430)) (leaf 0x1ea35469895))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xdd5b324a)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x15369f28e)) (leaf 0x1d239c728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 31 6 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,(up h 77 [78, 69, 109] (by decide))⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 23 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 114 [116, 122, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(inc h 20 5 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 27 4 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(inc h 46 5 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1fe3ec798db)) (.fork (leaf 0x14224446889) (leaf 0x152874))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xf05d9256)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0xb7d68236)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0xde1b43584b) (leaf 0x128e4a276)) (leaf 0x3e86e0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x20230440841)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0x10a60d418)) (leaf 0x3a03c0700d119c32048050))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x124818)) (leaf 0x1f62fc5d83b)) (.fork (.fork (leaf 0xfa1ec3986b) (leaf 0x14968b514)) (leaf 0x1ee39c718c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x14620c11803)) (.fork (leaf 0x110197) (leaf 0x2bf))) (.fork (.fork (leaf 0xde14427847) (leaf 0xfedf63ea)) (leaf 0x1be3446788f))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xc7d8830e)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x13866927e)) (leaf 0x2023846c8a1)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ee3cc5b8b3)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x1021842e821) (leaf 0x13683c)) (leaf 0x1ee3646b857))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xe2dbe37a)) (leaf 0x388690ca18c31061842)) (.fork (.fork (leaf 0x13623c45883) (leaf 0x15eeb6294)) (leaf 0x114a27))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(inc h 18 3 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(inc h 34 4 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(prev h 25 6 (by decide))⟩,(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨⟨(up h 61 [62, 57, 53] (by decide)),(prev h 43 6 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(prev h 22 4 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(prev h 6 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 38 7 (by decide))⟩,(up h 112 [108, 128, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(prev h 14 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨⟨(up h 69 [71, 65, 77] (by decide)),(inc h 49 7 (by decide))⟩,(conC h 9 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x19a2b44888d) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xe75c738c)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ea3cc6a8d3)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x138840)) (leaf 0x1c23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x13a2540e815)) (leaf 0x1b22e44c889)) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x102dfe3fa)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xcdd94242)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13e675282)) (leaf 0x1da39471865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x2023fc60881)) (.fork (leaf 0x13a2644a893) (leaf 0x15587a))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x12d82a)) (leaf 0x1da344668c5))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x11d88a)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x12fe5827a)) (leaf 0x1fa3746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x2023c440871)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x134838)) (leaf 0x1e636c698c3))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0xdc5b124a)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0x2022043f879) (leaf 0x15069928c)) (leaf 0x3d8770e81ce388630a6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(prev h 15 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,(up h 76 [68, 92, 108] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 23 5 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 40 5 (by decide))⟩,(up h 114 [113, 118, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 36 4 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(up h 64 [63, 60, 128] (by decide)),(inc h 45 6 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x2023e47a8e9)) (.fork (leaf 0x12223c46889) (leaf 0x151872))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xee5d53a8)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xb5d64234)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x126645274)) (leaf 0x1f637c6d8d3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0xea1cc1a833)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0xe615c29843) (leaf 0x10960b414)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xd55a3246)) (leaf 0x17a2ec5583b)) (.fork (.fork (leaf 0xee1cc2b837) (leaf 0x144858)) (leaf 0x1ee3a4738c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x2b7))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x12f82e)) (leaf 0x1be344678c7))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xc658523e)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x13766727e)) (leaf 0x116a2b)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1622bc568ab)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0x10aa13) (leaf 0x114e2226a)) (leaf 0x1be3646b897))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xe0dba372)) (leaf 0x19631c61883)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x15b6af292)) (leaf 0x1fe3bc738af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 17 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(inc h 1 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 33 6 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 25 4 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 10 5 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩,⟨⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 115 [116, 123, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 38 5 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(inc h 28 6 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(prev h 13 7 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(inc h 48 7 (by decide))⟩,(up h 119 [115, 127, 87] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x11718d) (leaf 0x14f86e))) (.fork (.fork (leaf 0xc611421803) (leaf 0xeadce252)) (leaf 0x1101c7))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xb1d5c2b6)) (leaf 0x17a2b45282d)) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x121e3c272)) (leaf 0x3b03e0700d91ac3204c058)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x15a29416825)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0x1a214427849) (leaf 0x105e04262)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0xd1d9c244)) (leaf 0x1722dc54839)) (.fork (.fork (leaf 0xea1cc32835) (leaf 0x142e7e284)) (leaf 0x3d0760e51c431052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x6704e)) (.fork (leaf 0x1aa2d44c895) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xfadee25c)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0xc2d7e23c)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x133e604be)) (leaf 0x1be36c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ba3544e895)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x11161b434)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xdedb624c)) (leaf 0x118a2f)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x1488e0)) (leaf 0x1e23b4728cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 16 6 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(prev h 0 4 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 32 4 (by decide))⟩,(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 24 4 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(inc h 9 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨⟨(up h 58 [57, 50, 26] (by decide)),(inc h 41 7 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(inc h 21 3 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 37 5 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(prev h 27 6 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 13 3 (by decide))⟩,(conC h 11 (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1a22c448889) (leaf 0x153876))) (.fork (.fork (leaf 0xa212422809) (leaf 0xf25dd256)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0xb9d6c236)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0xde1ac2582b) (leaf 0x13c848)) (leaf 0x3e86f0dc1b63486505a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xde1ac2784b)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x10ce12266)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xd8daa248)) (leaf 0x1f62ec5983b)) (.fork (.fork (leaf 0x1f61ec3983b) (leaf 0x14c69128a)) (leaf 0x1ee3bc73867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x15222414809)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xffdf83ee)) (leaf 0x19e32c6388f))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xc9d8c240)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x13ae6e280)) (leaf 0x1ce394718c3)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ea3946a8c5)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x11862926c)) (leaf 0x1ee37c6b857))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xe45c124e)) (leaf 0x1ca334628c3)) (.fork (.fork (leaf 0x1962ac45883) (leaf 0x161ebc576)) (leaf 0x3e87b0f31c434859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 18 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 53 [55, 37, 21] (by decide)),(pinD h 35 0 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 26 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 11 5 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨⟨(up h 61 [57, 29, 125] (by decide)),(inc h 44 5 (by decide))⟩,(up h 115 [119, 123, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(prev h 22 6 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(inc h 7 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 39 5 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 29 6 (by decide))⟩,(up h 107 [111, 123, 43] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 14 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨⟨(up h 69 [65, 85, 101] (by decide)),(prev h 50 6 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x15a2744888d) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xe6dc6250)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x1be36c678cb)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0xe619431843) (leaf 0x11be3026e)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0xbe13c0f80f)) (leaf 0x1722844c889)) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1025fd3f8)) (leaf 0x1de37c6788f))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x121892)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0xe618c29833) (leaf 0x141852)) (leaf 0x1e639c718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x2023fc778df)) (.fork (leaf 0x1a62cc49883) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xd613425843) (leaf 0xf55e3258)) (leaf 0x1181cb))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xbdd742e6)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x13d84a)) (leaf 0x1ba36c6a89d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0xde1ac33863)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x10e615266)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0xdbdb024a)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1468dc)) (leaf 0x3d8770e81ce38853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 15 5 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 30 6 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,(up h 76 [80, 68, 92] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 23 4 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 19 6 (by decide))⟩,(bitC h 36 1 5 (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(prev h 3 7 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 26 7 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(inc h 12 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 45 1 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ee39c5b877)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x109145) (leaf 0xeddd4254)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xb4d62234)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x125643274)) (leaf 0x1f63746d89b)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1622bc1882f)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x108e0a264)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0xd45a1246)) (leaf 0x17a2ec5983b)) (.fork (.fork (leaf 0xee1cc33857) (leaf 0x146685286)) (leaf 0x1ee3bc748e7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x2402803004003004)) (.fork (leaf 0x115195) (leaf 0x2b3))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xfcdf225c)) (leaf 0x1a233c658c7))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x11f80e)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x13f8ce)) (leaf 0x1121df)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1de39c578a7)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x11462126a)) (leaf 0x3d06e0d81aa34862094))) (.fork (.fork (.fork (leaf 0x820f41d835) (leaf 0xe05b9370)) (leaf 0x202304588a1)) (.fork (.fork (leaf 0x19226444809) (leaf 0x15a6ad292)) (leaf 0x1e23bc738af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(inc h 17 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(inc h 1 3 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(inc h 33 4 (by decide))⟩,(up h 109 [110, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 25 3 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(inc h 10 3 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨⟨(up h 59 [57, 51, 43] (by decide)),(inc h 42 7 (by decide))⟩,(up h 115 [116, 119, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 21 7 (by decide))⟩,(up h 103 [104, 101, 99] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 38 1 (by decide))⟩,(bitC h 46 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 28 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 26] (by decide)),(prev h 13 6 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(inc h 48 5 (by decide))⟩,(up h 119 [120, 115, 87] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1f23dc798b7)) (.fork (leaf 0x10f18d) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x9611421803) (leaf 0xe9dcc252)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xb0d5a2b2)) (leaf 0x1da2c45688d)) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x139842)) (leaf 0x1f23646a859)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1422741081d)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1318b2)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xd0d9a244)) (leaf 0x1822e45b839)) (.fork (.fork (leaf 0xf21d439835) (leaf 0x14267d284)) (leaf 0x1ea3b472865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x5702e)) (.fork (leaf 0x16a2744c895) (leaf 0x1568fc))) (.fork (.fork (leaf 0xa21342580d) (leaf 0xf95eb25a)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x11e80c)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x13365f27c)) (leaf 0x1c237c6d8d7)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1da3345688d)) (leaf 0x10e1a5)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x110e1a432)) (leaf 0x1b235462895))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x12681c)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x1546a128e)) (leaf 0x1f23a4738a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 16 4 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(prev h 0 2 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨⟨(up h 58 [57, 60, 26] (by decide)),(inc h 41 6 (by decide))⟩,(up h 114 [118, 122, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(inc h 20 7 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 37 4 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(bitC h 17 1 0 (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 27 5 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(inc h 46 7 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x16228448889) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xa212423809) (leaf 0xf15db256)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0xb8d6a236)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x129e4c276)) (leaf 0x3e86f0dc1b63484d05a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xbe15c27847)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0xae14c23817) (leaf 0x133836)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0x16e0e41b827) (leaf 0xd7da8248)) (leaf 0x1762cc5583b)) (.fork (.fork (leaf 0xfe1ec3983b) (leaf 0x149e8c516)) (leaf 0x1ce38c63867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x12222408809)) (leaf 0x114197)) (.fork (.fork (leaf 0xde1442780f) (leaf 0xff5f73ec)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x120810)) (leaf 0x1ee2e45b897)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x140850)) (leaf 0x3846f0dc1b034050060)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ba354668c5)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x11762726c)) (leaf 0x1be35c63897))) (.fork (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xe3dc024e)) (leaf 0x1ca324628c3)) (.fork (.fork (leaf 0x19623c45883) (leaf 0x14b866)) (leaf 0x1f63d479873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 18 5 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 34 6 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 91] (by decide)),(inc h 11 3 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨⟨(up h 61 [63, 57, 29] (by decide)),(prev h 43 7 (by decide))⟩,(up h 115 [113, 99, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,(bitC h 10 1 3 (by decide))⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 22 5 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 39 0 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 29 4 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 14 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 121 [122, 125, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x15a2744680d) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xe7dc838e)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f63cc6d8d3)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x11e635270)) (leaf 0x1c23646a859)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0xbe15c0f817)) (leaf 0x1b62744d893)) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1035ff3fc)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0xced96242)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13f677282)) (leaf 0x1ea39471865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x85)) (.fork (leaf 0x1aa2644a893) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xf75e725a)) (leaf 0x1ba3446688d))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0xbfd782ee)) (leaf 0x3603c0600b11582a048030)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x130e5a27a)) (leaf 0x1fa3746d89d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x2023f44087d)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x10fe18268)) (leaf 0x1b235469895))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xdcdb224a)) (leaf 0x1822f45a89d)) (.fork (.fork (leaf 0x2022043f841) (leaf 0x14785e)) (leaf 0x1f23a4738e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 15 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 31 4 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,(up h 77 [78, 73, 109] (by decide))⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 23 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 40 7 (by decide))⟩,(up h 114 [113, 122, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 20 3 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(prev h 4 4 (by decide))⟩,(low h 88 [86, 84, 96, 72, 120, 24] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 36 6 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 27 3 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(inc h 12 6 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16224447889) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x12b826)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xb6d66234)) (leaf 0x3b85f0b015e2a85308e)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x13b846)) (leaf 0x1f636c698cb)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0xf61cc1d833)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x109e0c416)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xd5da4346)) (leaf 0x1f62f45d83b)) (.fork (.fork (leaf 0x1021e43b875) (leaf 0x148e8a288)) (leaf 0x1ee3bc738e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x11620c05803)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x2bb))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xfe5f525e)) (leaf 0x1a233c6384f))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xc758723e)) (leaf 0x17a2d452835)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x137e6827e)) (leaf 0x2023846f8d1)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1722dc5a8b3)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0x1021842e859) (leaf 0x11562326a)) (leaf 0x1b235c63857))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xe25bd24e)) (leaf 0x1c632c61883)) (.fork (.fork (leaf 0x15623445883) (leaf 0x15deb4294)) (leaf 0x1de39c6786f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(inc h 1 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(prev h 25 5 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(prev h 10 6 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨⟨(up h 60 [59, 58, 64] (by decide)),(inc h 43 5 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 22 3 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(inc h 6 5 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 38 6 (by decide))⟩,(up h 112 [111, 104, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 28 7 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 14 3 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩,⟨⟨(up h 69 [70, 65, 85] (by decide)),(inc h 49 5 (by decide))⟩,(up h 119 [115, 103, 55] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x19e2444788b) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x12a824)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xb2d5e2ba)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x122e3e272)) (leaf 0x1101d9)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0xda1ac1682b)) (leaf 0x13a2544681d)) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x106605262)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0xd259d338)) (leaf 0x1722dc4c839)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x1438d6)) (leaf 0x3b0740e51c431052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x6d05a)) (.fork (leaf 0x1aa2744a815) (leaf 0x1578fe))) (.fork (.fork (leaf 0xda14426845) (leaf 0xfb5ef3dc)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xc357f2fc)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x1346614c0)) (leaf 0x1fe37c6d8cf)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ee35c5b897)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x111e1c436)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xdf5b736c)) (leaf 0x2023045f8a1)) (.fork (.fork (leaf 0x13224444809) (leaf 0x1576a7290)) (leaf 0x1da394668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(prev h 0 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 32 6 (by decide))⟩,(bitC h 43 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,(up h 78 [74, 70, 14] (by decide))⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 24 5 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(prev h 9 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 42 1 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(prev h 21 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(prev h 37 6 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 27 7 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 13 4 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(inc h 47 6 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x110a1f)) (.fork (leaf 0x13625449883) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xb214424809) (leaf 0x12c8a8)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xbbd702de)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x12c651278)) (leaf 0x1c23746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xee1cc2b853)) (leaf 0x16629451883)) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x10d613266)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0xd9dac248)) (leaf 0x1f62ec5583b)) (.fork (.fork (leaf 0x102a03) (leaf 0x14ce92522)) (leaf 0x3d8770e71c431853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x7a0b40e80d)) (leaf 0x1b22644b889)) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x130830)) (leaf 0x1be33c6584f))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xcad8e240)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x1021c437851) (leaf 0x13b66f280)) (leaf 0x1ce39471863)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1de39c678c7)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x13783e)) (leaf 0x3d86f0d81ae34863096))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1288a0)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0x19a2444688b) (leaf 0x1626bd578)) (leaf 0x3d87a0f31c434859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 35 4 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 26 5 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 11 7 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨⟨(conC h 0 (by decide)),(prev h 44 6 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,(up h 76 [75, 68, 108] (by decide))⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 7 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(inc h 39 6 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 30 0 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(up h 70 [69, 72, 102] (by decide)),(prev h 50 7 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x19a2b44688b) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xe65c5388)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ba36c668cb)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x11b62f26e)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x7e0bc0f80f)) (leaf 0x1b22644a889)) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1025fd260)) (leaf 0x19e31c4784f))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x121812)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xea1cc31853) (leaf 0x13be704de)) (leaf 0x1e639c718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1a625c49883) (leaf 0x1548f8))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xf4de2258)) (leaf 0x10f1cb))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xbd5732e4)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x12de54278)) (leaf 0x1fa3746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0xea1cc32863)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x10de14426)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0xdb5af24a)) (leaf 0x1822f45d89d)) (.fork (.fork (leaf 0x1021fc2f83f) (leaf 0x14685c)) (leaf 0x3b8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 15 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 30 5 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 23 4 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 57 [58, 49, 41] (by decide)),(prev h 39 7 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 19 5 (by decide))⟩,(bitC h 36 1 1 (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(prev h 3 6 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 35 7 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 26 6 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(inc h 12 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 45 0 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x19e2bc4780f) (leaf 0x1508f0))) (.fork (.fork (leaf 0x102145) (leaf 0xed5d3254)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xb4561234)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x13a8c4)) (leaf 0x1f63746d8cb)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1622b41882d)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1328b4)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x123896)) (leaf 0x1f62f45d8b3)) (.fork (.fork (leaf 0xfe1dc39857) (leaf 0x145e84506)) (leaf 0x3d0760e81ca388620a4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x610a212422843084)) (.fork (leaf 0x10f195) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xfc5f13e0)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xc4d82302)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x13f84e)) (leaf 0x1101df)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ea3945a8a5)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x113e2043e)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xe05b924c)) (leaf 0x2023045c8a1)) (.fork (.fork (leaf 0x15226444809) (leaf 0x1498e2)) (leaf 0x1e23bc738cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(inc h 17 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(inc h 1 2 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 109 [110, 101, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩,⟨⟨(up h 59 [57, 63, 43] (by decide)),(prev h 42 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(prev h 21 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 38 0 (by decide))⟩,(bitC h 46 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(prev h 28 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 13 6 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xe95cb252)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ee3cc738e3)) (leaf 0x1622b45282d)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x11fe38270)) (leaf 0x1f23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x7e0ec0f81b)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0xa213c26811) (leaf 0x131832)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x122894)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x141e7c284)) (leaf 0x1d2394628a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x4e01c)) (.fork (leaf 0x1aa2d44a893) (leaf 0x15687c))) (.fork (.fork (leaf 0x10114b) (leaf 0xf8dea25a)) (leaf 0x1ba3346284d))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0xc157b2f4)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x13e8cc)) (leaf 0x1ba3544e85d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ba3344e88d)) (leaf 0x3482d0560a814a28842024)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x110e1a268)) (leaf 0x1ba3646a895))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xdd5b3364)) (leaf 0x17e2ec5b8af)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x153ea028e)) (leaf 0x1d239c72869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 16 3 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 31 7 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 41 5 (by decide))⟩,(up h 114 [116, 98, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(inc h 20 6 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(low h 82 [81, 84, 86, 90, 66, 18] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 27 5 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(prev h 12 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(inc h 46 6 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1a224446889) (leaf 0x1528f4))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xf0dda256)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0xb8569236)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xf61b43584b) (leaf 0x12964b276)) (leaf 0x3e86f0dc1b63284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xda19426845)) (leaf 0x14227448821)) (.fork (.fork (leaf 0xee1642b847) (leaf 0x10ae0e41a)) (leaf 0x10e1d1))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x124898)) (leaf 0x1f62ec598ab)) (.fork (.fork (leaf 0xfe1ec3986b) (leaf 0x149e8c288)) (leaf 0x1ee39c71867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x18620c21803)) (.fork (leaf 0x111197) (leaf 0x63e))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xff5f725e)) (leaf 0x1be3446784f))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xc8589310)) (leaf 0x1722dc53897)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x1386694d0)) (leaf 0x202384688a1)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1f63cc5d8b3)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0x1021842c851) (leaf 0x1368bc)) (leaf 0x1b235c4b857))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xe35bf24e)) (leaf 0x1aa324628c3)) (.fork (.fork (leaf 0x15623c45883) (leaf 0x15eeb656a)) (leaf 0x2023c4778b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 18 4 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 53 [54, 61, 37] (by decide)),(inc h 34 5 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(prev h 25 7 (by decide))⟩,(bitC h 39 1 0 (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨⟨(up h 61 [63, 57, 53] (by decide)),(inc h 43 7 (by decide))⟩,(up h 115 [113, 123, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(finish h)⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 22 5 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(prev h 6 7 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(prev h 38 7 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 14 5 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(prev h 49 7 (by decide))⟩,(up h 120 [119, 128, 88] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ea3cc72875)) (.fork (leaf 0x19a2b44e88d) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xe7dc8250)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1be36c6b8d3)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x1388c0)) (leaf 0x1c23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x7e0dc0f817)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1035ff260)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0xce595242)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13ee76282)) (leaf 0x1ea394718a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x5)) (.fork (leaf 0x16a2644a893) (leaf 0x1558fa))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x12d8aa)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0xbf57723a)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x13065927a)) (leaf 0x1ba36c6689d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x2023e440879)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x1348b8)) (leaf 0x1e636c69893))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0xdc5b1360)) (leaf 0x1fa2f45d89d)) (.fork (.fork (leaf 0x2022043f861) (leaf 0x150e9a28c)) (leaf 0x1e23a4738e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 15 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 23 6 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 40 6 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(inc h 4 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 36 5 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(prev h 12 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨⟨(up h 64 [63, 48, 128] (by decide)),(inc h 45 7 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x2023e46c8b9)) (.fork (leaf 0x14224447889) (leaf 0x1518f2))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xeedd63aa)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xb6565234)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x126e46274)) (leaf 0x1f637c6d8cb)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x7e0ec1b833)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0xe615c29813) (leaf 0x109e0c264)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xd5da4246)) (leaf 0x17a2ec4d83b)) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x1448d8)) (leaf 0x1d239c63867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x2b9))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x12f8ae)) (leaf 0x1a233c6388f))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xc6d8623e)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x1376674cc)) (leaf 0x2023846f8d9)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x17e2ec578ab)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x114e22442)) (leaf 0x1be3646b857))) (.fork (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x12789e)) (leaf 0x1a631c61883)) (.fork (.fork (leaf 0x13623445883) (leaf 0x14a864)) (leaf 0x1de39c678af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(prev h 17 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(inc h 1 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 33 7 (by decide))⟩,(up h 109 [111, 101, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 25 5 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 10 6 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 115 [116, 99, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(prev h 38 5 (by decide))⟩,(up h 112 [111, 108, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(prev h 28 6 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 22] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 119 [115, 103, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x15e2444788b) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xeb5cf252)) (leaf 0x1131c7))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xb255d2b8)) (leaf 0x15a2944682d)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x12263d272)) (leaf 0x10e1d9)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x620bc1682b)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x105e04406)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0xd1d9c336)) (leaf 0x1f22e45b899)) (.fork (.fork (leaf 0x1ea1d439835) (leaf 0x142e7e4fa)) (leaf 0x3d0740e51c431052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x6a054)) (.fork (leaf 0x1aa2d44e895) (leaf 0x15787e))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xfb5ef25c)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xc357f23c)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x13466127c)) (leaf 0x1fe37c6d8d7)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ea3545a895)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x111e1c268)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xdf5b724c)) (leaf 0x2023045f8b9)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x156ea6290)) (leaf 0x1fa3b4728cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 16 7 (by decide))⟩,(bitC h 34 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(prev h 0 5 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 32 5 (by decide))⟩,(bitC h 43 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 24 4 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(prev h 9 5 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨⟨(up h 58 [57, 26, 122] (by decide)),(prev h 41 7 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(inc h 21 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(inc h 37 6 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 27 7 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 13 4 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(inc h 47 5 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x10ea1b)) (.fork (leaf 0x12e25449883) (leaf 0x1538f6))) (.fork (.fork (leaf 0xb212422809) (leaf 0x12c828)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xba56d236)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x13c8c8)) (leaf 0x1c23746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1a233c2884f)) (leaf 0x15629451883)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x10ce12422)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0xd95ab248)) (leaf 0x1762ac4d83b)) (.fork (.fork (leaf 0x1f61ec3583b) (leaf 0x14ce9228a)) (leaf 0x1de39c63867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x19222424809)) (leaf 0x1722644b889)) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1005f93f0)) (leaf 0x19e32c6384f))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xca58d240)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x13ae6e4da)) (leaf 0x1ce394718a3)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1be35c678c7)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xce19431823) (leaf 0x118e2a26c)) (leaf 0x1be35c4b857))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x128820)) (leaf 0x1ca354628c3)) (.fork (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1626bd296)) (leaf 0x3e87a0f31c434859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 26 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 11 6 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨⟨(up h 61 [53, 29, 125] (by decide)),(inc h 44 6 (by decide))⟩,(up h 115 [119, 99, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,(up h 76 [75, 68, 92] (by decide))⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(prev h 22 7 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 7 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(prev h 39 5 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 29 7 (by decide))⟩,(up h 107 [111, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 50 7 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x19a2744888d) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xe6dc638a)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1ba36c6a8d3)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xe619431823) (leaf 0x11c63126e)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x7a0d40e815)) (leaf 0x1b22844c889)) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x102dfe260)) (leaf 0x1be33c4784f))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0xcd593242)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x1418d2)) (leaf 0x1da394718c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xf5de4258)) (leaf 0x1ba344668c5))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x11d80a)) (leaf 0x1e22c457831)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13d8ca)) (leaf 0x1ba36c6a85d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0xf61cc35863)) (leaf 0x1ca2a4528a3)) (.fork (.fork (leaf 0xc21642b849) (leaf 0x10e615428)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0xdbdb035e)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0x2022043f87d) (leaf 0x14fe9828c)) (leaf 0x3d8770e81ce38863066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(prev h 15 5 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 30 7 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 23 5 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 114 [113, 118, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 19 7 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 26 7 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(prev h 12 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 64 [63, 62, 128] (by decide)),(inc h 45 5 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x112a23)) (.fork (leaf 0x11318f) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xee5d5254)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xb5563234)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x125e44274)) (leaf 0x1be36c698cb)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x7a0ec1a833)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0x1a214426811) (leaf 0x10960b264)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0xd4da2246)) (leaf 0x1f62f45d8ab)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x146685508)) (leaf 0x1de3a4738c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x640a813024043084)) (.fork (leaf 0x16e2644b893) (leaf 0x2b5))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xfcdf23e2)) (leaf 0x1a233c6588f))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x11f88e)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x136e6627e)) (leaf 0x1141df)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ee39c5b8a7)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x114621440)) (leaf 0x1be3646b8c7))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0xe0dba24c)) (leaf 0x3045f0bc1702c050040)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x15aeae292)) (leaf 0x1fe3bc738cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(conC h 8 (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 17 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(inc h 1 4 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 33 5 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 25 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(inc h 10 4 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(prev h 42 7 (by decide))⟩,(up h 115 [116, 119, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 21 7 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(inc h 38 4 (by decide))⟩,(bitC h 46 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(prev h 28 5 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 13 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(inc h 48 6 (by decide))⟩,(up h 119 [115, 127, 103] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1f23dc738b7)) (.fork (leaf 0x11518d) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xa611421803) (leaf 0xea5cd252)) (leaf 0x38c358670c818e30843046))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xb155b2b4)) (leaf 0x1622b44682d)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x1398c2)) (leaf 0x1b23544c859)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x7a0d416825)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0xc214427849) (leaf 0x105603262)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xd159b244)) (leaf 0x1f22e45b8a9)) (.fork (.fork (leaf 0xfa1d439835) (leaf 0x14267d4f8)) (leaf 0x3d0760e81ca31052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x6604c)) (.fork (leaf 0x1aa2744c895) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x12e8ac)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x11e88c)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x133e6027c)) (leaf 0x1c237c6d8cf)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1de33c5788f)) (leaf 0x1161a5)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x11161b268)) (leaf 0x1ea3646a895))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x12689c)) (leaf 0x1fe2fc5d8af)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x148860)) (leaf 0x1d239454869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 16 5 (by decide))⟩,(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(prev h 0 3 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 24 3 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨⟨(up h 58 [57, 62, 26] (by decide)),(prev h 41 6 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 37 5 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(bitC h 17 1 4 (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 27 6 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x1a228448889) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xb212423809) (leaf 0xf1ddc256)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0xb956b236)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x12a64d276)) (leaf 0x3786e0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xda1ac2684b)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0xee15c23817) (leaf 0x10c611266)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0xd85a9248)) (leaf 0x1762cc4d83b)) (.fork (.fork (leaf 0xf61cc3583b) (leaf 0x14585a)) (leaf 0x1ce38c53867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1322240c809)) (leaf 0x13225c4a889)) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xffdf825e)) (leaf 0x1a233c4784f))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x120890)) (leaf 0x1722dc4b837)) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x1408d0)) (leaf 0x1e639c728e3)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1da394668c5)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x117e2826c)) (leaf 0x1be35c63857))) (.fork (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xe3dc037e)) (leaf 0x1aa334628c3)) (.fork (.fork (leaf 0x15626c45883) (leaf 0x161ebc296)) (leaf 0x1f63cc69873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 18 6 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 34 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(inc h 26 3 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(inc h 11 4 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 115 [113, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,(up h 76 [75, 74, 68] (by decide))⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 22 6 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 29 5 (by decide))⟩,(up h 107 [111, 99, 43] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 94] (by decide)),(prev h 14 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨⟨(up h 69 [65, 77, 85] (by decide)),(inc h 50 6 (by decide))⟩,(up h 121 [125, 105, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1f23d4728d5)) (.fork (leaf 0x19a2744680d) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x129822)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1d239c728e3)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x11ee36270)) (leaf 0x1f23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x4207c0e81b)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0xc21442784d) (leaf 0x103e00260)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xcf597242)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13f6774ec)) (leaf 0x1da3a472865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x7)) (.fork (leaf 0x16a2744a893) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xf7de825a)) (leaf 0x1da3446688d))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0xc05792f0)) (leaf 0x1101b1)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x13165b27a)) (leaf 0x1ba3546689d)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x2023fc4087f)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x110619268)) (leaf 0x1ea354698c5))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xdcdb2362)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0x20220438861) (leaf 0x1478de)) (leaf 0x1d239c728c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 31 5 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 23 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 40 7 (by decide))⟩,(up h 114 [116, 118, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 20 4 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(prev h 4 5 (by decide))⟩,(bitC h 23 1 1 (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 36 7 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 27 4 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(prev h 12 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1a224447889) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x12b8a6)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x11b806)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xde1b435863) (leaf 0x13b8c6)) (leaf 0x3e86f0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1722dc1c837)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0xb215c29817) (leaf 0x10a60d264)) (leaf 0x1a233448851))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xd65a5348)) (leaf 0x1f62fc5d8ab)) (.fork (.fork (leaf 0x1021e434839) (leaf 0x14968b288)) (leaf 0x1de39c71867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x12620c09803)) (.fork (leaf 0x10d197) (leaf 0x2bd))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xfedf625e)) (leaf 0x1de37c688cf))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xc758730c)) (leaf 0x16a2944a835)) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x137e684ce)) (leaf 0x2023846f8a1)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x17e2ec5b8b3)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x1021842e851) (leaf 0x115623444)) (leaf 0x1ee3646b897))) (.fork (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xe2dbe24e)) (leaf 0x1c634c61883)) (.fork (.fork (leaf 0x19623445883) (leaf 0x15e6b5294)) (leaf 0x1de39c5786f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 34 1 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 25 6 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(prev h 10 7 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨⟨(up h 60 [64, 52, 28] (by decide)),(inc h 43 6 (by decide))⟩,(up h 115 [113, 119, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 22 4 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(prev h 6 5 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(prev h 38 6 (by decide))⟩,(up h 112 [111, 128, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(prev h 28 7 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 62] (by decide)),(inc h 14 4 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩,⟨⟨(up h 69 [70, 65, 101] (by decide)),(inc h 49 6 (by decide))⟩,(up h 119 [115, 87, 55] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xca13422843) (leaf 0x12a8a4)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xb355f2bc)) (leaf 0x17e2c4578ab)) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x12363f272)) (leaf 0x1f637c6e8db)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0xde1ac1782b)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0x1a214427811) (leaf 0x106e06262)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0xd2d9e33a)) (leaf 0x1f22e45b839)) (.fork (.fork (leaf 0xf21dc39857) (leaf 0x145683286)) (leaf 0x3d0760e81ca38852064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x79072)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xfbdf025c)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xc3d802fe)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x134e6227c)) (leaf 0x3bc3f8700df1ac3384f05e)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1f636c5d89b)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x1358ba)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xdfdb824c)) (leaf 0x2023045e8b1)) (.fork (.fork (leaf 0x15224444809) (leaf 0x157ea8290)) (leaf 0x1da3946686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(prev h 0 7 (by decide))⟩,(up h 87 [88, 85, 95] (by decide))⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 32 7 (by decide))⟩,(up h 109 [110, 111, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 24 6 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(prev h 9 7 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨⟨(up h 59 [60, 57, 43] (by decide)),(inc h 42 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(inc h 21 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 37 7 (by decide))⟩,(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 28 1 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 13 5 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(inc h 47 7 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16625449883) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xf3de0258)) (leaf 0x1b633c6584b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xbc5712e0)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x12ce52278)) (leaf 0x1c23746d89d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1b235c2c857)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x10d613424)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x12581a)) (leaf 0x1f62ec4d83b)) (.fork (.fork (leaf 0x1021f43a86d) (leaf 0x14d69328a)) (leaf 0x3d8770e81ce31853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0xba1340e80d)) (leaf 0x1422644a889)) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1308b0)) (leaf 0x19e32c4784f))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xcb58f240)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xee1d439863) (leaf 0x13b66f4dc)) (leaf 0x1e6394718c3)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ee39c6b8c7)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xd619431843) (leaf 0x1378be)) (leaf 0x1c23646b8d5))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0xe5dc4250)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x14c868)) (leaf 0x3e87b0f41e634859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 19 3 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(prev h 3 4 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 35 5 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 26 5 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨⟨(up h 62 [64, 58, 54] (by decide)),(inc h 44 7 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,(up h 76 [74, 80, 68] (by decide))⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 7 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 57 [58, 59, 49] (by decide)),(prev h 39 6 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 15 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 51 0 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x37d458c4de59bca291a721cde5148939066f28a429c7f37945204e3d9bca28fa6eacdd5147138ee6ea8a369c73375451a4e379baa28ca71acdd5146137666ec8a1a9c67376450c4e319bb2285a717cdd9142938b66ec8a129c5737bc5054e299bb626ea713cddb137138966ed89b69c47376c4da4e219bce26626f0cde11311387e6f089869bc7378c4bd4dd79bc625e26f5c96b1bd6375c4ae4e1d9bd6256270dc8510c2d386642684d29c2f213422f4e1590a21092709c84d0825384642684109c1f1d1c42e4e0d90ba1cc448287349c17206c30987bc9c1309041a24e0790ba1b14702c7590e5d380e42a852b11ae14a2700c4df0a5137fe2ff87cf0f3937f62ff87cf0c5d37ee6d984530d7e111a6fccb2d165e37de30a823110b137d658a8db7162d37ce2c385890b1616346d786ab0d5a21aa6e9c15b10a93736103820b10aa13a42bd4dcf9322264c6eec45d10b537665078db51421375651684eb145d374650e8899143d377e52481231495379651d8dbd147937c64fe89fb13aa22544eb4def9bde27ac4fc4def9bde37c46ed89bd1bd226bc6f2899f1bc2263c6ef8dd11baa37646ee8dcf1b9a31c4637891e9b9b37344964dcf9b9e24ea6eecddd128937666ec89529bab37544b14dd19ba225ca6efcddf130137c66ed8de91bce37846f189d113a626fc4e089bb135626b44d0899b131225ec6f88dd71ba6256c4ae89571296342c4a44df192d603044b24def9bb637a46f389e713d227544eb8ded139a26ec4d68999132222244c94ded93ae27544df8891138137ae6f589471b6225226f5cdd31295376e4d88dbb136537a66f38de51339379e6f38de91bb6375c6e9896d12de259c4ad895d12ae252c68489489bd3378c4be4de79bc2262a6f2cde51bc6377c4bf4de59bc226326f1c9751b7225da6f0c9831b6626126efcdd11bb625c26e8cdd51ba225826eacdd91baa25426eccddd1bb2250a6eecddd1bbe31bc636891c9bbf37344954ddd9b9e24e26edcdd11bae257a6e8cdd51ba2253a6eacdd91baa25026eccdd91bb631b4635891a9bb737344944dd99b9e24da6ebcdd11ba625326e8cdd51ba224fa6eacdd51bae31ac63489189baf37344934dd59b9e24d26e9cdd1127a374c6ea8c6718ca24526eacdcd1245374e6e789309ba337446e98c6918ce245a6e9cdcd124937464998dcf909e24ba6e6c84b1241372e00488cf0015372600488cd0015371e00488cb0015371600488c90015370e00488c10015370600488b1001536fe002887b000d36f60028879000d36ee0028877000d36e60028875000d36de0008873000536d60008871000536ce000886f000536c6000886d000536be428884d10cd36b6427884b10c936ae426885110c536a6425884f10c1369e005884900113696422800a9b47210c0054da19082002a6cfc82b00153676414800a9b371fcc0054d998ee6002a6cbc771001536563b7800a9b271db40054d918ed6002a6c7c62d000d363631580069b1718a40034d898c4e001a6c3c625000d361631180069b0718840034d818c3e001a6bfc61d000d35f62f780029af717b40014d798bd6000a6bbc5e9000535d62f2800a9ae7178c0054d718bc2002a6b7c5df001535b62ee800a9ad7176c0054d6989fa001a6b3c4fb000d359627c80069ac713dc0034d6189ea001a6afc4f3000d357627880069ab713bc0034d5989da001a6abc4c30005355626080029aa712fc0014d51897a000a6a7c4bb0005353625c80029a9712240034d49890e001a6a3c485000d351624180069a8712040034d4188fe001a69fc47d000d34f623d80069a7711e40034d3988ee001a69bc445000534d622180029a6711040014d31887e000a697c43d000534b621d80029a5710e40034d29886e001a693c435000d349621980069a4710c40034d21885e001a68fc42d000d347621580069a3710a40034d1987f2000a68bc3f7000534561fa80029a270fcc0014d1187e2000a687c3ef000534361f680029a170fac0014d0987d2000a683c00707ce0012682c00707ca0012681c00707c60012680c00707c2001267fc00707be001267ec00707ba001267dc00307b6000267cc00307b2000267bc00307ae000267ac00307aa0002679c00307a60002678c00307a20002677c009079e002a676c009079a002a675c0090796002a674c0090792002a673c009078e002a672c3c30011338e1df800899c30ebc0044cdf875a002266ec37d0011336e179800899b30bc40044cd785de002266ac2ed0011334e175800899a308f40024ccf84760012666c2390009332e11b8004999308d40024cc784660012662c2190001330e10b8000998308540004cbf8426000265ec20f001132ee08a80049973044c0024cb78222001265ac10f000932ce08680049963042c0024caf82120012656c089000932ae0438004995302140024ca781060012652c0810009328e03f8004994301f40024c9f80f6001264ec0790009326e02d8000993301640004c9780ae001264ac0550009324e0298004992300a40004c8f804e0002646c0250001322e0028023000d32260028021000d321e002801f000d3216002801d000d320e002801b000d32060028019000d31fe0008017000531f60008015000531ee0008013000531e60008011000531de000800f000531d6000800d0005) (q (ReplayFast.packedGroup 6 0x196c42b4fbf86f20d9c4344fbd96ea0a545bb4fbb9592163c5654fb997521c1c5d54fb7959216545654fb58cbe103c01d88529f67215c1328ccd04cd3ec679187309f5f15140bb8daf1b7e36b27d6caff04162bf27d5cad7159222bc5654fa996ea1a745bb4fa78e1a21aa7d2c26910ad3e8e42980b3111e02c27d0c3770fda21627cfc8571f3b09b443f82689f370db47ca4f5d9ce23d746d74f9982c221527cbc20b0ba621541bd804d1ba53e561a188b706753e4e42980bb10fe02da7c8c12103d6077a7c7c37502360d1a6f5c4030cb138ae0f881d89bdb07c40ec8ddb832e06546d44ec99d92217a6f4c85509d23c2a6f3c12103b137be07981f30279389e14288589c5336c41fd4dd98d7e1aec6d54dd5819222340674de596ea0a7c5bb4dd190ba1ccc483872e9f173e2c6e88de51baa38cc5158dd91c52389c6f78de71bd2376c5058a0d1bda38ac4e089bf13fa27ec4c889930142126c4294e2b933226b471589bf13f602fc4d04e2b937626a44dc89cf13c627ac4fa4e279c4e27247158df113bd38a67158df11c52278c4fb8def141937466ef8a549f17299c5328f8b1ba2295a7c5ce33144e38ec7218de39bbe294a719ce331bc637844fb8f8b1c5227926f1ca091bc227ac4f94de19f1627844ef8ded1f1b38944e24f8b9c4a389c4e54e259c4a3e2c7c68de11bc63e246f54f8d9b9e265a7c5cf73134d3e264b28f0512cd3e1e5848dc116153e1659c8dbf16753e0e42e8b451e462d1a7c0cbcf05ca2f327bfcf7f18261f7c6084f7f90ae30441af8c129efb30cc79f8c309c43314c6e48c549ef7316c6e58c5c9c53389c4e78e291ee637a44d54e279c4e3dec6e78e209ef73dcc4d44dcf9322373c429806713253de642e8e951b5618ec3974f7789d2174c2c04f7590aa059c0218e7a9ee7268403b89a29ee327ec4fe84b3095a36ba7b7cb6f16fa2dfc5ba8b7716d222ec5b14f6d87fe127a7b5c8570c721d2c20086589d4f217c40088030d923a9a7b4c85708161d2c7584f679b5e36ec6d64f6590be20242ab88009ec708ac125821a9ec3217c35e8f3a9ebf18043714f5d8bfa19827adc4550ae13d66152869d10ad356e42a85251ab634ac6d74f578f3a23e43cf4f558db2216a7a9c17910d1356e42a8f0b1ab614927a8c2a7054236b27a7c06f1b593d365d48bab0e2a216a7a5c85f0ff224244004e0986d638227a4c38f10bd332e15c8ccb057d3d1e0908359027d3d16025827e9e871b0442e4f4190aa35646af85229e7f202c1cd885e9e7b05f40bf8da89e77201c3bb88029e730d2c1aa88689e6f0d6408e833c9e6b12944294f33823603bc0b181429e6303bc0d94f2f82fe0172782cf05009e2152796c32b065a36b2795c095012e36a2794c313062236a2793c34d06ae21a2792c6a90d5e36ba791c63f049e2162790c85b0dbe23e43704f1f8db6216a78ec73510b93c6e0de8dac9e3312bc258886a9e2f1f443e687cb0f9e36bc25484ab10d53c565ff87d318013c4e73582bb1e231c4438b8dae9e1f217439b88df0e71365e6ba8d9710d53c360d6888703613c2e29088549e130d0c45c833c9e0f1d5c3ae886a9e0b014421188589e07217441a86cb092e1cba780c4b5096e21aa77fc451093d3a563658e949dfb15842af8efb8c6e36aa77cc85d0d9218dc3984ef78b2e16444354ef58b3621aa779ce710cb53bc614188589ddf2a0c54c4eed959206fc5654eeb8bee1b82774c5fd1b5d3b9e184836b06753b96371885a9dc70c241b6833a9da321743a58ed09dc31f0447e87c49dbf13242624dc5984237146114edd9156076276dc6330e6d3b6644580c89daf2e345cc4ed597ae370c5ec4ecd987a3b32769c30907113b4624988350c661cca767c85906ea0a0a757ceaf188d3b367578c449d971f343e5886a9d930e4c45483889d8f076c45381d69d8b180c42d4eb39d66215a761cd431b5d36266a28d891b5d3b062668dae9d7f06041c74d8990ae36246c586569d7b15642624ebb90be0e9c74c4ea990463aa26c4cd451b113ae642a83751cf53ade298853510d53ad634888d70d1d3ace33586790cb53ac642b86591202195a757cc411b8e310a756c56b0ad236aa755c81d1d5313a42bc4ea78ace15946d54ea5831e075a751c18703b13a866a38d611b5d3a7e29088e90a453a7634b869910d53a6642f81811d3136266c48dae9d37214c2e48e8e9cdb39b442d4e9987320e4274bc85d0d8a1d6439c4e958d9236aa749c28710b1382e17e83031c16217a748c38d10bd3a3e429874b0926127a746c243047e36a2745c85502060db46e94e67848e399a744c36d06de1482743c81f0af13a1640687fa9d0707b40c381dc9d03215427285209cff05ec0f04e7d83c222b40ed4e7b82ba215273ccdcb10621f9c40c88469cef1a2c47e868e9ceb217c400890d0ff939ce3c187851b5539c634d86951b5d35f66be877b1b5539be25188529cd71c047354e6d9ca61b7c735c7051b5d39a625388529ccf09146d44e6589ca1e142624e6390aa14ac47285249cc30bf418a88131cb5397e06880d31b5939761d483889cb718043e7879a9cb30e2472bc2ab055236a272ac68d10b1394e42d86db1b121b7a702c85d0d6a3812728c2e710ba393e35a87349c9b0a341498dac9c97318c6394df59bea2c7a724cdf51639391e6fa8b1a9c8b) (ReplayFast.packedGroup 6 0x3c4872c13b113604f2871c16302ce36b2870c6530caa1e62797c07300c63cba86fc1f321bb03a409e50db806204ac80550d98ea2216a86bc74110b543563bf87811b55434e74e85911ce143463a3885aa19f1d1c3a0874510ae214c1ac80391ff135ee6bb8d7b0f7943365d88b9f17222e4a865c85b0e823c7a864cb5516cd3e1e5aa8b6a9c8b39147c350c7959e2b82862cacf15cd430e5538ab8a1832a9c55f4e2d9c5a2a626efcddf14e942fe52d8a74a17b377c5374e2f94b629ba6ebce1f1bae2b8a70fcdcf1c3e2b426e7ce371b9e2aea71bce371c5e2aa271bce2d1c6e2a6a716ce351c5a2a1271acddf1c6a29c26efce3d1bbe2972746cc7718ea36c40258e8d005542ee172875e9ecf0a9c35086a305423d9a7d7c53d02de3eba75ec50b0ef636d427284cb1d7942e62ec8418a16f1da420b50b58ed21192859c7f10c3542c63f88426a15f209c23950ad907a1d8a855c83d0e3942a641e8618a14f20f42a750a5907a11c2851c83b0e35428641d84d49efb20ec2304e2190761aca7bfc2e9044938961de82229c6738cc7124f739c6627bc7b98f7f140538f67198e3d1c4227c26e2cdc51ef93e067c08f7ca13f2ff4603509d97fa301284dcbfb180942665f48bf2a12f2fa45f85095977e37e2849cba7176942465d28bb4a11f2e9c5d9508d974a2eca845cb8d173542265c78b98a10f2dc45c0508596e62e02841cb71170542065b98b82a0ff3e0c5af4df595da37d283ecaef1be941ee5638adaa0f32b1456d5077958e2b727c5cf8b152141d67c58a8e9c4b27bc71e4e339c6638944e34e3393862772725cc4b1c9538c66248e4a9c77312c6274e439892313a7c4cf8914f1378e7c48a769f173e247c58a7a9c7f38fc52f4f899f12378c7218e3b1c6238cc5144f899c7e298a70ece3f14c1392e6268e4a9d5f30fc7574f7d985e3df27e3cc2d1f8d37166078dc49f0330346e24e39981638e26fccbcb1bf13e165e48f849dab2f1c76a8f8117a13b5676a8bda9f072cac7c14e41965239027d6cb271f593e1e5928f869beb2bec6fa4e4995f23922723caf71c8d391657a8e449baf2b3470fcab71b9f2a94717ca971c6f2a04716ca6d1c6b377c52c4e3d94023dca6efcf7f1bbe38f471a8a2113fe38b26efcddf14993dfe4f68e2193862762711c9571c453dee4aa8e229c97392c7bd8e2118b13dee7bd8c609c97392c7bf8e2118ad3dfe7bd8c5e9b8b371460f8f7f182d37166e28c269c7338e460e8f7f182938e66e28c249bf337e47c08bd49bf33b545ef4f859f0a3e045e94f859daa2f727c1cf831f0a37e459b4f859f0a2d0a7c1cf83169d39067208e391bf22cd271ccf85168139067c18b4c9f5b3eb47208df9166539067c28b3e9f5b3e0c5a54f879f0e3eb46fc8b309f5b3e1459e4f879f062d226facdf51f0e3eb45834f879f0e2c4a724ce491c823eb45824e419f0e2c42723ce471c823eb45814e419f0e2c3a722ce451c823eb45804e419f0e2c3271fce3f1c8238c45128e389c7f377c5284f739ee638fc71b8e2f14453dce6ef8a4e9c47388c7b98dcf1c3e375c70e8f88a0e71034838c03b10a541be60c8fa1183541b65e28bc31c1e216a72cc85f074a3962835c85f07523962834cdb5024e03f40714fa797522eac7a68fa6a0cf36dc31d860f0be141960908e2aa0c736cc22684469ebf216c3848f5ea0c336cc031805c9ec736dc7b14f179b6a0bec07580e29dbf36d476f4f2f9b663cba79dcf3b10bd3c663e587cd1e323c5a82fcdc30e161dd277fc85309163bfa705c2f71c15417612082491c0e21626e6c2031b99416e42f82ad1cb939fe0f68e7e9bfb36fc6fe4e659b6a39926fdc4970ab637ea82cc2c3111a0af282bc853094223647345055827e225c0a04ed99db2033275aceb510b1414e6dd808aa0a3149442a504f8a562152826c39110bd412e1c4885ea0930e4c42f4dc19b82179a823c52710a941162948854a08736dc2f84dc79b8e20b2820cdbf0c5d40fe34488589b9337241e0503d816e214a81dc49f10a540e62508852a06f1b8442d50358dba216a73cc75d1cf140ce275884f020940c66db821aa05f01dc428846ca05b1b7c42d502b8cc2215a814c65f10ad39de73b8858a04f1a4442c50258d162162811c73910b94086398885ca03f1ccc42e501d9b6a038a80dcdc305e940666de84fea02f36cc02e50158176214a809c0b310a5404605a8852a01f02e4429500d84ca215a805cdb1005540260af8854a00f1cdc42e50059b6a1312801cdc104214006397885c9fff0a0442c4ffd84da215a7fdc26b10ad3fe613388569fef195c42b4ff58cb2215a7f9cdc9107d3fc632e88569fdf0a2442c4fed84fe21627f5c7fd10bd3fa6400885e9fcf1fe442f4fe59006217a7f1c7ff10bd3f863fd885e9f1b0e2c42f4de19b66111a6e5cdcb078938c67188de1140a37c450389eb13de276c7c689bf013e27026f0c9eb1bc13f7e0bd8fdd8406078a7edc85d0e8a124c7064fd9849609346d44f4b90be20742b18f4a9faf214c2e3845b1cdd3f5642e872f12063c727e9c20d009203127e8ca7d0a6e29fa7e7c3011b513f366d8863508420fea7e5c8550a5e38027e4c70b0e2621aa7c4cf8912d137866f089f29efb3df461b4fc79efa30d26e7cdcf13293dce7b989a49f8b215c01b8c9704cd3f0e29188549f83))) (q (ReplayFast.packedGroup 6 0x214c2058e9aa48f1ddc40d8804a48b039c07a901ca48703e408e901ca48340ac8a88d8b1b5d48fe068806d019540468098ca32021397642f818f1cb948f653e8a7f02de05dc6d64e1f85c201d415c4cb3827a32cc09f516d90ba18cc3a5901e996b06ac65a81ae9ef7035406b8868a0db039c07c901c9c5b1f843ee833f0482215a85ec033023e04f271ed1df1c7946e66de8daea3ab216c8ea90349c47388c53488532372275c85e88551dde478c716506fa0de41b47bd8b7f17162de48b65167a0de459a84ad06d21293b568368ed49c3b388c70e4e45a2ee39127d6d1771f5947ae71191eb1c3e2b9a720d1771c8141fe8bb907e9bc7388c6f14e3f9c4638fa6efd1eb1c46377a7c4ce231f11373e71191eb1b9d48ee8f58e232179375e71191eb1bad48e68f58e231c3e2b8291bce2323d638b271ace2323d638d271ece2323d638f2719ce2323d638ca71bce2323d638dc55f4f81a0de3e026e2d06f1b8938e68378e38a1333dec84c50979ef6425a7c2d06d1f0937e68368bc11bf148d67bd8be4a4673dec5f352318916123c6d5522f90a6034c01a9014a45b040480e4e7f840639fa915c22d057148a6096812f1b51489e1a088a10689489611782b8a44736bc87e860b0f8548862af856110aa174c2748d7b1b56448468a8de8a43f07c4090813ca05b40d447a902ca43b20748e0c8072381439e01c81f321cd3d9e5ba8f6716ed486e1ba812b0675475e3a291d6a4332b240e58acaa42f0b241678868a42b217c2b1881f1fcd3afe42f83a91d7d484e40e84e90b01484687e87771dc1483e3bb90fd0f3d4836094820103bd482e78a8c02a413080c04881dca40f1d142489020a40b0d640909203867a231419f520183e6404a8ffc28f052221a26eec6051bba3c7a8fec0671e3d47ee31c91f98e824082807c8532022221c80751f786b2046c1a051f596ca21645be8b7f23e73ef45b48b5116ad47c67578fc71d9a47a28f7c57b11da15e28f6c6310c6a36aa7c5c5fb0f3141d671190751f1646c45344f8b9bc63e2a7bdcbe10efa2f8a711ca1d01e6287a8f5d1eb1c4646e4429840f1ef547ae42b8f7b007a388a8f4cc511c95479e09091e586d60d1a8f1cfd114ad478642a84dd0a7a4112669c041005a402a66accd519a60afa8efc9fd01b227ea6c2cd850f8934be6978d0b1b55477602591db805e402a8ecc85b0c0a475e22d8f1ea3ab23647724d879b16361c81a51d390ae40a4815840f0fbe04f28e8c129040e3b1a8e7cfc11b0e3fd28e6c40f023e402a8e5c75310b54726019900a9d3f3a7c42a517980d645e26c2cd850f79471e0f8812103b547160908353067945be42b8e7122de36ba8b6cb89172e2e848b651c390ae39c46d785ff205547063bb8feaa31b463481551bf853236b28dec34910d146ee2978dae9ee717cc8214df1959216645654e339c6637c47b951b99ef600ec71151b796ae2da28daca7d0a9229fa8d9cbff0fae30028d8ca7d02d629fa8d7cba905a62eaa8d6c3ab045e0ae445f82c4a357215426f87c51ace411268fc8551bd213a468f51a994fa151453f51a795462aaa8d2c85509ba41146b28582a347215426e85811aca41128d0cd3d1b5d467e07881aaa33b465c2c1505f9a8e164c74e905f10d5466e564859d15953c465d48f11175546663248f1ea32f34fc69c902ca32b352c6a1902ca3273b946a28f1ea323060c0c28da8a04b216481288fb1ca9463e53e853d14fd347e68f9044a2db424c86690951776425c7c2916ca303161c8c0518d91aa40a28c5c4cf0fa21e5a8c4c5892261461e2298daaa30b40146d55183840e03128c0c58d10d545fe5ca917d97422eba8bdcd2b1a42413a8bcc05f202d356e6808cfd1a42356a8bbcb2122762c8a8bacdb31b5145ce1b583449d4b080c752517190b239c46d78609204d45be2ff8ff0a2db426c5f3916722d72fbc8b4cbf71805459e7c08e391d5e3f1c7218ecd1c6145962c58daea2c72aac55e51619f8223d47f8515f86da45128aec4590dc9456e3cc8d630f4145661fe8e28a2af13742c48580a2ab35a46ae8580a2a7180c8a8cff51a4a40aa8a7c121229b0d4c784514b90b6180c4098f1ea293215c20587dd1fe9451e429874f0816214c22d85cf20754516094833aa28704a41ba833aa2831724896513f90b611648844d299a52349481c5105a1fa441289ecfa1067d44ee302885aa2731cfc3a68ecaa26f3e841ba903ea26b215c1ac8039201944ce6d591211c5144c62708580a25f1714896c5030b8144ae7d0833ea253217c1d48ec8a1a739c42cb90d2a24f201c42f8f3f03023d22892c8550fd637a2891c4011c514486286850b1b55447e87888550a1e0cf288ec11d1b51446e4298f1921fa101482b51198402078a88bc5090a0e36aa88ac4031c513cf66d48f3d2221444e07480ff2039444607481172039443e42d845310264422886c8130c061e6a885c5071dbd442642d86032195441e6d78e710c16409a882c7a10f3e17fc2678daea2071de43bd8daaa20317e48214f5d9eba215a833c5f720cd43ce3bc90f2a1ff36a479e9068a1fb1f3c3e88daea1f717e483350f99bba214a87bc16721eb00dc82a50f38bf6419a878c33d113e0d127e7c2ff1f9d43be1169030a1db217c1d4904b032606446d450eb90be0e640c58f8ca1d303f480e50e786ba) (q (ReplayFast.packedGroup 6 0x3e847f6538590ba1d0476d5051883e14cc8285383a1a21d0489a538190ba20d46798cf10932496293ed27d10b54dfe6df8daea6fb029c054900ca6f743e481d4e6d82463c22923c8351d5a491a93ed27d1cd94cde42d8701266d4de61ac81211e114d966798cf70a0213242719364a6ef20d49314edb90ba1d6476d537598fe31e472b4e2790b23fbc4428e26a6e72dd47928b76a6e30244429536f8416174c74152d790a6034496b528585ae4a129b6c4e720093e2657981f715e1426684c8f8926d629ca7c4cf8915154dae53e8a7f14d622945345369970e2e147a1885aa6cf123c8915365a1aa46129b1c4d10c064d863cb890f0f314d7e7d0833aa6bb1a7414c8858a6b705f4186922ca6b300ec0f98144a1af215c86b902aa6af3e841b587c4a6ab217c3bb8fe4a2e70c248b95353824a47729a8c79b11ee1e7a9a7c8550236374a9a6c16902ca21a29a5c4511bc14d266518ca7193a414a9a3ca57217e2a1c54491b114d238ba76ecedd03b54a4642e8dd925214d1641283a50f794d0e2fb8dd920854d06077816f028544660bd9118a67f07b479581d8a66738a48919332a67b216c99dc6bd10b94ce678c9056a66f18048ea532f8d7a4cba99acac9038e2b2a999c03d10ad4cc60ec889303bd4cbe4038fe4a0ef217c1cc92baa0f741ec83b8ac915962b044578ab49f070edc794904a9a8340e46a0903aa2ef07b47d6c18703c536763cc8d9d0f393f9642f8fe111e23f92919c3bb106a076282fc59b20bd425684a92329bf337e491950979bf2425a723ce471f59378e6f18a8aa1333e245465233a4664262720ce4122ee3e0c5b0532d9c822d72995ce4116b53e165de8f84a653216c78885430a7e3e9a883d10710b14be667f92f8a59b181c9664ef991e63be2921c0e52485477604791dca3f747ec42e5207a40e21728e0d1c110bd487690e885ea227045c889532790be201c3bb87faa0cf1aec83350fb8ef243ea86dc24721b53ed67da88569f3b3e7442b53258d423d4435191b8a05b40b442d53238aaa112c2338de0a2c3458442b50f38d7643ca990c3b91e7e1fd47a44e17a1f2385a98fd13b1096088285fce1d217d4a8e2aa92a2a63b3b2c78c85cd1cdd4c6e0668893018d4c664068fe2a62f207c7f1531599ba21a2989c30b061a36a2988c55d1fc14c3e2e991210b814c3642f8f291f194c2e42f83b71f194c262039028a60f36d497353058926174c2b19140a607180c42b530190ba401c78781db092a026442952ff9cce0d4419e52fd97763e1297dc091013e393c42952f9a1fa133c3cd52f78996401297ac7cf0c1a1f02979cd851b5d4bc62999046a5df012c06652ed9a4e347482752eb83da06ba974c305060e36a2951c4532545393e42e87451c9d4b9e04d809d1b514b963019148a5c7032c44180cca5c3425484b52df96a62d5a96ed287005e405296dd2cb259e21a296cce35246e3bbc8d88a68993f1d1442d4f1d8e8a3c7264ecc9d193e06ba96bc85300ca3e4a654c63b0c7a482a76acbad246b48d45dc8ed49f6309049568fb0994f329c65681ae9947328c65481aea5ab214c73788d11e6946ee29991baa41715842af8daaa3d327f406d89faa13f2fac5f68bf9213e3e0475791e91d9a3f1c9058e38a5a721749618e0d0e82216a968c8111fe54b3e5ba8f5916ed4b3688185f520854b2e5bb8b7505360a8c964c8591f52215a963cb7511762dda7accf59053a2162962c2e1009a0332961c6c110b54afe1ac92bea583217492a8efb8c723bea95fc34123ee143c42a52bd809a215295dc85f1f1a22f4826501b90aa04a480d52b9828a22040a14e3d9c7a12544e089eb1c6538f642989d70126270471e52b7891a113c2aa92a2a56b217442d86c11fb54ace6688dac994b06ac65281b0a5632ad47dd8abd15a54abe71c916ba46645aa7b7cf6f23e9494e42e849524a54ab63a08856a557059c0a351d7a3ae216a78dc1bb1e353ce68ff8f38a553215426f87eb1f8623ac82352a790aa14bc26e9044a54b1b0c3638daaa5471b1c2358de09f6f2b245658fb70b3e21aa950c12f18ea091c0189298a37b0d3c8de4fab95b23eac55a8abca53f43f43e24ef190b2389c45a8ef0a53b206c79d529b813a402a8fcc85d0d7a47e2877c30b21dd4a666d48f2b20154a5e210850507fe38a294acdf1233636ba949c85d0d7a4a463a29020a51f026c944528d83e204fa945c17102ea21a2944c071202d4a1e046808f1b514a1616a88689f8b3ecc7e28daca5072ebc6018bbb17ee3e14940d23317dd41661179058a4ff047492f501b86ea374a77cc85d1df2408431c8eac9e730d2c79c8f7b05aa0b7480d527d88ae36ba93dc499092e36aa93cd0f9219549de062888f018d49d60798796a4e711442fd8daa9993332482c4ecf809a3b3a938d0d1204149be6fb822f24db1f1c47287c0a4d701d415f5269900e1ddc932519790b6465c83152678b8e116c81d50f980ce43e292fc35924bd49269248854a4cb1e6c47087a0a4c7158c40e8804a4c336e41668daca4bf00e409e4eeb90b61d04775525d9ef603327cecccf19a23e7292dc6112085496642e8e070eb218f47bc500990aa40244418f98a4ab495442e525781d207cc0d552558926494e3a59020a4a318dc880524f996a397a926c0770199492e1058580a493010c1068dd29d37) (ReplayFast.packedGroup 6 0x45ac7264dc983ea37227fecffd11023fea979c39f22d5375e6eb8e44a35746ac9795169a1364a048b491669adf214c22b8f211a923f246b78e6ea5d3217c9749076a94b180c4039192a0a3414442a52f789ce4bdaa51c049011e436aa50c1ff01914c5698a8da8a5af4b5c7264e8d80623a32a4ec09f293a3b62a4fccb31cbd527672f937d1965526e0fc82d71b91526604881ed1fbd525e1d09495872a41328cec58b2339524e2fb925aa923360c6bf8ee4a91f0e541cb8868a91b181c7b9548b8c063d52a3fc56128fd52260a790549d4b124c752546d91ce51b2a43cdaf21fa357c7ab4cd790ae00f466b546f94d251bc42a4d239a4639baa42c1890ac607ac0ec54839bb6412aa40c745207551fe235934aa8df48eca37547d9cd6115c790547b83f6078aa1fc45b287d51e63a794778c063fd2906c17b241951d68d78dad28e72ea41668baaa8e3062ca2e51a1a3463ddc6c291a10af151be77791e325b151b66808d0528c149865d48bab235e4984788546b99fe340ca3054698c025022821c5fb0c1e410aa33c8550a7a4aa293ed33724f9519629e85451b5d4d6e074935aa85f50bc7348856a8c72b24a0c8acaa8c343f43e38ee10c1613846d7545f89d65176074901ca8b747849538142a85f415c01e8e69285e39ba8cace53232a36baa2ccdf7057550e60169438a8af2ea41658baaa8ab03cc0a154538922100481d54519b061f0aa27cdf7206151363508daea897347c6d7539b90ba1ad43ac90069edf215c019900b04ea3e92a0ec5750ae61ef2999c42126654c5672b8f629d9b028c89a4fc79f8e3b3266bd00d1f4a335c98a53ff86e247fa8a3c45b228e510409e5415a82a4ffa9b4d369283a3dba9f8d41527e24e6a96cd41527e24b6284fd41d213d41be9b4941d20dd388e9f894151c45459ea0e9166a3d74fc4a0a91eaa1174da48454ed7a6d23b5a6efd3f11bbd373e9f894151b9d48ee9f8923a9baf4fc4a0a8dd6a4734fc4a0a9238a46f4fc4a0a92369c6b4fc471a4e33a7e238ca777d4151ddd38dea0a93f11c6d41d6a0a907515422aca757d41d1d5d3b36a0e8ecca8934da45c45447a82a2a7aa22d4151539510e9b48b8aa397510442b91cb1ff951063a7840f207550fe3a7914aa87b03c41cc831aa863116c2e38fd71a4640ea7ebc8570b8e3f5ca189056a877184c3e35439807e402aa02c2751db1472e8e59404a86f1bbc9a5543589be1f449e851658b124592a19c0331d1950c601e942fa39640328f8c0eb20393716a0e8dc523e150b67768ab49aaf216c3018d571b56376469891089aaf35446ab8798a857217c764818b1cad50a680e80f32745509e56a8aa321855096403885aa84750549f8923b23623bba862d0c51f114c4642f8809262150861ae813c992b3cfc18b86030f4132ae6558c952565372e16f8dca997332e40d9541f8c064f5a963cb63258e2d92a0ecc39104a30eaa0dcac31f553b3e76788589cd339bc4698e68a833072c0e38daca82f061c83b54159526062454a541386b243c2a08c77d1cd94fa642f93e92095436686c8856a7ab215c3a793d4a81f1cb43918ee4a81b4a045fb540b8c7618f46d554098f9e1e8288ec1252239431e8638e44a80f12443a58639203d501601e903aa807124431e9296a8031f3c932526d9a1239526c6cd811b1a49b29ffd3f1247a47a496c53fd840604840f88091076e078a9fdcd831b1e49b29fcc13d01e61e6a9fbd3f113d6477c71a53f590b20b84026885906ea09047f653f38c663c8c8a18858a7bb4f749f8c9bf013e27029cbcaad157a4e5a9f7d32b16d94fb62dc8ade9efb385c7be846ea7d701cc15c53e991863d229f3c5590ab636aa9f2cf2b20c94f8e17e9076a7c339340e191fea06b216c7aa890720694f7e1db93d2a7bb27ac71953db90ae100431c874b20514f6617e83b7229d4f5e42d87411dc94f562009028a7a70484939c359067d44660949118a3ab216c8ea92731e414f463e188ff0f894f3e6a18f209bcf07ac0c38de6a79b3cd473792d5007a07dc09e51b9859a1c448dc53cb807600e481453c988424f1e24891229ea32dd47a88b76a78b3e245698ae4a64b4c945bb53c3997236b29e0c20b242541c681491d320e1403e429900f202a43448fe53bf81e604f2723c27904ee3e927c4cf891c8d39167c48e449c933e24724507d9f1241f26facf891be946e68dc8daca77b00d40bb928ca777061c0f69330a773395c74853b78d82216a9dac30906813bf631c8efc9933326464d82b8a2d70b0c65082b8a113217c40686b71fd53dbe5ab8b6f1ede42045c59089172a42345d092e1175e426c97e916b22cd3dbe5b78f6e9d0b217c35e8e84a76701348c153b18072487a9d7c18d055601c483053ad9f722e728d3cad71f563eec8d353ab809a3752925c1db1dba492a8b0c8571ce23d742049160a753351436a86d324814bc642a841f25e14e9e42a84df0a7241129d2c35902420cf29d1d393121e4e3a9d0d1a511ba468a9cfc5d3241636ac2718582a73b29f42a58a7ea7372aac5568aa308b6388a9cccb750d462dda9cbceed15a54e561ac911e9b930e5c6e453938dae1b543cb53918c7a108481f538f8dae1b543cc538d86b61f7c42b538b8f7a243c3df538990ba1d043198f0e9bcb2dd45bb8de5237d45ce8b9889d1dcd4e1e82790451e0a)))) (q (q (ReplayFast.packedGroup 6 0x15340b78e4d219e546a8bad1751a3221743bb880726ed45d61db8f2310ae504c42a8359067a049479b8d19223e55ac7d08e571d9244a441292210ba637a42748d1f1a2a4e2c8d08df7220640c48ba556b9e460edc9028856a2270e94a158e589a330edc0f5818702424cc2854cfa106ea215427487bd1af6361433d8e1b2152190ca9a8d151a3237a27e6c74f24623c7c2288dab1b6210046d48fcd222621528abc58311ba455aab4c74f28fe3fd42008daaaacf14e429d886aaacb214c3a7840124cd534e99594d2a4730c7c18e904aa18f431c6f89219247227f44fd8f7101ba36fca31556383e2046468e55619c6638baaafcb6d29d32df4a2354c9a52a4312a79d4f329922b4c7778dbf29d152561ce9494a5170b4c165928aaaa7554c42e540584e65012aaed1dd2ab74ebc98a555988a24b02aabd1030f45552e75e954aaaab1ddc9bb55538eb24e22664c071019932ae42b91351f3e00e416a81f31bab04fc659934d029605341cf8dd51cbe32ac66455519046184c9c552a390464a8c6bd8daaa1832a8c55590c129e5553e8ee8da8aa9b07cc0d3925eaa9743cc93d5549901e2044783554797462ebaaa2ca7d02e629faaa1cf8729c651247d48b65219155066da927aaa7f1d049eb88db206d422e93d92a2a7c34f840e091fea8ff122ca3f523994ae431c91c919b29cb539453e4f2d81e20e646528f2c9c7729f4a328a7ea46b2e4c91a4e419cae3d229a1c63719f64d0a948ccf125214d9667d856526c94b3667a8cf925994a8663c8c77254141f683e8e40a0ff41f483f4df59bea41fa757ceaf1c75390e7578e42a887510c845553da8862e5aa23d4431729378e6f19446a1334264a234e4995d63922a22ca8928893ce61aa8f38a85f50bc42952478d8a491a9c3ce03270d3e0e7c1885eaa0b541442d54a7a94e217a821c77920855296a52885aa8a7514c4295497a92e217a752c09f1d494ff60c793fca883510442953c98c724f2264ac7df192954ee1ac8857271a180c7585391a7222162a9cc77d07760d0a97ccd0325f14cbe997885eaa6f3c8c12855359e46190297bc77b25ed3a360478e8ca87f50fc42d4e699cd2214a9e3c639278d501ea03885ca75f02349d75243861a490a885c55f0ef6139c8854e159e0a385270cc0f31c31386e6fb8e1aa72f4e5c8b35433823e50caa99c7bf0faa3a72a50cf7b294221a2a98c56108d6174c754515988364562a97c3991f1939164298f1921fa115c73454b380d252ca91cd2391c8948d65d78b9f2469472e8e58852aa5b172c2e18ecaaa57482c75451ef9046174c8f74fa58ba615442e051cba3963e92a94cad3218939ae73590fd08ae1b927c4c0f3035547ae8f58f88a4cf499c42955279a2636aaa92c1eb030e077a8cfc399233d548e5fa8beb1e2a45a2a90c705206d547e77790c0aa3b383c790531da63a214aa8dd5171e41546637c86f72715545e37686f1271547be27491ee9ad735ac4355515807604f28bfd44322fe4bf28ccc64b2331544e0a1887d0281544638a886aaa1f37dc8b55347a68e5112a24cb7b289154367dd8ad2a5674acc1614ffb845e3feaa85c9fd01ba27eaa84c2e129ad541e40985fb23ad54162fe871127ad4a4667b9290a8670274a19528ba51636b2a81d4a921d9347610381e2a95b27ec06f94ac9a4f349c68e8fc2aa0336f46f2542796de509a856d0ad217553fe2039460a9fb01dc2c154fb9a0e34046829222a82b079c0f152f78aa64bdaa73c9d514ae539c7778dbf282951365ba8b7727325132691cd23207553e61cf8e90a9bf295c42a8a6b2362537a715cf2b1c5553de5b494e2a9eb07f48c881e2a9e7459c7768ad2a9e32ea45d582cb05a221a2a77c85916c63ea4a13542180725082a0bd41710bd53b65748e48a1eb536487a9474a87b485c15d51b985a646e2796c2f91e5a50f2915c3a51b52395c91552b3a2d6325c95954eb950e5112a74d1a92529539e4ea885314ae3bbc96c918f1ee1535e15594d6a13f01b416982baa46b4bf45d69281246a427aa72cfaf14fd4fae15593eaa9c72de4a2454e180724a32831c46720c5403642e874124f63832938d2712019537e7178eeea9bb062c0c68da8a9b727ac71952f3a1c64bcc9a6538f807600e47fa514b8c061d048a588130ade4e3c9eb4f239e462172948c85d091a4a4273fc0911cfd53665d48bab28ea0b44165928aa9af01c415c54d589c21f44267858920314c965b690811dae2d4c5ce8b5726d22da45d48bab20de1c5c9928b74a9a743149b4532596da420476b8b5310ae2e745ab936916d246bc992906ea5072e747b3926116fa4234a2192e1172a426c5d09282a9a306b444b81aea97f03a4a5f54cf9dde2ab2a66cccb1e35532e77790c29adf1f2c6b790fca993459c5698eef243248f2a63cba9175646bc8dcc717237153165bc94491725530e68f91aaa98343f43e154bf83d6046495c54bd90b2089c1468e92a977518ca5ccdbf252952de53e8a7f247a36eca32542796d241ba8b3caad25614a0e94191669b8b4a046158dc4a343468442a52b1956a4ac455e94269e9f0b0c15f82271e9d52d65728f88a967018480b54b184560ae2a57c857006e0a4c7d24dc597ee300c71c8dc4a95b038443454ab80ea3f4a7fecffd10ad52a61159030a28f214c2e39146a94f0e7c1ca8f489ff7) (q (ReplayFast.packedGroup 6 0x215453490a91c5e03dca2294e7155643045618fab1c9241fc9958b6d21023b5c2e992830b7a07aca2d50a994ae38fc84c8aa3155e2ad4560907520f64f7485f8b5302a629a4717944529ce469c86090c320fe39249959324a93b215c1208859067209141238e671cae36cca4e8fa122423474ab9549d9a3a215297bc857076e4e92655c18b19554fae0c692bb2aef069cabb4cab81d24aecabbc1a102794c9699293352aed422e764882509d24e2a6bdd175208634642498745076e215c79b8359067a049472b9413223e3e846d48db32ae620d4810557390aa3b2489488250ba637a42748d1f0842440c90591a09c633cfc4038f8caad73f6c41a8e589a330edc6f3812111265492687cf29274945d68ba885ca877206ca1d5175a2ea343c3be8d1910264ddc1db917506220c4cab54e439c8638c2687cd0f10b9398627495509a1f343c730885510ae3c8c4298d1922ea55cc9c18d7b21160cdc1898cab1c1a4fac2de92f6a7d7502c6d994a31e5132ae1b98857226a0b5c1ac809f1956528c72b4e619a3245d468788532ae635ecaa58f232706204c31e863b27ce3af4a0591971cc2422e4628fa1211535ee6878f2310a6215c1ac8f9f007235ec8ba833706260c4442c827304ea09c49f58d0f10b20dd48ba88c51a3255cc42a8ebd1e4635ec42b835910a63e7c13a8273066e00e4146949d1f42215427490a90a1a4a8a9f5c3a927d64a62687cd7b2ae645d419b83131a32204c791885706b20edc22d85c71a1e00e489a8f9f1d9a02ac05791d724be04fc2fd80f3280a216431e93e70ae2553475f8e5723b6053442a8ebd281615dc6fd4d0faae63464791885706b21d1424994310b8e116c8ba88c50efa204c7d085511a1e51b48ce4d0f90b20dd468788549cd7204c3e890fd1cd61e4c6a38f5a9af745d419b83130622215c1ac83b71af621549468fa122ea1df44628d7b10aa0dd442c946d1a3255cc1b98551066e0c4c4098f2310ae0d641db845b0b8e124c3a2919d286200e489a8ecd05ae02bc16a925f027e05349a690db072a0e7c0cd8e40a51b214c01c8f2b251a052c8bb519da2ca15c426784cb1b5e4c8ca05546da8da53ea9dfc45b22ca07ac9df8570a117422caa88d5525ed35ee68c95730aa245d446288131e463af42e984e91af645d427485d31a32154419b83130622204c791885706b23e8422d87451a1e00e48eb8e53233a17ec85c4d7b90a64e0c8ce8e6109d23e84a988823211635ec42c912106ea42a2730cf2310ae0d647cf803909d2174c19b831306221df47d081f11e564ec49468cb301e6398485c90f31aee21649a2827304e23dbc72b92b2a1734a340a79465208a3f0c8908f051b664a62687c745092634642e3845b22ea23142748ebd0aa21df44098f2310ae0d647d09267286200f46878e1121721914a83940b29f64c8c8b28d711b5d541ea8395349ae3133c2b8557589ce502aab9c3b722ea0c4418992e71bcd55ae9738de6aa07216472b9502a15321542e984e9104637a46bd8d1524f64a8a8bac3b710ae3c8c9d2508b8c76422ca054d199a3245d43be90a92ad5399641a83591fb6214c01c8def2706383424b927b22423992854c80726ee2172ab5d175066e55ac1db831306223472910d3af29463ca2992cb6d2102215c76b9325250637c4862556b876e45d419b8313062255ac0c081eb2add55ae1db8d192ad645d491090a92ae60cdc17e877d154630247d08bb716a6295c71f9099155e2ad45608a6914e64f747179445234e21545558abd29e63924995907520f641fc5b184e929f62e746158beb1e2a2fd442b8b91264a55d48d79473247a35c47778db921865322abacb6316a6217452b8e3f21322abc55a8ac110aa13a42e98a6914e641d483d8ca90c7655d4717917f16ee4e6433386651bd21f0c89085bb20c643f2abcd23d29d555de5b690811dae215c99290c521863bbc53e8a7f231e05bc941557593d638caab9c85706b23e841ba867f1c8e00cc7948db310aa174c6f4850b28162172ab8d4e9174155be9738fdca1534884ab591751a32215c7d0955109d2139c42a885d281636cca3f8f292946214a68ec18703d64b9c68e5221876e3c8c42c8c0915463464ab5917524422e743be837510aa174c85488252ada2d9466ac8571f7a2d4c52b8e3f213241d45518aaf20f60dd45348a73066e4f74717944515562b0c7d5907f210e2e4476b8b9d06b252bc61582fd17d63e8466a90c11c924cac5b68b7d288e2e848498d71175e425ca918bb725f935c60f5885509d2174c1ac8d7099ab0dd45348a5727ba38bc42b8eef2a8a50cc0c0837106c60c4c42b8f291cae01cc75f94a7072e4ffc4348cd51ff955b642c8b6514ae0dd4534833727ba38bc17e8fa12a37215427485d314d2215c1ac94af03d62e446b888571f7a2d4c52b8e3f213241d4557907b14e651145558ac318562edc8bf4d7197522eaca3a91b901de32cc68f8d27276200f42dd85a920ad429e9d78f28a2ff2ad45f594451556469c55e907f29e6421c7248ed7265642345b692e116fa45fca91522190b23e8468c956b22ea0cdc1ba885d0efa215427488231af6216442b9221224236cca3f8f291d1a214a910c85509d24f443e588231af64bd491085d3286a216479188571bd2347c8228d151b5e54d46dd84690c8616148538d711a86) (ReplayFast.packedGroup 6 0x3754865863310b218dc31c8f2310aa1d04301845708a244848818dab1b6a139469581251cae52a4854955521d947d65f58a571c7e426453993dd1c5e51145588aab15863eac83a907b1c9241f45b290c3218a4cb45b6908123ea3b5ca238ba121264b84a9192fd175e43348d7947327a248f46eb531b83d606aa8e6c4570c6e18e43a08efd2537215427485d308a244846d5936d1a3e131c87e8daf29221f0aa1cc85509d2174c42992e728724a6c8e6931b28823cd42d484b3234243f48dc882528b21f0a971c85509d2174c8908dab26da347c3c89451898e51446d7537d9a9634fc831939e995732ac0c08cd4a7a32d9442c8b592a862da45a88fbd29c5543e3be863310b218dc31c885521f2115c22891211b56543c42a86370c7211446d584e522424f443c88efd2009543e170885509ca3cfc3be8efd0ba64db468f904503d603cc3c891ab028606ac3e188251f5e0e14a8750a990aa3bf485485d31d92347c41291a09bab061c89a4d2ba29a0cf49c683590f4243f42038ff71a4234ac8234ecdaa62440c655c63710aa54c477e85d309d2208c8908caaaa4b0edc0908de711265492935c3a924d540c66d5910309961e6266ec1211bce224ca9251359e7e201c95d52f7a7f636ba68cc8571a320ce497b803906b2437c89a524790ba4e04923513590ae4ebc733554fa242553c6d55175a7fa2ad268cd2f710ba215c01c8d1922ea0d6489a8f9f27060b5416b8f0f05ca33743ac903106220c4c19b92871d9a0dcca518f291cae01c46ea937d25c53b368ba8cdd2062410c19b831306224bdc68c885d2706215c1ac8ecd10263e8442a954b1d7a4fdc6d88dab27ce114c8cb8e5310ae00e42e984e921714fde9d78f28a0634bdc68c885d076e40c2aa7c4210ba637a2664c08d1991337697b8d1922ea21749c18f0f05ca215c1ac8f9f19ba44d416b83b710b20dc413882752a9e4bdc42e8ecd10b20dac68c837510aa3af442b83591f3e0a3413a917527063c3c172913500723e841db93f724e220d4877950306220c4c19b92871db202a4a4f550390ae0d6419e8f37024a540aaa7d3a506220c4c19b954f011a535c038839f24b943be8f7882309d21bd49c553f78932125c93d91030bf6496a766d2f710ae0d6401c8ecd0672437c9d78e669d9b295c76689d727ba42fc71f909920ea2a8c557907b25ee07cc42b80391a3245d4604835916a60edc9c18b91176e3c3c9fb92f710ae0d647cf8ecd03e600e41db90ef06220c4c19b928719664b5a877d3a510ad4fde42c8b630eb227ac9fb91df275e4b64a2290c1155a2b0c7d5907f1c924cac5b690811dae43bc5fa8f15208640c4188831305fa0cdc794928717d641546598db12946476c42a8f0528ce4a0c6158ead1cc940c642b93af21de0d647d0833d1e6e504c09288551cae36a48188df72116201caaa50ef86b2231419e8f37024a395c8778da89d9b215c97b803906b23b3419c90df275e399a766c7451a32124c52b8e3f213241d45518aaf20f64bdc0f98857007245d4604835916a60edc7cf92711d9a2e445db883518563f5c6bd82fd066e41546598c971ece215c1ac8f9f00720cdc0f98cb306263b347b78e4d1e52063472b91789ecf21645b1939b173a27aca3a93af1c663ca485f94a3201621545348f051c5e519ca228f6715562b0c723917e9af70edc42b91751a32124c97b803906b249c441a8fd71f420cf479b9413024a21546bd9135015a3b3442b83591f3e07cca4d8371295e0a3498a8e57031a529c8bc93e11e6135ee42c8d7b1cae513c8454f319e6236b27ebc359118a0cf479b812522254bde97b885ca2cb15448b28570aadb131c80252f7a5ee0cd44298d19092655b42e3885706b23f5c3a29267007a50c440988c5066e1df47d0855128da4efa7ebd2f7066e215c4298d1909261d14ab69267007a0d6482a8fa10efa23142e383351fae50c42a8885906ea21542748e6b2152116c8e59175076e3c3c8108d95106620bc98e9357104a335c6d88e11215a105266bc27304e20dc419a831310ae0d647948e57031a3d24a5392b3072e05b466b4e6b9cd64f42ab6d2f72ada0edc723c181066e0c4c1888cd583d655baab6d56d10ae0d6468c92f70efa23148548cd50066391c5b18337156a527417e8beb06260c4460483b7176e27ac68e8c2b14ae38fc84c8aa3155e2b0483a907b1e2a2fd49ee90bf16a621545348e2f288a539c8d390c3218241fc724932b17224c92a32d06328c942a6403937699ab45d468c88530e8a4bdc3be88c52ada410c7948493062636cc19b83111f420edc78790210eba20bc68e88552242174c2748de91a3e380c3408d6f0f855276ab688530e8a34642499175273555b642987451a32124c8ba956d106a4082ab6d2f71a3255b442c92f7118a34648ba949caadb0cd442c8b65118a30241db956d07523352ab6c3b7173a2a8c19a88c5181255b2655cd1f234152761ba885510a61d147d084e92a323c3a97bc8530e8a346424991751812215c1ac83b725ee0ce48108835293a499c01e8cab007a0d649f58e66a93b214c249874510ae408441a8c2b0482216478789eb0eb22d8c5db8339048e295c9ee90bf06b22d4c7d08e3f213241d45518aaf20f65274889832328e152765fa8f152086527463d818b01d251c49748beb172242a40a494bea153))) (q (q (ReplayFast.packedGroup 6 0x180c96e836b1a3221641db87412a4a18cc66e93891fae3e8442a95530eae0da41b088c503e6180c04f8499092e237c91788c5030e44d2917d279283e44248c9922f1c2e118c85290ab205e469486a8563100a3f3440a8187232607cc79691b91b7e52446c78f7326a24e7c07993eca3731c6416982cd237236b434d80ef279632e28d2c09f0c0649e43a0863319ba21542e981f3030e16dc2dd92bb292a46941cb8e711ef63a2296ece0d106a3b240c382a9257644d4a4a839724f23dec191929b25ba396294dc11d28b950be5a8932b16da41bc5b48b57218a37c47db87d9248132e665c813aa7db50640d94e89a79640527ebc36b10b20edc68c87412a4a18cc66e9389275e21542e988c503e6180c7ed8835030e44d48849193093a54ec7eb90291ce219c426e85bd1d113f5e7eb833921b9428688192511b55546687e935128a343f42729450aad71e443e1557390aa4484ab94fcda71a0d641a987a10f32358c9205255a71a3fd2a90c4572a41375640395549d9b18e47668854aa4b214c68c943f2a4a214c68c8dd524aa20d441788330e823c3c24988550c063e841db8fcd2ad6546487d90a10efa0cd419b832f27da40dc42a85d309d250bc94d50a1a1f60604894913521420aa4884845122424f246d58db519a95466a9288531a32375492a88352ad606047e688330e823c3c7d083b72a320cdc189831103023352a8cc85509d254642e98859226a39b43bc94269cdb1d04301913523264424a0f885509d239b4a4887cf0f8535be301904d226a507c884845121420cf4a2a910323994286092811d20d53f2642a84e91a3e4114ab38daea85f214c42a8d491e6a50bc20785c30b4e41547e48547208955ae7e6952510a634646ea9255105e20cc3a08f0f092621547d085d309d255ac3be8335066e0cbc85090fb27da4a6c7908d491a9634fca1785a30b05428668c87412a4a214c6ea92551f9a55ac3be82fd1f423c3c85081871baa3f3468c87412a4a214c2498bb724aa3c3c1728833105e3e846b7956b0efa0c441898335066e0cbc17e91ab259a203c42c8a6914ae4f7471788551c7e29cca228aa315562ad455e94f3173a30241db8b911dd61b5c7c488252642395c6c8874110a6124c6b78b9d10aa174c55a8835185620bc41982e514d2295c4ea93dd1c5e27ac85d94e70ec2428c8fa8fab0e3216cc15794389dd72e445348a5713aa4f7471788551c7e29cca228aa315562ad455e94f3106a30ac417883310a63bac22b89eb154621542e985bd1f5546ae42c885510a634643018fa123563e2441293211cae40dc6d8920b26fa4b8c6f08077287142863a08853092635bc4198603283e44248c984511b22215427485d321761d843b38765214242c4857902f215233ec67a91011c2a16cc2bc85830f524d446b08e189c8b214ca968e44a537214c9f6885509d2174c86385a722423bfc7349441080e3c6482a92230f861a04a3350c790aa13a486353ed90aa13a42e9845708a24484863d1251a3e1a04a604e159bd2347c70a50a988a2215427485d3224242a468f904519e643f49a88d5f1c3147d6681919b1ee247d27d5ca6914ae4f7471788551c763bbc2748d1f208a4a546d791f50a7627f478089faa873216402594389f13215427485d310a63e849ab8f191e6a50bc20385a30b4e46828d5cf3f10aa13a42e990f908ae11448908d1f235620949908e571b62482c6d581eb1f124012ab5ca571c7e29a453989d527ba38bca228aa31556215455a8abd29e63e8468c87412a4a214c2498dd51e1e49547e68d6f173a2edc6048603076e55ac4f594e721864e545b18fab030e44d27d5c18714ae38fc84c8a6914e64f74717944515622a8c5558ac31f5641d483d8e4920fa3ea484390fb1e2a2fd441a8c2b10aa1d04301907717d62e4488491931dae1144863912127da4f24881929aaad7215427485d31f421d0442984931ade20d441788330c06216445c956b283e44248c994271b6e4b343bc8e6d031a062c6d48125229a3c24695938d06b2169ca8787a0a153482c94d4cab9cae4494340908aa72b21542e988b90ce61a1c892911f272a52a69c6902aaa1f45447224e6d90aa13a495d9077239a39b468f904521fa36bc6af9350a39b4e341ac8c950fa24ea2a13c85910aa174c301941f2212364422891211bd2347c85d8767216242cc70a8db128aa3c2408e8e572116360c70d5455a71a0d647b5556b830e44d2a49c779292535be42988552a62174c41184e92716183430886f522423aa42bd8d1f208a482c2d18d65080235046d74fcd9a321d04429952509260dac42c8edb1baa495441a88c5076e0e9476482a90556215441788331e1e0b943018fa10ba6061c89a92bb22123b948c98451064243ec274909f22423f348228d1f1b6a1dec2af8d6f1f5e55ac80281eb192a0494a2a535b823a4d6a86ece6704b64372863ca571c7e42645348a7327ba38bca228ab115462aac5618fab1c922154a5a90c7265a2d64a134dd590a63464a1f8d190c6621641b5952510a6180c7d083b71baa4734197833706260c44319885906d6214c7d0950f295232ac0c08cd4995718cc42c877d06220c4c65582e10c6e18e47918853092621543a08efd26fa4b8c6d9934b1e5201dc0259438a953214ca8787410c0640da8e6d0cb0efa47326eac8530c06) (ReplayFast.packedGroup 6 0x61c42a84e90ba644848228d1f185646848c288251abe4fa47888b9122fe3af455153a79e224e9c7d351b985fa4bfa96ed2dd076e337496e4f2d90aa13a468f922f8af248bc2c051a58122471a96ed2e925ba217a855c8570c6619b481550a5a8a63762909d065032a065cabc4eab903a21542748eab2426347c917cd3d29b54b7635e885caa5714346ec885c9d87466c6b2d21929c945668ac83b7118a4564974885d074a1af47a18ec8a2b34ba442f86bd10b955c6ab88baea46b2faca238ba121224b8491a54b9a34e52e48d494eaaaf3399c9d254b995ae52e4abc508990be155c84454939e4618cc9028856aa2b07cc3c480f12a2a3ac28cbc7810efe49ea974d2e91a32217c1dd881d1e754ba668c885f25d2158c90e54db8f8a36148aa8daea5d33464090921d031207ac99851cd90be158c90e533fa3224cfa725c1eb23224cc2abccad7234e4864abc50d5a1aa3f92757ceaf1c95424e03680cc991b39cc9bb4ea590ba1d14752939aa85f15147e14ecd9ce23b328abc5d30aa2455aa79cf23067941a68349110a95b52b44fe54a99f7643129b3c42126cd43ee88e833c9faf464c9208ee49a33346442e528b859a4a2aab5cab513aa4f747178eef2186214c862956b23d534661db8d191ade3f5a7c2cbad1f0941a60748149028535be0c395638122558a9f8c7d90f961e8268cc8531a323f5c1ba88590c66046c3a083b727e23a94810900705ca0ea4429837510b218cc0c08cdd106a35bc188811b062634726b7c0751ade41a47e9906aa7e3214c68c8fd7076e50fc9f84fd399223f4a834c0e920d14ac60cd8199228d4fc61b6874110a60dd442c863319ba37546158fdb105e4e243ae875705ca554c5ce84932362295c9ee90bf29d62a8c5558e3f21322ac455a8ac1234e2edc83a907b18123c547d48bf516c6180c7d08b9127e2537c95890c31c9241f48438ed7195643ec6d9856108a2418c8659037226a52a40c58e6729e650bc63c8beb28561e343ca882522a2518287dcb9106ea2d8c42c8fa92362295c9ee90bf29d638fc84c8ab1156a2b048d3907520f62a8c555874110a618cc66e938905ca1d747ed882f27e2537c9588e4920fa421c76b90c306da375461587572aa62e742498bb718123c5487d8bf50236180c646818722693236a0f9109232643e4a548331191a0aa4a7994710316052483b905517d6096ca174c8d866230ac5ce8cdd10a60db41ba8b6310b2046c3018fa11d9220946468dab0802424c0c6928ea127424c733825b28e2052482a50939e2a3ea45fa942f1d6240a45f5869b0f125182655c11b06220c4c68e556b9be23dc2a79c11b1a393236429877b09ce51847708407267354b499c54a99812046c19e941306a62faca1753f190a63374249837510b243ec319811b0e82180c0a7815302ae0564a928db30ac211449a590cb00ee203c06380c527e252a41978c8d1e5152a608d9471295132366469054a7e3214c34c8e9d1e024e562e18e6ea953046ca5483311cce3ed482a54a982360cf4a0994a8aa4b13a43a091212792440c6d5920b200a07ac0798143028a103ca9d4fd79fae4ff4a925465a65a2db2863c03520a95406a8093729d9b107c72a515789ba16248ab554b86263ca4812ce572511553eaa78854a2bb1c148ae517190b239c48b8841f20494f3e9e7857a9faf3f5c42a84e92a4a07cc68c8fa12a96174c766877d06220c4c19a8337065e431c87d94fb250e4ebc7948db1005e402c9058def027e3c148c28fc3092e5192863c337066a0c4418991dd10b13b36766954b1a324e24a928fa11fae0edc301874121f62edc8638e0d030e3e8430187411722295c71f8a6914e627ac7198e2f288a2ad484c8ab11582469c83a907b10aa39849d791df0c664e545b18b9d1f52375461585d3181213a40f99077226a2faca0f910923264fc455e94f31c9241f48438ed72ad632ac19c90dd16a24cac5b68b7d288e2e8484992e12a4616f497e9045175e4d049de9474aabb3b2c43587d90f3946168909184a3bb47749d78da8aad74e341ac902b24824e8c3388f40995721542e9833d223e049408e8caaa18f21542e984e90932125c93d920b220644849b68e81218e1a04ab591929d9b216445c8b651fae552c5db95251a321d047d083b71d9a375424c8497220655746da811d031649ec7849135257618dca0f91cd22113b367668b9d25d22e745b288591baa21542e98a690c7218dc77e94daa5d340846ea88550ba607cc53487410c064ebcaae8c77023a062c074927f25d23c2489a92bb271a507c88491cd271e3fd49d493a30ef205147a091e11a1216cca6dcb911856302427481f3156a295c71f8a730e82180c84c9075275e55746da8c77023a062c074927f203a36ac9748f09226a2d4488794db232e4e3493c941f22122a8c0d98e2f274634b45578cb10b0641ec5608d6126e649848bf4ecd90aa174c27487411d9a208ca498f0f271614348ac86f50c1a1b9c822857b1e423594761555da75e4c54092955ca92721542e984e90e823b344118f0f29264e2c37a952aaa970edc66e529b91ba160a7ebcd1910aa0dac42c83b70e8233747eb910f25362154aa58cdca537383441a818706d6216466e88c506463af487d929b1b5636c472c4fd786d6346442c83b70e82549466e8fd7074a0da41b088c503e6)) (q (ReplayFast.packedGroup 6 0x1d049cb8cbf20bf3fb414586330d3a40aaa8ac06520294bfe24c8497214153ce26687d10f39452679182412291412642b8efb22914dee7928ef0a69301949a450ab9bee42ac7f65577874621a2a20c8570fba442c9eac857120e1afc6ec8efb1bd553fe0c083a91d21548e995906e9b970e8c6e55273823649ca7c6c18b031a3f629f5c8570e8244ec95d90771e7e4f5c8848fd7099a4e8aa6cc7411df6401a7c7c3591f1d526e1aa949aa7730ea49dc4dc990ba1af46ea5177876e02448bb4ccd998e33341454df18fc20d12958ccc7199a389a9cbc37524360cec655c1271b5145de094820722ed549635e885ca68b20e442e50eb9fc6244c7f0539990be1ddc7a5508396c62164843908316ea2ddc9cc8b6d0d424cac94a8fe595a63922a0cc59926fe506269bcd3726763f92a7cc39529f14da63e388e70f854ba620e8e54a39b44849b34fe59a6e3f941db91ccaabf4cacaaf54ef96da53ba837cb6d21023b5c5ab8b6920de4ba49b48b7516ee36f43578f10a5d32db48408ed716ae4da45b491af1bca41ba8b2ccff099e4592a77cb9d29dd5596429848f2ac934de69b8fe525d23464875835910ae180c9c6832f1e860dd442c836d1f42217435e86bf120e18cc764902b22a2209434b8d6f10a651542498dd92206139ca3b93450cd245b441788331c8941a679f8f48a1d74ba444f90eb1a6e41a418883131a3941a644f8857067a091444f81eb030e41a468e50eba5d20dd442c885d0c6634dc68c86b5173a1af448386bf0d762edc8758f431fca2ad46b7885309264f74a9294df19560dd442c8fa916c646c452b93dd217e53ac71f909915622b048d3907520f64e5c724907d210e214c6048c2b06da3c545f58bf5113e3e84764833d256220946f88a571c7e426483a91b1217e53ac558907b06ea21647d48c2b17d62d8c1b9889f06da096c12c90551b92053c0b1814929b2537ca3893971cce39240c693eb20fa3e3455190871722430c76b908d25c2548c97e8baf1742511c5be8b6d265a431456481eb29fd37c65518b511be2430c99590c527a954961ba8859113e5492958c8532562171c22d8f8d288255daa7fc19d02794f565b694eeaa4b053ca924df18c0637c48cd8e7127aa40a488194fea1d734dc17e83991a323d0c974889f10ba1af47c690eb031a4dec69b8d1910ba1aec7d08fe525d20db41cc82fd01e20c6c3e98f430d7a4124412947724f637647c6818d031243ac483837510b2227ca79860325fe439c301885d120e1aec07881f32a2a050c09e87c728d61f140b5803b1f6a4e3c33484e70d3219ac73887db0f2a376493d8e291ba216bc2d3883320be15fc69f8d3b1b8e370474e52ff90a6100497f90291fea1a6c3c494610f8e3504334866b280e169c9e3537ba5fe215aa3bc77b09ce1f12852c8530e9e429269bc85f1a6e1af442e4d3790be20747f2856323813d8e20390389fcb3f941db8fe525d204640c381eb26613f967f2885c9bd32df4a214fe5a5d2217c35e82071fc955ce42f82f9074a3a4296ecfa916a553be42c885716a23ea45ab8b7d288653ba7f2cd19243a217c0c488070eee3f941dd8f90a5d34ba499d92dd10b94cee1db933b10bd4b7642a87ef25ba174cab98de91ec64ba42b1885f1e86157c69b86bb120e49ec6ec954f1b62342468a8859117206242d2812128ee0c441898f2923ba4b9c9bd9288a8ef04849bc8f0910ae4e34a3b53cda71a0d64981d3031fe955ce42a8f6325ba4ba42af850d1bb2217296ec85d25d21af466e885ea7b34f6442c51598c06198a7b1cf6310b93aae3bb8eaaa29b0bf48a64ecd9d9a21627d3c0f321793d8e97486bd10be0edc7b18fa710aa456427487ef25ba174c97486bf0d7644848228d1f1bd21af442f89070d82553c210957306b244843f784e90efa0cdc9b680f31abe51b4911925f10a6124c22b93cd1d424e7aab9c3b72ae53d8e42c836306e23e9c5b2885522b21fbc96e92e90d821af435a8f630482302442a84e90ba61afc35d9121208a347c42f8b9d14d2295c09081eb030e4de4a4f94a70efa4f7455191a11c5e205c41088252a363d243018f3f072e4fc49d880f3034646146d8928f1e514ec609083592762050c42981730a82124c4348dc310d620bc2e585c0a73f34ec9cf525f83e6497aa4fc24106b221542e986bf0d7644846f48f051a3e1af442f86b5120e1b042748121274a1df475e91a124f637644128db11a123ca4933807105c200e40f88ccb293e33227d3d2e90d7a217c1db8c091f4e4ba496e915910ae302442a87ef0ba61afc35d91211bd21af442f890702424f643018d8f0efa440c7848d151a1249526c7cbb710ae180c35a86c10d7a217c0c394a7024222e41b1837116a2215427487ef0ba61afc35d91211a3e37a46158b9d120e295c71f8a6914e62ad484c9075234220947648f4917220cbc188831327ba38bca228ab1158241ec6c78b65072e061c0f592e723ba078c42981fd09264b6c434945722fe2a8c0d391469ec7217c17e914d20ee3d8c0c6911c9b1f0c4c18888b91e0a09f413d867f0cee535c7da92e720163ca27d3d2e90d7a217c1db915925d24b7452b8e3f213241d45348a7310aa1fbc35f86bb224221644f58e331c5e5114558907b156a2b0442b8fa90ba637a4210954f16c62d4435e86b5173a1b048818bb710be) (ReplayFast.packedGroup 6 0x387453994eb1c5e3bbc8608aa31b9e47aca1690c4a3cf0d648f35269a45252629ccd3990482217442b9269262a1df474282fd22954c56934885d262a37c49cc885d0482215c93487411e464c5466f9021092e126464693990482215c98a926910ba1d047918cdf204233348c185f70932125c125824d1b925374aad94f301da41dc1cc83330636204c3e984d10fba555a6f8c85f0d7a37c2646c80d1919337e9cc885d0d7e1aec88b86bd0d82090442b931524d233342e2824b049a0dd42a89183025217041db8ddb2616082c8258f3f19be02449d58dcb26c6035406b91bd0685460e170885d009a027c93d91831b6a410a993d1810d4e37ca934d39904824c54934885d1f62215c30187dd22164f527a5c8570fba4c0a934d31524d21df47a5939910ba124c429824d275e3ca2934c85d1baa49a2a79d39910ba12641208857262a53cc993504380e23f62934d39910ba013424988530932027c12088570e82092c1268f231b920dd442f94dd24d24ab417294f3073241dcaad833307660ec46da80ed24f64bfc2fd831b1e1a410c6fb918d19c23d647ff54f3a7323724126885d0932124c4299269255a0b9412594dd009a125c12088570e823c8c1ba91030c061f748a994f3231a19ccaad8db5024e49ec97f92cd1bee36bc7ff8dbb248a46fa913c0d11cbe46fc1148ffea4d337646da955aa7334e6498a92690efa3d2a934d26906ea0d4c91354ff9e861af4a7f555990ba14242838dd92ab146fe14f91bea73349a417e9398aaa71ad4aa9555990ba214caac8e9aa7330edc8a154018c025002934d269262a4e62934c3b724d14dee146937aa4d30dd493992689bab1af46ea50ab9dae4232910c85d0d6a3f6a9f5c6bd20b5526e1d8949aa58313243bd87989d9f0b946e8539798f631fc9cb53e1851a0a4c9f0526985c2215c93488530e9e1f74301840b1d623fdc76786af0d52172477f93152582215c429874f0b92102c77f87dd0c0621746f58e9b2206115c3688ec0a58321749608e9b0a0e13243bd8457290e14729cbc313272d49a698a9399076e49a28aad3531b5135a66b4929b22a949a698a885d24d2215c3ee885d0e82180c6f58375009a4fac3be831106264a1ca2094f305c24ebc91090ab1e5232ac319900b1de241cc7fb8f2522163bf497f9063214149a68a1877d265d4fae026885710ba1d04301837505c24ebc9f5822b272d4c9e42f86031ec24c9c93487770f524d0c7564dff899a1f447ab531590ba20d442f9315062637fc79182411fb24b949d788529bff4d141ba8dff025238b26ffcdff228a0dd49a29272a28b2174391872d106a217c98a82fd22160c4c188877d11be0dd442b86031dfa18cc77d94f31b66418c7948cab009a3bc47928ff720e6102c8058f2b10a537fe42e883510be4c549a283751bfe1c7c026927324430c4c18892e52606214c83993af250e3ca4655900a9bff21746ff8f0f0e8220d442f931510ae1d1491088529bff21749a2837524e6510642b860328814f867b493e0a62b217441a885f268a372498a9077268a0dd46ff885d106a217c9a287410c061f748a28f2304823e3489a910b27aa49447729109099a4e8a8a2d34506ea45126ffc8570482451298ac18d1f1a062c90d9314a6f7089c7f75251a7aa3f5a927c6b5101e1c0ca0f52c5a37614b2956c85d1e4609049568f0ea2a7454c42b52e590ae1d3c9728856a297204c9b14ec1a1fa1e7ca348ec09d0b217c2ae88351d094d8e3ee93629be3217c2ae8cc3901a43aa9a4cf1b269236b265fc74f08163ac286ac85f100e43526e4cdc92732372442f883510b94c5e42f8563262d4c6642f855d26314a7642f86b72539359e26687971ace14726f5c8570c7237aa8aec6b522b93a2e1068e8a999b214c22d8e9aa9473bec9204dc99b92528c17e8ccd1f1a0edc83b4ccda9460e6417e8dc906ea3334459821f076e4aec1a3812b29b9333666694a31b92215c3a783b705c20e6417e804d2576063465f885c999b45dc4294cab825632aa9f5c8571fda0a2c319869d231932fe89d8375068a4e5c9c68cbf20bd46368c688569ed307240e28daca9473724a518f43055621747b48f23048209347c688571e521f741db93ea9ed30edc1ba927310ba013489d837510ae1f743a08f6906ea44ec02694a310ba215c3ee82e10e82417c15a8ccd05563d0c6618df10efa0c4c1c283831e52452c943812b20164b1405380a5249d45267948346a92b0c24a4a54a3876e528aa50d1b129d53d660268f59053652827b4c8531d363da47b5840b08ae11447788ff7220653cc792505fa0be215a824cc091c71528e89d94a3062641241208fd910ba215c3a09149275e214a824c37524e6412288dd11b1e32115c96a5049a94621743be913b10ae1f74a7990492276528c3be88570fba53cc1898cc5009a0dd442e92870e82510417093af215636a49288db10256402c885920b20e649ec6d590631d624dec7fb504990a617243a7840b1fee3bfc24990491a8234a42648dff1b5d528e89d94a3228609048a492ad10b9528e6e4913b10ba528c79182411f1a215c3ee93eb22164f52a51c85310ba3724764804d06ea0e7c1d182e1275e37c4a518d3b197e0adc1598da924ee049c0ff8f39068d37062bd88ef0af934ee170804d06ea0a2c12e83449be30dd46f8913b10ae))))) (q (q (q (ReplayFast.packedGroup 6 0x12a473452558cde495295cc8532572102c6d3885d0c66214c3a7915921e6180c24993ab0b923a6c7428d41222e39c46b38dff1e7e1b443be8fdb268a4aea95cc77b0efa1a5c42991b910ba124c34d8d6d105e39149a290f30c061a649d5885f0c661d3c95c82ab05523d0c88e8f0f0cde365c42e86330e9e4eac42f8f431e1e19c415482ab0efa180c0c091350f2e49d4865919308a239c48818d5f1b6243fc9544d979b2e33c47b5954f2ab2504a6cbcdab241611448319109206e39c4869878b101e138480c8e9d1b2e4e5295cc77b0efa21746b6934521e6180c42993ab0c66124c3a792b910ba18cc42993ab26ce3daca2a88550236504c89490f6a57336ac6ec856126963c3c337866910be119c73884e1246a3b22aacd5591f2948d641283a5271543de1a1955984ae34da6b6c85d0c061a5c34d88532372554c9d5885f0c66124c5db93dd1c3a426483a874f1f524a447ed916d25a63fcc17286730ce227ac7228c0916c635b43be877b22064d9c89184011ed6559442a8a6b29425564551811b23622ac46e48a5729be4f346d3907b218243dc724907d210e48d40fb85c31d3a203c93a90e52572096c13192bf1a6e05240a583a900ea533291ac69b298e180c34c8b9d10a61d3c4ea8fa9214a415c6a086cd0da239c45c887971ac23b5c565923513f63c0440b8dc6a46b2a8c615885f1dde4cb45b68b7d246a538c5b48b591bae4ec455a4d6d8d2e214c8dc885d09261a6c7f98e451fb6180c34c86331b3a33243d0880f0da23a7473490a51ada353c6a885c0a7630edc72e51b990ba124c419875d22d933262e185cb0d2e180ca968cc91d39369e42993ab030e217a985c85f07320bf496981872615501e879885309261d3c7428d41280e36aa6cec60310a61d3c6ce87991eae20447228da72ab954ee40787cd26a1557642e955d1e0e20cc80f4d7390ba43cc42984930fb21f6c3a78e851d1e415c6a08ff51b5643f426384db280e406440786d11ae63c1c7874f4b9e9618cc42e4f4b876e04ac429874f1e9654ec19e8343191e324482a814b1f5b07ac7d64f4b8c060edc0958c7718ea214c3a785c90fba3d2c742866323724ec46ff8e7108ae3a3c42e521b849a486a92ac6690f853fce3a788110fb6172c7f94d8f86da0c241a154079ce243f4a034cc9901e1e829d8cdb122053ba6186833aa05b216c772902d1dd13fc642b8ff1205555de1cf9576aa5f54bc42f551b9a9634fc2bd4d698c6a448a9f2c313070e0c441db93e510ba1af4403877d26ed38de78282030189378e6f18a7d213238fc52b88a314fd384e429803b1c2555a6ab488569ac745446b15227a44e21626e7cdcf1ddd4d266799348a1bb22dc86e4d1d8232347266ac17b19a953d60f294f4a0e3463483851d3a31a474a91bd2371c6d5366a6c885ca39b33c48e64ecd99fe3b329dcd3b910bd45966839164a227444c42f542d9b4e50b28fcc85d106a47e2745ce8b10a9496e3bc925aa6134c2442b4d5d9aba35a29bdd37b10b153e6a7c885ea92b525442f53678a1a4d9aa95c50b2a553e3e1208f8eaa43548442d541fa83e216a8a2cf23228946861558197012a45e294dd29b0b01493e927885aa8331674a0c5353849a4d4aa3fc6b928fd4d0e67a9342a0e741cca50549f990a320491e4c879916321c91e539f96a619445a84ea18072437a944c03b20255336a6681b8aa7f54fc42d53c7867622741a25407898e4d42882c777101244127f7c8530b92348a7fdc8591ff608bc7f753c3901e2044435511ba236214a649cf9919264f0a875d0eb10bd549e791952702363c8c1ba833aaa4f2164319941310ad35566aa95269feb193c738864b1a813fa62ae88091fd13fe601e8ff89cf7011c73d4dd3826a04cc8094ff191a63fc2650d1911f2132b66568ca10371324e7cc8c931ba549de88e8eaca9c30d64a704d3ba73243cc42c521590be20d498bc6c5262e244490a4feb90123faa7f0c8071fc14eae9d5885ca4a3049c1898f94a75720d49d551459bee19ec7f653f983ee54b49fc4e2d98fe31e472b83a905713ab69c6833c9e4b0b9480f5073a9d63f449a3524586220c4c1c38e2a9ef70d841b48f7aa4b717e492d52cd90be155c40e8e74a563215c42c92b1051a3e7a7acc7eb271533861728759057d410e87c8cb4a63703cc98d51bda75e4552863d0c71b594d8e16d8868a757217435e8fdaa5170b4494551559fb245528fbc375048247da849c0d1212539e62ea8e78aaaf046c42a52018926027c9008852a9e73e841b583750f7a139442a555b86da47da9a4c4e523093c6e0f98f1b269203bc78654ff8d7a53fc42f4e1f8752387a8b0c8570c6645826f9c3b727494f6631993d8a64f4c9c3528df2a943387442a8a6b14e652826e4caab1586469a730c7eb1cc1460e429845b0e8a39baa86c22f22d538de9ee8e1d14e653ac5568e372a1a3bba666c6bd10b93f8642f88350d7a3f82646c40b0fba147266fc83510b9554eaa9885ca05b34e469f902ca9530d3419f51878996461a6b1c7990f42358c7ae54ef96c64cb4a7753098d364c226e7cdcf295137c64f591df24753a16429874f1dfd4c562e88581285b164c86951eb85ee0db41a1501790b23ffc45c8e92a21f216c35f910ea0c3216c830901710a643e43a28f20a41307b40bd9208a5a31d0c9684eefa7ba) (q (ReplayFast.packedGroup 6 0x18f476d8d171c0e20dc7634edb9c1619d431e86c51db61b1486e8e0b0fd64e0442a82070252214c048881b1ada39f41038129012220dc7634e7d83e239f43bb8fe69db73b6c3268e289c171b143ac863d1c16456436290dd10a64e0441b81210122373404891d09b9b2154210912504163b1a705d0230e82216a6b6c18903da35b280dc4eb09d2406a8acc6c50eb24e0486e8853012218f4309881b1a2e344c0988e071db61a4c41b86470c964564309903f1c16474442a5159a2b2024423486fd1a9637340f681daa2b31ddc8ac8e709c1713a4705914e9e0f024483254718d8a437442993811cfd43763a584911db545663e887c91ab21e7288ac509222935b604f85b703c139fe90488a11cfd4c2e42e930b268a3fd442993ab10be18cc3a78d6d0c06456486e8fb520561f7ca38874f10ba18cc301934522b2437481587df1f6a3c1c08d948906853c1e3a7885d0c66180c9a2915921ba40ac3ec87df26124f6c7da90f327563c1c2e984e92416441a783c7eb10ba18cc8ac90f3268a4eac42f874f06864154783860310ba1d3c1d4818100ea4fac89a8f1f283e464c787845121fa0b948818dab26a2546426383211e253c1e2e984e92416380c8f081eb0a8204f40798f070d7e4612783c4e90ba6217441786331e1e3c1c40788170af23ddc6cf902ca8e3215408d90f1068641540a4947121da06049f5906b1e1e3244a5550ed9a6e330468e54ab85ca52aa8c2d103230945663a7840b0fba456286ed3ab10ba43741ac885f023643c41a182571a3234dc3609128a1bb215442e90f30c664eac8e687eb0ba613a490581eb21ba046c68f9106a1bb0d6442f8343067a437412b8247048a0aac8768d36a20f1fac785885f023a049472b911322523b2484588250d061a042bc8f77234634f48834d6d90a64eaca0b530b90a64eac42e8493261635b2a0bc85f05fa0edca0b4d6d90ba214c249916d0eae4eac42f91b91fe635b42038e45076e4eac42f885d1fb610046ec86332522440c770849325a63b24200840b081e2174319929122063f6c6ec849322da1aec9d5885f25a6482c6b4936d104a03cc0f5885f030e3d240908c95027935b64298ff310ba3f6c3198603092645b43ab93ab10be4b4c7fa91b90e9e40a433187df0fb21f746b69339251e214c42e8493237245b43ab8ff3267235b47fa874f0c66180c33187dd0fb21f7c81482e52756217c969955307520604894912724d61df474790f90f3603cc0f590bd273d3a3e4298e8f206a170ca88528f83d64a3c42e84931fe63f6c319929122da1d5c8dc93ab10be170c43588171ad24fe4881936710aa43c408d90f6a7f3203c42e8603092645b43ab91b9274a048412d93f8a51f3a3c0c390f90da2048494790dd1d5a1df47d34ee1904a0e942738ee09f4f3ca47d3879aaa6734dc1a14d698efa0c2477084e71bb235a434286810f8d4e7e9478f82a6734ce44294d6d90a64eac1db885e9feb214c9d5885f076e214c9d58ff5282e35b49cf93dd1c3a426483a885310ba124c3a7864f24ce2a8c557907b0d361a54a9986c12aa64eac7fa9129252a2ad45608ad720fe217c76483a517ea209435d86510fbe1a5c8dc8c2b0c662edc7d48beb28823c543ed93471c8a2aac55e8ad31c924cac84294ef239a1faca3b8dd8a9df387484c8aaf15822b5c9a38aab157a2b4c7248c0910aa537c08d90c31e124314a774ff5aa66214c6b693ab10be1df417e83090c9e214c42e84930e9e18cc34b91b90d361f6c7228ff5203e3a6474e885d0cd6501a74ec85310ba124c34b91b90d361f6c72287c311ce1f1a74cc85d0cea501e2d694070da23a3aa03c69b10a6124c2d685bd1ad2501a7fac66f0cd21f0c47387c6aa67214c42e84930e9e1a5c34d91b92756217c3198fdb1e1e20bc33786692a663fd41848e450f86239c3e34ff5aa6621744298fdb105e18cc3a78f0f1ada46e49d58ff510ba18cc429874f1e1e19c47ed84931d313fd67fa85c31d3a54ec6e39076aa77214c8dc885d1fb620bc319874f1e1e3fd42e18e9d0b42169c33886690cde124c32786970d363914407953b2142214c9d5885f1b6a3a046a68f4b22261f0a850d0a108a246627fac85d20ce193c32486990d2e1a6c319885309261d3c7fa8eff207236ac6b9885d20ce19c442991b92756217c83b94ff03124c54a158f4b10aa4aa46af93489ae735cca0384c71aea203caae553390ba18cc429874f1e1e19c47ed84931ada3a644298fdb0b5a54ca74cc5bd224554ce429874f0c9e3bfc88153158cd219bc2708825074a4c54a9954ffa756217c1cc885d29fe0ea474c93451fb535b66b688532756217c17e83b720ee4eac0c3885e9b8f214c6e387d51a0606241a993ab10be46e442e84930302138486988171dc23ddc42a811b23d64d148b6866f0cd21f226e3ce710e26205c2cd880f0f9a371a6b6c6990d2e1a5434d885323724eac42f885d0c66124c3a7860321e635b49a2882f1c8a4ae46ce8cc90f42203c74e8da708023a6c7389487098e35646d58dd908a23c3c73482e50cde19a43388f01246a1f0c954836d0612046c19d9135241650ac9a58049192249326d3c6030d2e214c8dc885d09261a6c6b6882f1c8a4ae43d08f3f199218cc34c8d9d268a4eac42f874f1d1e35046d386d11ce24aec7878d590612495274dc85308ae) (ReplayFast.packedGroup 6 0x3b6c30181d103aa44d40e99031264e55942c0945f1e55385e70b81cf2579385e2c08d3d21fa42d664a87970ef6440c6b08e191ed6490692084d71eaa42d470b4d559aaa02444294e7990ba412c42d86c1271135560488d54a1d3217c6da877b1cae3b848254f9981fe3e6409b901ca6174c2c42d4d5590ba216497d8b9d1db607540e981d1039e027c0e6809d1aaa027442c81d503a607440e7807521d24eac42d50e990be4aec83583a901fa43a40ce81b89aab3554768883510ae3e5473c95272001355642d88591aaa4aec42f8397072a3e841b98365295a54b46da84e71cae44da6aacf9510ae45b42de930a9cf30db47d0881d2716139c3bb936910ba39e441a85631d2a355431e85d12272407a89bd235209554b642e8b910e8a2faca96836d1e2a2fd47d08c2b10be2ad45db885d13aa4f7470e909920ea302442c93b70d7e3764825908b281648d453594a1226e407c81384e11562107468485ad105e20cc7fa907b15823c444f5926720ae35045a991a728462a8c6cc8daf20fe459c861869f1c923edca69552daa4e4c026aac85d106a3a5436586c90c7a44dc80f8d550e7e54b29fdc60d27f636346fe552daa5a170297dc85d25f61d6442c885b0122214c3a2947f0d6a4ecc98b81d503a6027c7528f09271a45ec42d81d1262e075489a517ba4fa0d6442b915327e63bec301840710aa3fdc271850b22f54bee42d885d0122214c3a286b527664c5c0ea81d303a2073c0e692fb260216f42d88f2328ee0cec7d0885b2286347c6ae547790b2554c9d288569abb44d493e501ba55a3b9aa25cfa106ea1efc42a860d2242512a95ec4e9257a406a654cd21204d3b1e7d88ee6a767216c9d9885910ba1d64763931703aa074c04f955310ae3e547d08ca901224bec42985bd0b6251fc3a293a127360db4a0584d92aa132a642e85b9195237429d9cec7262e07540e9809f0122026c9d9505d808a3ffa9d9c85d10a64ecc42b874b20ba3a946ae885b28fe51dc42993b310ae180c35a8f09271a16f46ac8f231fb236d492d9568a8ef41dc41194769ab30cec8a18fa1274151de7918efb06763e841b594769d4b21742d885d320ee21547919142a0bb21742dc8efd20ed3b1e763809110a548466818cff21fa49d49164ec7a62e07540e981d11d8e484479f905d1d8e3a946ac8ea5013e337c0ea92049ab3356442b505d8fa2417442b8f951f424aec488943aa0bb554c42d4cdf99be4172908cec703aa027c9088ea510ba356441a885720ba4812908cec7262e3b6c0ea81d3242233e442e4d5990ba1d647684ea583aa216c42f8ec703a62174a498ea4a4231f446818cff10361ddc908943b1ab23a5c9074cf99d8e33e476d87d1262e07540e9924710be131ca058ea510b5491e42f92471e463a9442d524790be3ab43cf877b28163a9442d4cf99d8e184c67c885d248e1d648ea8d9f09be3d628eac6c719e233dc04f885b0e8a393c8ea85b9286d367e42f8ec710aa4c5c0ea81d310ba216ca938ea49d0f41ac07e9110a7670d64784556d89b655b2763c85903aa4c5c0e98f0906b2215c42d81d5262e07443019379226a51fc98b81d503a63c249c68edb22b621747b59102a54b36ac77d92a49c0f13346465317813a026c42e8f2910be20d498b5479a8f2215aa97c7a111c61e7283bd01f12164082a10c0f128413b6e76d82ff06024b9a76dc1d503a2217476d883520ed3b6e04f81d103aa3b6c791809110b654bc4295333a2424ccaa97c85d0e8a4a4c8108f432a5d514e87c94529cf721540b38e7aa263166489855439bae550a955c03725553b6e0ea91c49c173e849e351e5861247928f6cdab23da4d9a6b6d1bf202d51c647b8fc09d17215409580491d153ff68c98ee50e1e36ba66ec3b719b93fe642e8dd920193b4e1d28ed2a393049412391c89a7b160469e8578997f32fc42b531190be1ddc988538199e23bec88a50dd9fb2450a7dfc4690e0a1bf2675cfd9067533b66768ceb1f7e372a649cc9301f636b2689c20b0ba6076a74bd38d1f420d0a8f2c35923c93a9e9c68f08a54b4a9492d51e5848247928f8c8231e5935be7918ee2a84b2174a1283b7092635bc4294fcf9b523f3c8f8542590ba125c24c85bf10be39cc42e881d284a3a9a7d9c85706b200e47d9525990ae1d049814d178d8a1d6431e8d17200e496441a88370c7a184c3ac8e971a26437431e938110ae496441a88371d2e344c0988ff921a236c4120829526f23ff46628e4aa1bb40fc3f5885523a20244429874510b53fe630987590d2639dc7d0824127a53a5e8688d172702215c31e86130eb23a5c42a84210fd640fc12083591ff13a5e92c8e970122214c3a2885a9d2f20d441b91d0a4b3345c6798cf124b13fe642b903f0d2638a414a8ff89a2f12446888d171d2e43741db88a10e4a214c40d86c528e235b43bb8fe6a8e3082c10391249d2f18f474b883721bb126424888531a2e344486e91250416469286ec499013e47429c0c63d0eb21b149c090dd10a60244a388e0b0fd6215409482071db6381c6888d6d1cee3b1c3f58855040e013480d87e70fc6184c3ac881b0d8a1d2439e82e1276601dc37e857d1d0e367c6b54ec79d2e20dc7634e07a702382c3f58855040e1b1409490dd10a6024431e8e07106e3b1a76dc6c521ba382c3f5938110aa081c09488530122))) (q (q (ReplayFast.packedGroup 6 0x55ae42f830910be0e940e981d103aa027c825885b10ba4b0c7634e2393d6214c8ef8e22a10b0e6417c904ca103420484292c716d952c66d48e57296136161ba8cea9c5b0b8403a822b1c5938be9ee8e2ea1a73e348b94ef58b8e116c4099164a85b1a6434b942d1dea434a960c85b1bb250faa38cdd91a314c26984869b080e51c2667ccc7199e0b0a6bbca7329d5461e6ec9388a25b174c8965481a902214a769c1fb040a21a272ec77d0eee39727c5c7791f154f4e7d093d2a02340447d74ee590b61ad4772539b8e8a4e6a64dcac115ad406ea8594baa9ef21645b18fa929ed4a4e41a9292a627027404d93129e3b3c7442f901b06220c4c9734c9f94fa29fc2a0854710d5406e048885d1c7a387484c9075203621640ea8c9f1e46450c5348a7320e62ac483d81d306760d8c1b88c9b1da64d7c8c38d7703a24bec78e92bb1e12338c9c68b6518122edc76d8f1517ea3cfc615885f173a2fac42989d513d60274960937910b14b0642b8b510c72240c76292c110b6214c301845725763cfc6ab91931eaa416c6a58f76a583216c3018b91072a52b4a378aad283641fc8188aa321823924995906f2582114435f90caa58318e495d8f3f1df6440c6da84e5258236148358a571c7655aa818d10f2061327e0ea81d32036074497d8f1d1936461c76d81cf013e07340488853193e13a42e988591e124e3442e92bb1e7e473442b8ec50e964c0480f8d790b7215e469e8d35205e11d48598e1b1afe36047f851cda6f2216286ecdb50ef6157c86e8f2ca0373b4c78e8c9b230e3b6c0ea81d303a2073c04f81cd20360244784938d0cda19ec3f5860f10ba4aec79f8853193e4de42e984e910ae45b48e6874b1d8a16e49808fc11d7234f42038d7d29b5406e8c3860f10ba07440ea8f1d1936074c0e7809f039a406c0488853252e39dc04e809b23da112464f85d309d215842338d3d1bc220949db8f82a3db214c3f5912123da36d4abc930b10ad47b66d591ed2666215c7a38f95029e553a73bd01b0122214c8c3860b0c1e21740e881d51e3a326c0e981cf013e073404e809b1cee33dc67890e8993f217482d8c9f26014a5e94b9467221636aaa33c85d19ee43a642d87451bb24c0273bce770fa243a46d591ed2666108442b8f951e8e053ca334e779b5e107c73b8e711a4a215c8998db52af14b1628192c4a03721740ea8f230c664e9442b4ed383a2075478e885f03a6073c0e680911da6214c42d885d1e861d1480d93012926216278ecf1d0122214a64ac77d06793c7604f885d106a3c7442d4c9b993621746ea885a9937326c04888529d8b1ea43d88ec50f41326e42e8c9b192a217c8c392fb03aa074c0e881cf013e0734048809d01363ca47c1930d1cba20941d192bd11fa183c75991230e8a216a891c1cd013e073c0e981d5230e325464d809110be027404d8f2903a2215497d8f83104a4c3472e83a3257a23f43078db522464c1c6da940b1b6a183c2dc85bd0b6216b43968f951d7236ac714860b083a34246a0903b1b5e43e48c4913101d206ca714ce29007a0ffc7a3814928b9502e80f8eb928154c1e98393009d673acc770885f1e5255e2770c857224646e48b6877b1dc2139c2af85b10b5a20bca358f191a7a3d8c9114eb38e8a216a891c8570c6645b43a593010b7a16b475c8dab0802448c6a0866b083a3acc9ed878728c13ae635f885aa57b21546fb885927ea0dd402682e1257a215c75c91451ffe1d2c80f8f090b7216c4671857900ee0b046688cdb25e5326e42f81d503a6073c0e68c9b10ba216c9db874526024c1e42a81d5013a3ca4a934c9590aa461c0ea81d303a21eac3da885f06da0c2495d885b1f2a0d0c64a88569f333e6442a53918e861cec75b4ff3905e3fca7b2c81d1ec93c0e12093de9da334f487e537186ea09049395187813e0244429809d230e026c794885f10ba20d442d8f1d90ba1af478e5369a1fa4da26aac2df10d13e3e769885ea30f07440ea918710be3e3c42c8d5510aa1fac91a88bd10ba216c73c93b710ae4dc479193a4a6e321740ea81d3039e0734980874526e1461e7c788591aaa215404f87eb230e3b449b8518790ae461c1228f2310ba3c0c41a9391260e3de28c3c1d503a60cf47c7809110a63b441ac88569da33b4442c4f8f90ba3e3c42b9187106a074c0ea93a306761ddc04f8d5b0c723f5474a881d29e5356e42b8d5b106a027c80f4d5b8e96024442953a3813e3c8c42e8835203e1d2c0488852a30f07540e98f0903a24aec79f8f8f10ae4e346aa88551db6073c04f81cd10b6180c80d91871e124e3442b885b0c064b0442a850310ba1d049ea8fd52212507c95685b127464d7c266851b1b12356c7fb5187a30e215c42d860325763cfc9c68f4320b6412c41285d309d24e2c70587e91e46374442e85b9105e1c8435f8f771a7a454c81590fd264e42d28c3d2ad26be21747ea87412212507c2de85b12602464c9d186390c6e461c42a84e91a3e411485b8d5328a142de6af8dab1c32362422884d7216e384a91ac85f209613a491a501b90be3b4c7a1901a9f1f07549bc4d5583aa074c6aa8f8f10ae0dd47ca4f8f90ba355476d81d503a607440e7809f039a216c89a86030e824fcc6e893010b7216c441a882f10664edc9f586bf0d763c248a192bb20963a9c9cc8f8f049620948a8902b1c2e) (ReplayFast.packedGroup 6 0x7cc7bd900ea08f21542108db11d6234348238d5f1f9e4e4a988c777030e217a8b8c8590eb245c280ed20506460c7c3bb885f0efa0ce412282471bb648e48268e57203a4c443bb87b30f6e217c1b68855048a091c6ed836b10b2217491c885b25861dec3bc85d310ba091490d856124d14c460cf9330a4d336cc9a5857924d2214a9a5c48d26954d2655a94ca9b9f174c2bc50fb86b243ea960cebd258138ce71994eb288a4dacab052e5a5ca29cca228edb14ae5582a25c36b2895377e9728ddea88f2dfca23553d96fe54f2a21cb7f288542065be953ca65b4cb45b7532ba6564202676d32b16dd392656a8e48a96b2b54a5a4de39bc62aba85fcde3156141d66f19074a133426455750c3a13241d296cd2d921854f769ee90be9c3b4f7470e4e339c6642fa649cc9310a9461e8c3885c99cf339c676554f8ac2157caa74ffd9ffa216a91bd2371b9d33ee67d93489ecb3ca47b2548ba916216a962c127258941be9a2906ea8130474a04539ba7362172842d08510bd3f867f0885e9fd33fa442f53e3a7c6217a9c0ccf327013b3667e8ecc9d233a4442f556d8ef655b29b3c63526cd496e31b86c324b551e63bb92cc9dbb07c476e5073a0e6295c71f909928f241fc988907328f237d483f8ccd19d64f749a34ceb8242295c71f909915625262988caa3155e37249ee9346999b2b7c1db885f268a33349885479a0e6295c71f909928f24d1c4f58e32a0e741cc84c93dd1c3941ce83a9073154633ac6fa907f15be388c5518ceb1bea2b7c83f941b22ee217c666885d03da45dc42f920d0aa243ac404885e9c472ad471191a6a0e72abc83d8df520fe372456f907313d652e2839c85d10be20d44f58e331c3a41cca50930513ae41b2a5cce331c3a52e2972ce331c39388e711885d22ee217c41a93dd25c9388e76d8e1d13d638ca972c5c52942140ca128fa4999b333442d541ba836217442a92e5106a2ac49828e22a8374ff442f4e239c462ab4a0d4ceb954651e46758e7f25ca4ff442f52e58aa21714972883510b94b9697293dd2942509489652e59db64f7470e4c9b956a3eec64d54b9a2ee21545348a7329724ff455a8ac0a8f341d4558907aa34f2ac456091a6a0db27ac8ef8dde9ecb217c3be8f6499d72ad483a907920f63eec5518aaea07b1af442e4ea383d63a8a83bc85d0e96124c83b50d99f26436481e4ce386b2338a978c8550fd64bc2786ce3d20a321543f590511f9636ba92bc18b24ad32ee65d8f0ca9bf537c42d4e7b89262172949c74110b9537e6ea885ca43721543f5954e9f9f44747e750dd8d7a416a88fcf23200d43c68788345223e3e8468f548b9026522a962c0e701ea0c4c80e4d019a0233f42e984e92589520ea41885ea7d702448e8510590121ddc8828daf11ee4be2654cca9207d45c642c863322e13506429840b1a8139168ad8fd6a69b21549a6811b2011450e04f849303ad483641a8837241945462748f58a1930edc9345449a9c6512496390c8aa4704bc773557390be0e64ab950418bfe4104388885aa183046c6c7540986265172a37c2471cce3ca4a2e510d899644329f9ce4307763aba737d0f900c639ba7f8cba90e1a2eaa98cc85f0d6e4c62818c24122e5485e0bc9216a9530d8ca544e3d90b6346489d8f1e9fdb21641158fec9dbb048476e4ce3a23a0cfa7f6c24b1fd93b6e42a8a691fa235daa4cd1a71582526455a506fa6763f6aa40c85309265202704c7e11c113a467a488c71d214c4e9b888c723ed50560fe9414aad70d841b48868a9772174a5d8dd510b552eea5d81d52ad64de2a5dc85710b6180ca5d956b03aa074c989885d20de3b6c42b8f09271a3dac04889d513d6074497d92bb19c630243a58b511e7e30ac42f8e3d1c3a426483a8bb71e2a2fd45f58b9d1e3a2e448188aa3072a2abc83d8ff11e4619f49f987270c6e0cec5b28a69232644246ab837106c629cc22894ad20e6440c6d5912128de3724a0484e51dbe430483f8e3b14ae39246e795229fe3215c42e94bb1db63fccab581d503a64c4c8378f09271a3dac04d80910e96074495d8f3f1e3a027c7f891512286364c8ad87a11fae39149f586bf0d7637642eb8da51b46448486e5143a2061dec42b874b03a2075495d8f3f1bb2114478f506f90ba29ac6f1907510aa52ecab5931317ea3b6c78e92fb173a074c0e881cf03aa027c71e94a1156241ec8378aa31b923c248a1921b271a2edc791824110ae2d443a5907f10b62e449cc860322a6537c7f890c10ce63924995929318563a1c55a8e7aa0df0754ab5885503a60dd47ca956b297607540e98edb1d4e074481850c59e7e202495d503190ae216ca1f91350c061aec7b59030a97702444294e7b90aa0dd473d8b651e2a2fac55194bb21864314604906e9b9751bc861556baad6217c188831325cd32664128f2caad721746ea885aa6274c4cab585b10b724bec048822f1e3a0b940e98edb03a207340e781d5193220d442e4c9990be4aec1d28f3f10ba326439483970e560dac784938d10a6216c3a283a5045e372c7ca88572212180c675906d28f24b94a0f943f21f23f5c2079429242203a4275814503664a2c2cc94fd0575473663f8c7910be0c3c72c537b84824deaab5d3132ad6024442981d303aa4734980824110ae4cf4929530186d60cea8e6c36b2626074c0ea8f230675)) (q (ReplayFast.packedGroup 6 0x1947e24f6d8ef221747b6938525d240743bb885f0f6e1ebc3be818722be40fc7928858a07f440c6968d3525763cfc8848df310ad3db63bb8cdd10bd4e1642d877710be1df49c283a51d921ddc1db885ea70b1ddc42f83a50eee4e14123877d1eda50ac3bb885f270a091c72b877d048a3db415592291f2a0c8c3bb940910bd3db61db885ea4a30db49284f2599e221548908f24a70b3c8c974901d0f6a1ebc42b93851e461ddc42f83b71ed94e1642c885d0d6a1d649c2903f1a6634448814f6d8eee217c1d2885d0efa3db49618ec89edb1ddc42f83a510ae180c42e92e9203a1ed43d7877d1eda440c6d890cb1a723aec93b901d0efa1ddc42f83a51eda440c6d8942aa4ef3e3c72c91cd0556047493b8e711ed604741a98f1706460d0a7b5cf6b205e462c7be52778efa4e3493b8342a197180c8658ebba85644d27b6c8570c0621743be8d2d2196061c89a52e990ba40743bb885f0ef61df4974885b1eda090442b86031d76216c7b6824110ae180c42e874104963c8c974836b203a01dc3bb885f0ef61df4678922510b63db4791824110ba215c3a08cf10c06092c974836b203a1ddc42f87b70ef61ebc3be86b51a161df40908ea69a1749648158f6b1a163434684885329b24e149c782e50dd2507ca9f8f211e7e43e492b8f8d19ba07cc943904d196a405419292271f2e3812912d225074a0b84117911d05720d0c75392c3279a40ac6858ecf29b236843398d9321761d94857902f1a7e34e47904ebba206376469690cb1f1a44d2702c04d1e153db63be836b25d20cec096812f0eee217c1d28e571ed945be79f941ea5d31ddc1db885ea4db217477d9076a44b0e9411795089d9f3c8c7d88ecf25861ad41d292249ce3215c42c8e7124da215c42c8e7125d245ba7b6c7770efa3b22918d2310b923db280ec85d203a1ddc42f877d1c0a0edc9e34e058eee1de43bd8e0510b23aec93a885f076e0484126824b1c9549d642f824d0496376c09083b70f6e1ecc93d927510b6217c76392c31f1d49d62d885b90af148b6a5d81e29d771ddc42f83b71d75555e11782e11e893e5e7cb85d32aad3aee3bb885f203a1df40c08ebb10b64f1c70288590482215c301877710be0e9c3be904d1e7e412c48782ab04963f6488e922d1d4e49d27a2c8591fb23d146d44e0590ba40743bb885f0ef21df470283b7074a39e48818db31aae1ddc0c3885e9aaf412c8e692bb2586216c9148f3f06863e549c6831710ae355c9a593bb10a539e63bb885f1c0a40743be863d030e36c442f83b71cb2216c09683431f2a4cc49c6885724b210040f688529c0b1ddc3bc877b24f6217c70288571cf218cc42d8ecd0eba1d5c3ac82e526221ddc42f83a51cf21de43bd927b1c0a215c1dc92d31d223cfc3198cab0f6a1edc3d987af121e216c8068ff92a5636c49e48853275e48ac6a58dc0a45701d49ad922a9cf340743be8e790eee4c4442f83a5210939e69e3877d0eee4c447c792c31c0a215c42f83a5209a3cfc884941f1a8a216c30187790ef649ec9698e790e3e0b9415591cd0c6640743db87b3121e44741a1938d22a640ac7ae87970ce235846af8dc1255201d40818fd31e7938163bb8cab26221de480e87b70f661ebc3be8e05239a3e3c7ca926b2586216c2878f252206553c2e992689e4b10842e98f0a9c0b1ddc1db885e9d6337647ed4caba62240743bb885f0efa2154655863310ae0edc9354caba62221543bb885f203a1df465583b724d532ae98888550eee217c1d287790ef649ec3db87b30efa215c655885726221ddc42f87790ef640743da87b70f661ebc48783b91d62217c1d2927b10ae0ee49698e911e7e215442d8e050e823b3479287570eba352c6e0811b02064922758cff910b532ae8e68f8f1cf20aac969885b0eba32ac417871f0c063ac46c7820d271a50b46e0526b90be47347c78f95055632aa924c20d249249aa758c85b0ef64c443bc927b203a1ddc3be8eb10eb21ddc42f877d121e1ecc3db901d26223e641d983b110aa1de43bd927b10b63ac417283a528de1ddc42f877d121e1ecc3db901d26223e641dc8f750ef21dec93d885b1d621d743ab82e5074a1ebc3da88551ff24b4c3018db11d223cfc9358dc11a96556c1ac91f704b60914a6b934f1e0a395488a8ff50ca2439c6f79360a8df215caad8245048e535ca37838129f151be42f8e91055651baa7cc85f29f251bc804807119c1535e07f832729ae36a2804c85520124d3416382c921c549ae1d28855020601d493581b9199632b46494d4b90b61d04301885f074a352c8208d612ae61e5c3ec87db1ded4106738902907fa34246d78e55208241626a5cd431a9640d27ccc85b10aa217c7c791351b1e3e54961938d1f320d4c42b941f2212395c9c993a91d1635846e04eb190be0e947668f951cf2215a766c3b91ba148e6301874120554c463bb818710bd50b6a16902aa03b1ddc42f83b706d621641b6885506460c7c3bb885f0f6a1edc3bd87af0ef2243c3be901d10ae4c4491c904d10b63cfc3018f43239a0aac42e86330e8244249eb8ecd232649dc75891c3205634bc8239007220619c42288853210a4d847a0820b0ba6469293bc777063e1df48268f3f10ae217c91c885b1e862174884860306d649dc3c487dd1a324c7c71282532a6e36c46478c91220611444299495072e) (ReplayFast.packedGroup 6 0x380c3f58d1f1e2a2fd442990d510be39ec5ce885b16c6387484c8dc9218629a47b8877d05fa0c4418994fb17d6217494a90f31fca482c83e92dd1e5a20949948a5706b207ac71793e72a5251946998bb721ea43540c3885ea1eb3d241cb8b911a3630248b492e70242457c9a0820921e94ca642a85d3224a1084879920b26513dc642a85d3224a10843f58d1f09d2422c7b8860b0c1e1ec49059447a346511a7b8c8550ba6449421087eb1ee2422a894c85910a6435442f885b22520aa41558f4310ba1d148799229292e0c4c66a5497a45221542e991250842482c42f8e7b07520604a4b904d226a3e541cb8f0d2add44a686a885f030244a4188831304064b9c8af4f0d9b6a486c22890631ca63c32ab7d22900ea399c973956f067a38dc0f2834b05c64d8a994d10b20a2486c872cdd920c53dc6764860f104a482c796522190ba124c9cd5345a68a488286ac85b10b2214c9d590d4a5d33f949748e48a39f21543f584e91d3d435609081eb21aa217442d86bd0776337499881892439435642d885910a6217435e87451c1a12342488cdd21a93ba60968ee8a0374b2480d4cbf90ae180c3ee8cbea7cf275442993e72995498e7f2921924c53bce42b88530b92140c20587dd1a823bcc8e791bb1c0d47a655189d51db62aac55e885323d2340c682919b1ee147a65518edb15562af45348e2f10aa53948f490e49ee33dc499450e5a46e406ca9452639fca39248cd9195a9ca532a9f3d18f25b247a46828f709acb2a8c53488552a52359491b556b9e4e55ac1a152819e2a4a0269dcf7125b150be42a841f285d3b6e70e8edaa5bf557c8be4ded86220c4c6f64fbf8d6a3efa6f6cf2b1bd94abe7fb94c722d13efe4118fbea9c704a47cd52c7a8ca2d5c9638b6925c2538c84d90cd255d3efe30987591f7d34ce6f48d331f524b7a98cc85f106a4c62966d1b11aed37168488b9f25c241ec6e2509d973e33f4a624ddfa362377a6e2d09b25fa37128b4d08d22fa4b848b452af9b524bf472192af19cd4dde5f69376a5bb2d8c42c908725ba4caa940d28121394dde9408bf8a0f72e8c5d850919742424283ccba1176141d683a9078a187430c83d54eba0ea41ea7c0cc291f013f1e6148fc69b5330ac7c04ce798563f1aa60c77d29813ac6758885ca04b31d48124ebb900e3aea984d30910ad4c0e981885a99d333a46734cf399e6214a669c24d19a54b160c592c4a813062ca04538189324e02895c1232255547ea8f8d1aa2f345e46d44ddf9bbe53aa7f7ced7211d53de42b8b5129ed4c6642f881f26313fa642e8fe910b620347f7877d0d7a4dda7f4cfef10be0c4418988c71a393fbe7f7877710ba20247f4917725993fbe42f91771fd32174429849310b6116c7f487451fde33cc40984d10b8a34ec9f3857110b61d1422d88131dea442c6ec9194a6534b64a945425a71a0d0a7f4c85d1fd2375442d4fe99fd25094429932910bd509642f8fe9284a498c95d90e5039a5202872cfe910be081c0948faca9030d642e381a710b6520487252639fd206540cb9578a84b171c7f4885f2a4e509493188570e96558c0c3885eaac7558c85294bb10b24c2442d943f230542960948fe9040e3eb2886c0492391498e9319417106a2172a89c3192a25498e42d9263282d4f5636793d4aabf2d4442b885916c63ea4aaf4fe9a68a0edc7f4516190ae1d048b054f796ae53daa45c673231950fe429885b08b61d2ca1f948b1a9243f2a1fc85310b650fc22d910d214946d68da939d26fd43365ce90cd21022e82963cb9d21222e845c8932ca1034204963953caacf3d347f89566a59327f425989faa653061cab15567aace4ca268dcb6310b2519468d4cfb959616645644c8b991632246f24cfd99fa33fc9b94d079a0a341c9b94ff79902320c6f24d1ba9d24b749964fe990be20747f45239a472215a9bfd37f247934866908d1b1fed45a697e8c2b22d149ce1209272a6071d047724d8f8fbe363aa46cdd9291944363bd910ca88f34f46d75449a8922e4aa40c45b29013c96a71953caa3f51948f9532d96ae4cb2a67d4cf2a3d49ce1ba9272a65b4cb4792503fa99640fa7cdc3091f35520601c803d290148c63be94129fd3217c3bb8fe8a20b33fc6818d07220933d6a5d8ade99e733cc67a9230a4c71ddc931503da07a2012a60c309298147cea7491f3288d3bb677693c4a1b30b949c4551590a60344a8a50159f722e745cf4f9390a63e4c80a90d900764c0a90bca7d14fe551490b923caaaf21641b595569937326c5518dc899db2d5c6764e059e0a381267bccf719e6440c67d4fb19f6221727a8d0211c1a3c8c8b98858a89b0aec45e82c09f87559c7e14ef390ae35047794f8796b23e1a825cf430d7a412a8f4d2d9299647a4a7254b381360614a59550d874a54329b9d373289a215c7de88589bcb37947a892c89a6737a496394429db74f7476d8a56a5cb29a49724f25a9d2511c963d2c716d140fea9491b6a2bf04840f581e2a6d7048466a548d9df652346d54cd3825e334aa22d03d25863e3a704c7dd1c12215a6e0c85b1bb23c8269ccd391a863702698cd311a5a373a9eed3dd29d651149b58e2ea03b532ca9452e99dda4d229c2d1b12995498e403903d24c53db63bb885f076e3db27d1c85d24f638348688ff91fb6215c429835924be00e409f80ef1f46)))) (q (q (ReplayFast.packedGroup 6 0x4e6452b4d3b9a7607aca90911910b6337478e9521024207ac66e90d529763f7a88cc8552232026c04e8f291d0d548669d952127c62fac0908c0917ea33745db885b172234a49668cdd181234ec090952127c634a478e885aa59b29ac5a88e1d1546407484c92cd1b9241fc55a8aab157a46c442982071f5a52ec42c9083197e3b5c52b8e4927ba53da78ec8570c060484429885d09261d2c1038fad29763c7404d809d10b224147948ef31fea40ac7da87df29125092694cbeb1a5221542e9885310ba215c42d8ff317d6124c3a58bb7106616b42de885710aa13a481c8b511c3a2a8c80e90991db6372483f8b9110b62ad45ce8f1517ea214c4f591c926563b5c9278e0723c64cb4963956722d134a65a88e1d1546407484c8edb1b9241fc42a84e90ba64354429885d10ae216c7f98b91156a2e7478a8bf513d647249958ed71a523d348f193e7191934a65a889d51c3a2a8c80e90991db6372483f8ab513d647249958ed714d2215478a8bf5176e215c4298d290b92295c8f18b57265a45a46e28ba9175646bc99a8f1117261c5ca7292c92a8534a642a84e90ba6215c301885310ba124c3a58bb7249e101c81c8d291dfe448431b90289e9b33fc42a8b9110b62e7442e8493176e2d4442b932d258e45a45b28ff11e9a46e48b687eb0d0e3f0a646c52f099a140c646556796ca1facab34e078a5e381a963cb9110b62e74963932d255d493e5a88e1d1546407484c8edb1b9241fc55a89eb23924cac76b8f1517ea215c788924f22d236ec6a0932d14ae47a2927cb511c3a2a8c80e90991db6372483f8ab513d647249958ed71e2a2fd442993731e2245a4a74932d27de478c65f8b64aa43048466e88571fba048497d8fad0416081c42d860310a621743a586b52a42554c42c947f1fe6493c411925b0926215480284e922423cfc98193370dfe41dc42a84e9106616e4a9c8fc91dee4a6a83bd0771c9e3bf43748dce9def1f9477b500590ba496c42988552a624484802926d1046214c3a585ad0b7244c4ab694d128a64a92936d07724da3bf4ab6500590aa217492d9531224213a486a882310a6124c3a5953920ee49b477e877b200a34f49fd931b1b5e43e420392ed1e6954e642a925b2a62448427488230242214c249874b0b5a16e469e903921fa36bca2585ff27f654e4a2a9102a073214c20392ed207134ee66e885d1baa216a7eec1eb25f63f72a85cee710b146d690c91b4a7cf07dc2e49330a3a34b9c8e853dd9c5e2a8c9ee8aab157a4f9a8ffc1e523fd46d68cd91b4a5b32e7c7fb94c4a0371a9c94a53e7a9964f9a724caa313d638cc5558ab5157a275470e90991b92214c7f28e4920364b6267dcaa313d638cc5558abd13aa33ec9e294b51b7e518ca8592d899f738cc55589d510a62af49e294b519f634ea9f3c9eb13aa214ca94901b1ddd407684c90c29a0f3c14827551faa3e341ca7451ff83de47fa8f9d4e923e6322c7fb9463278938061058e04aacf215478895671c014cd699a885a9a0f2a8c6458ff71a0e518ca5b901ca3c7215455189eb156a29a44ea8a571c5e478c76d8aab157a214ca9493e723364b246b2533599f64cd4930547da8fa36ba86ad0d510be3374837c85b10b2214c837885910b644a442b955310a6216442d912921aa217c98483a506123b2495a85bd10a6216442f8309074a3b2415482ab223a215c42e86330e9e124c7a1900710ba1d5c42988571fe618cc8dc88550ba632fc301874f1eda13a47fa8e0324723ed49c687d920aa07ac2a091d31d96552407980f126a14f9e42a8aa314ae29a471793e71db62aac55e9529243247a2a7bcb5116c6216442b8fa9258e2ffc3e98c00a613216442a87eb10b62174429912910ae1d3c31993091fe643545ce8a69197e295c7178e1d1546426476d8dc921862d4483f8b631f52421c42f8aab176e46e47fa92390fb253dc55a8abd24c64fbc6f48f7110b244a442b885510a6216c9b3850b0b7a3ac27b8cf710efa0bf4a368beb252a42327b8c85910ae1d3c9848f1510aa1fac5fa8c090ba6180c42f8f7103d64e9c15482ab17224474aaf91d322d203c45f554f790a6216442d90d52252215c42e86331fea48e49c6874f0c063ed442a9309197e4d9c42f94f706220c4c9b554f790be0ea40c090f310aa13a43f585d31d92437489a82a905563c7c8c9911d08a24154881912123c2488a846c8592252215c7d48e1d1546426476d8dc921862d4483f8b63210e2154429885b197e29a452b8e2f15562ad455e926327de37a442e8ff309d23c545fa90d51812174c5ce8e0313d6559c9f3908d2a5253dc5ab90cd212e426c6d48e4319ce38e4601940d1f0a2e7c5c88b92a25321641ac912910aa398486a885f0612214c42d934510ba124c3a287590d6a447c9018f37024a444a8f1d4cb23c64f9a8e4caa313aa3b6c5558abd1c3a42646e488531fca392480d8dca9cf7322c68394b6a253214c42c885b10aa44a4285850d0b7a3ac2894c85b10b2214c83790d52252217c18483a51d920aac15490fb223a399c7ca8323281144a686a885f10b6216442a85d3224a3c1489482a90556061c73d83131e524b9c8e44e7b85520aac91488550ba64494210885d21e6482c42987451e8639ec89a8f951e1a0aacabc512995463b6c5559129156a2af442c88550ba6449421089eb09d2) (q (ReplayFast.packedGroup 6 0x14bca6a4e01830e41928a5c85d229620d470083bb2411452e8a591611c02217c0c783bb10ae217417e90c4a297215c8a5885aa18b431482d913ea2c338041dd885d10be063c42b87dd0752216c8b088592296217c17e93e925760aac154831720293806700936510ba55d442a88350aae162ca3c83bb01224f0474153659c02217442b87dd121a2024aba885526ca528e42b885b221e507c3a086032945389e1b5822f1c4d40569148f08a5bf42ac96f515d90261d04301915c9c03380442d52dfa5be4242700d4172296215a849d0931c0248fa925c58903da492aaa3d547202a41eaabac85d22ee51e2661c85f0d7a330a7f5c85f103e3faa7c8c17b275604847ee8e3ca45b07ac090922d1f2155469d588590eb2184caa89575195142269d5885f1036214c84492b71ce54eae42d93ab10be1ddc42e86bd1baa4cbc90e83bb031238f60f5812126614c3e2e3930ea7570edc9d588591c7a512c12082fd1be54eae42d81871c7a4f8c42993ab19b938f60c38e3d10b53d6642a85d309d21fac7ac8f2d0c1e553a71ed44b1c7a2164120937119e64fd49cc822b272e4742679c85509d24dc471e885910a621743a28cdd0926442c2e485d30a0633cc9768e0920163e847e58e9f208a36bc83482ab1e86499489a877d29823ca46c186071b623c842288edea4cb442c6798daf0c0243f427488530e8a499478f94911ffa3d7c228938b2206208468a8eb7105e481a834d37110aa33742e984e90a06402c7d090450a6e21748858cf310a6124c2e492ed1f9636bc71e88591c0a382487e8dd520d21df4a53885906e23e84170944b0482214c3a291352576422c1cb8df729223a4c6ec93ff23fe4f841ff81fd2006037c82b5069a6ae41a4a004e099eda0c2470491351d814bb6429840525da415a805d44b1c7a3c0c42c52e786263ca4973804b2016097c77853719c7a2164a259371289638f442c8d27062636aca198e569b5736ac42e8e3d1a4e21641b58fa121e2337442a85d309d237544298745297a143428594711bb20c443be8cdd2896214ca1994bb269216d4aa5922f20d23772a5eccdd1b5638f4693833710b23e8442a85d309d2512c1ac82e10482381482294bd1cde50cc0f58f29268252cc6d64e6f806e05dc82a4d279c7a21649bc944a9b57512c71e8f0310b143c666e88550ba638f442c944b06b243c4274885d10a6124c3a28dab1f42347c6938cdd289650cca5d85a91e5239bcaa54dab9c7a2164781944aa1e321542e9944b048243c289ed44b06b2046c89e50e5a41643946d54e3d9c7a4b5442e8cdd1c7a2e444f5944b24e63fa45518dd51c394b5618883131a3933ce42984930e8a115c67992d51a92370270ec9d51c3a426495d83950252512c7ca8373072e0d94a568ddf1b922d8ca718bf5040e407478a8beb173a0d648d8910d03d6457c7439413176e026c55a8e6722c64b1407491112556054c0a4947514d6051c91d825b04aa4ba45a98b7520fa4fbcab84e3d90aa1fac274885d21e6214c3a28cdd0926553c2e98e3d2806442c2e485032282376490d92f11c0620bc41990631dfe446c8dd85150a2218043058797298244d271ec8550ba6214c42e84930fd613a43a28e3d1e864ad42de8f0b200e435422d88131ca6348a71ec85d024238f487988530e8a512ca36877d0ef6397489a8f9526f2486c69b90d50d7e4762a36c8550ba6217487987eb2a9e512ca368d2321aa3c0c9bc943304f6387c7948db32a12448464c4d2390a6124c42a90f30e8a116c2e38ebd1dea348c90d8daf0d7e4c8a71ed44b06b2214c3a29031074a0c2486a913508b638f2ab8d0ab2ae1401e343867f200d4d26a258203024250cc9a45571aae24242a06d40d209138f642d8343209638f2a75cde329d54d2672594bb1f593bb6a678eed269252d2a31cc8b1fee518a8d7d17d20f22ea45d591af173e1c5ca72903f29893e1e7c39448a11f423c9d69442a7e7327c3898e3aa1234bf46fc909b1b5242449f94edfa4163b7a761cfe51d864ba2848d40d19ce412660190489b5330246d44f8198123e026f4cde92121510ea2190909daf3b5c848508fa886423a944d28910a5341e10581551a0d41c6a258857231a41c486b87df21bd3f760bd8fdc9bdb231c6f64ce9876a33a28f3c3b723cd4e169c28dcaa04b31ec812507da0fa4b72674c20919d14ed61b593b49fcf1ad442e527d90b6214c3a286b50926348c93e547da8fa216a76fcedf1b55479e18491e69ea729f453f95451ea53fae42f85571fd5377e6ef8edaa3cf09048f3510d813a443269dc353063204f2a25d44b10be061c69d544b90b6217435e8d3b0312061c90e53a1904634f47d083751a3e4e8487e944a9dbf138c76f52c190be4b047f34d3b90ae214c42e874b1a76217cab284930eee216c42f86bd1df23f82960c9111fc5559669d885f0eee07ac090933107762174997885aa287081c8a1547990be2024a3c506f86123a5a69dc85710b634ec42e885320de3374ab292c0a0df21547f48cdc9e3b29fc8d4851f245d34ee1db8d3aa0d320948344d3b9a763374429885710ba1d2c42d8309226a124c78e93e3288a180c8c9941f1e3e47347c782ab223a3db442b860320de215c301830922e63a9c791915b275141be42c906f1ade363c6b14f1d90ba20d47a886bd10b54466879921aaa43) (ReplayFast.packedGroup 6 0xedc8324fa9a2ee215466e85d3024207b41db885910ba216c7d494e124be55440798e672a9e3ea409095511cce0edc902554fa1e61fac274954f19ee486c93d942f19e21afc7d190e50b7a55e48f0877d24453ea65c8885b076e55d40c3809122be08248bb885527fa337455a8121282a295c5518a691bc653ac0f68b6310b2217442b8b511f5218ccaa98b9d13d64b94ab0949922c63b0c83e955f27de37a48d78cc30612511489a90d927121d743ab919f103a521491991f9232e40f28cfd575030e07b41db885b061244d442b860310ba1d04a2291fd233e0e9442c8633176e525495d839710b6215c301919316c655d45518b5110b23ea45ce8b912abe46bc97e8df9024255ac67794571a363db49f88e450fb650947db83212a5248fc8ca4cc3976e21746ea9417198546be5c8885b22fa4cd48d7508ba8f243529e7c03b0072496272dd0f9093a3e4a9e1c591278551a6a348e5b271a37ba741c20b0b623a0a7f3d51b1fce11a49e74d2190aa14cc6908e62a90721543f584e92906422c412860f2a9e486c6e78d351a623c7aa80c85b2a0237943829193206e3cfc82151b5a99e46d2a8ac03b093a545282ec859237e41746d64ef590be158c40e86bd106a4b028a4c12d18ee31ec1db9148aaa30d64750517982423a9a89ed13d10b546468c89178a5d30eec41a93eaa36b2a8c7f291b525d144f642b86031c8934167508e66a6b34e645344eaf807607cc757935899770d6401c813a9c771c243858e3a996f32dc65d4d0390b64eac35a88530e8a340c682947ca4634eac42c8613289648c489e955126d151e642e93ab10b651e442c8ef510be345c8444ef599ba4eac42d885308b6204c2e38ef524f951e6a3c8cdd10ba51e41db8ed528960d6442984930b8e47c4a3c8241275640c47c891ef2a6213a44118fa50aa2174c9878581282244ac308941c9dab51e4a25931310a947c6a3c8cdd289651e498983bb206209049d585b90b7a16c49d293d31f221df48f85479a8f2217268dcbeb16c6346c8be92fd236e53145cf8ed526ee4a046d490491c853fe63d68f76a0cf419c7fc543d9bb24082757c89d02753cde1898f369e1f21743ac86b51e1d390e72183bb1d5d33fe8db8b9d19fd48fe91f806d03fa50f2a3dc1e928f555d6aba94df221d33fe84e8cff20f14a2687c849d251149167cf913b2325443eaba885d221e0244a3c83b70242491490952a180964a82abac85b0242217c1db957522ba443c42e912f0b5a16f488c824126f20c4418991dca233237c42d881310aa174c42c87eb2232347c6fd86bf264634b48b28daf0c16361c729871f0e463ad2897d57501220484887885f076e00e40f8915d225e0244887835910be0edc01c81f122ba55d442a85030a1a16ec90f8f6510ba215475e8dd91c1a3ac486881a520253d9642c937928660c447b28ddb204944be897885904824de4188831323b944be42a8ebd09d2174c2a8885d21e64464701927b19e21afc991912f1c1a3ac47a390d12021409603190249e5f0aac7975217858e485a83ccb9d1722216c8be907925b2531a8aec85f22ba0c441898f2b076e379a824cce71e2a41228aec85f0122484c8874cc397d63422909c3b72425443e42e910f10b63754661510f9986215c42e957510aa443c8ae8ebd1df5457642b915d10b6505c301957510aa2174661885f02420edc409910f229a1aec89085d30aa23eec75e8dd924f636c42e093af0ada3ca47539360a29b048466194bb10b6215c3018813076e21743a09109229a43e47eb93531d4e0c446ed954aa2bb215c42e910f2aea330c42d911910b1330e42d8cdd1f76217442f8557198542765c8932d236e2e4442d917d20f24274788550b9e4618cca854fbb90ba3eec1dd915d106a024476e515da7fa217a7ddc3bb10ae2174aba88550242216c4098fbb22ba1ad498c885b10ae1d0430188131dca1bfc35a915d02420eecaba885527b20eec8ab53d9a7b24e343ec87db22e204840f883bb2aea2154784831106263cac27488231a264c9c2c09353230220cc6f6517190b245c48378e60a633217c98c8feb0aae207c3be87812496528c75395329f772174a3c8b512aea29a47dd8ab520ea452c52b8e3f10aa54bc8c78d77217e326c83f8589099e2e7442b885b0c0621743a08813221e2e4409083bb229a21645b18fa90c66421c9c7938d2a262fac882938d10b604840f883bb10aa0c249018e971982509469b931f1c4a094ca9b8097005e344c09f91e10b7a379a882d10510b246cc67f914b02422edc42e957517ea4464a6a8adf277a53b4a6392dea71f215c301938f1026215c30183bb03e2048469d918aaa673a5c8b853d990ae216c301874110263f5ca5193d909964d82a89d38d09ba0bf43c79425203234dc29e95129a770bf41a98d3b2a6545368a6918b1d4e1df497c552faa5e55d442e885b1d46215c42c910f22323372a97d47910b9446642a8ebd223134265fa8f1521214c9e1dd81890b724192751c1210776453442e8ea3105e16e42de8833024255d442a81f10122344c9a984e91d7a4c9c75393af1e514c9e42b910f1df6216c301874110263f5c91c92591bb24c9c68485811e161e943d6952e9d4702440908ea2998350947568cc11a6d492eaba885509ba02449255157aaea21548ab80911c01452eaba88552296))) (q (q (ReplayFast.packedGroup 6 0x29fc53e8179274a215c0f683bb1f523ca4a5d8f091d4e216c95d8f3f281e38ec9f9870f193d503e42d86030e820d5c1dd941f281e3d5482593cd1cb64a2466c9576a0cb419466e885ea0cb216c8d890650eee201c8d880911e9246c4993881d1ce94fae8d893eb22ee217a9f5cf4927d620d442e53eba3623d241dd93eaa74b46c442e812103da3d241dd93a510be20d463d8183266131ee9d2885f1e92217441a812118f6399c97481211e9246c442e93a510be20d463d83bb10aa3f447508359264e3b748e3952719c6481464a820b1f4220742748f1d1d5531ee8d88f49077631ec99f53a5a3624ebc8d881211c064e947468f28a74b09047a483bb27493a8609091b106b23a847a480951e56341463e52e9a3623d248bb92e910bd46c6a3c944b1e920eec8d890d5048247943be93a4a3cb21747a491e5198a1fd43fb8cdd2aaa2172662d3ab198a216a8f2d3ab104646c442a84e91e920eeca25947921aa09049e991a90242217c8f2885d1a064a7a7a4d1b110aa46a442d8f4910a6512c9d5947921aa4a7412091e7030e0edc9e9938310ba48b43a2820b1f2213a44118fe7253d3d267a49525275e380aa92c85f10b6201ca92933b26a9549642f81212a4a0244a42552590be216ca928807103a3f8aa92c85f10b61af442e4f4990b63d240c3885f2a4a4b027a4cf4910b646c442a918f2352321c53e8e911ec20edc916820b247a4ff466e8dbb10ba0edc09091e70612215c8bc87410c06542c7eb4dbb89d236ec8d8885527fa13a466e885d10b6463c8d4949f0e82180c93c8f7709d216dc24b84991a7a507c88192f69eef408477e8f771a7a373ca0c94e51b5e01dc068950520a536ee42b8359007209049c193d3253e36eca8d8d392a3a3f1291ecf6110b60edc9a993af1e5244d27b0c85b1e923d8442e4e9190ba216c99d8f49236221547e881212aea07ac8c78a7d0d7a1ad448386bf0d764b0c42f94171d2213a491e91b110aa217c1d484e9245a082c7a4812110b6551453f8a7d02f246a4a4f8c891f5e34f46aa839725760c441898e2b241636c48534d55a45a082c42f83a91a7a546c11383a3294e3554abb82c7052e513403b857b2832350c9758e311eaa44ec301885706b200e41209284a47b48f4a5b8dbb23421f3c30093790efa0c4c1bf93571fb2329409b833ea6f338c4784937902724e3442b946926c21dec8818e191df651549204e919f1e215442f94a7245a0484aa28a7f14fa05e46438ec91d221df41888313072e38ac6aa8f4f22423d648b5822719964acc0619016a2d748f4a5b916b0f9e49ba942d28504dd4bae42f81212aea0c44189837f1c564bac90580631b624c327a4d1b110aa3f44090885b104a207442f8187076e21749168f4928421ad47a1904b27d2529c748877d06220c4c1cb8f2b232229fc53e81792a8a355411382c3058e08247a95191a47a52dc8c8802f28d15086a10885710b6207442f885d0e8246c442a8f490c0647f41db818703d6463c8d4809126a6507c884919329ca5454aa591791b113d3e53f8a7d02f255146aa8c87293e08147a792171da53d2642f83b7030e209479f8f49209a0c4c9a98e56a84346c442a8fd1024207aca108241007255d442d91a9293e37bc16a82d71b0a37bc8d888551fa20484aa8882510b6551453f8a7d02f232247d78e0f1e7e201c42f8187076e3d247468e569c1f0a3442e82d705aa383c1ac8241294a217c0c383b7245a3e7c301826123263c0c7a18d37294e3b4a7cfcf9f1f3a44ec66391930d6a3d0ca538d550585361691e94b71b7601946c2885f030e0edc8f3938327a648b4a348f3f194e32749758f6910464da47a98df719ca5132a52d525294a49126f7d1b110aa3f441ac8121048207aca1080391bde209442d8a7f14fa328c6448fb31f5e43848d88855104a0904651835900720a34137821d10b63ecc3018a7f14fa32247d78dbf2a8a05e40c3949b076e21748678df327ca333c8d888551fa20484aa88e2b10ba3cac42d860324be00e44128f3f10223d249618dd300c645526e9c85d14fa374c90084571faa40dc6d193f2999f464c35a8f43199e529c6aa50e190be1ddc403952521c252929f9ce3b27e5328e8d888551fa204840f594212aa200e4aba885b247a52dc0328d8510be0edc9c19469030e3cfc7a48ca3017a4dd47954d858eee201ca3453838efa37ca960c18710be062440e92c0a38b02547014d5585b23552abcc1230a060762741c3bb01223a0a63ecc7918fa549c42f8f2918fe0eec090818710b655e48e28df3278e3ab49c188571f42380c3018d85245a215410593bb0b7216f48358e57226a48d476284e91a3e468c69e8daf2922360439690d6a777217c09093baaaf331fc63e83bb2af2512aa93cc7f18fa0eeca93944b275655e4188885b198b20d40f5881b024224341dd91c103124cc29c1cc7f18fa1d049c18857198a55e2a93c835103a216c486809119ba4c9c8e051c585fe471299fcc7518fa4cfa701c3b71c06422ca93831106263472a93c3b721162174a938859076e422c094885d2756214c0c391432736216a701d17710aa3ea4832850310b6061c04883b710b221743f590f326de375468f84e9239e442c70194170842376493d90e520a2182ca60913528023db48a88821102e4e447068f5f105e3ada832c1870122) (ReplayFast.packedGroup 6 0x1f742818d0110ba3fc41b5822f074a0c242e993ab2aea126424b93af05c2216c9cc86030e82397c42b885d0e82180c3ee8c8119063214022905f1e463f6491c8db5230e417272fce5f1b7a3db488592731a42523476f8dd91b5e36dc6a28f45031603e465b50f390ba34047f8885710b6180c3ee87411bd6217442d874106d60e948858dd91f62408477d8db3076e548c774904e996f32dc1944e5f90ae217442d87410c063fc49d593af1a0213a42e98e5f21e6215c3ee885d26ba40ac8858efaa1e743cc644939905c208bc71390171fb23c146da8dbe9cbf215c42e885b0c060b849d5822f074a0c2472f8dad2a1a01b484f92c305524bbc9eb94dd076e44d2680cff110b634041db818728c63624885850309d2174ca0b8f8b10ba4eac9d78499092e49ec2db8dd9220636dc2fd90c91d5a215c3ee92ff252652347ab8d210f4e1ea4a234f8b9f16442c42e88570fba4a4c30193611a1e34846f593d521fa408431b90e49fe34eac9d78e029f1709049d593af25423ca46f94eada7564ebc6db9229076e061c12092a11e523ab489a8f8a9a032174aba93ab275e477c551946314d2378ca0b8beb176e34046c4910b0a063f442e988e1099a216c8798b6513d64b946e485191fe2124c24c849724f6275c6db85fb2476342486491b5299e2ad484e824125423ca46f9509da206216c5ce885d2aea2a8c42b8b512526523484e8d21252a532a7f8c5d31b124eac42d90f311c20b8442e93af28c6442c28185c11fe23e842898e631e0a3fb49af88572526180c77e8deb28793fc627485132089343e9b0879d0efa44d2a31d1772755340642d8d890ba64e6468090f328c64eac9d78d0ea8c72d4476d94629a0334047f882411b124e6428185d3173a4a9c7d093dea54f4a9c7888b912155518e5b29575154629a46f194eb2756372483f932b210e518c7f29163156a3cbc71690c8a1e721749cc910b21e6473c93d8dd09a1f09041db92a11a1d34067f88d892732140c2e993ab1a0214cc68f8e631f424ebc1708f051fda4d7e1db922926bd3fc66c4885d2732140c27485d3282e215c30187410fba34847f88b9d172242aa7f8cff11e221f4426692a70a5e40649b087e50fd24f0a6c4d41717d62edc6c492e126e63ccc8bb93aaa6e74dcc42d4f339e662d4442d8a5723e63eb65348e3f2aea2a8c84c90c327562e749f5818729760edc0908fad1aee372483f932b275e4d4ca0a82091e524aec784839717220d34a7890aa9e674eac12093af26a63ca46f950e3a1c63cca6c4cbb71b124bf4a0b909a9b13362442d91f31b124eac74f8b5104824ebc9a98f291be547ce9d58ec3aaea2a8c52b8e3f213227aca908dc922ee4ff45348ab52ac23b0a65dc16f19753a7e74f8d8923e62d9442d8b9110ba43cc2e99381246e275c2498fdb1ba21afc8909124a3e72e449f78e9f1b12216c52b957513d65484ab091f319ea46ba8f9d1f3293e321ca3a8e7b29d148de9f593ab23be27ac52b8b9d2aea2a8c91b932d22fa551c99a8f8722ea375a8f9d3ef1546533c77691f319fd4b2e9d594bb235f0edc0c3915f02424fac9f793ab2aea07cc5ce8aa3299e46bc0c393ab173a55d496592cf19163fdc67e94c722fa547c55a8f1b28f60814a4751afa9d245f48d78ba91756515c55a82d107523cbca3d8205036e3c9ca04904f19a600bc6599474a09f395c7c14e9f94d24e068bb93aa9d87458c7614d89a6e6216a78fd35b2379374633f86871ba143ee3ee885b10ba1d04301913521f63c7ca0f93610a363622a90d2e52a4238ca8ded3ab1c5a46f26dfcdbf10ba1d042e988590a064e0474f904f1bb23e846cd85332376439431b90231b4a4dec42c91bf1b2642ec3588e210ec14dee9bd918ca5df023c9774e279c4e2162aa3d54710b5461e42b885d0e821264319927b230e17dca455257a4ae4552771c859275e3c3a939d0f322063b7a680c7eb1a01471642b87410c061f748858deb25494eb60d488a903655436170950ca8eb2e74a3a917c9fdf4cb47f7508f9e4a423a76bced7275a3fba761caa31d8552eea5d91c4a6e7380c42c93af1e1d55b6ab69372a1372fd45f58f152135530e42a84e92985532ea9493eb29953bbe4f591df1ddd49fe0f980e924fd3c3e9d58cdd1e1e422c42a83b71cc240c4a254f0f90a621743a28f0f1e460edca25927306123b8c928812b222549cea2583b724e6214c42e87451e1e3c8c1db8fbf28fe48c284dd09b281a390c6d48f80a46348c48455067a0ce2172848cdd521213b7e2818edea1cb49ec8725383a7064b9aa3dc17b28f551e6a3c91c89f07061c7c14cfba8f233ea8f1d47923c5340620f8d00a36b2a8c8da4e439c863f1c6ea8ce6a363207442f4d099baa34226d4cdd51b5147366ea91cc9f1f37547c753e39baa4f8aa0bcdd5282d4ee66ea93b8a227375488954a79baa529aa15cdd528553e0e6ea8f82a577375495d4ec99baa3b2272ccdd51cb1431e35e885ea5cf1ddc42f4dd590ba061c1db885b1baa38f29afc2411f424d7c19f831125cd3cbe04a8f2eaaeb55d4a3c4f3383e6046c79990c69bbf27ac8ef8ddea7d721749f588551fa246c47a49065106a217caa28c7518ee31e48aa8fa89a8b3cfc8848d45283d55167a49065106a217c8d893af1e92419441a885f030e4fac42a8fd123620484419882f2a8a)) (q (ReplayFast.packedGroup 6 0x29a48f18eef13ae524c73093b510b13bb677693c519f6558490c803914d2438c08d9055029e4ac41db90c11cc14ac642b885904824ac27eeccdd1eda0edc7ee515f830e3db497d83b7040e457a7e8c85b076e061c7e8957515464dbc42e87451eda1ad41db955310ae208c274940310b209049c191e719ba4f4ca1a92f50ba6140c9cc8d1f28f94dbe42989d703da45dc048936f1bbe55e45348df1299e4ff455a94cb2336530c7718e02a9870edcaa988571eda09048f3882327064f4ca615493876e554c42b8f6d10ba479c42c94932441500e7b6885d28063374a3f92729a03061c1db955310ae45dc68092a1275e3ca495d839504823db47c791cd19d20dac72c82b124524524a7a8f38a5f74bec56f5553aaa6061c1db8e3caaa7216c7b6955310b254c498991e71be54ed6a988241276a37ce6f99530a45b06041db8203245954c6a2593fd10ba3db4a9886b510b554c67b695311eda21740908fd50776512c2de85b10b72215c92d84e91d52216c3a0955310b24d4c9d0925710ba3cfc379941ea4af495c87c80631e423ca437492ad0675495e42e8fd510ae3db4a25885b2aa62164aba8fd9275e495a7eac85b1eda215c7ea955310b2512c9a984e9275e3ca47b6955310b2217435a8187076e44d4a0f86eb2a2e4ab47054fd5a8964ff47ea8f6d17222ad48ef8857238a174c42e849709323db48fd925b09d2208c952920b1a7a55b28efc85d2aea2a8c24989d72896215c8ef89eb2aa6216471a93852a42458c04f830917222d943a086b516a20edc2d5812122a60c2442b860310ba1d0435a944b2aea07cc0c383b702425404a85917900ca03447c95153a98a542c8bc91b722a6408c91c92d12a521d6c3aa901b1f6d38d68ef89eb1c6a37c49ac8a56a3f7217424b84991eda142c9524fd590ba3db442b955310b21d0435a8fd523f6373c7b6935b10ae217435a874110b23944184944b275e01d4aab885d030231e463f82a9277246b48b74dcf90ba13a4aba944b275e215c7b686fb0df21bac6e7855f241637046db941f21f23cfc92b51c5976e215c7b6955316ca2d44a25885d2a62471442c8ec327de53a4aba8aa314ae38fc84c90c313d638cc6e4907f210e3b5caa392fd212a4d4c92d93af1e52505c84d83a521a60edc827954122e5434eaa9885910ba0dac35a83bb21a644d49e3941f0dd64ab26f9c85d1a0209041db8f6d25f6061c35a84e91be63b24155807120c24f4ca8b4ec9a8663ca26f9c2411be5340684593af1c053f760908fdc9edb3db442e8d011d923a0c7ec83bb10ba55d442d83a903024eac0f993af26a646f488e8f291d7649fca2e80e921ba215c0da910921f24eb2776caa322c6532c7768ac91596527c8d494189edb33742e9885d1a023db47648e831fb20eec9d581870b7216f4a0b922d0242526c42b91dd06265174074885b1e123a9c89a81510e82180c9b08cb12066041c7bf931f1a6e4f1c79193cd1d5e3f5c7b68bf510ba340466e941717d62edc78a8e8314ae526c5a88ec91fb2477442d83bb030e48b4aba8313024251740a88857154638fc84c93eb14d235dc6e48ab522c63a9c3a093ab01d244d46589033020e3dfc98f8d37278e3c8c8a9923929763c240f993cd1d5e32f49c68d8b252a3f947d690910c062e4463b8db5258638bc6ea94829c5f2d9471792caa71b4e341a6940e9faf3f5c89e91e11ac23fe2658c60310ba55d40f98cb1195e4eb40a292790e5a4f3a7ecc24b18f9477676493ab23ba4ebc7ec51dd82423b248ee93aaa9373db474181211a020eec0c38ec9245a33742de85b90ba62174419882f09d24eaca4d824124fe4f7c9c193d3007253849898c7d29520dc479690451e1632f440b85410a8e3c1443592991b860aaca5388689d0734049d58e8319ba140c68083bb10ba061c9f18e571d924eaca5d85b9245a048479b88570fba442c9fe93aaa21713a48858deb09d234042dc85030776061c9f18e571e46496442d4deb98fa216c3a0860324b237ac690872d0c6e3bec8728db321fa343c266851321f6341c8ed8f28a4b3215c3ee885d0e82180c8a992590a36145c68790450f4a3b4279bc1211a024eac42e83bb1d92090479b8c7d23b9395e8bb93aa9d934eac9d78e029edb4eac9d78e03074a34041dd93ab10ba3db4184836b26a63b249e38e5728564b0c8188f23023a4aec42d88571e123cfc30187411a8a3f34a0f50d38776434a680ccdd1a023fc487983b70b7645ca879c85b10ba3fc468090f309d2174c70293ab26a64ebc1d292bf05c23c7c0f9822f2962027c24c84972126413c42e87410c063db46da818b248603a408e8efb20ce35b483854b1876e45ca78fcd0123ce3fc295fcd011fe2479c42b50f3a1e634047f8836b09d20c242e993ab0fd60b849a992bf10ba3fc42748d010f72174c8798f1f0f764eac9d782e126a6216ca5880770af215847b68efd2686448487993ab1fe24d4c17093af0fd634043dd84e9074a174c8fb88571f06216c9499020a963217411783a527560ae4a5892c31b6a49fc42b874125fe0edc7a852bf90ae090495f91f6a04321749618e57204236d497f51f7a75607cc1b5822f074a0c2493f824123ee395c9c38ffb01de32ea8b9c85d21a63e3c8b9885b25863ec2879cff11a0243cc120818706d60c241db95231dd23962879d0f310ae) (ReplayFast.packedGroup 4 0x42e885b218e46c49d5818923814eae9d59313218e46c479d83bb1e0d431e42e90c710b54c4e989885aa7574eac1dd910d2116485442e944b024250cc7ec8e4aa7574eac94e885aa21b4854103885d2896443477a83bb1942091463e4ef5a7564a7442d521590ba48549d55313a6263bd28d8d313236148569899214a53b4c4c94e51c1a626470279dd3131e75431e863931390b64c4c42c8f0f1dce45dc42a53139dce2154989917728954c4e773931310a93b9e773811b1dce554c42b8f6d262621627b6d55310ae3db473083b71f353b9e773922d1be627ac55a9479211655d45518a6929d6554c5a98de31db6372483f932b2aa6215c7de8fb8a45b37cc916908a9dcf0484aa98df310ae422c12083b71dcd3ee67b6885b17223ee47878b651fba554c5a98fef176e3f74aa98b53236e5314996954725fa37e4a0b909a9be7216c6f98f6d1fa24bec6804df39fa237cc56f4fd193d63f44aba8aa314d2378c9728dc929da33b40488d0099db0edc42c955310ae061c5a98fdd19da3ef45b291b71e4a41cc9958bb710b62e4484794c52a8e4bf46fc93e321353f460488d011cc23db27eecfdd13d63f4452b8e332aea554c42b83591eda2a8c55a91631dda3f4452b957519ba216caa9885706b23db48af93eb0242))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4a000000000008000004000000000000800049000000820200080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4a000000000008000004000000000000800049000000820200080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4a000000000008000004000000000000800049000000820200080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 45, 53, 59, 84, 87, 90, 107, 158, 183, 229, 231, 234] 0x4a000000000008000004000000000000800049000000820200080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j11.mp hpred)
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
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 117 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
