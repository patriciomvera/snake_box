import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xf55e3258)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x11d80a)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xba16c2581b) (leaf 0x13b846)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0xbe15c27847)) (leaf 0x1a62cc49883)) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x10d613266)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xdbdb035e)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0x104169) (leaf 0x14267d284)) (leaf 0x3d8770e81ce38853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0xda1341680d)) (.fork (leaf 0x19623c45883) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1025fd260)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xcd593242)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x13f8ce)) (leaf 0x1c23746a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1722dc5a8b3)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x117e2826c)) (leaf 0x1a2334658c5))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0xe6dc6250)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0x1021c43786d) (leaf 0x1478de)) (leaf 0x1da3ac6686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 19 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(pinD h 34 0 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,(up h 73 [65, 89, 105] (by decide))⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 26 5 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(prev h 12 4 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(bitC h 51 0 1 (by decide)),(inc h 41 6 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 23 4 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(inc h 8 3 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 29 5 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(inc h 15 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 118 [117, 102, 54] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x79072)) (.fork (leaf 0x12622c41803) (leaf 0x1508f0))) (.fork (.fork (leaf 0xca13422843) (leaf 0xfc5f13e0)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x11f88e)) (leaf 0x14227448821)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x12f65727a)) (leaf 0x1ae34c4b857)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ba3344e88d)) (leaf 0x1ae27c4b893)) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x111e1c436)) (leaf 0x38c358670c818e30843046))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xe0dba372)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x14968b288)) (leaf 0x1d632c5586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0xda19416825)) (.fork (leaf 0x11018f) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x10760740c)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xd4da2246)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x13b66f280)) (leaf 0x1d239452865)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0xb5563234)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x11fe38270)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xeddd4254)) (leaf 0x16a2cc52895)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x15e6b5568)) (leaf 0x1fa3d46a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 21 6 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 36 3 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 75 [73, 79, 107] (by decide))⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 27 7 (by decide))⟩,(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 13 7 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 43 6 (by decide))⟩,(up h 117 [101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(prev h 24 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(inc h 10 4 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 39 6 (by decide))⟩,(up h 114 [116, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(inc h 1 4 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 31 7 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 17 5 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(prev h 49 6 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x7)) (.fork (leaf 0x1021f43a86d) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xf95eb25a)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x11e88c)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x13c8c8)) (leaf 0x1ee3646b857)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x20238440861)) (leaf 0x1aa2d44c895)) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x10fe18268)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xdedb624c)) (leaf 0x17a2b45282d)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x145e84286)) (leaf 0x1de3b4758cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0xba16c0e81b)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x131832)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xd159b244)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0xce19431843) (leaf 0x13866927e)) (leaf 0x1ba3344e85d)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xb155b2b4)) (leaf 0x1422744a88d)) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x11be3026e)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xe9dcc252)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x157ea8290)) (leaf 0x2023c4778d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 20 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,(up h 74 [76, 90, 106] (by decide))⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 27 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(inc h 13 3 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 42 6 (by decide))⟩,(up h 117 [118, 119, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(inc h 9 4 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 38 7 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(prev h 0 3 (by decide))⟩,(up h 78 [80, 74, 70] (by decide))⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(inc h 30 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 16 4 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 47 7 (by decide))⟩,(up h 120 [119, 128, 104] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x12620c09803)) (.fork (leaf 0x19224444809) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xff5f725e)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x120890)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x13365f4bc)) (leaf 0x1c23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x17e2ec4f89b)) (leaf 0x1422644a889)) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x114e22442)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0xe3dc037e)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x14d69328a)) (leaf 0x1e23b4758cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x7a0ec1a833)) (.fork (leaf 0x16228448889) (leaf 0x2bd))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x10a60d418)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0xd85a9248)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x13ee76282)) (leaf 0x1ee3bc748e7)))) (.fork (.fork (.fork (.fork (leaf 0x105127) (leaf 0xb956b236)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x13a844)) (leaf 0x1ea35469855))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xf15db256)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xf21dc39857) (leaf 0x1626bd578)) (leaf 0x1ee35c5b877))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(inc h 22 5 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(prev h 37 4 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 76 [74, 80, 68] (by decide))⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 28 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(prev h 14 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 44 7 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 25 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(inc h 11 4 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 40 6 (by decide))⟩,(up h 115 [116, 119, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 2 (by decide)),(inc h 2 5 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 106 [105, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 18 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 59 [60, 57, 43] (by decide)),(prev h 50 7 (by decide))⟩,(up h 123 [107, 91, 59] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2023fc778df)) (.fork (leaf 0x1021e42c839) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0xf75e725a)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xc05792f0)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x12964b276)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0xde1ac2784b)) (leaf 0x1aa2744a893)) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x10e615266)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xdcdb2362)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x1438d6)) (leaf 0x1d239c728c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x13a2540e815)) (.fork (leaf 0x19a2b44688b) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1035ff260)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xcf597242)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x1021842e821) (leaf 0x13766727e)) (leaf 0x1ba3546689d)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ee39c6b8c7)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0xb215c23817) (leaf 0x1378be)) (leaf 0x19a32c6288d))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xe7dc838e)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0xee1d439863) (leaf 0x148860)) (leaf 0x1fe3bc758e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(inc h 20 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(prev h 4 5 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 34 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,(up h 74 [73, 78, 106] (by decide))⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 26 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(prev h 12 6 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 23 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 8 7 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(inc h 38 5 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(prev h 15 7 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 57 [58, 59, 49] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 119 [117, 115, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x640a813024043084)) (.fork (leaf 0x18624c41803) (leaf 0x1518f2))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x12f8ae)) (leaf 0x1f62fc5e8bb))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0xc758730c)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x10215d) (leaf 0x13165b27a)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x17e2dc4f897)) (leaf 0x13225c4a889)) (.fork (.fork (leaf 0xe616c29813) (leaf 0x113e2043e)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0xe2dbe37a)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x10a16d) (leaf 0x1458da)) (leaf 0x3e8770ec1d63885506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1a224447889) (leaf 0x2b5))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x10960b414)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xd65a5348)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x1ca1a432863) (leaf 0x141852)) (leaf 0x3b0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x11b806)) (leaf 0x1be2844f897)) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x121e3c272)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0x820f41a82d) (leaf 0x12b826)) (leaf 0x1ea2e45a835)) (.fork (.fork (leaf 0xea1cc32835) (leaf 0x1616bb296)) (leaf 0x1fe3dc738d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(prev h 6 5 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(bitC h 45 0 0 (by decide)),(inc h 36 7 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 76 [75, 74, 68] (by decide))⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 28 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(prev h 14 4 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(bitC h 53 0 4 (by decide)),(pinD h 44 1 (by decide))⟩,(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 25 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(prev h 10 7 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 50 [49, 52, 114] (by decide)),(pinD h 40 0 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 79 [80, 75, 111] (by decide))⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 32 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 22] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨⟨(up h 58 [57, 50, 26] (by decide)),(inc h 50 5 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x5b036)) (.fork (leaf 0x1021fc3b86f) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xfb5ef25c)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xc3d802fe)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x12d653278)) (leaf 0x1be35c69857)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x2023e440879)) (leaf 0x16e27c4c897)) (.fork (.fork (leaf 0xe615429813) (leaf 0x110e1a432)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xdfdb836e)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x144858)) (leaf 0x1f63bc7586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x13e26c0f81b)) (.fork (leaf 0x15e27c4888f) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xda17426845) (leaf 0x105e04406)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xd2d9e33a)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x13a66d280)) (leaf 0x2023846f8d1)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0xb355f2bc)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x11de34270)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x12a824)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x15b6af292)) (leaf 0x1f23d4728b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(inc h 21 4 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(prev h 5 5 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 35 6 (by decide))⟩,(up h 107 [105, 111, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 75 [76, 79, 91] (by decide))⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 27 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(prev h 13 5 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 117 [119, 125, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(prev h 24 4 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(prev h 9 7 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 39 4 (by decide))⟩,(up h 112 [111, 104, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(prev h 0 7 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 31 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 48 7 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1322240c809)) (.fork (leaf 0x11e23445883) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1005f93f0)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0xcb58f240)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x1346614c0)) (leaf 0x1b235464859)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1ee39c5b8a7)) (leaf 0x1b22e44c889)) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1368bc)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1288a0)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0x1de1bc2782f) (leaf 0x14fe9828c)) (leaf 0x1da3ac728ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1722d41c835)) (leaf 0x16625449883)) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1338b6)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x12581a)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x1428d4)) (leaf 0x1ee3a4738c7)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xbc5712e0)) (leaf 0x17e27c4781f)) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x125643484)) (leaf 0x1ea3646a895))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x12c8a8)) (leaf 0x16e29c4b837)) (.fork (.fork (leaf 0xee1cc33857) (leaf 0x1656c3298)) (leaf 0x1fe3ec758bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 22 7 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(inc h 7 6 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(prev h 37 6 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 76 [68, 92, 108] (by decide))⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(pinD h 29 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 55 [39, 23, 119] (by decide)),(inc h 45 5 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,(up h 73 [74, 65, 89] (by decide))⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 115 [116, 123, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(prev h 3 4 (by decide))⟩,(up h 79 [71, 95, 15] (by decide))⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 33 4 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨⟨(up h 59 [57, 51, 43] (by decide)),(inc h 51 6 (by decide))⟩,(up h 125 [127, 117, 93] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1021e43b875) (leaf 0x168eca592))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x12d82a)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xbf57723a)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x128649276)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0xba16c2684b)) (leaf 0x13a2644a893)) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x10de14266)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0xdc5b1360)) (leaf 0x1d62bc5582b)) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x142e7e284)) (leaf 0x1e23a4738e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x7a0d40e815)) (.fork (leaf 0x15a2744688b) (leaf 0x1548f8))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x102dfe260)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xce595242)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x1021842e859) (leaf 0x136e6627e)) (leaf 0x1c23746689d)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1da394668c5)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x118e2a26c)) (leaf 0x1a23346584d))) (.fork (.fork (.fork (leaf 0x104139) (leaf 0xe75c738c)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x1021c436851) (leaf 0x153ea028e)) (leaf 0x1da394668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 4 3 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 34 3 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,(up h 74 [73, 76, 78] (by decide))⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 26 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(prev h 12 5 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 41 7 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 23 5 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 8 5 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 38 4 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 29 7 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩⟩,⟨⟨⟨(bitC h 27 0 1 (by decide)),(prev h 15 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 56 [54, 64, 40] (by decide)),(inc h 46 6 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x610a212422843084)) (.fork (leaf 0x18622c41803) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xfcdf23e2)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xc6d8623e)) (leaf 0x16629451883)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x13065927a)) (leaf 0x1ee37c6b857)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x17a2d44e895)) (leaf 0x1ae2dc4f897)) (.fork (.fork (leaf 0xe615c29813) (leaf 0x11361f26a)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xe25bd24e)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0x149e8c288)) (leaf 0x3e8760eb1c43285506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x7e0dc17827)) (.fork (leaf 0x14224447889) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x108e0a264)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xd5da4246)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x103163) (leaf 0x13be70280)) (leaf 0x3d0760e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xb6565234)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1398c2)) (leaf 0x1a233448851))) (.fork (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xee5d53a8)) (leaf 0x1ea2d459835)) (.fork (.fork (leaf 0xfa1d439835) (leaf 0x15eeb656a)) (leaf 0x1f23dc738d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 21 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 6 4 (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 36 5 (by decide))⟩,(up h 107 [111, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 75 [79, 91, 107] (by decide))⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 28 3 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 14 3 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(inc h 43 7 (by decide))⟩,(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(inc h 25 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 10 6 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(bitC h 48 0 1 (by decide)),(inc h 39 7 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(inc h 1 6 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 62] (by decide)),(prev h 17 6 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨⟨(up h 58 [57, 62, 26] (by decide)),(prev h 49 7 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x5602c)) (.fork (leaf 0x1021f43685d) (leaf 0x14f86e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x12e8ac)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xc357f23c)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x12c651278)) (leaf 0x1be35c698c7)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xee1cc33863)) (leaf 0x1aa2744a815)) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x110619430)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0xdf5b736c)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x146685286)) (leaf 0x1f63b47586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x19a2b44680d) (leaf 0x15687c))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x105603262)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xd1d9c336)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xe619431843) (leaf 0x140850)) (leaf 0x1fe37c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xb255d2b8)) (leaf 0x1ba2744a88d)) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x138840)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xeadce252)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x15a6ad292)) (leaf 0x3c4770ec1d034058070))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(inc h 5 4 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 35 4 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,(up h 74 [78, 106, 10] (by decide))⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 27 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(prev h 13 4 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 42 7 (by decide))⟩,(up h 117 [118, 125, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 24 3 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(prev h 9 5 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(prev h 0 5 (by decide))⟩,(up h 78 [74, 70, 110] (by decide))⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(pinD h 31 0 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 16 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 48 5 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x18620c21803)) (.fork (leaf 0x19226444809) (leaf 0x1528f4))) (.fork (.fork (leaf 0xb212423809) (leaf 0xffdf825e)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0xca58d240)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x133e604be)) (leaf 0x1c23646a859)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ea3945a8a5)) (leaf 0x1722844c889)) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x115623444)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0xe45c1380)) (leaf 0x3b85f0b015e2a85308e)) (.fork (.fork (leaf 0x1de1bc3384f) (leaf 0x14685c)) (leaf 0x1fa3b4758e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1a22c448889) (leaf 0x63e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x10ae0e41a)) (leaf 0x2023045c8b1))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0xd95ab248)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x1ce1a433863) (leaf 0x13f6774ec)) (leaf 0x1de3a4738a7)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xba56d236)) (leaf 0x1be27c4b88f)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x124e42274)) (leaf 0x1ba3646a8c5))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xf25dd256)) (leaf 0x1ee2e45b8b3)) (.fork (.fork (leaf 0xfe1dc39857) (leaf 0x14c8e8)) (leaf 0x3e47b0f41d03605c078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 22 6 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(inc h 7 4 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 37 5 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 76 [80, 68, 92] (by decide))⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(prev h 28 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(prev h 14 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 118 [117, 114, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(finish h)⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 25 7 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(inc h 11 6 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 51 [52, 49, 115] (by decide)),(prev h 40 7 (by decide))⟩,(up h 115 [116, 119, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(inc h 2 7 (by decide))⟩,(up h 79 [75, 71, 111] (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 33 3 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 18 7 (by decide))⟩,(up h 91 [92, 89, 123] (by decide))⟩,⟨⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 51 1 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x5)) (.fork (leaf 0x102a03) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x10b13f) (leaf 0xf85e925a)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xc157b2f4)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x12a64d276)) (leaf 0x1be3646b857)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xea1cc2a853)) (leaf 0x16a2744c895)) (.fork (.fork (leaf 0xae15429813) (leaf 0x134838)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xdd5b3364)) (leaf 0x17a2b45582d)) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x145683286)) (leaf 0x1d239c72869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x13e25c0f817)) (.fork (leaf 0x19a2744888d) (leaf 0x1558fa))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x103e00260)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x122894)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x137e6827e)) (leaf 0x1fa3746a89d)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1b235c6a8d3)) (leaf 0x17627c4d81b)) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x11ae2e26e)) (leaf 0x19a32c4684d))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1298a2)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x156ea6290)) (leaf 0x1de3ac7386f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(forced h 1 0 (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(inc h 20 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(prev h 4 7 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 34 7 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,(up h 74 [76, 78, 90] (by decide))⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(prev h 12 7 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 42 5 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 23 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 38 6 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 77 [79, 93, 13] (by decide))⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 30 4 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 47 5 (by decide))⟩,(up h 119 [117, 115, 55] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x13224444809) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xfedf625e)) (leaf 0x1f62f45d8b3))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0xc8589310)) (leaf 0x1ca2a4528a3)) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x132e5e27c)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ee35c5b897)) (leaf 0x1722644b889)) (.fork (.fork (leaf 0xea1742a853) (leaf 0x114621440)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0xe35bf37c)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x14ce9228a)) (leaf 0x3e8770ec1d6388650aa))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1622b41882d)) (.fork (leaf 0x16224446889) (leaf 0x2b9))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x109e0c416)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x124898)) (leaf 0x1d62bc568ab)) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x13de74282)) (leaf 0x3d0760e81ca38862064)))) (.fork (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0xb8569236)) (leaf 0x1be2844f88f)) (.fork (.fork (leaf 0xc21642b849) (leaf 0x122e3e272)) (leaf 0x3a43c86d0d61a630849052))) (.fork (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xf05d9256)) (leaf 0x16a2944a835)) (.fork (.fork (leaf 0x1ea1d439835) (leaf 0x161ebc576)) (leaf 0x1ee39c6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 22 4 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(prev h 6 7 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 37 3 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 76 [75, 68, 92] (by decide))⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(prev h 28 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(prev h 14 5 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 44 6 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 25 5 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 40 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(inc h 2 3 (by decide))⟩,(up h 79 [80, 71, 111] (by decide))⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 32 6 (by decide))⟩,(low h 105 [107, 109, 97, 121, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 18 3 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨⟨(up h 58 [57, 26, 122] (by decide)),(prev h 50 6 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x6a054)) (.fork (leaf 0x1021fc3783f) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xfbdf025c)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xc4d82302)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x13d84a)) (leaf 0x1ae34c63857)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x2023fc4087f)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x11161b434)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xe05b9370)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x148e8a288)) (leaf 0x1f63ac6586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x14227c1081f)) (.fork (leaf 0x15e27c4780f) (leaf 0x15787e))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x106e06262)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x123896)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x13ae6e280)) (leaf 0x3846f0dc1b034050060)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xb4561234)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x11ee36270)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x820f41d835) (leaf 0xecdd2254)) (leaf 0x1722d459895)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x15deb4294)) (leaf 0x1fa3d4728d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 21 5 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(prev h 5 7 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 27 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 13 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 43 5 (by decide))⟩,(up h 117 [125, 101, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 24 6 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 39 5 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(inc h 1 2 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 31 5 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 26] (by decide)),(inc h 17 3 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 49 5 (by decide))⟩,(up h 122 [126, 114, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x19222424809)) (.fork (leaf 0x19623445883) (leaf 0x1538f6))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1308b0)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x121812)) (leaf 0x3482d0560a814a28842024)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x134e624c2)) (leaf 0x1f23646a859)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1de3ac578ab)) (leaf 0x13e2744d893)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x11762726c)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0xe65c5250)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0x108a0f) (leaf 0x150e9a28c)) (leaf 0x1fa3b4758ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x20230440841)) (leaf 0x16626c49883)) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x10ce12266)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xdb5af24a)) (leaf 0x1d62bc558a3)) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x141e7c284)) (leaf 0x3d8740e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xbd5732e4)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x126645274)) (leaf 0x1ea3544a855))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xf45e1258)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xee1cc2b837) (leaf 0x165ec4586)) (leaf 0x2023f47d8dd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 82 [81, 84, 86, 90, 66, 18] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(prev h 37 7 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 77 [78, 79, 73] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 29 4 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 15 4 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 45 7 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,(up h 73 [77, 65, 89] (by decide))⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 26 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 12 3 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 41 5 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(prev h 3 6 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 33 6 (by decide))⟩,(up h 106 [122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 19 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 59 [57, 43, 27] (by decide)),(prev h 51 7 (by decide))⟩,(up h 126 [125, 128, 110] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x106a0b) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xf5de4258)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x11d88a)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0x13b8c6)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xde19c27847)) (leaf 0x3485909a12c25049812)) (.fork (.fork (leaf 0xe214427811) (leaf 0x10d613424)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0xdc5b124a)) (leaf 0x1d62bc5588b)) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x14267d4f8)) (leaf 0x3d8770e81ce38863066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0xde13c1780f)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x154878))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1025fd3f8)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xcdd94242)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0x10aa13) (leaf 0x13666527e)) (leaf 0x1c23746a89d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x17e2ec5b8b3)) (leaf 0x13e2744d81b)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x11862926c)) (leaf 0x1a23346588d))) (.fork (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0xe75c7250)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0x1021c437831) (leaf 0x15369f28e)) (leaf 0x1e23b4728cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 19 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(pinD h 34 1 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,(low h 73 [74, 75, 77, 89, 105, 9] (by decide))⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 26 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(inc h 12 5 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(prev h 41 6 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 23 4 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(inc h 8 4 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(inc h 38 3 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 77 [78, 79, 13] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 29 6 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩,⟨⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(inc h 15 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(inc h 46 5 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x2102202402803004)) (.fork (leaf 0x14622c41803) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xca15422843) (leaf 0xfcdf225c)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xc658523e)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x12fe5827a)) (leaf 0x1be35c63857)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x17e2bc4f88f)) (leaf 0x1ae2dc4b893)) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1358ba)) (leaf 0x1101c7))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x12781e)) (leaf 0x15e2ac4782f)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x14968b514)) (leaf 0x3e8770eb1c43285506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x15a29416825)) (.fork (leaf 0x12223c46889) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x1328b4)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xd55a3246)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x2c4388350660c818c21022) (leaf 0x13b66f4dc)) (leaf 0x3d0760e81ca31052064)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xb5d64234)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0xc21642b855) (leaf 0x139842)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xee5d5254)) (leaf 0x16a2cc52835)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x15eeb6294)) (leaf 0x1ea3946a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 21 7 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(inc h 6 3 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 36 4 (by decide))⟩,(up h 107 [111, 99, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 75 [73, 91, 107] (by decide))⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 28 1 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(prev h 43 6 (by decide))⟩,(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 10 5 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(prev h 39 6 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 1 5 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 17 6 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(inc h 49 7 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x87)) (.fork (leaf 0x1021f43a85d) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x12e82c)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xc2d7e23c)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0xc21742d855) (leaf 0x12be50278)) (leaf 0x1b235c4b857)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0xea1cc32863)) (leaf 0x1aa2d44e895)) (.fork (.fork (leaf 0xb615429813) (leaf 0x110619268)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0xdf5b724c)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x145e84506)) (leaf 0x1f63b4758cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x13a26c0e81b)) (.fork (leaf 0x19a2744680d) (leaf 0x185703604))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1318b2)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xd1d9c244)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1386694d0)) (leaf 0x1c237c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xb1d5c2b6)) (leaf 0x17a2744a88d)) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x11c63126e)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xea5cd252)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1498e2)) (leaf 0x2023c4748b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(inc h 5 3 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 35 3 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,(up h 74 [78, 90, 106] (by decide))⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 27 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(inc h 13 4 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(prev h 42 6 (by decide))⟩,(up h 117 [118, 125, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(inc h 9 5 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 38 7 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(prev h 0 4 (by decide))⟩,(up h 78 [74, 70, 94] (by decide))⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(inc h 30 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 16 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 120 [116, 128, 88] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x14620c11803)) (.fork (leaf 0x15226444809) (leaf 0x152874))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xff5f73ec)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0xc9d8c240)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x133e6027c)) (leaf 0x1c23646a899)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1da394568a5)) (leaf 0x1b22644a889)) (.fork (.fork (leaf 0xea1642a845) (leaf 0x11562326a)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0xe45c124e)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x14d693524)) (leaf 0x1e23b4758ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xea1cc1a833)) (.fork (leaf 0x1a228448889) (leaf 0x2bf))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x10ae0e264)) (leaf 0x17e2bc4f83f))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xd8daa248)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x13f677282)) (leaf 0x1de3a4738c7)))) (.fork (.fork (.fork (.fork (leaf 0x107127) (leaf 0xb9d6c236)) (leaf 0x17e27c4b88f)) (.fork (.fork (leaf 0xf21642b849) (leaf 0x13a8c4)) (leaf 0x1aa34c4a855))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xf1ddc256)) (leaf 0x1722dc598a7)) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x14c868)) (leaf 0x2023e47b8e9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 22 5 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(inc h 7 3 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 37 5 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 28 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(inc h 14 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(prev h 44 7 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 25 7 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 11 5 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 40 7 (by decide))⟩,(up h 115 [116, 119, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 3 (by decide)),(inc h 2 6 (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 18 6 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 124 [123, 128, 116] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x14e86c))) (.fork (.fork (leaf 0x10613f) (leaf 0xf7de825a)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xc0d7a2f2)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x129e4c276)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0xba16c2a853)) (leaf 0x1aa2d44a893)) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x10e615428)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xdd5b324a)) (leaf 0x1622b45582d)) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x144e82286)) (leaf 0x1d239c728a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0xea1541a815)) (.fork (leaf 0x15a2744888d) (leaf 0x15587a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1035ff3fc)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x122814)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0x1021842c851) (leaf 0x1376674cc)) (leaf 0x1ba3546685d)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1da3ac668cb)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x11a62d26e)) (leaf 0x19a32c6284d))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x129822)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xee1cc31833) (leaf 0x1488e0)) (leaf 0x1de3ac738af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(inc h 20 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(prev h 4 6 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 34 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,(up h 74 [73, 90, 106] (by decide))⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 26 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 12 7 (by decide))⟩,(up h 86 [85, 88, 22] (by decide))⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 42 4 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 23 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(prev h 38 5 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 30 3 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 57 [59, 49, 25] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 119 [117, 115, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x18628c41803) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xfe5f525e)) (leaf 0x17e2f45d83b))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0xc7d8830e)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0x10915d) (leaf 0x13e84c)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1be35c4f897)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x11462126a)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0xe35bf24e)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x14c69128a)) (leaf 0x3e8770ec1d63886506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x7e0ec1782b)) (.fork (leaf 0x14224446889) (leaf 0x2b7))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x109e0c264)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x124818)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x1418d2)) (leaf 0x3d0760e81ca38852064)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0xb7d68236)) (leaf 0x17e2844f88f)) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x12263d272)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x12b8a6)) (leaf 0x17a2d452835)) (.fork (.fork (leaf 0xea1cc2a835) (leaf 0x161ebc296)) (leaf 0x1fe3dc738b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 22 3 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(prev h 6 6 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(bitC h 45 0 4 (by decide)),(pinD h 37 0 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 28 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 14 5 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(inc h 44 5 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 25 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(pinD h 40 1 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(inc h 2 2 (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 32 5 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩,⟨⟨(up h 58 [57, 42, 26] (by decide)),(inc h 50 6 (by decide))⟩,(up h 123 [127, 115, 91] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x6704e)) (.fork (leaf 0x1021fc3b83f) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xfb5ef3dc)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xc4581300)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x12de54278)) (leaf 0x1ae34c63897)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x2023f44087d)) (leaf 0x1ae27c4c897)) (.fork (.fork (leaf 0xb615c29843) (leaf 0x11161b268)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0xe05b924c)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x1448d8)) (leaf 0x1de3ac658ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1422741081d)) (.fork (leaf 0x15e27c4788b) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x106605262)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x123816)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x13a66d4d8)) (leaf 0x2023846c8d1)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x11a804)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x11e635270)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x12a8a4)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x14a864)) (leaf 0x1f23d46a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 21 4 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(prev h 5 6 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 35 7 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 75 [76, 79, 107] (by decide))⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 27 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(inc h 13 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 117 [119, 101, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(inc h 24 5 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 39 4 (by decide))⟩,(up h 112 [108, 104, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 31 4 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x15222414809)) (.fork (leaf 0x13623445883) (leaf 0x153876))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x130830)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xcbd9031e)) (leaf 0x1ca2b452825)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x134e6227c)) (leaf 0x1f23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1622bc568ab)) (leaf 0x3605c0a01322584a018)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x116e2626c)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0xe5dc4250)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x15069928c)) (leaf 0x1fa3b4758cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1722dc1c837)) (leaf 0x1a625c49883)) (.fork (.fork (leaf 0xa213c26811) (leaf 0x10c611266)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x12589a)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0xee1bc33827) (leaf 0x14167b284)) (leaf 0x3d8770e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xbcd722e2)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x125e44274)) (leaf 0x1aa3144a855))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xf3de0258)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x165ec4298)) (leaf 0x110a1f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(prev h 7 7 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 37 7 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(low h 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 29 3 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 15 3 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 45 6 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,(up h 73 [75, 65, 105] (by decide))⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 26 3 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 51 [55, 59, 19] (by decide)),(inc h 41 4 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(prev h 3 5 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 33 5 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 19 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(inc h 51 7 (by decide))⟩,(conC h 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1021e43a859) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x12d8aa)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xbfd782ee)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x128e4a276)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0xbe16c2784b)) (leaf 0x16a2744a893)) (.fork (.fork (leaf 0x1a214427811) (leaf 0x10de14426)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xdcdb224a)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x142e7e4fa)) (leaf 0x1f23a4738e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0xba1540e815)) (.fork (leaf 0x19a2744688b) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x102dfe3fa)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xced96242)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0x1021842e851) (leaf 0x136e664ca)) (leaf 0x1fa3746a8cd)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ea3946a8c5)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0xee1642b847) (leaf 0x13783e)) (leaf 0x1ba334658c5))) (.fork (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0xe7dc8250)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1546a128e)) (leaf 0x1e23bc758e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(prev h 4 4 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 34 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,(up h 74 [73, 78, 90] (by decide))⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 26 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 12 6 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(prev h 41 7 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 23 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(inc h 8 6 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(prev h 38 4 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 13] (by decide)),(inc h 15 7 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 46 7 (by decide))⟩,(up h 119 [120, 117, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x2402803004003004)) (.fork (leaf 0x14624c41803) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x12f82e)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xc758723e)) (leaf 0x1662ac51883)) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x130e5a27a)) (leaf 0x1ee35c4b857)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ba3544e895)) (leaf 0x16e27c4b817)) (.fork (.fork (leaf 0xe616c29843) (leaf 0x113e2026a)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xe2dbe24e)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0x10616d) (leaf 0x149e8c516)) (leaf 0x3b8760eb1c43285506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x620bc1682b)) (.fork (leaf 0x16224447889) (leaf 0x2b3))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x10960b264)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xd5da4346)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x105163) (leaf 0x13be704de)) (leaf 0x3d0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xb6d66234)) (leaf 0x14227c4b88f)) (.fork (.fork (leaf 0xf21642b855) (leaf 0x12163b272)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xeedd63aa)) (leaf 0x1722d452835)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x14b866)) (leaf 0x1f23dc738b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 6 5 (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(inc h 36 6 (by decide))⟩,(up h 107 [123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 75 [79, 91, 11] (by decide))⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 28 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 14 4 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(bitC h 53 0 2 (by decide)),(prev h 43 7 (by decide))⟩,(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 25 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(prev h 10 6 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(bitC h 48 0 2 (by decide)),(prev h 39 7 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(inc h 1 7 (by decide))⟩,(up h 79 [80, 75, 71] (by decide))⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 32 3 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(prev h 17 7 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x5702e)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xc611421803) (leaf 0xfadee25c)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0xc357f2fc)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x12ce52278)) (leaf 0x1ee37c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x2023c440871)) (leaf 0x1ae2644b893)) (.fork (.fork (leaf 0xe615429843) (leaf 0x110e1a268)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0xdfdb824c)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x146685508)) (leaf 0x1f63bc758cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0xbe16c0f81b)) (.fork (leaf 0x13e2444788b) (leaf 0x1568fc))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x105e04262)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xd259d338)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0xe619431823) (leaf 0x1408d0)) (leaf 0x2023846f8d9)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xb2d5e2ba)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1388c0)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xeb5cf252)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x15aeae292)) (leaf 0x1f23d4728d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 21 3 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(prev h 5 4 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 35 5 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 75 [76, 73, 107] (by decide))⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 27 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(inc h 13 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 42 7 (by decide))⟩,(up h 117 [119, 125, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(inc h 24 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(prev h 9 6 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 112 [111, 108, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(prev h 0 6 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 31 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 16 7 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 48 6 (by decide))⟩,(up h 122 [124, 114, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x12222408809)) (.fork (leaf 0x1922a444809) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xa212422809) (leaf 0xffdf83ee)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0xcad8e240)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x13466127c)) (leaf 0x1f23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1de39c578a7)) (leaf 0x1b22844c889)) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x13683c)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0x128820)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x1468dc)) (leaf 0x1da3ac728cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0xee1cc1b833)) (leaf 0x340580a012223846010)) (.fork (.fork (leaf 0xc21442784d) (leaf 0x133836)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0xd9dac248)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x142854)) (leaf 0x1de3a473867)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xbbd702de)) (leaf 0x1be2fc4f88f)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x125643274)) (leaf 0x1b235462895))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x12c828)) (leaf 0x1ee2dc59897)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x164ec2298)) (leaf 0x1fa3ec758bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 22 6 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(inc h 7 5 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 37 6 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,(low h 72 [71, 70, 80, 88, 104, 8] (by decide))⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(inc h 11 7 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 115 [116, 119, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(prev h 3 3 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 33 4 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(inc h 51 5 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x85)) (.fork (leaf 0x104a07) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x10ca17) (leaf 0xf8dea25a)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x11e80c)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x13c848)) (leaf 0x1b235c63857)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0xee1cc2b853)) (leaf 0x1aa2744c895)) (.fork (.fork (leaf 0xb615429843) (leaf 0x1348b8)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x12681c)) (leaf 0x17a2c4568a5)) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x145683504)) (leaf 0x1f23a4728c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0xee15c1b817)) (.fork (leaf 0x19a2b44888d) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x103e003fe)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xd0d9a244)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x137e684ce)) (leaf 0x1fa3746689d)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xb0d5a2b2)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x11b62f26e)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xe95cb252)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1576a7290)) (leaf 0x1de39c5786f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(forced h 1 1 (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 20 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,(up h 74 [76, 78, 106] (by decide))⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(prev h 42 5 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(prev h 23 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 9 3 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 38 6 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(prev h 0 2 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 30 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(inc h 16 3 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 47 6 (by decide))⟩,(up h 119 [115, 87, 55] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x11620c05803)) (.fork (leaf 0x15224444809) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xfedf63ea)) (leaf 0x17a2ec5983b))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x120810)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x13365f27c)) (leaf 0x1c23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x14227c4e89b)) (leaf 0x1b22644b889)) (.fork (.fork (leaf 0xea1742c855) (leaf 0x114e2226a)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0xe3dc024e)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x14ce92522)) (leaf 0x1e23b4758e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1622bc1882f)) (.fork (leaf 0x1a224446889) (leaf 0x2bb))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x10a60d264)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xd7da8248)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x13e675282)) (leaf 0x3d0760e81ca388620a4)))) (.fork (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0xb8d6a236)) (leaf 0x1be2fc5089f)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x12363f272)) (leaf 0x10f1d3))) (.fork (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xf0dda256)) (leaf 0x1ea2d44a835)) (.fork (.fork (leaf 0xea1942a835) (leaf 0x1626bd296)) (leaf 0x1ee39c5b877))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 22 4 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 37 4 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 76 [75, 68, 108] (by decide))⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(inc h 28 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(inc h 14 6 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(prev h 44 6 (by decide))⟩,(up h 118 [117, 120, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 25 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 11 3 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 40 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(inc h 2 4 (by decide))⟩,(up h 79 [80, 95, 111] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 32 7 (by decide))⟩,(bitC h 40 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 18 4 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨⟨(up h 58 [50, 42, 26] (by decide)),(inc h 50 7 (by decide))⟩,(up h 123 [115, 91, 59] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x6d05a)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x150870))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xfbdf03de)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x11f80e)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x13d8ca)) (leaf 0x1ee35c69857)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x17a2b44e88d)) (leaf 0x16e27c4b893)) (.fork (.fork (leaf 0xb615c29813) (leaf 0x111e1c268)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xe0dba24c)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x148e8a512)) (leaf 0x1f63ac5586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x7a0d416825)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x1578fe))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x107607262)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xd45a1246)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x13ae6e4da)) (leaf 0x1d239462865)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0xb4d62234)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x11f637270)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0xed5d3254)) (leaf 0x17a2d4598a5)) (.fork (.fork (leaf 0xf21d439835) (leaf 0x15e6b5294)) (leaf 0x1fa3d4728b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(filled h 44 (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 21 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 107 [105, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(up h 75 [73, 79, 91] (by decide))⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 27 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 13 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(prev h 43 5 (by decide))⟩,(up h 117 [125, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(inc h 24 7 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(inc h 10 3 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 39 5 (by decide))⟩,(up h 114 [116, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(inc h 1 3 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 31 6 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 17 4 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩,⟨⟨(up h 58 [57, 60, 26] (by decide)),(inc h 49 6 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x13a2340e80d)) (.fork (leaf 0x15623c45883) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x101dfc260)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x121892)) (leaf 0x10f1a5)) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x13f84e)) (leaf 0x1b23544c859)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1f63ac5d8ab)) (leaf 0x13e2744d88b)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x11762744c)) (leaf 0x1d63346584b))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0xe65c5388)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0x10c16f) (leaf 0x14785e)) (leaf 0x1da3ac668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0xea1942a845)) (leaf 0x1a626c49883)) (.fork (.fork (leaf 0x1a214427849) (leaf 0x10ce12422)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xdbdb024a)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0x2d03a0380690cc19024028) (leaf 0x141e7c4f6)) (leaf 0x3b8740e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xbdd742e6)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0x126e46274)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xf4de2258)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0x14d86a)) (leaf 0x2023f47a8bd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 23 3 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(pinD h 8 1 (by decide))⟩,(bitC h 17 1 1 (by decide))⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 77 [78, 79, 69] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 29 4 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(prev h 15 4 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(bitC h 54 0 5 (by decide)),(pinD h 46 0 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,(up h 73 [77, 65, 105] (by decide))⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 26 4 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(inc h 12 4 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(low h 52 [51, 50, 56, 36, 20, 116] (by decide)),(prev h 41 5 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(prev h 3 7 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(inc h 33 7 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 19 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 126 [128, 122, 94] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x37466e889d69c7337444ea4e379ba2274a71acdd113a138ce6e889ce9c6337d44e34e2f9bbe25d2716cddf12e538ae6ef89709c53377c4b74e279bd6254a6f2cde5128538966f289409bcf379c49a4ddb9bce24ca6f7c9251bde376c48b4e239bde244a710c8130d41387e407853c9c3b204c22f4e1b902201f270cc80d00d1385e191881e9c2b0c641834e13853e36b2708c5470b61383e28985151059383634987890ed1382e34987890d71330e6618dac9c132c045818e078462206a702cae31b762b92701c6090c1618343078db30dc21b8c4164e018276205a6ffc8111bc203ba6fec7cb102e010c40d4dfb902a166c44f85989bf3252c4a68d21892a019c40e4dd7894e01ec40c4dd1939636e44e64dd393d227ac6f0c553102e03ac2aa88189bbb276443189da9bb328145038dd58226046c40a856f102d378e4fb8dc113f137ce4dc89b710b6263a6fbc0bb134537d66fa89b3134637a46fa8ded1bbe26cc6fb896512ea261c6fa8ddf1bd626cc6fb89b5133626744c7898312e637cc4b14de992f221644bd4df79346256c426895c9beb37d46fb8ddf12ee37b44b48de912b237944a48de31baa37646ee8de11ba637446398c7111b137466e888e69ba7374c47a4de19bc223fa6eecddd121937666ec891c9bab37544964de39bc624ea6fbcddf1bda37ac6f28de7131626344bd897512ca259c4ae8955128624d46fb8ddb1bae245448b8911120a34844814df7924a13c44904df59bbe37b46f5899f1342263c6f8898712ea259c6f9c953129621244a64df1931e25e4429897a9bdf37bc4808db5120537be6eb89049bbf25ac6df896c9bdb37ac6f489569bd737ac6f68ddf1bb6375c49389291242245448b8911120a347c4814ded9bce24da6f5cde5128937a66f48de71bc624e26f4cde5128d379e4978dbd1261379649e8db7127d378e6ea8ddf125537566ec8dd5123537666ee8dd9121537766f08ddd11f937866f08de318e231bc46b4de39ba223926f0cdd311e5377e6ea8ddb123137566ec8dd5121137666ee8dd911f537766ee8ddf18de31b446a4ddf9ba2238a6eecdd311e1376e6ea8dd7120d37566ec8dd511f137666ec8ddb18da31ac4694ddb9ba223826eccdd311dd375e6ea88f71bae37646348c67119d37666e888dc9baf374c4754dd59baa375c6358c6911a1375e6e888de9bab23b46e9c81111d1374640688da9b9f002444e800a9b9b002444d800a9b97002444c800a9b93002444b800a9b8f0024448800a9b8b002443e800a9b87001441e80069b83001441d80069b7f001441c80069b7b001441b80069b77000441a80029b73000441980029b6f000441880029b6b000441780029b67204c40788289b63204440688269b5f203c40988249b5b203440888229b5720240054da9900e002a6d3c80500153696401800a9b471ffc0054da18ffa002a6cfc7f3001536763e9800a9b371f440054d998eb6002a6cbc759001536563ab800a9b271adc0034d918d6a001a6c7c6b3000d363635880069b171abc0034d898d5a001a6c3c6ab000d361635480069b071a9c0034d818d4a001a6bfc683000535f634080029af719fc0014d798cfa000a6bbc67b000535d633b800a9ae719d40054d718ad2001a6b7c567000d35b62b280069ad7158c0034d698ac2001a6b3c55f000d35962ae80069ac7156c0034d618ab2001a6afc557000d357629380029ab714940014d598a46000a6abc4b9000d355625b80069aa712d40034d518966001a6a7c4b1000d353625780069a9712b40034d498956001a6a3c4a9000d351624080029a8711fc0014d4188fa000a69fc47b000534f623c80029a7711d40034d3988e6001a69bc471000d34d623780069a6711b40034d3188d6001a697c469000d34b623380069a5711940034d2988c6001a693c4410005349621f80029a4710f40014d218876000a68fc4390005347600384370009346e00384350009346600384330009345e003843100093456003842f0009344e003842d00093446001842b0001343e00184290001343600184270001342e00184250001342600184230001341e00184210001341620e80089a07106c0044d018832002267fc415001133f6209800899f710440044cf98812002267bc407001133d6202800899e70f140044cf187860022677c3c1001133b61a5800899d70d240044ce9868e0022673c3450011339611c800499c708dc0024ce1846a001266fc2330009337610e800099b7086c0004cd98432000266bc21700013356109800899a708440044cd181fe0012667c0fd0009333607d8004999703e40024cc981ee0012663c0f5000933160678000998703340004cc18196000265fc0c9000132f60638000997703140004cb98126001265bc091000932d60478004996702340024cb181160012657c089000932b60438004995702140024ca981060012653c05b0001329602c80009947015c0004ca180aa000264fc051000932760278004993701340024c998096001264bc049000932560238004992700a40004c91804e0002647c025000132360028023000d322e0028021000d3226002801f000d321e002801d000d3216002801b000d320e0028019000d32060008017000531fe0008015000531f60008013000531ee0008011000531e6000800f000531de000800d0005) (q (ReplayFast.packedGroup 6 0x3f362e1815f1b66370c6d84fcb95923eb45634fc995362a745468a8f150221ec53c4fc78e6a20b27e2c5fb10313f0e40f830510a20c3a7e0ce6d07b13efe05881da9f7b050440b4fbb8cca205a7dcc28906153ede1858885060939c673888209f6b207c189832f061d3ece08881e103b13ec61d7810907213ebe2b985791b5d3eb60fe867110313eae0f381d29f5306040bf8dac9f4f0cdc19c8fa5894a13ea76bced7104137be40b85511e4138c608881d29bef34c469c86ce9be30bf4396881c9bbf09b440d4ded8b0e16246d74deb9b6a110a6fac5830afa36ba716c0df0a762052717ccc519b636b26e8c8190a92182c2ff4dd38f6e3d726f1c2e705c620aa6eecb55050e2d5a7d0cfa11bba378c6e98e3913ce37447178e2d1bea37ac6f68ddf138e26dc4e489791be237dc4bd89b9099e25326fbc95312ce37dc4bd89b909ca25726fbc97512c625cc4c4899b1bee26ba716ce2d130638c46f989969c5f38c46f98e2f133626c46fa89c89bbb37645084fa1944a288c7d08a131bba28527d0ce3913c639047248de79bb2283a71cce391bce37944d88fa11c5e26726f3c9c51bca26ac4d189c3137221744db4de59f4226644cb8df11f4738ac4bf4fa19c5638b44c24e2b9c563e847d18de51bce3e7c6f74fa39bf225427d0cf8912c13e7e40d8f9f1242117448f4f9f902e2484022891e9f3b2b546e28ad69f372c3c6e18b109f33206c58e881f049e2c7a7cbcbbf1dba2f027cacc0b0f8230327c9cc351ea230ca713cc551b9a315a7c8cc5d1b9e317a717ce2d131238bc7c48ded12c938b67168f911bf2389a7c8cf8912c53e3e0ce88189f1b20642a886650c053e2e54681c1151d3e264ad8dd712b93e1e4db89b90a42146c6d94f8588a6203401c4f8380c201727c0c8170276332409e4f7f8452092410f4f7d889616727bdc5470b5d3de63a3874110593dd66dd82431ee93dde6c88db29eeb088410f4f1186460c6478884dc9ee71ee43d34f719bc2375c2fc819c9edf12f425f8dae9edb1edc3d34f6b8ed2231c3b54f698dfe20727b3c8171e4235842d64f6590323cc47b1c0731b613d865cc8b9b1df61cf440e4e138536384a7afc1a710313d763d288bd0f553d6e1e988209eb30b5c67082da9eaf2054088839902413d562cb88149ea70aac40f4f5187da20827a7c4ff1e6e3d362848db29e97212c0c64f49902a036c0a281249e8f06ac06d818e9e8b059c02e4f43813e028c6d64f4186c20d7c6d64f3f87260e5c4154f3d90363b741384f3b8dbe1b946d94f39903a1c1446387069e6f13fc6a484fa9e6b1c0440e4f3383560692798c19d0346332c797c1ad1b613cb628e851f10593cae3c587870f0a1e246d985170a3220b2794cbf30f1a2fd2793c7390e7e36ca792c7b70d761e92791c189108a0632790c5a9102d3c7e0ff810503a93b061458ec09e3b122426c4f1b8b92171c4164f19999236c278bcc3b080230f278ac6190c2620b2789c865027d3c46247881c9e1f1aec3684f0d84d6206a785ca4114ad3c2654681b1151d3c1e384881c9a7b34f46ad8dae9db30d3c76c4f059af235fc3684f038a6214a277cc6db1df13c066a38d4f0a013bfe60f8dc918413bf643a81d29d4307e47504efb97320bac5cd4ef98a1a1d7274ec64f1d393bde14583d29deb207c184888b06093bce2b687a69de32dcc5c24eef9792371c5e54ee1987e3b82776c81f053a0c12775c35907993ba644683d49dcf181440c4ee586a60f3a771c4851b653b3e7678ed50efd3aae7558c489dc33aac6234ead9d5a207276fc7870f0a20b276ec33f10353b6e33686690ce63a8440c4ed987ce0f5a76bc3d710e60f32766cecd0a013b566c68d910d9d3b4e0ea887103a13b4632784c109b53b3e6c08d830d9d3b3645185029d9320543278ec89d97182c3024ec98aee3b1e40a85971ace165275fcebf10293b16198881a9d8712f42414ec187ce0f4275fcd6f1ad6164a75ec5351b653aee183881e9d730fac75bc16907a53ad62e985289d670fac1e94ea98fda3aa2758cdff01023abe1de80f29d5b0afc43f82c09d57310c6e58c449d5315442fd4ea789f622bc27e4ea58c9e130426c4ea38aee1ea2746ce8d103d3a860bc81d09d3f050c40b4e9d8cbe3a6e0b881d29d330c1440f4e9789b222bc26b4e958612207a749c8150b2a22ec2c94e91903e1d243a8881d05220c1a747cd551b2636ca746c7490ea22074144830c9cd739ac40e4e8b90363a24441826a9d1309bc40d4e879b96102a742c337103539fe40a864f0aee39fa741c3d110413a0634586d09cff205422887bf0b2939f6120823b1b5939ee0f1817103ad39e66dc852f0ae614a273bc2e905ca36c273ace75105605740a385aa9ceb052c0b085aa9ce704f440b4e7187f60f32737c3ff0fe22062734c7291cd139b615382a91b5939ae6c587051cd31cac6d94e67902e16cc45b85ac9ccb21e42f84e6387fa0f32730c6950f121d9a72fc6e70dd236ba72ec3cd1cb70a941518dac9b1720743808d8b0e093966149828f1b59395e14c82971b59395613a827b1b61394e6328c749c0b38145774e519c0a2bb2727ce0515d539367028ae89c9738145734de39bc6280a724cde31401391e6f189fe9c8b378c4fe4e439bc627ea6e9cdd313e939066e989f29c7f374c4f84e3d9ba627ba71dcdd313d9) (ReplayFast.packedGroup 6 0x38247e58b5a9c133e647048b469f333e647268e471c962be27cccf99166139368488e4d21262afa848d08f21222aa2847d08d211e2a52846cf9f211a29fa7cfcf9f211629a27cfce331f3e2962719ce3b1c66290a71dcdd91c7628ba6ecce431bb2286a6e3c7451b8e3be27e6c5c102b63f3275ac57b1b7215342998eb4a1af1fec35150d58ff61182869c20f041943461a1832aa19f100c1b350cd880603c27c9c40300d9389e20783809f2b103c0e24e2b881a0ca271cce391c553e2671c89a71f123e544df4e439c72390c71389a89dff3bfc7c950999dfe426284ad0952131432e5f88bfca1932fbc5fe50c797e22fea862cbef17f5430e5ec8be4a1832f645f150bf9762389285ecb97174d42ee5ca8ba6a1732e5c5d250b7972a2e9285acb73170d42ce5ba8b84a1632d445b250af96a62d9a856ce35167538165598e04a1572ad470250a995162a7a853ca89153d42965458aa0a147297c53950a194c229d27d0cfa1149d427e7d08a4c9c57269c7214e399c7238ac4c04e3992fa2652729cc4d1ca538de6258e529c8331346284e499896314284ed09d146d379e84e8a349f4342747d08a389c8b391450e509da13a379c7248e411c6e38e44f2509d9c8a288284dce45143d394e6278e529d5731047554f9398623e4a84ccc2f1f253f966168fe4a12f30ac7f24eff98123bfa84acc071dfd388e6028e229f2f300c7114ddb9802376a712cbbd1c4937e65dd8df89ddf2ee47778f9717853bbe7778bcc9f972d0c704cf99165938d657f8e349c7b2bf471e4e3f95f638fa7cdcaf71c8d3e667258f991f362bd47048b049f373e6c5894f999f322c82702cac51c0939465618e509c9f2b047274f9d957a3932725d0931c963e7455d8fcb15953e767ce8ad8a1272a94848ca91211f29ec846ca65211729547cfca3f1c6728ac71dcdd9142d390e4de8f889bb33e546ec8e431c7627744dd8e329bb337645044f95934a389e4be89909c5324447144f91921e38a2729ce531f22389c62d4f919f22318a729ce531f2a389c62c4f959f22318277fceff183a3e546094eff9dfe309a711ce2318363e546084e239dfe30926edcddb18323e546074ddb9dfe308a712ce251f2e2f1a712ceef17a137e66fc8f97178937e67778bce9c6b38d46fc8e09161937e67cd8b1a9c6b3e645944e3d9c7a38d47048b0a9c6b3e6c58c4e3d9f322c9a71fce3f1c7a38245844e3d9f362c5a71fcf991649391e7238e3f1c122c1a71fcf9b1629391e7cc8b229c0b38147238fcb15a5391e7ce8ae09ca339447238fcb15a1391e7ce8ade9c9f393c7238fcb159d391e7ce8adc9c9b39347238fcb1599391e7ce8ada9c8b39147238e3713c238fa722cdd914193e267c48e451c7a38d44ef4f899bb2282a714ce291f1237e47128ddb1c463e7a742c6bf1d0a3a62798cf311031397641083f91cb942260f080dd03193f1e5cc8b9b1ec23f1a843c1111f553dee40b85b71ef542166db805f00b93dfe6dd8f7e9e570c847884f7d902a16e47be4f4b8356036c7a58f469d833b044104f039b723c0a7a2cdb71e893cce40c80e31e653cb63c287871e5a3caa841cdb9022a039c0684f1d898a3c72761cdb71d8542063d987c70f4d41fe7d682089c17370c705507d9372143c4db4f83815236dc03a828d02de3e0a83dc4db114e138283cc1d310d6075a83bc8150242217c091507587aa2082839c3d7104141c66df8094a0df16b440b506d87aa2082835c3cd104141a61eb8820a0cf180c40c50658bfe2062831c601103141862fe8818a0bf371433c505d8b5e205a82dc5b1102d41662ce8814a0af0aec40e50559b761a126e4cdc90fa9372e6e587f4a0a7370c35c4dcd9b9a105a828c30f103d413e186881ea09b0c2c40f504b9b7e12ea824c7071039411e381881ca08b378440880ec9c37375c70d50439b76087a820c705103940fe6de8476a07b371c3ae503b9b72034281cc2bd103940de15f881ca06b0b0c40e50339b8e0d32818c2c1103940be6e0856aa05b36dc02e502b9b6a00aa814c13f102d409e6e08100a04b37241e35023824e2052810c1211029407e6de8052a03b047440a501b8246205280cc1251029405e6dc8528a02b068440c501383462062808c19f1031403e6e28214a01b069440c500b84d2206a804c5991029401e2c98814a00b166c40a50038b2a2052800cdcd10013ffe138881a9ffb099c40d4dcf9b9e202a7fdc3cf10413e8e6db84829ff3373c20f4de9902a15b43df85989bcb1f147a887649fc700dc22a88149c6f38dc7f189c1136e143c4dc4fe39fc637944d18de91bca268c7f18ff91f4626544be8e291f1237e47128ddb1f3e388c487883f122137a64c789931bd23e8a7fcc979013a25ea7fbc1fb03b53fd608f88149fe702bc0558dac9fe3193424984dc9da33b4440a4fef88a23b4270ccd211c313fb651d85bb1479384640b85b71c21399e40b8e671ece16e46d94feb9036099c1358225193a36c27f4c7cb1fcf1ea446587a29f3f3e7c4914de59bca26aa7c9cf9318713f967c98c369fc737944d64df99bf2253a7c4cf8912bd3f863e387a89fbf206403c82031f1d3f7640e86970e961c027edc5ab102d3f56059816f1fa93f6660a87cd182d3f5e5aa827d16ad3f566db82931f053f4e5468611151d3f465cc872d17353f3e5468617151d))) (q (q (ReplayFast.packedGroup 6 0x38ce7c88e291c6538ee7c88e291c75390e7c88e291c8538e67c88e291c713e7e7c88e291f3e2a0a851d09f2145428684f90a0a12b3f6484a4eff9fb23bfa84ccfd92131388e7ec8e229f2f3f647cb50c397a6430a860cbd3218137e69068df89c4b48345d98e24a4932f4c5ea524797a62f5a922c4c5098e36ba921c0e9207548de326923699333fd464c9018a483045408b8daca47f12fc2c18deaa47b3c2454d523b8f5e1ed441652359a2e11647a74f7d902a3df422585b9246948e631386251b65439e2ec85db102e19942a890e71b5e44846938deea46f19a42c08646a0b3205482c923591663d52919ca8d037e2a3a918c2ef05ee20aa7dcc81f063a3ee275bc82107fa3ada7dbcfb7103d48be4dc850f136d48b64bc84c312f546f640e8b791df646f2915c119245307e40ec52279e522fe2912c6572005488e7148f911c763c2c7198fed1451488613b82791055487e72a82271ffd48765a0881b16c22d8c90dcfd7169248665958b32a42f2d745af8fd71656436a905ceab212e3b849055215a0c223047e24df38cce176c6f95213814e078c83c4fa1903e41448b78247226148263db87aaa423381c79e509f9f22427c9088a27241e48247d052119bce3e82907d1b714253e464ec8e2d13b538a671484531f2148365db87511769482e6298e52a413391484e5153a2a62072745cf3b1d15481e7f68a14a40b1cfc7b44ed990420fe476c520396822d2278fc0991e3d4806343869b20a947668ec8780a3ff08bc19882dea303460440b4e799b5e153c73c5167a2ce20628fec6e51d1547ee2808d2b09f547e66d9910f0d26364436c51f78a1211348aa91f5914a136a8f9c50b0a1a20b28f8c6dd0f621b628f7c50709321412783c8a71e0d47b628384990a0147ae24f8ec2a3d3195c2288e96a3cf07fc7694e93902a1f1429c8e92a3cb142c32984e09b131b4c6c486d0a3c7114c228902b021e20528f0c65b0cae07540828814a3bf08ac82151dd805e40aa8edc4a51d4d47666c3877aa3af207c12591d586623f0a8e9cb6f22ff2e0c5c8917ea3a3129430351cf84fe36c28e6c3fb07b146160fc9184a39716dc6d951c98d1241528e3c49f1be947165f48bf6a38728ec0ac8a3ca3832a3430d8a8ea37f3fb45148fcaa37b2df47c4cb8d173937ce24f8fc49c7338e46f98f88a3772ccc5a451b99476171451e51b79476053451e51b597320bec5cd51b3902e151c3c08d6f20b5465e8cb8816a32b205c6f78551232946c651d85c3147946be8ca8f20a35b298c5354d6d902e20642a290671ada416a8d5cd4b1b6546a606e8186a34f0fa41ec51a5951a187c5474f2797323c9c5cd4d479a9a351c8204d63a0c6358c7e251a38f7e1e926a8cf071aa23cd28d0c6970f6e457a8cfc24d048e36b28cec16d02de36b28cdcaf10d322bca8ccc6970edd465e2a887cb1bde4656696905aa2ff42f487190bf175a43046fc917ea31b18248c651938a6e1e2c3b151919032182c897518fa02e36ba8c6c60f1059462e5c0918997222e828c3cba11759461608c81d0a1fb010487e5183a00634cc80251818f9637ba8bfd0c517ae45e48becbdf22f72fac5fc4df19be236c28bcd0951f2e3aac84b8e491dc238da78fc1e71e3d45de3068db2a2eb18348255173840220aa8b8c24d048e3ea28b7c81f209a221c75d516d94d62a028b5c48b1f4545a6248870aa2cf183424e9062a2cb36ec6d75163890e3e8a8b0c81f014e0c74826515f8eca35ac3b6515d83a221a40eb4d3b889e1b4c69d8f54a2b720642a2860b20cd35966b88d6520cd456628288ab09fd455e3db86971a6b1b4469a86d8a2ab113428484dea2a739a46d98691209145463db9136a29f141c24d8500a29b20840b8914b87d63fea8a4c3951f61451e40e86970fc63cd28a2c4510f8a1b428a1c74908a24506249865709b13eae2b685851f56205289fc8190aa212943f68fc4a27b37843bd513b9a7234d426d51398a0e123426e5137a206443a884d10910313c4619085071e2144d6835913387fa2062898c0a1014a36b280ad01510ca404a897c54920cd43ae0bc90eaa25b1ec43d54d9f9b3e20b2895c81520422184811512990420ff476b512790420ff475c512590423d440b48f5a9bd7111c6f55123903206ac0719100a24315fc2bd8daea23f375c03c84faa23b07e40ed511b8aea15c46d7511981aa040c81d5117903206b40399014a22b370473b51138ae23c0a888c48f0a0e1372765c8190a923b2a887c76d0ed61a4c886c5371b65442e3b58d8d0ec9442624c860d220f3b9c45c9062a1d7029c8755105829e055473b51038f121e2c6d95101903240344278f5e9e27205c7898e72a1ff07dc102882aa1fb00b40528107205543ee11690429db33b644104cbb997a32ec8354eb99d72208287cc667103143de41083fd20d605f40bd8daca1eb05140a48e76a1e70d741ad8daca1e340744338ff4a1df05140a48db0a1db0d5c1f383d8a1d707e40f3810503b543a62648fa2a1cf35ec3bd50e59afa1dea871cba117463bec5c68b7716f943865bd8b8ea1bf2dec5c550dd96b22db27cccf991689436e5978b449f372cbc5a54f9d9f3a3e6a86cca93154d3be65498aaca1173e7c53e509394ce29f2725ca67150538ce7198a569bb337645194e47943228ca726cdd914593f2e50c8a2c9c13) (ReplayFast.packedGroup 6 0x41a29b9c3fd0a9e20629b8c3e907f20a740b883d8a6df206433292b11b5e152c773536d9476172c51e536b9e122a5a9b4c3e51b994d9e37c86f70ec94d9633685510c0d4d8e5aa8b571bba473a735ce6b10394d862228daea6bf370c6d94e6ba4ee39aa98ac81d0e524c529aed1030d3a1e0a9adc1af035220aa9acc11b1d414d5e2c2856d25fe078440a535596aa3cec5ab4e7b9f5a199473d53538a9e405a9a8cfaf1bda37d440a881703c241e29a7c3b310354d36984889f2221419640c87e70c1e419284ecab925e22ada861d0c3213a4d2c518509da13a29229a5ca3b147a28a44378a26a62f2dac98b8b68a5eb4bd440d5349898e37aa9a3c5390d2e1d929a2cd371b65357640d822505be33947444d419a8235746d75343902a3f8c0f59022a1f33eb40ed8ed302c643e29a0c8211cae452a99fc767118a1daa99ec4c9099636ba99dc14b028e20aa99cc4891f454cde6d88f2f00c632bc95a8ca920e14cd67d492c320754cce5c08bf917222fac5d092d924f54cc640f828906624c3a997ca151c8e20545228a47236e289c7e54efd9dfa0752987c81f047a4c3a996c7ef07f21dea995c8171bea3c8288ec16322394ca633384c10a014c9e7d681f920c54c962608646a6472e745cf8fd11712437a990c7cb239615b42da531f902a16dc29a9004a63b3484270531b8aa21f2c3bd4dfd9bfa380298cc065030d4c5e150881ea62b1a547835313863e20aa988c1e3014e074a987c31920a14c3669084dea617205c3368deea613123c28384dea60f2fdc711530582a2055c73b5303951a06ec5475301903a40c44259034a5ff074c42a81d8a14b20841f492a0a15342a48528a8d151e2a1453c887b14ed4bf67a0906a9a9f136c6a784d8a5f7078c6cfc17103b536a66d48d9e9c6b3d449434e3f98f63204709822906620b5a923c9a3245a38e288ad13722063d4445a87e30ed2383434c8db3222a40d285fd0bf248d38967129246a18338948604e4f9c9e38fa6f3cde71491430e84e8a4aa48f491c861519ba48e2f8271ece3d233638d459e52f99c7a2ce297bce3d166d37e65d78df8a59b02cc96652f58f960ee440b52f3876a206a978c1ef0cbe205291bc4c1246d4b6e3a492daa46b345491a51e18c9a47827d5c5811f554bbe26086610a1613fa89ac8210bae173489a52ed8baa122c874523f8d7a48fa73ccd111cf137ce6f988189eeb0d4414d822d1ee94bae7a88f5a9c8f426c72352e9851247fa973cedf1e5a194c26e5215a42a2062972c7bf1b114b8e34b87b70da14b8640f80b122dd4b7e1ce839b10554b764108f411ff54b6e24986970fc61c2a96ccbad1bf13d9e40b87cb1ecd4b5e020902aa5ab07940ee882aa5a736bc6fa854b0b9e4b2a968c0b51f514b3e22886d0a59b02d46d652cb8a66405a91fc45b247d4b263c4869d0ef94b1e8ec8db2a0ab1b9c34f90549d87122476150018fc24002962d195236636ca961c35506ae36b2960c0b3205939e66868d090b9e39e295fc0a9015a36b295ec69722894aee85f90c0a5734ab4954882aa56f38ec7198f0b236e289a928d25108ba205a654cca91956062a777cb9d249349245d58eeea02b405440c52b5996632e40c54caf995e32d40c552b389ba227c26f51cb8b72472a958c5db0bb236ba945cdd7094a4a2a957c7dd2001461e8c38df8a5532d549548b56a0ab1a3c82a52ad96ae2d54140881aa5570a04142882aa5530a1440d52a790560eac0a58e72a54b1b0c5ab52a38d9a2caa950c8211ff6223c8365279902e046493c529f902a408c4209018a2671264899529d8ba2128c8b1529b821a043c6d652998a721ee43b25297849e206a94acce51b614a4e0c38cb103194a4640c8a771fa62a0454b5225902a1144912528f9f2e45f6923917ca51b2fe47cb4f2f83563cba945d071035a2062944c29107d60f62943c82107f605a483a4ea99d522062942ca8d151e3f3c310882c9f932a747e48a7715014a0e8818780a503206c6ef88811e1949fe8e091a51b6548e65469239151d49f603a902ca4f7491c5ef5279875e380289ed13d207549de2478db2a4eb0b6c44082d8a4e7207481a8847207149c63338fc4a4df381c117926d8f0622dc3be526b8c9a124c26c52698ece22cc3b652678e7e440c932cdbd05ea36c2931c69f20a949863c6902499e707ac0c351f98f6e47e2676cced19e620aa92fc81f063a0a548b74d8f8d2e1edc36c91571b1e36ca92ec82102f2398a92dc7490ea220741449050a4b328ec51e815b02be36c27a6c5071e99495e27f88a90a0549560c38ccf0315494e40a85390f72400a772c82107ce3b92928c0451035493e26184dc9c8b205406e802f021e3fd28e6c3e92399474e3468de4a2f337046d952278e8a1d3c4164f07903a3c1c8234fd99fb22fb4865922722f148367ec920d17a62d8c5b88b5d23a53e467c88a29102e205450a91b71c8a28c4522517f9fb248345e9917ea11f3f648bc50bfa41a42fa6edcfd91bb53bbe9068eeea1373e4484d4f9da3363e7271fd19b1c7d38a67c88e29211e2ab271ed19b1c7942b68cd90ac9bcf3e446f3524d9f2239126ecce291f22376284ecf9121393e667148f9123363e62845cf911c52422a846cf911c524232704ce291f22466c7048b6c9c9b38a47c88e4ca1233e447149090a49738a47c8908f154d)) (q (ReplayFast.packedGroup 6 0x2e6417a8b9aa86705d4a194f7f9efe0e1c1c1838907164bd44108ed706fa50fc40b8fb3287e205c1c38ed706fa3dfc97a8581225220643f785510cda46546b64fb3816602d40f081711f663eb489488190fde4c6c2a88e0723b21e048338fc520861e2c6a58dad1b6603548cb84590ada3f6c2e190189adb35b47c691d923563f12a21cf0b240e4f6290bcb4110362cd45a49216a8831d546e7543f875e206a866d397282e20aa905cdbf21dd4c1e5fc8be9260e482a932cb99173646d49328f26a3d712248f550458d2a4f3a669d3151cd54b1624792049b031a3c79a54378b82170c6d954318d1e3c1a7bfc173070e3dfc7a892a09eff3dfc40b8387104250c47a9943702e641ac6a2912910321fbc98d8d811c0e1c746be8e2121ae1bbc3764f7f875e206aa1bc17320d60fe4410543190420a74a185439951a4f94547543182e60e1c8358d012862124ca1c94371a420e2c40d8f7f02e60e1c8359431091e50e4a1b881725ea1604962912910313dfe7d980b103c244a47bf92cd01aa40ec0c78cd3199641fc82290cd041550f67a6923508b250ee4558504a58b205c3f788c31b024b12a1bc82102e60e1c14e9436a8730ebc40d543790420fe483554358f6e1a5c8aa8765226e177c89c54318e9250c2a19c0d5207550c61c3817322961a5c79a542f853a3b5a837cd2b1a6e41ba8a5c8210522452aa16cdbf1b6544f66dd869f227a4b32a15d2b309be114c7fa4f6789da3d342778f66a8532e641788b9aa827504c6d75427893e3b2aa12d1572205508e0ef81f503b14ade2e891eaa45b3bec5bb5097a12e3b829fed3fd103d42ce14e91d69e2f124c8a194151fe94c5e98b8f172165432e78b90caa7b34f6491692b69c0b4c5c78b8e049fb33c5c7ec520da62e3c5c9065223a7b248b4911517f9e2e45fa847cf17211d437698b90dc9c5348b49ec8e28a16b4c5c85a4ef1a62e3bc26ecd22d1bb13e6691693d91f31422e91693d92115423691693d9211939369168e4ca12348b49ec9090a49748b49ec924a9c6748b49ec8e329c7748b471d4e39a45a38e2785d3d91e153e7e9ec922d1f3d428e9ec90a2a13f4f6484f8a5f14e93aae78b8eaa9dc33c5c7705421a62e2dbaa0fd3d914b950769ec8a5aa8374c5c5b85419903e4c4c415832d20a1505e0f48147203150563a4845309b1451e3a49146a827153c3bd5411889a47646d9540f90420f6c1f89068a81b208483488771ff5502e2608f4d09c5502675d885720a1501e19b80b11d3135c62a38d71273150162a3878b273145de3059176a807035c81d54018fda4c6a9ffcff31d314ff61998eec9c134f6498b922d16823822905cf172132482a9fdcf0914ed356e6ad87649b8b371441553f99c5a1d9a9fbca9927eb298c84953f38f7215dc3d253f1a7b248b47268f0b241e38ca9f7c1b710553be677c909ca7db1f043d253eb9ea20dc434b876c996f32dc64e9294a7d30cec7fc4de381c2034c81d4f179e2e30ec3f78c3c9e2f3c5c40c50a1a7b229748505305950e3f22882d105260a378a9f3c4dd1142138269ccdf71a72232c36b53e5837e06ec6d853e3903e4a5c2668e990662206a9f0c3f90fde4c6a9efc17121494f762c2810b102d4f6e40e8691276d4f66528817314a548f640c8a79150a48f29ebc82107ce0a447fd4e4390420a741fe93ac9dcb20841488ee4a74b2d5436f8b569b0320846c093a4a75b20849d6906aa6672e7499953c5a45a491c9e2898f1c854f1640f832127894f561449126a7a749ec5f54ec190420d4c41083fd1d813bce3df8ef2a7a316047f453cf8f121db29e6d0d91f3949a63c49268a7970b7442782de9b07360c6c8926ca79307ec058915ca78f0fa40c64d939b0a364c93653c5903e0cdc04d904ea7873d4c74c53c187fa3f7a9dfc81b075e092c7fe53bd8ea241429ddd22d134648bc71d4d8da45a390a9b5ca6d15024daa6c0cd811b1a49b277bc3fd1ded4ee697b8b4ca76f20743a484931ed14ed635d86bd1b5d4eae6908186a74b346c68b93a5220649b29d2d3a502d6361c9d593b0a76701dc16b53b18f6e1db29d7c29d1d6d4eb64498f5aa7570ff49d588931eb60a7440f53aba4ba0a7440f53a9855e0b7a9d3c5d30baa36ba9d2c8190aa21f2c8ec53a386a642929d0ce55036a4882721d22f1c854e7e3e587a6a10743cc841539d8d8e1b2426c539b8b0e405a9ccc77f11921e029cbce2d01ba1d9289fc8190cda44fa718c1e102e238c2989c315262545e617a873922f14e5684e8a9715554e4e2e1903ea72333446d852ff82e24bfa9c7ccc11f1d4cce9248bdc9ca307ec727c16303b132ce82b8cb32069427684e8e4e9c0b42748548a871c0a2a6c8568aaf2162394477892f7216e2d3495d8b61218a2dc4999908e9f3b42747ce538da13a3942855d09d21554e2e84e8e049f3342747cc4e09a13a38229c4c5371e9945e68bc8db0999333246639018a1972f9c8cd8beb2196423c7948bf8a70f07e40e8538587ba0f8c99d5383903219b42a8849924294e0699f910b1ae236ca9bfc2df195a0b5a9bec04123c544760f0911ca2fb1d2422884d8a1672ccc5a7937b215e2dc48598b81216e2e4495d8ba1218a4b648be908ea6f72d3c90e519d81ba07848ce8061030d4de60bb82a500ea42129bbcfd1171146b654d8fc91fa646b29bac81f053a) (ReplayFast.packedGroup 6 0x52ae83b8103020e36b40bb947b25d650649cb81e9203934061fe8819103e0a743db881525ea34041f8881b0662210c1d5823d20a20c7c12b831526263a2499d81e91c0e08a4770932d27ba040c083854f0f4e36b46db93b4a95320640b294a781ca3f7a817c5490f1614dc305902ea4fb3fcc93e54a587d605c47ad54a38312217c0c551af902a4b3406a948e9ad73c2c5364d51934648bc7cf544f9042513c72888170b02207c97a829d02d20ff43a48fe90fee1fe497591271c861edc34b87a70eca4f3c79a8d510eda4f8c6b58db309123cb422693b520f6153431491aea9433c2c849549f8512499e73b8f629e8f439c3d1544fa5ea513c7284fdd8662206a8bfd0d3152e3c2c9199258a7ef2e645cd91b522f1513e40f8821053a513a8f3c33301623edaa27c82102e2205c40c86650b02154482d91950e924f4431f8d6d0fde4eb49758f5b07d61edc34b8d51208a513a728c81503c2394408291e702c607e40ec4ee184be09748104fe59fca3b828f3c81f1ca22ea44108a15249a430c850941f131e3634997941d14e242a4551938b103229dc54291ad155e4e3471e8815020a479c91789a327b229b49fb8aab213a4be45a08b4d215e4874a0d90b5236e07845ff817103b241e409c80b5016628a4a448f9d242e50848bf549ba4664d8aa48c3fd234d384e12f8b2a9ca3208440f881b06622054728810f021a384ca48816303c20ff4a4d929b233e469c114905105be4dfc89282b10f6e1a5c8a38fdd0eda3c1c6908f4724cd527659a8b48a2f31cfc8bc549b87fa207c19880b300ee3bb413182d69ca33944410549996ba50845be54979c7e4b32678c4892769521e5aa827f16ad3bf690b94209ca3263c40a81e1292239444d1922f2886289c77e4d478a0e351c2824d058d2e4ec277ecf29131e3634997941d14da48bc5f38b411036207c1fe829d102a078477e80b302c602d48d3912517b607640f98d051ca2268c7848aa317522ffc6148eb7224e51ec1f28b772572521c59587b70d2e08f4a0c939719e24a7aa42d3e71fba17aca425495a72e3fd2a48c82125ea524440a949527ba1edc3d35495903e05c450a924d21864284a0f898f1b1a4cbca0e8a7121522a8c9c5881914ee2a148d68aaf271a38f4513881503c22ea45ff947503b2074c4d1907f016a02cc9178a3b2886522453693f71f3a2aac84e92f9166a4dec5a7941b215e42d490b942122fd5246410881f02e20a7494b8a15249a430c850941f131e3634997941d14e242a4551938b103229dc54291ad155e4e3471e881503c22ea45ff881b16820cc47769051016202d405989a3245e4f6453693f71556427497c8b4d215e4874a0d90b5292250848bf5493a32a4b1a8bfcbe7171230a49168bdb1e5245faa48caa3131e3634997941d245e285440a89a327b229b49fb8aab213a2d0440d8819144e205c97a92171f3a522451d907f03b24f7494d930b208633649288e8904ae2cac5998b4916ba2d5c9d2827f286d41fe68292f520fd33566828cf119aa4c4aa47c81503c2041494f548d9036089413a8e88a91750e46e1927ea91329dc40c898f134651f4917924b21b23f4c5315437947628f492c8dbf286d521e50a924d2186507c6c6932f283a29c49828aaf271a4bdc5a690a121524e2c85690b11de22e2440a8e05241a46d4a1f8b4924b22ccc7cf9394a1a729b49fb507f99e233541dd907f21a60efa722c81503c239126b6cd6d102d4fde53b929115024fdaa42c3eb0572061a7b1c2df05b608947b1548395564272a40cf0b14da2a02a3fc22905ad51f64c789a3245e422a821c22920853c5e3268f16a8f70fc41ef8f5aa6d307b49b451a7a586469a848d0911f394b1e8d992c6a2f7431493d917b211d51e686783629f7f07840b88fbea3cf02c48f35477889a1b4aa3ac1e125fd48b641092c3214940262db853520114c8e5bf8b8d264648b45ce54738a9e4b2aa31c6970f6e518aa38c52b0a864e6aa37c7e322a151b614e8321014e0c42a35cd1f1b5d51a67cc90dd274a49fa976c4a125d9519e34b87b70fc61d9282ad3b520aa36ba7cccf991c124374a32cfd71655518e29b876ea8c3436c86e545f8d16498aa2ec1712621516e2e785d11b5d4c7e410931f09860e2440f8eed0662206a815d251205551668918f649aa7112c284907aa3931a6c8e44f7f83f22062733c4891f5d405e2a590169d8f205422887bf1d8d384670888171b661164733531f8e924c7c978838b1efe2054327882102e207647d6881f2622227c1c392f526124a84852829d1ea244a43dc8819208a354c40b856d0aa2472c82d4d53875e206a7bec0b127f9398e14e8e62a63f20840b8881f10423dfc40a83872542429414e8f51225241ac3dc88190fde411498f83af10354c7e40b856d0aa24c7c7be8db31036123c40c881f053a475c9f38d531a9219b4830545783ea07740ec54559e9a41eaa29c6971ed1511e2ed9446a8a320543c58535273235846fd4f7f9efe207aa27cdb32206359c7b55443944e510c40b544d9a6213727accf591e61512e2be854b259543ee41083f921f651267d4906aa88f128c99c4fbf83fe3efaa22c25520ed3dfe410829d0712206c7bf83311d31510e7269442a28f124c8a351ab88a63f6e3a486970da13dfe7bf829d104143a624484a121d13ece8da8db1287f)))) (q (q (q (ReplayFast.packedGroup 6 0x4bc7d687ed0e924bd4a1a8493242a4a74a8680dd22564b0c2a785492032114c89e93b529ce1f046c450a1a142130c40a81e1020a46bc770950f054e090ca8a50a196563f4450a924d21864284a0f898f1b1a4cbca0e8a7121524e2c40c8a77150a46b4557938d1c7a38bc8698aab213a4be440a91b729123e7459a8b4f215e4deca0d90b5242e50845c190b91752298c91789a302e2078440d8b4121b651a469090dd16fe2e4c5d092d91c4a46a4a8b54699682206c5d48a63245e05c440a8749131e04148db8a1522aa51a45bf8b9317424b64712951701ba0fa4961903b1cda3fea86ecf9921ba4c0ca4d551797fe30a4a82546994ee51a440c55159dba4142a89c3e92a234b0c7fd4e4f83c2393aa87c4a50fda47b428091fb22064e643c185490d3a3d32a86c815020a542406e812f291d542e1fe9458aa1307840b881d8aa0f126c82553c982c64f22a1dcf4d28763d3a8d4c3e9235141b685b8b9125762e848aed2d92a094f1e0f0882102f20fa49e3915d104205e405980b5258641b40c98ffb03b20434736550597ce2f6c794917a9a834ed4a2f8daeaa031d243dd9500a2bb45740e98193021a043c73694cc9ae31cac82450559e16392aa7ec10f1cd9540632c9000a61f0a44987513f9ca2205497a881f10420a7440b913f01623a14a3a93dd29a544fe410829d247e44fc1fe81791c863d6c7a887b7280a41147a695010e261c34a7e8ecd0a9a12f482a5501904205e434b829d07fa3d6c7a893d51e0d44fe91f8819227e1fb42a89501263619b425291d90e46476c83084591ae236cc8a784c31a823b14a69550382f24f22a80c7ed0d3e4c6aa7fc7250e461deaa7ec70f0e221dea829c69d0d2a414a7e3d29720a1371640c87ed094a19b42a89214a317506c8c592d89f133e246fc5429a85237147e34f919f225072a7dd32f283953e65af9420a9ef1edc2c393b5282153d611e91d4a9e70a748f354f1a5363fdaa77cb3329855356a6a8a96a9db205c51491b71c11433e86782dea9d7207c14494e98632413aa73cf4d1ede137aa72c4590a09389e19e8e26a9c7467ca274ecb9d9636ca6e6c39f07c20c940f88dcca03f052480f54e19032205c2c086650aa235b2a6fd109295b46446d94ec5a52e3b1296dc33122e23bb2a1ac74923ee124ca1a92db1f5a52b2a6ec7ef29b552b6a5681d8a9b7208414e93aca9b337049b154d7a3e64f9aa1ac74923ee124ca3787e3286a4422a6acfd314f14b6ea378d5525b5436686c8f9ca9a71edc9cf54d1a256408c7168764a2cb459496654cfa536074a717c98f142a20544d1922f27b144368868f6aa1ef208414e8e4321ee05f471754cd904205e49d654cba3362faaa36c331047a51b28f3d1e7103d532696193d6a1b3528486c54c7830205fc7d492c3298d51ce2e79472a98f396c821544da89a136283fc12f20fd3c7e40b8a29236e4232923d2471b1a3c7c4c754c5942a205440b8a29236e3402a61cb4926e952ee6ee94baa9834a5c8ea881aa97f434c7848a96a97b0c5c99d912aa0eb3d4483a54b58f6e20840b88e5d0f4e207c40d9297066252d29efd3df1041394672894bd103e50be41083f9285d52f61bb8e50a9772e245aa8b57274a521c37294371e16434c555909d27ee4c5aa5cca290272289aa5bc17106ba0d6ca4254b586ba0d6ca57d2cd1dd952ce6fa8fe6a8f3207c7f993fc99d32abc9c64ec59d8a3bb2a52cbf30f1a2fd28bcc2fb22f14da618f9368a78f03749e3534fa69e205a867d37f252b327c94a50d1948a5072647d1b124fd389e1528e26a3d752247ce524381aa490a743cfcd1479521696681d2a7670a949d9537596ba5082728ce511041383e70791029a033f2c7854e519ca24bd46809297296152ae94b944e9a03206c680944f903e0a748ea4e51902a340497a8e51252e513c9ee87b70f4d513ea2e881e9ca3206c40a8e51021e043472d91d49ca3517440f51d5a3aa207a7f1cfe3006a1b4294bd297103d34064108d011ca2513ca5583e926ea394440f881b1a02513ca55829d06ae52148cf81772759521640f8e51289e52ac1aa835710360cc49668eec9c4f01d416b4d019ca23404a2754118f4e22fc3d54d01903e4bd4680881b10865042a55c821103e4bd4a5892971036210c34b87b70e92205414e94ab1c4e521440a81052956389c40d83ab10864bd440f829d1dae206c19887b70e92205474388bf0f4e4a5c35d86bd1dda357482892b123d607849da8db926a638b46478ed7103633fc1d283a9074e434486794a506c60c9c1148ce91d11323e64c8f491fea36c46478f8526fe00ec1149478a90b206489290450eda1d949cb878b27c652146fb8db3091e52caa42c7491fe2207c14e912502d2206c1988d5d20a25214690848f220636f42268f2f295e41eaa42d4ad290952ce6aa870aa9631edc90488bf0f4d52be978818ea95b4bc49f34e27a5ea207c40d8843295650461fe88190fde206c19886970f6e1d243338e87117e1e9c94b86bb0d7a4ac48f593b528264dcc9a98e0723b23f142968e89226636cc37294110d9d3a1e9048fe70d761af46f692b123d552ae40f829d10360edc1d5884306621a5c11e948d20a20c7c12b831504be097474482291a02207c14e87b7102a52ac76b8145267643bc1ef947b05ee06f40ba8e8706c61e341b28e2706fd) (ReplayFast.packedGroup 6 0x50ce7038fc51bae0b726fbc44d1bee137a995cdaf0a661d928fecf51254138d60b88eb2a94f20641fe817b294d4d3e34792629e6b17348bb85f0a2533b5c8948d39103215443bd552b9ea23fea71bc55123b139267248e36991f4aec871915c9eb3080c03c83331eb14ece1fe93b29c0b285492690c314c629bc5358a871f9233a497b8b4d213e42a485690b11de220549068e05169246d4a1f8b3324b2323a759c28b1d65462e53b8bdb283a29ac8d68a81215a52fc858938d1de24bdc85b8b4d25762d848c59504a5374bd43db929b28224284a958819103e05a4a9a8f352a562064850934f2536207c0b49535250e394440d83b3102e19a41fd84c11c6a0a748924e358e924a742968e349e6b4ed41fd86970e92122479a829d224938d6a1e8cd2a69f428440f952b103205a4a9a83fb0d2e4d3c6dc881b214254ac40c8883252e394471a835b28f138d63a48db91036207c19b81692a6a4a1c1fd86970f6e38d48ef8ed7253a4c547f98e6d0a5a39ac74a803f089a47f49958e88a69f1d249da84891e6a0a74892515b9dce22b48ad5291a522520a8b5c5bd0b7e20b2837c81720de5392995c2570d9d54aea95929b21421edc97a8e510c7e1914995916b269e5042995d52b253642843db8e5125ea504440f81712a6a20540f086390c8a18fc31988bf25ea206c1d9932b252e513a995c8170d761a5c3a49447276a152c9cd932b20b638b42968d2d1cd23c1ca1990dca5131d24223926aa8673d449d5529b82e2428440f881525ea4a6ca1980b5016643cca93534f8d7a1aec969934ea86707843db81d327ba1e9a94dc697252e206c76280b5016643cc8ef92cd253636e4a19837b25125212a9ad14b112a45faa99c37d06ee41aaa98c8951ff554be71c8fcaaa5b2d84a0f54cf854e0aa496694ceaa4f0a74a934e719cda39c2647d4831e16547a8bfc2911d6552fea5f917f152e3c2c6e18c8ea9df53bc5be5229820a48a2a95d0a1102a54ac40d81e102e2207c34b87b70766205ca9693dd0afa52dc8a594851eb954b697a8fe6aa574bd47f38581102e0ecc40d50759f5a0762a42c1710e924a5c9da91df0912521479a837b20e9423e614935321724aec862908f17f22fac93d92d917422e4c5be829d224e2ddaa94c5d90a5a15049cd552787f241aaa92ca272972548e0829508a9fb0434a7e4fbf820a3efaa90cb2b2a353e765138817142a20549ba951b274a521c7ce551f94c629ac72594beaa3b2e4c5d0551b9f3653e45a090da9f3b50dc84693cca50f0d3c1f49286a7df298c84693cd27f6492a9d0d3a103664882a23c4c5288d3e2e5468a8f1f164fba743ce871475490e0869242a16b2fcc3c68bf49c7b207c1988eeca90b0784a199484a3bf0a9c8ef504b9b6639a48255335990231f499a4ec59d8a207a96dd2db103d420e0bf8c7d2105467663f8c772339496e92d881ea8e3174ca38531182e24c42855d0ab1c794e2e9c58e3ca15b42ac8564e41a71642b2755ceab1c8139267558e48a837506c85a5353a8362e0aa0fd41b1701379e6f3941ea187430ca0f538d95624e32a0eca47283934e63f78401103152460b49490a1ef43dc41054c9a9922082a71d4e3103d4bf697e8820a1d343a440f4e159c2a207aa7ad4f5103d490e0b29242a8f751ec4105009a01220529e0d3c11031505ea0b8814a7d71f049f54ef79dee20829b8c34f26e1400632c9000a9e753cc40f536987464da2a25c5cf28954ade24392b6a28f451c40e5409a812207a698cd311a714de604b9378a22717642a791129c3b494470e4e1f9c5a387a710ce071c415356a6a90d2a6474c8c8de536ba6d6434a850d2f5214220849a98f9ca1ef207c14e91d5049a43daa78c17929e1546622c84fea937153c9385517a96251cc9da5353903652aca5854699c5a4a7287bc24721ed43a6148831d22dd3e768508f9d099a4bd4410881f1d8a52c27ced2f521423e74a585271903212949384f9da1423e7440f87f90fee394497a86bb0d7a43a40b992b10c5a206472186bb0d7a4ac440c88cb1042207c3a49469276a122478e93e7089a3cb49cc8f6b1abe39a486e8291224d43a697a8e5121423e7435e86bb11961fe445f87f721d236bc9a990a10c663e729a9d46926a6207c41081691c854d4e46586bd0d7636bca34881926a6153c3b09398a1bb4e748245469a8d23cb4997844d20f547463f6854f23a151a69cc8d591ed5508690b8db3220638346ac9398a42f1e2c2a19398a07b3cb481e8edea9130fa47fd532f9e5a440c24793e69f3b428472892f529621aec7f38ded0c7643a28b5c4a322d54abe3a692aea27f30a489f511d820a4472925d24b1f3954562a49398a27b2d345b0512b8ca2192476f50018e9a4002a86c6650b9a191aa22c2532889517654b8ef8a30f2e4c8c354e9903e0a44a7454d5a9aa4daa89fcb9317424b647128e432a093d1e3a1923aa0a739a488190531b6542767168186a87b345ca1e4e1585223852714ce292139538640b8581103219948cb94e10c7e3d1a850c821102a428489f810528ba207a94ec7b70d2e1d92850c815227e041485081f91c9d42868508820a86b1b5c46586cea143207c7288819102a44fc0828aa325ea0784a3a950902e23eb4a5c812f0266074c05980b50986428440a810503c205c40e984c3016a02cc40c84a52a12)) (q (ReplayFast.packedGroup 6 0x7840b8881f175251d498881d92a4a074c7178e6b1f5a130c05a80b326d6520c97c8b3526f62d3c857941b21424c7c7a98bff2a36208440a94b5020a42847a981e102e2074c0ec812f026a37baa8dcb2b2a3630a49a995130f6e1e9c6bf86bd191e1ba43f6950f0e2a504a647cbdb17122e4485e8c8ea9c323349db54b796c2506a99ac815296a041440f8821266a0784a5b942ea66b2054a5a91b7142a20849238e4721a2206453b924d218629c454291ad213e42a45518ce92156207c08290a1266a0784a92950902e251d49888fad20f238bc73584c3263e4daca4192f9166a4dec5a790af2836538437386e90fda543c38a94130ef61e0c6928d44a9c32ffc5ed8ba9171243749a98b91217a438c95d92d9185254126a2c5490f1250ea6f7c81b103e0cc440a8105047a46bc8288229288a3a2299ac81f104242841558815296a04140f0950902e203740999079016a02cc99a92c3259a471c40d4e6b931e268ca3e922f20ff4f347e993eea1434c7c8504e8390420d3c1fc8e829f934fbc8458fd32799556640a81e12ab152d640b94b50f9e3f2483f85811cd64c7c40c88170cca37bc6a2863f29c21e8c2fb85f51afe349c9b7507f9cd62064a5a881720fe1c74a00507f902e39aca5a8fc9263e05cc6a2881f0f9e41fc86b8d111ed9435e40c88171cd652d47e4931f02e6351440f87cf20fe20847a985510dda1bbc86b932d1ab541fe4108f53102a07843e785851bea51d4a8481d31b7635fc6be8d7920fe4b348948cbd20324a7c81187c108a61d24368532d8fde4cb48ec8e20aa2f1a5c3684ea9839a4b6a7e4ce6b296a3f2498f88170f9e2064332858110423d4c8cb881f1d5250cc5c49517103e3f2440b8581296a20643e78e6b0cca3aa4a198815263e2ffc4108f53185246049289197142a49345138a31103608f49e28fcb297e3d4c40f88170b023f7411e90511c2e53d47db84cd0fd61f9c2a8866520b61f8c3268ff1016a191c7888d750a1a531c3fb923b208a5502a5fca63297e289c40f823d14ee20647ee905129ea263c9988b771f6e1fbc5c488170aa2199482d8ba923ce073c05a89a31c5e531c7e68d1b29093f3640a91030efe381c9bf8e891f9a5112a8bd51729621edc9e88d4310364a5ca608ec50fee1a5c3f787eb016a073431994c725d6462aa8bc81f102e160440c8fdd0cca2ffc2a8905b175228549268a27146229dc861909f102a2cac7b694b127a2545c9cd8b41252e53049f18a631ace41444c78a6f0e96363454290a91f96344468491210c664d549528d4ea3174cbc3b64ea9903215443f68ea90e361dea6b6c1cd016a4bf2890c82102e2205c40c85510cca448482d9195185235b48c787ef1ace38d49d68f2716ee462c75a8a629f9339ac4108fc9102e52d43e7931f1032205c3368aa31682207c40c8fdd102e30a45ff8ba902e23d4c2a88be7142a49345138a31232a416ca1987ed1a7253745c494bb1c6a4bac5ed89a316ee4a7479494d30f6e38e46b3929729823b148228fcb1b6641447a6927f283a4424247874b0986381426f5433902e20642a891952ab73f14aad9066a9773df494b94d2a38f091c8214fc9902e52d43e78e6b102a16144108f53263e3f248f391c71a7254240f0817120fe4eb47ad929f1ea238b494e4fc99042205c98f85831cd615f440f8e5f17122ea46148bff1ea6161455194b50f9e20642a88be7142a49345138a3114ee430c84f8815165654240f0817125fe4c447d6907f03a6263c7178a3b016a02cc9dd90d1245a29c4536936b17b62a148548fc9271a520c7948e4125ee2ccc9bd8b4f215e506c40d833116822d249068b55297609845bb9051286638d2a63d4c729b9471e40c866d0aa243948e38fc4aab7352c6b2555981ba40628b8d1a525e748cc74354b5a96a206c7358821102e0eb42c092f30f6e207c8b8835d06b61e9c9668ec4a2e345c440f542997360be4a145557a6c636fc9aa5555903e549caaa8e3c9ab705cc9d68f5b1ea21a5c3db8d5b1ed955561ae92cca96b205c9798821263e207c40a942f2aa60d740878585296945c6198952723be05fc8b892cd2785554e0f094b6a5a30fe4a6d92d125b539ae94d8820a97f298c53b8819283a45b4a5f4e539ca639aaa61c81b16823f5ca61504b891e412a7b6d3b51ed9477e12391de9ca71a447834d658f0247646b28db29d573aac729518796fa461a8adc8190cca17348ad5551aa6e440aaa7c4c325e24f9a718c36106be38c294dd31f253538c69668e309efb3df440f543d9a2a50f26fccb9d1bf15536145914caa973d349f355498f861e143b64e4f83f2393aaa3d3231bf1551697c8b4caa8714446d954d9a9b24d528adc8190a8a182c8ad5541902e15448ca916b0fce4b1a8b4c72b22d154fe40b86650afe116c6f7518fa242463aa9ed35524ca462a737ce6f22fd50ce1589432aa77440c3c04d71891e35c28b5c8170aa2465482d916b1b6554e6895932ea90b34648d28f87290954de247872b0e1552165ed8a15249a430c5188d8d1f9650745388a6b150e3f2484f90a9271a42ac5a0881521263be497c8b4d215e4874778941f172242f495d950525b22e8487191b5287e437492c9090a867206469c9433265941b69a9941b20d9457695d915c9c0b4a8c9528e04a1bb2d0440d8b352a362d245958fd726e9) (ReplayFast.packedGroup 6 0x494aac8c52f2449563e45086d49bf736c487781591bf54d2635e8ded2691563640e83eb0522415a827c81f066e413aaa0cf131f7a00f4aa04c959f7a325470050358c9a136c26e844d091a440a94ac06305d240da8dfd1bf29f532ce65992952069562e7038ffcab13208414e94cca31b20648c685cd220d468e2bb91a2ab0f3bec5d05585990231ec72d83fd05ad560e6898d151e753cf640d8edd1e7a210c7445581a0f6138426d8d210ea2415aa03d407103d55fe3db8f5caafb43447f694faa44f489c3694d01944e205c40a8a131fda340298cc1e307d605c498c557b82e20fac92a55799a7241aa931c68d24c555de40f80a721d15356a6a951eaac7558ca415575973e4922ab9cd4f23953cc66418cad1e613c6664f8f18aae338b429c90189c07206433392149c53205c08483af1c51463e2a6918e9c0b381436d8e02aadf4bc40f384d8aadb018c95a82c4a02f173c80b4ebb902e041475d51bfa136205c5148a31237d46b6535923d150e46b2ab5ccb9196240e29d4c2ad275155a694b8ef4994f130c74c4ca5994a329c74c556786625596117937eaac7363484d8a3121a229b47cf94d51e15558622887c50b3d41b65ed906c9ff720841f4834f1ff554de3a49536aabf47cc9945429a8522e62aaec44d0d9d502e68b844d2815492e53c924a99e7017c67953fb8e923c72a5fc4971f45470e40d900b11123a22816cc771cae01848165259947628f492c88151fda205c8e194be9fbf20640718fdea26344c440f4e29829200f47894f0b9b1a426c51890d11f963c2ca8f8a63211a38a49fd8ef89c0b463436e8e0299ff1d2422884d6a1af448c86b8cfe99e7037467954bb88a23d528e7c287239d350672f8d40a24305a440c518b8d2a49a28e3c29b238d435e13a90d69a871ee4a6354859de242da7e6c1692029479e2988764a30309d413d9180aa83038c6d84ebba6763ef2898d1311d75401632585392009531e29a878b1ed54e861028f8aa2e707d48b95181a3024e8279ac4911e694cb6996881ea1af08947ff50dda6ea4374a438ddd28724f32710c4511c414cb69968820a57b1d2495e532da65a0d84125835f259a38f2786c27d1e194d1e3f19346a65b092c198829d23ae38f482884cd0ea2193c6a9934d053a4cb486b8f510f723af26bac819256249c275ed1030ed6411475e54558c9e51529a3c7c5268d385e198804300f2080c7f980c0a64b193c9924fdd82320e42a5fc1531b614f1601e8f0ca09f3fcc8275181837a06e46d84e218a62400a8dfd1bf241e4342894d1131b5d356e225907b1a6e41629ffd3ff103d42160bb9084a65b0fa41a990d782e23feaa9ec5350f161da2935ccdf19c6377a8e0c3f51055383e3c287871c1d3e2e1fa93e8a6df494402184faa6571f8c995550baa162062952ccdf19c63cf2677c3991f6146fe72390d1237e50727d2c6671f494f8e66f8ce3201533fe7b2803d04f64a029ffc33727fd523622887bf276a1b42647c33106214286a998be69ccb1f8c29992cb092619346f08e6520194c4654b938c9ca3186c9af93e4a96b1e0c45c877ea66b4bd499a94b51ca24c4485086e90dce323aa4dc8190fda526a850d0a10766206a988d2f5263e4c443e094112669394698f931110424bd499a8815296a2e24728881b291a33fc97a933510424c7c7288f5310365234762881f1d5202cc05a951299ff207c7df8815236e285494b87c10766513c4c78d8d1c8e434440c8a77249a430c5388a85235a427c8548f53103e0cc4828875119fe4f8c5d48f2917b62f9c1db8cef17fe268c71793bb245e4dac9c690ab254a206433385cd0c9a124c7f891090fc61424822936ea54b298c12e8b2b0d2e4bdc6148b41169a42bc9528a77212628546c68e4721a24dac5d48ef926063e2c8e08fb516ed4a9659990cd243a2d245bb941b0de21bcc90693b122aa4a949849102a6df4dbc6d9548da63e4c443e092f528224cd29bdc78b1ad23daa6a2c7ed0cce543c38a94130ef61e0c6938d44a6234bd499a931126f61b9c98f86e91bda52d440c871f0e3a206c1d994131a123db29bdcb41296a206c1d98f29103e0edc1d58843263e20849888f5317124dec40c8bff25ea4cd434b87b729624a5c6bf93e30d7a3b14958948d165649aa866cb4d215e3bc45998b49241a37bc98b8b5516ae37043728f26a4d720548db8a15131e363472390d1103229dc92690c314e22a148d6909f215242b45d48f53066241446148be7020a3efc75481e1016602d47a489a31c5e4eeca3d922d0cce48bc9b58bdb271a4bdc93588150de23ed418d90cca4d72ddc9358def14c6470650a8d8d1c8e434453b936b249a430c84f8a7121522a1440c881521263be471491c1234a54f45144def969a42bc7788b33262e2d248da9363241949ae3a491f7221251baa46c331252e414476293e30e9220549b4948d0d9a0c54935881503c220547548def028e4cec877923107e20f7c6549274a80318cc31887a2a6df345429b8f34991f20643f686bd276a4ac4a4d551b889a142426d5289898e4a229bdc821263e4bd499a881b295652c2a92c6111bae441e8838818a6234a6c41054758a9e1e02923c44d09b54cd6a5a93350766206a99ad335102a52d40828aa3236e29dc40c8a15249a430c84f8821248e391c8688a71150a42a48d68ce92156))) (q (q (ReplayFast.packedGroup 6 0x51028b2cd390f05446e40f80b3016a470c0e687f70ff2208487987b722361e5c8b285070a123cb49c4881d0522348c34e87831a724bac8a84d239e5a4e647a685371ac21dac3b487d923e61b046e451658f6e446c40f88210ff21fdc31c86430162029c32691c3039a072c266916525da3fc483d87431a464e146bb8daf293651cc1fe8e64a2cb1edc88d8797103e02cc05a882121e618e432180b1014e326432691c3099a207414891650ea244e492784db090e1134a108f6ca2cb41448b28edd19ae140496684a11b724ed28b2c81f103a0a4405980b521e602c464c81cd039613348288edd0a02543c27f8dd70942349c8b28f8f1ebe0f240c29056a7131f8c82293891ed54e163f1904509261db48af8edf287634a488186232a0d45966f08cc12596459288dc643193250449cf92f50f8e206c40b881f10421fe43fb86390162029c32691c3039e072c26695eb27ce34842438493103a3cdc14888ab1f6a13fc9288d011c0239cc17f833519824b346dd8cd722364e1482b4f378162073c0e584cd0a02141476e9163a4a2340264cd1c3039e072c266929719b60e3464c87c128224bd440f80b1259a33048b186390fee1fe43e587c71e6d458e1c6929728224bd491b87a51c0218dc92891630e321c847535163a52e498c6f684a122c5326666d92972386073c0e584cd03920e3440f80a701624b341818cc11932190c31c87f70ff252c4a6992f50f8e3cda64cccc1197a36e41c6929727e6406440a9237102e05147fa8c991e2e207478292970b121edc3d24f0590424a5c32687b7296244b4229825110361e9497a87c90c6e380492882651e0a128424384fb0a0a3a5c8f287530a0e14243a795e89e0b36bc9318f050e9e557c38c911f07fa570279bce0124a23cdc45585052bd7141caf54f3789fe3cdcaf5c50923e61f648a855e9905a1f6489b4dfda5ea37f2af3d4c316f9470e8e1882106aa0d5c966881eabcb46dc78555e3a7ce18ac27f55e18f965012aefc81b06622e648da95a119b20b1c16495dd998a4b32aedd4391df15766672959ea93f0cc4a4f55a1903608f4ad055d7a7224402992c5772649324666d8c911b593a063a48e80abab12349f3511b902a446c912c7c50a724892ae9cd3b1b65574634f877c999b333466395b8ab27205c0a49592a38f088c8e355cf8662496a801c4512005541e283872b2a0d5056a0a9022ab9b34a483d55cb8662206a897c8190c3644baaafc819094a17343339107231a183c3a9955ea9230a74a4851c3839a42929f1c33120a1338e1148f3c99bf494466f8ce310360cc474493e323864a5c97a94b0ab93124c92755c78942206433387ed0bb6358a9f8ca29102e263c91793f0a41711342298db324165342ae2d2f525014f0640c80e527814c1e924927b17d64c1aae1c81721ea56e2ae0c28b1cee0b82adfd2c31b5a396c821c22120853bae1fc8eea9a97419c6a58fc4ab533b9cad49060ab7b34e49d655bb8662206a67fd1430cae124c4578cfe9d2720542288e92ab73205c7de88431d3d50b68dc942d24b1484e0b89212ab6f15dc2b68dd5270e205aadac7e30c1e1cdc3c78dcaab67206469c85512429500e0bf9402a2bb207c1258e3ca21714e43dc910aa43f487c6d84cefa65a33bc40a558797b62e4c85e958722b956c640e828925293dfe40b8de10a923dfc70055af9abe1da2a98c8212a623d6aad6cd3907f21deaa85c8152236400a6cfc1e11b3d4d1683d8d4f26894486890950aab5720841ac942e9a9b121c9f3558fab1e1b628e0c3f123814f661fe8f62a8873634a215223a4464f6440a5489a91220826abcd571a9a4182841cf09234a2062ac8c4c1091e1d2428384510c9e138a844c3e902e24222825cd1b1a2634648255563a5e219340e9508fa11e20826a2cd7f1a89379e6f38a3b2186493450a8a1310da28f28c7c81d0e960c9a86bd0d7103539962e98e649eb33d6440c5541aa82205a684cd09231d394e40e87491ca5356e6ad8814a39b05a48e64e339c66558aa05cd15281534ee69d8814a1bb437440d5513aa262082a31c7e328c534466889590a693341c9a45295a52a2072798cc8b1e6140b60bb902c99df08fc677517fa2fe2082a9ad535104138d671a88209d673acc4104d719ae22072a93d52710414c3e987881ea8bf1b9ca2f4ee990423ba4835558ba52e562a87ec24d21f9394630f8e50a50f4a1c41051df86b6477aa23c6e9288d4bb637492ec98f331e48414df19be22e62abed57d237d4e3e6438c8324b1325e6468c8924b13dce2b68f7299873eb43338f8ea25b1f1c896542b89ba4bc4a154c9399b6324c6614fff9ffe325c7fe54bf890a52fa878d0f110293316662938eab5305cc69c906aab4f1f5c3ee882c9a033ff47008cd919824b32a21d4431a0156968818768ab4733646608dacab433954acf53919f7a32549c8559f90363a244218ffeab3b1ee475e4d6d816635b2acacf4d2b29371e39787531b8d45261a991489d9320543df84511d91566e6668db0a60f2f6c98355998bc2177c9f35591902a3ebc3df9590a0230c6c189933a995b32e46569010ab2f1a6482b5027835605148134df1973646d46f855958e2a1c6c281530797ba4c1a9aecd1b1a2e1f2c9ae530797ce3ca49834d899b5e4ed47b784471b123d3426d5593807a39ca929c8150cae) (ReplayFast.packedGroup 6 0x33840d7877d2602378417f831b0626333475d55e39e9a578caec862b1e6e129440c8a7923864ce405889a3016602d487987cb27e228a4794922f1e822ffc5f3898f1cca4b2c5ed864f102a28545d491b729dd3b8e6f08cb2abb33d3499c92cb039a13340e493e72b02348426a844d030e36cc8888e58abc702c40e684cd0392335c93592a5259a494465e93ab2bc5561e40c95c70cce12946b1863f0c7617649da87a4a9df3c2453190a31b1a426c8618a6f21523764abe91ad2a3e4e348558d0921263be497c913d2836423c8488efc999b0fdc7fc55af816602d487981cd1cde0a441f58f41238656bc3c593990f06357c7038f190f6e3b243b48f6b0d32343aad7cf4d26724b2c8e181cd099a07248b293e71a42061c7168e590dfa4a728b2c6310c663f9a78cd2972961514605980b521e64b2c0e68e6f1e8202c499c8e65039e072c26681c91b6236f4a2892cd1922336478c8de1103600f473994bf20b21e0278cc1c9099a072c0e681cf2596399499c80b1016602d48798f411cde51449668cd9192236f464a94bf20b253dc9cc92170a9a36cc40d95b9229e327c79e4e73a5ea1f2c7398f191bbd416696583eb01624ce40e684cd0392440c82c8d21091e39640c354bf8c6e18e47f354519b7a0fac6dc8cbd1982061c69094f70f16440c7a690590c564f9a82cc49b0f163d348a78d230eaa44ac9f354f7992a36f43c193990d3e206ca7b95b90292056440a864f0f7215dc82c87a928a2111431f8639297e36baa7bc669280a1694a1d4c95a5ea1f2c64a4cb38d3a1e249ae878325ea3252687c0b3016a43cc99c84cd039a07249658e59103a0fac0c38d211a1e4f9c0e581cf1cca206c9498e6f19663d340c694f70c7e18e440e8e6f07d63bdc8974d0f8c6653da659cdc321de3b0aa7bd1c30f6e207496581cd016602d48798e6f039239641f581871a424a4c7a0881b01624ce40e781cb099a4f44a7b92f52b2632cc6d88d0f0d3e3c943468dc322ca3d343c595af0ef932ce0e48e592596073440e83eb25264ce405880b501663d049e891c30f6e39bc0c38d21031a206c0e781cb099a564c6598db124a2370c9a48ccd103a53bc928862b0c5e50ec8978ef7103953be9f395a51e9a357c77b8d74a9ef3f9ca5894f70c6e18ec31893e72b4a142428391030f064e646af94be999b20741f587a50c6e18eca1d8ef7225d39669178b79103a4b2c53190a32672263c6c6909b218629bc8548e652386073c0e584cd1c5a32f440f8ba9016a02cc05892cd1cb232444d18cd719b23764abe91ad10420fac8798f4117fe2d0466686310c56193c3288633102a28547179441236e036ca8f87b727a23f9c9c687a514524bd48558f0b25f22d34857921d1de2507c659925122b23cb43b486cb0d8230a45958b5729de561a666d2cb1cca4ce440f8cbd103a02d472c80b319224b3466b8cd910423d0426691c30162073466683eb1b7638b43db8e0d2bb237b47718ef72b8d57669658e2d1cfe036c8e187b71cca4ce440f8cbd103a02d472c80b319224b3466b8cd910423d0426681cd1cde333440d8fb507d60724aec881d104207341f58ef6abb3206425295d91a4256340c5903905fe0c6cab58cf92b3e33946d88fff05064bd41db882b1fce06dc31f9106abb338349f395a51e9a57643d24cb39ffa377c73982ff1965493e1db8ff89dc73d34a1d958127ce34a477155d98c7e358a666c81b103a0fac71691c3039e07340e584cd039218dc31c86690cce333440c87b71cfe3f9c3d292f52b264cdcad28d212b1a40e417f95d8ab4b4f9c9ce85090a0e569284ec8150f721114a854ec3a6ba4b246f095b8a673029c40f5543a08a1db48af8edf0cc247ecaa18500a70b33340c78ccb19a256e2684c81b16824d8c858513d90362d049b1913c9ccb399440f80b5016643cc4104e65903e205c3e594050b024b2c0e684cd039202d405980a7016219a4a1e8e650c7e18cc3fb87f910423d0468488170cd21f2ca0284a1270a3d349ae8e6f267220729c2c4a1287a1f2ca028501270a128438b8e6f1d8620729c2d35d1b6612149f34d099a12205c3e585811e5a4e642a68f6c9a13342439293849a134d746d98d0920f622848884d09903a0faca588f6d27ce1aec6848d212139399605980b51042205c2c08f411fd14e163938500a6731ba499c4d238a1a1d4c28054bf8d3a36cc7a6911b297d326692892f50b4e3802965d2cb193218ec31f8d231e4a4e9a6e4c76d116a1da2691d2cb193218ec31f8d231b92072c40d87cb039e4bd49288e011982207c059919f06623402691c7a31a4e37266859348abcf2cccaf352cb90420d841af92cd103d358629c859eab2b1a74aca508ba1163c2477c52378b0e51ca656c8172b7232b48774c99903e02d40598c991e82208264cc7b71931446e38d87150a01326626681cd2386326440f80a7223648dc05980b5104243cc6b0864d27ce121c24691650f4a3f9c9da9471259614cc3ba8e0d0ed236cc363951aa2cb02c40e781cb099a18dc6f694f71b764bd49668f37198222ac700925109fd3586283850928de1edca2085090a0e35843ef91509ac3142428391031ac214242839103103a207c34e91511ea21f6441091f305221f1c8b28f5a9ac33d3429b876b0ed21f648f987c728224e646b086c11b9151063f4866b0f92)) (q (ReplayFast.packedGroup 6 0x4f946658667094a206c83085512b7136863a18da09f0b07240e791c325963994a288f93016602d487980b11e824ce40e681cb099a207495a8f851e923b0c881928b222206ec3a18f33039213340e681cf23864b2c7329339016602d48799451103a072c0588f41256a3e147a48dc11d861e24a2a8445251606ec65e8cc7259a337c6dd91289e6706341e48f330cce47b430a87551b4144a6a2391289d873e4c6468c851b823dac7168ec31ed614c46e08f51079241143b68f3328aa1a3ca2393609d8706349f28f2f19a2541c40c8db30fda3b0c40d4f49991a322440a8f4901b643bca0a8d21091e495488193ea9f271f043dc8f489f0b32346448c850c62193c31988151e92036c87787c1291e408c3d48f8510361f2c01d93851f26386295acdc11a2e142495a86370c56199c6ad88191e66036c0d583c903194ad6a1d943d24a234a47c0945520f64bd47a486310c661f043d45451a67202cc05a90f31e822ffc2669451103a4ad499b881914f247ec28495910c56113483d5591899a4ce40588dc31a2a4b2c4c7922f1346322c7e891c31e522f9c5ed943b287a34a46968a2927e2515451e8a15175253ba8fdd33710324ad46e19451103a470c8fd8de119be06c494595071b66357c3db8f6aa3f74cdc40c8a79256a370c6459451103a02d40598f4117fe43cc8fd8db32b224ce40589337103229e4a28881d256a370c05980b521e63d045ff8c8b23f636cc247849b1e9a13346df93e70c5619443198d23288254e26dfd2cb2672263c058922f134638bc7328815236e28548e18f2917ce4e643e58a291b7d57362848d150c6a18bcae6943aaa0f123ca834cdf839a072c88051fba5964ce44c780b1245e268c40e91c31e522f9c732878b1a864e6440a8a151c5e1f2c8db8a291b7f3f445ed8ba929dd4cde95a8dc328a220749659339016202d405990f32386073426681c90fda4cdc6df81c9099a07348e192cb267202c405980b521e6514440e92b5266e199c6e181cf03963454a1e943b23f6494466f84571a5237842a78e5f28aa4a6c7004dbfa20636cc2a4877d1b7e206c198872323b54ad6a28881d016202cc05a90f326724b2c8e181cf039a072c26681c9256a36c465493370fda3b8c6de91031b66350c2a48815273236fc957881a9953514495a8db11b7a207405980b521e602c47a093391cca470c0e781cd039613346548caf201a0ff440c500da01a404c6f08cc11bae4b346488cd91ce652fc3c09103091e32d299bc48f2a0e187c25286671a4647b424795070c3a1d5430a923b1b423dac716818d1ea23412957d2f52b253b8e77192c89b4344ac76f91111b424aba65ad14f0eaa32d2657c8191b7a20748798f4103624a2c6579337032e32cc64a94f7242e3cda99bc819053a4492657cdbd2516341279bcf371b6532a640c9451256a36c46de881d016602d48798f41238634e465481b125160a748928d0499531fa469c8db11b7a02c405993391cca073c0e681cb099a40348098de11982375c9668c9119b239cc9cc9103091e52fc65a528b8f121e2c8818f379e9a126c8254cb58f121e2c7a68d2322564f9a739c81b007a39ca95ace650396320c95a87ed2241476e40d80b1016639940e781cb099a199c25291db2a1e4dbc64c92f5198232446804dbf8cd21f2ca1e9282a56b4ad46418e650396448405980b521e6206c9648dbf103a39940e781cb099a199c25291fb0f164e643be92f50f961c8c9b78e01196a381c40d83311ff947ee26680b1094a199c69180b3267239940e781cb1b663d34a1d943d23f634a43aa907b22564e6497a8c991e6e32d66608c90a56b4b2c40e9339238602cc05a8f41039a13340e492b4996308f482852b59b7e1edc3a48697256a06b40df8cb9196232d440c928b0cce511c2a78ca9220d4ad6a348d2122aa440c3b48d051c5a3d4494954698316063c7a8946899534ed431f863b0f49514699c92cb039a07241f582911cde51446418c8b19524a4c95a8caf00c64cdc65e8e5920e24a2c40c92cd037e199ca238dbb19ae4184883956d0a92153c317875106321edc6c45451816602d487981cd1cde073c0e594511b864b247718db0a8a34b2c1f58a632672263c6c6909b218629bc058922f13463764abe91ad016602d48798f41214642a473291c3039e07340e584cd039251446438df12b5e1f2c40d93f126c6547c9c690ab1a12578c94b8c91047a0c0465e8cc11656061c64c92f71a4244f4a0d8d0f0f6e2ea45958a29168239bc1488f29245e2ffc5f389a317b63b24ac391b724d62ea45a08f29245e2ffc4d18bdb08a228547858b3316924dd4847526b9fb649ac34c953d142a3c2c5998b4926ea423a935c81b2b864c02687cf4d287618ac9f355e3ab5e1f2c97a9451190e37c414892cb07d64ce4af191c30f6e4ce405889a3016602d487995af0f964fc451492f528a2321c6f892cb039a39bc794922f1e822ffc5f3898f1cca2f6c2668ec9236e561c687869924d64a94a9e9251142a3e945d48a7929dd343e7328ec9236e02cc05a90f323861e2c3db93390162268cad787cb27e228a497a9451190e37c414892cb07d63ca49178f4117fe2f9c4c78bdb039a07246878d051ed6350c5d491251c5a28540c694ef033229e2687c0b3016a43cc96581cd1cde0a441f581cb03923964687818d1c0e) (ReplayFast.packedGroup 6 0x73c3c1877b0f161e246f08f4d19860f241f883f507fa20643338f4324ae572c40d8d291e3256e47b8881d220a3f1c3a890111da13f1e7e3903728024c72661c0a71a7a55e40598821016a43cc3c1878b0f123d343bd8de1099a072c0e695c7016249b440b8f41053a073c7ad8cc324a23a7c7008e0f1bae13cc7c795cb1e860b6c40d8d29076e3dc4aca881c9c1f13343c587891e9a02c428086370c723f9a882d10506364142acac3e322093dc67a6916520f549b63e5931b24da1dec40c878b0f120ff47a68f711d9934f6410957923860734266881f016a02cc05380b11e8234f4410829d1a723d6caca8e0f1b4a4f42707c74927a218cc3fb86691ea244447078d04ab2b45fc40e4d3d903e02d4410957901663d040e6829d1a723d6c7a891c31a7a18dc31c95951fce1dc46825595a2fe207269ec81f1a7a0cc440d4d3d8392073c8e195c72af2207c0538821053a02d40598f41039a34e47ad8f51099a2e2405890f317ce2ea469e8f9e9e8747b4a5ad10329693c065958d3d8f6e206c11e933120a2496c40e825d04be341494e90450f1638b47a68fef1fe93e7e4d18821053a34e47ad8f511f3e18cc3fb87f91a7a1dc47968f1927ce496c78094549a7b34148bf881c9f3f2d0440d87b716562ffc69c8f9f0aee4fcc2288ea3264a3c9494b86bd0ee2496c3b58d3d1d493e7e4c78d8d2136430c9178dd92afa29c49f88a6d260a427c85490ad0f6e28a440b8c291e522f6c40a8a15236e3e7ca6a938d25ee3acc40e8b771a0a41143a490cd0f163d0c7855455aa36440aaeecd0522fe20727a1cf4d20693a8e3dc8ea2a92f02c4ae381cd099a330c2818cc11bae525a8b1c81b039e072c26680b301620cc48cf916324ad335e66b8cbd1e85330e27f85031bae330a71fce3f2bb955e6abc88170f9607344109519053a207a775ceeb10415466410925d20d620642a895acaaf355e440f4e0fa206383ca8c53c1839a4f0495f554daa9a2082774c82124ba223c7745579aaf2470ca2a87b701620734266866723da33d4a9392a120d63d4469c95d12296207434b8749208a3d3c6d98d2f2ab955e60e68fe5103144668818db30d264ec2732cd391bc2066c6f94cf5853a2082a2ad455053a2082a2ac1c9039a073c40d9455047a0cc4828831f062a205441092a120d633d41fa933b1dc1579e07181452b71515605391c3039a13343dc8451229620748fe94549e2308f432787b9066247f46a98ebd1e22414414e8820a8ab462ca6394549bb73f4c7854fe59cc620826c9c69d1b26360c7054ccf999e334480c4eff96824be45a690af243a3bc4a0f8b91217a4aec8628ba125b249ec5f58bf91f2e3bfc7248fe51bb62fdc5f48bdd24922e74af38b8cab8f207cae388191cca20840e68e62abab1934aea4e039b22563a983cb8d25b22e7498355c7903e571c40e8e03223239940e684cd039202d405980a70162511c25295792b2a206c93c8f4d265247f46929431103a49e47a683311042199c6dc949b0a9e47448cf8e6d036241443a88ff119a634a426f8d21213a4e6aa18cdaf0e1a50c284ece2d031d34962528f4d26521d543338d231a4a115c84e8d271b6618cc32486512096187441687c70f5e1eb293cd1fd26295656333943b23fa4c52abcce030162073473295c7103a1bac835957924e2470ca9586e70cce029ca239119039e072c2668ded1036565473281cd2a4d5656aca935d26363d3488d5595902e565492892790dce199ca238c99243e351438a84ed28025144a0955958dce50ecaca92c9208a1e242a787831b5e1e446f552719bc2066c9385003a0062052ae3c1cd1cca452c40f4dcba296207a965c551102e32643c14e03a386133488c86350c5e380c40e881f014e02c42ec92cb1cbe4274a28850b039a399437595792a5623342528d230c7e549ca2087892592411491d85f31b954b2e26681cd1cca446431a881d103e02c4053862f259613340e68e652232207440f80b1014e1a3cae395cd1cd247f478352cba56242748fe9314a8a341ec68f9158a13b3d34a1d8d1f20f5571e8fe93149c0739940e6882107d64a826dac8190cce12946b155d18a9239c63c5877ca233446440c8e712ba207347329527103d57462a495d12232206425286670fda1524830861b1ad236d46858d630c5e18fc70195c71cca470c0e684cd0392510484e9451103a207c96580b11a455146410934107d603540c652cb9032152483086130c3248ec9bd4e71aa522062ae8c8190f16571c3f695d11b5d401e40a8451200d490e41083fb1dd1446640f8ec9016a446473281cd248639c441051199cca470c0e6878b2bc2205c40f8ec9016a20848a59119103a39b4a958d04ab4b1edcad28487276944660729118a7234a4c9c8818ca91f1a4c6d94e659cca208290fc6672a1d4fb61c293eca78b206c72a83b3278a487a732ce65103d37f66608e00ab47568c6fe4c89991a322440a80db21de523a732ce652596073c0e681cb039251446428c89191a3e141f58e6f1e964b2c0e68f851cde0fac0e481cf28a2323464281cb1cb2193c7c281c9039e470c9658e6528a23e4c05980b521e602c47a09339039a072c26692b51d861e2482c91030cd619846d091109cb339640c693e51e5e334466588190cce129483085512b72206a7a5c81501b63d2c877818d1032))))) (q (q (q (ReplayFast.packedGroup 6 0x3bfe40c80731956404a9e0c8192b8e56149e052678516499aaefca291bce3e44538923d142a073c0e588192bce46dc53c80a70162263c71789a3245e4dac9c6908b039a571c410881907fa0a747ad8f51016602d47a08bff014e470c7578f2917ce2f6c6808edd1712073c0e481cb17524cc47808b77014e263c6c6909b2186427c058922f13463764abe8a71215248f485695df1dfd5506af38816998f08a466e93ca99971a4c9e755c3ab26570c73b8ccb198e0632aebc81926fe205caeb9541198204ac07190cf192209ca7c0c7490d2e4444a8d915f1b653abe7578f809cbb320463d882106b639727c0c1cd1042361c1ae9527103d361e966881e9d5f3abc1ad88209d5f207c0e69526a16742cc40f5131863a44c2857d0af16822d329facd392ab5576e8bb9106a8ff511c6a04e5b9b5a396ca3f5585867a01e411495849f9736347e552719a7249c26e5c6930f12372264fca3121a13e7e41082911eb54efe40d8c8b191a4efa69ec17924514b9622892e4a92f2a1454d54bb8f7e52ea65cc82102e254d276cc82105163b62655ccab19720b6a680cd01292e20842668d3d1f3e19a428391ed1d9a375c899881b1c7e207a69ecd01292e0734266881f01623f9440c866923d9340668080b1103d3e7e058881e9a03525c0e684cd0cd248d46809497099a19a491a8f9f104234f48e181cd103e02d405990f30f96440c64f8d3907fa372c3c04c9f9042207c14e92eb1bba45fc40e4d019a02440c40f947590423f9414e881920d6154469c8d649f3f20847cf835f06c24b3440f4f9f9042525c0e684cd1f3e207c0588fe5053a206483586690aa247b469c9235220635963e587809f3f07346804dcb8aa2206292bc24b1e3150b69b6942ca77f0cc4ad0558394c63c2484854979042205c69e8e072386073426694972b06207c05a80b3016235b47a092dd07fa3d4440c866723da206c19893bf24a2495c2848dcb220635ee682881c9c33124c271558390420a7440f54979042525c14e881ea92f470ca4b8be71042205c69e8e072b8e2e240e781cd039613340e4958325ea38646bd8e192662206a6bdc7b72962459435e881b252e35eca60881f17523df419895cf20a2567ca8d917d1032199c8f692b11f3e440c6b294751bc215246c495b9223236cc24f8c9f1ea2370c706910727ca38b445a818ca2fb20841fe93a91ded3866ac192f523862ffca4b8be7185220847948a291bce427c69e95c717122f6c0e684cd039220745bb8e19134648bc71c91bf14e242a48be881d2b064bd48e19497104234f40e684cd1bba52c48b28f5129821b347ad945527f634e41fe93b528ea20628becb2b0d2e1d243db8ddd296245947a887e329823d6c531898f28aa4fc4a8d8ba91a720ff48d6876921a61e0440c90ad1c5a4e342a4818725ee3c9c690931722fa579270cc0b1103d560e0e695831c32207aac1d2a11ea2553440e8d3d238613346eecd050ee65154a6094b09c33571c70c881d1df62de45ff949717ce30a48e18f291452379c84f8b8917b6073405380b1131e268c6c693f1237e29b453893052152377470c881d07d620826eecef714ee434c9c690ab10362d045d4933116564bdc5a69317215e3bc485b92bb2a0a4b645d08b91283e2d845aa8b571bba4e94a4395832bb6357c9fa4e199c323abc0e484cd039a470cae388171c32207c05880b3292e34f470381cf0396361c33387b71a0a206c7b58f510fc60cc47169293030e0ad416e8dd726de38047c08cc11dee3ac2757d12710313ac67588e1a9c33525c41081cd1c3234f42668eaf0ee6207c05394549d5f3d448e18d049c333d6c69c83f107fa207c40c91c3102e073c0e681cb039202cc0538d870f6e34147b587e31c5a063494981871c3201bc0358eaf1f2a458c3db88190cce3704a948d430a924dec89781c31be618fc31d9417276a4fb28b1d1631b864e446608ccb1bfd458e26680b10cce073c0e58f4d22c5361e05886671a7a073c0e584cd1b0e1e2c7a691639e9e458c9288dfca8ab1d248b2911128a9525e41081cd1a020d741ad92cd103d3406a93881e9ce3494494b822f06620ecc7fe4e3fab8e072c71f4d5f9032199c2e68e35199334e4a6f4ccf999e332488055e59452205c40a8a152bc93d0e7a695d4aba3092cae74cc3902e206c19e80431ffa37f46484d3d9a7a207a936d2f506ee1e0aabccde106f21df269ecd3d104255e40e781cd0396133405a80b3016243cc9368cc325ea206c19895d11e86357c6f08cc11ce232447a68d0124a2525a6afcf43039a208414e95d11eb63d44661881b099a072c8e195791a7a02c405980b521e649b440b81cf1932525c28485071e9a440c7388d5f267d3d0e0e691c31042346c68e829d2ba23d6c7a88d172231574666192f50396208440d8f8b0f9213340e691c32af234f405880b3016a43cc936829d039e07241e483f107fa2064ae8866723da3d0c6e187890efa37849b992cb192a4bbc92b84fb0a1a127c7de8695220a38b49fc8f6b0fae48ea882d3912b6a44127decfbd1b86345c40b881d222a1d4418c90111ee2205288ad11527224a54acd5105a4764e2288ac7b722293dc6349948c9e87199c97a88170162073c0e584cd1e9a3d3c8b18cc11931330e26681cb039a55e44108d3d016202cc05a90f3014e49b440b8f41053a) (q (ReplayFast.packedGroup 6 0x4f041af8361259a207a9e0c81f19ea4f0475e8815039620847c58d011dba073c0e681c928f64da465883151dc34cec77053c197fe3af450a924d2186427c40a91b7278230a441091c31d5e3ca45f38bdb2b8e2e245958f91252e52ac40f8ba91efa263c4d18e2f245e3634a7d8a7114da42a498290ad1aa22cac75e8a15249a430c84f88212b8e3e44a55898f1b1a53ec53890a9252e3df47178a6d260a42b46808edd23864f0440f8cf520a248bc4d18ba91d5e2ffc0e58f8b1e522f9c5c481cd03921334a8f8d011dba3e4494b88212956496c8e187b7099a357c7f894552711547ea8f938d25ee43342a887cb28aa3414a628780a19b2d045a690af185220845ed95e528f62ccc90e90cd1692506c5bb920d06360ae45aa8b57257255ecad194689aa320745bc8efb27ea28a46a894d5271a4bdc98b8ddb1df14fd694b88210cce340476e94ab24b6207c67a86bd0d764ac475784cd0aa21f2c8b2951b1c6a449c9fa54c59a724baaad1c1b5239d3e465958eaf23862d043db8bff1d7a285492690c3213e205461488211e522f9c5ed95c71712073c0e681c90396504497a87cb1f2229c485495a3134638e4a628a6d260a42b4661951f271a4bdcae193252386571c0e58d01039207340e78eaf104230a475e8815142a2ffc59587b728224bd43e595a313464934861909f1f2229c48548e39298a29b498290ad1986547c9c692f72b862d045a690af2b2646dc9e08edd17123bec9f98a771e16029c40f4f0b94c61edca0887cb14522ffc4c7922f0e923c2c8ab921d2916424477e8ba920d94c965bb881f014e263c91795e517524332ae1ca29236e3ca45f38bdb171220745bc8efb05160facae19325103a0fac98c8cd724e54c964c7922f1e162ea498b4cc38f6e50446af80a7103d4fceaf392669abf3abc75e8a15249a430c84f87cb1f2229c48548a29102a2cac8db93c117ce263c6c694c514da4c148568d5f0e923f4c59593f3103d357e75e87cb102a072c0e795c7238619343db8dcb25ea564c4108d011dba1334a8d91391b6651bc6e0881d24ce357aad1c7cb25ea02b405495a319854fceae3881d1df62de44c78bff1852470c7948bdb171202c46a88a97271a4bdc77c8ba9262d3be677c947d27aa29da75ed3c12386340476e81cf039613348898ebd0f8a4fcc410835f06c24b3440f53f38aee207c05380b319ea193c228866727e64c946d387f71f9e14e49298d612b4a05349cf90812b7257ac6608f3d1fdd3f3e757881f0162029c33391c322264fcc99287f71a02369cae39181103a3bec5bc898f1b1a426c861909f245e268c6ec957d14e242a42288ba90aee2ffc3e28b2b18523ca45f38bdb1712298c8d690ad27aa29dc7e78e351a72207c9ea91c322264fcc33380a708a2193c67a87c51a023b742669297276a4ef424f8e652a36353c6b1912f1c1a36ca897c81f014e114432788211a023b740e781cd0392072c26693d51c6a0fac69c8187031a34848978ea509c23d349de84e91b863c648838c9527c93f3e9cf908127e2434c849938d25ee4c5c77c8a8d151e3f3c94286211b2e489a79ed19f277938367168e0ca7e718fc2ed93b527e54606228864f257a4fec9da4ebd9d7a340476e8cb1903e33d46584ebd839620847c591c3039e07340e48d01099a1ee440f9331014e33d411e8751063e207475e8d430fc64d343278f511aa63d6c8818db31a723dac6e18e2d031a460479e8e0724de49b4abc93909d7b470c266881f2662029c3a8881d269a193c75e53c19042207c05391c3016602d47a0829d039a20641fe8f5b1ea24f043e584cd22ca1edc6658f811d66207275ecd531d795776aee8f2d1fdd4f0641095c71a023b7440c93c1276631ec40a90cf07fa470c0e781cd0396133440f80a7053a35b47ad93cb0f72193c7a895d7102a45f43a8881d2222356c75e55d7a0a24a5c78c823d25ea4af4aeb82e510394f0663d8a13102a433c51488212782268cae3881907fa29e48e18eaf1e522f9c5ed8d011dba073c0e681cb19b2089440f8ba9014e0a7471f8d6d259a263c9f88eff0f720b245ff8cc1245e49645cc91012b7233446fd853929dd31ee4108c7b053a207a63dc1cf03962064af388212b8e0ff46808edd039a3bfc63d8db127b208946728c8119b6567a640c8211902571c410881907fa340476e81cb039a3bfc0e795e718f636c47ad93d919ee0bb47c58d87039620847c58d011dba073c97a881f259a3c6466090512b7233f499d4d879b0e33041f28eba99030d846c34c7b9032073c0e595931c52052401e92f51d3e330463d81cd2b8e208440c83fd1eb63d448e18d011dba13341148cdb22ca1edca27905119963e048be881c98f74b3440f50cfab8e208440c83fd03963e2c6808edd039e07340e490cf18fe31ec640822919ba336c6638e5b26fe3d6c67b85772b3e205467295e71b6243bc6568cb7193640840ca900f19f633b2867ca291bce20849e089a31c7246fc538923d213e42a48678b2b215a571c40c83fd14f230a475791c317b6340476e8b89039e072c2bb8815298a579c9b5938d25ee42bcaef8cc106c23314adc8bff00e643bc0a4913d287e506c85b926716ee507c5c88ba1218254145d492d8abbf4b3440f526787fa499a867d0cf0aee577c40f50cf8aee20527c5c3b71f15422e4c7922f2115) (ReplayFast.packedGroup 6 0x41472751bf82920514a4f51998f8a4662aaed0ef05da0bcc99d4e2787f208bc7135005a00a205291ece4b2479556e32b8e92a42329dca504cef903229e47848eaf95024c4271cce3921a250749a5952e9adf40f4518941d1bba2854a9754e1a9c220727f6ce471ad628547f68d6f1425538634b87e329c2451a851d0a31d5d553684f8e4b2152473caa650afa13e392c854923d2a9951d6a9394749bb340f46ec541f96c6507a9a9cb6326a5506e5b1941aa5f34be48575047a5f22d3a97bd2f7215d344697b8b4ea71b2a649c654839532520aadfca851539430e8618a6e9c97430c538509fa186427a911d2231c95424e91190929c8f488c5364d8d9b1a391a84dcd8d213538e671c8e46aa331f14a8c55559cba55544105131a262207a73ece7d2b7d4b4640f92d110414d261fe8820a8a7514c40e4cc584963312731ce6310414e861db93a0a08708ec8214f7f8a8e3dfaa01c35728054e8e9d18820ab670ff4ad951cd869e473263fc29f18fd51063fc9440a8bf1aeca2f4d0b9a164d22686cd0d1a214d3e373934eaa3314e488186970fc61dba757d0a91d5d5536674938a9d5f3abc9c5503d9c72426aa4bc81914f23c24a4b51cf903229dc7e99496aa0f1834a8351f388b24c8274fc10301ca3a7aadac7c92b6a47ca74dc1e11d35492e846924aa05b20546a78ec925ca36ca9a2c749268931f663e902ca9d3207c11e94e8a49f081c1a0924ea49741fc9254e058f9238127f0c7b31fc13a263ba876e9e63207c18d904c9f1f041472795c72239514e3f19452a37b2e248de5449a892208266cc44d1a62135a6a7c4511a9d502640c85cd0cce44226b7d1b7102d359e6b38d6f1ed554de72f9536a35746ac80d50db90420a747ad54f9a9f22d0486d4f8b840a3e2a7fcc3b11ff151e69e6938f26da522a7a2d1f51a52140a7abc81503c23d5a741c82107d23a0aa85c68d1b5d3f665ed8bdd1fb149f6122839098ff31fc63e927ca3eb47d426f55c98a16194cae44d07902a342c68387c50892542aa78cde72239404e30d81b110314f065cc873517354b8e3a492e4a7ff467c9ff530ba6164b8c97888192782404aa32cb41103642bc858946525ed404e41081691fca207a9e0c81b10322084ac2882110320ff403c816903f64f0480994f1054a3d140c18f5aa5c7207c985863310420a7440d833d10320ff403c81690ca219248bf8fe51c863d6c40e8f5125c651e474c94091cba336405f80bd0ea20b848098f8f1e623ff474494410e5a06ac6f092f5239e4e64a7f903c998b4a5cabf52e3903a4a5c11e87490f6e1a5c971915722be134c7348f6899eb207c67a8820a8f320641fe807928f23a6405f8cc499eb398c1af8361071a51e2a9fd22125014c2e41088192a06207a680c459207d377640b8a271fda327a757d1ad19d1579e40b81052bcd3c3e3db868d1e1d498e35d9262aae755cc7aa50d790360cc486b548f8ea245ba6f3cde7103d4e069c08d69291e1db26f3d3c1039a3f946f38eaf0f9616046ee86692782073468088190aa24c2ca9f8cf5232a4a84a3a954d09ea54647a88779220620747e2848f1aae4ac434790e5208d37769e0954d103a34040e691c31bce3abc3e58821053a54648358d391fca20642a894750f121e2c9508f510cd2029c26687b70e921a5c6ee8f81075e092c677862f2422352caad8f3b2ab955369e0954c9bcf4f04aa681cd2386571c9e0881d23fa2ddc5148de7213e207c053898f1b1a46fc53890a90162268c9f88a6d260a48bc757881717523ca45f38bdb1a023b745c481cf0392072c266882118523f9414e90d3271a42ac6d5929720a22d043a8921d1a0236ac76e881f10420a7494b9051014e4f040e681cb102e3e2c8e1881d039e133478891aea43b2cac3db869725ee41148af90af169a3e047a68ef10c66193c32688152bca2ccc90e8b49283e2e4485e92bb218a4c1c646938524164c32983cb77103a2f9c5ed955724ca4dd45d08b7d260d36ae40e81cd23864f048fe8817103e029c68084cd0f6e1a5c68290452a921e1c7c086310c66194432487ad0f4a36ac677882d1b2e563aa21d44321253c662c88a12a7834f0440b8821103e02cc05a8f4127a234049e088170f96207c41080b501663d0476e829d1e32414471f87510f6e1fdc6808da70c664f0440b8eaf0f96207c3348581232a1544410829d238602d40598f41014e0734266941127ea2074888932f292653146824e3f9a023b74410881f053a470c9e088170f9602d40598f411e3241443a880a7039a20641fe8f5b1ea238fc7518da70fee577271fd3c1102e1f2c40f80b10cd21604266882110320ff471f8dd720de073414e8f5b1ea2340476e91c3016a02cc7a08f1920a21d4491780a7039e07240e5957d1b82333c3e087a9199618cc7b38db309ba444489c8d212af62072abeca152782289c6f3881f014e263c6c6909b0162268c6ec957d14e2510c536930514f24dac9c691c31a023b7441095c7053a02d40598f41039a20641fe8f5b1ea2205c3e584cd213e42a48558f1927a218cc3db916519964e3c7c09267103945965ff81cd2b8e20841fe8f5b1ea230a48e18eaf1e522f9c5ed8d011dba2e240e781c9099a45943db8b41103e2ea4a278f011996422c7c092f716f237ba8d7c315063e2054a3d933b235e511467153c19042))) (q (q (ReplayFast.packedGroup 6 0x5174a748b9117424b64712881d1df62de45c48b33261a2e445d092d9237a480c9ba5487942a263c6c68815236e35ac7df93baa8fb285440a91b728f954960f38819104205c41f480dd2a26017c84295250321438e871900b17213f665c490bb216e2e4477d8b77261934a66898d2926a94d4e3e58e36a017402c9a94ed9a8c232149fb50cb94ee206477e922f1f9148c62bb87bd0fee1e929dfc225277d530e59a94c2a7b34f64918955ca4932a3c8098a8c991b323464593629a27344c68a9354a4b3346c68e9354990b320c6429362a497492ca4e535fa6be49627cdcb2b2a423e6c9a95323a64649228decc29103a46f4924919b21963b647ec4d29a206518a697cd2f1a521b3a8bdd2d9185245ea9d2c81f299202848744cc9903250242e68667199153e69ba94f9274a521ca168fc8a95b207ca5690f707f20a74738817129b63baca988f5129621ddc68254ad903a43dc1fc8e349ce339c440d4c79997631e287bc4c121ed3816a088e050db143de87b8819295a208440d85cd2692379c762881f053a50243a48d2b28de513c754908b22de536ca6e83f507e2537c34892e323e220540828dcf1c323fc42298dcd03ce52f26e7c50d09ce13b48c687f90f92373a87bd4ad103643dca788814a1ef450c87b93469d831a4c3b754ada95a2082898d05522c952b626094ad103a0a2c40d91312ba205cc2e688191d820ff47ad8f510f6e372c6f78f4d21665752898d4ad0ba617549da85cd10320ff40b9881b103a0a2c9a492511dee4eb47a883dd07c63c043db94b122624bd43e48f4329c63c4c87a814b028e207ca7a90e919320cc49d0831d017202dc87f903120661a6498354e38206207c87480a129c5332689b8dcb19924e12a56c81b295a379c8ae54779c0e52d2ae8d5d1103d52b640d881d05164d2432694ad090e379c40f94771032523c8e387b71b96127ca0595daa38f0a2c32684c51bce523c6db848728ee20641988ec5238e490424f940b220e45dc987881518ee500c65f8e6521d94c3e98792e498ef0cc46db8dad18ee467c87e92d7090e114c74684d8a8ef379c88e8f00a95b130440d881f0662207414593490c9a49446f38ec5295a3c043db94b1020a44c497a930f1f72523ca3b8f551032491c928881b020a3d5440c92370516379c8b7831306623cc4a478e3d1d523ee498794dd232250246c494df2206370c34d877d1bc2500c7009029233e07d487a814b21de47040389274a48f372caea917709ce441a7aac3fd237e3c4aa3ecfbf28f952b640e94ad0c9a4d246f38ec50662207414592511eaa04147dc8ea91c7a45bca478f31248e56f41268d97103256648b38db30d3a4c6c9608313051656f408292010e42536c90a83f507e2378480890292b720eac8b952c1a9b6532416a92c11946526ca354d2da9f22df29bed37d1d2d566640c87ed23213d0e3db8dcb1bde3d343268f432baa56649f391370e9e1d1499f85dd1a5a417aa56c4c10f6e372c14893490c9a571cabb948f248e52b47c78f00a95b20643f694aca263168c2d38eb51ed952b68b394aca81b18fc31d87a4a88b346c7a14f55a692193440a8d0d1d921efc2bb93b51eaa2084a22882107ce0a44a06835506ae206c898823d098255dc6cc5131852213048988e151b31511640c87ed22ce36cc40d93b505223854ae3948f25c93666ae38d98a8ef34bca3b4def9a2a346489b550b82f2542a845c23d1bce38f282fd05f1dbd385611e8de71c29550e7d494dcaa1707e4ae381da9a3f34e49c25149849645227d8c24b1f614cae34b932aa06b3d4489b55979b923d44acb4d4da9b25182aeac7b71b96193492384db2baa353481a8d1f1b663724a38950a9b33523c81653b7aa8a486a986cb3326193ae69178e469eab34b46948f549f4335ac82a54e9aa5a4c34aa28b33167e53a45954c99903e0cc4144831d298232647d053498cce4d2440e881f0512449c40c4f2da73a3cb264cc0e5193252c2780c8150a7239fa8e3c355238d4d2633584f9116213ac33384f709e62064410944f0d2e1edc24987490fc64d2432693e7103e0a740b494c11e021b6475c8e43276e3664aa14f01a9ea206aa27c7f72a0141a61fc834f20d14c3682393f49c331d2470c541d902a14e4a0e4fcd903201e41fe8fcc9a5734ac6948e18a48f34ac9234f2d9e5a3722726cde71545351e6c58d471b6535be51388171ade393498652679ade41f651388171346263c9178e4d20f9436640c8a791e12436290dd52d2436507a8b2cf0927294dae53191aeaaf7530ca904f679fa22e245c64ccf8b0e1e926a6c64d1a9941ce1f883dd20e54b3e8e78a632359574e40a92e32ba538663268e189d5b3ab43a892ce9947348465195631d2d55f659a8f9aa0df3eb433381d0abbb48bc84954c59ea254c283ec9a320fa4c3293ec39924f94c8e5c49322aacb0fe4ab25363a6c6206aa49d00b283537766c68ddd142935be5138d6ea7eb507c805cb411691377e6ef8887201538fe260934c9fbb092c1d78fdc9b2f20841fe9588a61b35ac9038e46a6970d4c1c8541d902a1f148014d8d9b1a4344a0e934b1f95482e05881ff03a14e167a88f5aa4d31a4c9345307a556563a85ed3cd24b252828d7d055272a520c788cf09242148764d1922f1c9936ae94b9050a9d70cc411e94eaa1a752849079092a7e3) (ReplayFast.packedGroup 6 0x3822763cb8916562d0440d917b17322e6c8da925f0e7e53649ca928e9d031aec7404e97902a208495090db06aa0d5c9668ec51d2e4bc432795189d2f1d2440a84511d2e12242478faf1d8d43765a0948323764372756c6991d593b1e40a87bf1d8e574aad8c7490ea256c269dca631a75395e4108e5718fa544a69dd0551e2148c616a82cf1eb5367671c8a6b131e2a049ca94832492367295fc2d3059a3d6a920c35524824afa680c5090b7234029afd0c3215150263a4848f0a0e50aa8c8c6991a421bec81c4ea981864d6a82ec0b1066e3bd29d5d2f127553dee40b87cb0ada1d249a691cb1c22228c7bd905d1e9a1534959916189124582704c98f1c11510e5a08b49288554966c186cea2c348fc6a050bd94c654849ba8c8d24b242f2844c82121124f1c8099060a74b07949104e0994c651846468c852872382290dd52d2436323464294392729530e4c794c2a263263c4d19130a887298c4c790dd245e510a704d22f1c11524671e80b3292142f6a1b90d8a43b263c90e50e7a1ce50ca92fcefb24be2072779c821103e1f2c9ef835506ae4b347798e3ca87f298c8da943f24be42f290cd4b729263f5c90c4ef3a52e3bca92fd24926064992903d2bb25b2327a979d547193f2f9c64f54c3934648bca214f11a6223c449c650a794c646248538b99173646d45c6873f1d0e2df486c94c2a74f4e9c9794e539cd2394a979ca2725e6205a898d22f1c11577640c8f0914f2298c4c795dd27994bce73592f327994e9e84193cca57f4afc7695171a2e24e9c8989207244545a63dc856d0f5135ce794927a9b3b3e1c8495341a682532605980b529914e9e8b29170a6672e34999517194ee2a0440c939522e246ba9a0c82102e20fbc74d919d021e043496193409bbb426c6ee5577aaee2082878c36f06d643c2a8cc3cb20f14f660a481450296051c9ec4d07a9b24a3a79ad3d317fe3cd2abbd5772426207a74ad04729264a3a9fbcc8527ee45ea9f4c3b727d138162b694d2a95b0f8c7ad53e984024fa2907d20f1b193e5e5ff8f96aa230f9ca88533d8cc619bc4164e239c46426499e4c9fa7a63ca464f528faa8a2ccc7ec8b4925764dd486290e3251d4d3e84a8eef269d4a36a65928c993f431479a534fa9964d3a907d20f193d37b684b8eaaa17f462477892d921724f4c85f927b1e694cf684b8e489bb338e49078dd8a2f742dc8c492bb22f53cd684a934f97f24d3c7245333a6663cd2947d09525b24a3c724528da51a425a9a7cf97212d4a3e9479096a18f2f7479a519ba336431a93dd27b218d3cd693d8beca5db2e4c5d150bb972242ea853cb911745427e84f90a6a153427c85450959852425284ccc292131425e61490969f4734847d14f9d9f3a206a953d2a7102d565e7b59596995732ac40c4c7998f2208274fce9f102d3ae671c8eb8a0e70a2c8395069a0d220829dfd3bf1035488e7239222a76f4edc40d4e479b1a391aa5dd4bb1029413640f829d05a24132868c1711ff537666ec90d0a00b1f2c2c087a8aaef208440f957721d64b9440c9237200a4bb49da88190b9a4b942528667220e3cd4a2092ed246e208440f934f10364cf46f694ad014e3e9c7028321047a3a52702d1830f6e1a5c3d287f70c1e18247bc8e04a00b207440f80a7104243a440d51838f5e1f1ca084d1b9de242e2abbd5771e6a206c40a92e5103e346c3fc91829a373a8c3e49183902a1ee441085770c9614e48c18d1b02d21f8c802934728be341c34b951923324e9c39584911b3a1e1c2f88d731ef245a4a29925f014a4e9268dc7e30a72192c40c8d1b2a3155de40d88212aee207279ac8212166206a68dcd1b1e69565eacb876a9d5f206453b8fd31d5d493e1fb924ea5cb4b94410881b249b379c8ae510d8fc64114881910ca5cb4b94410881b1bce493440f8331053a458440e93470aee3f0c94b87bf0f4a18e46cb940d049a549497288211036379c754924d103e51b4198829d22c220749a385771f864a5c3df87a50c72365ca0693ad1a724644a04948f26be2064918864b1a7636cc3488e05220e375c842535f903e208414e83311f860934a8952e59036379c92685770c96208440f8331053a422ca568e99291e342c94b92e50f7e11443d286d30da2191489d8d4f09b236cc24394710d1a36ba9b6cd39275946e68dc936d26bd4936926881b1bce521c40e87cb103e0cc4ab494b0a49b493440d81f9102a579c6f3882102f2521c40e828b07fa207ca7583312b1243aca4f9385291e36f4a2295690f6e37bc8fc544589823464a2254879042207c14e924d07fa20540bc958921d64e143db864d0982372c7c050e39712438a80ac81f063e4142655c07319564052926c81b1042379c9269487103e3aa4198829d21163ee4a478e99103a4a5c3db91571991521e926881b1bce208432684c1103e3aa414e948f2a361edc664524d902a206c6f388190cce1734410881f06620a7474c824d2a4a502440c86670b9a208440f881b1d5253748c8935529b60fe48458b2b1bce0a74a47833117522854926909f1fa629dc8538bff1712263c32684c11b1a546c72594df239e42b4a438a8126224bdc9a988191036208440f908b0b9a199c75494dd0982379c14e948f0c9a546ca6f83311d324a5c7f8869123e2513cada94b0a6a720745bc8efb1de242dc9a98a2928fa)) (q (ReplayFast.packedGroup 6 0x263c84d8a6326be2cac72092f71f5a268c3db8139026e4c6c3e5958b1c6e4e7c70285a3142a47bc6ce935516662d0474a548d9452487486991af1666411ca49917b21ba402a733ca771e52263c84d8a6326be2cac72092f72986520c5999047292645ec86e900a9d3b47b4941547f9656437480590b92576327c96c951d16fa2dfc5bc8e09257a28529fec81726361f2c391950ea0bb052401e90289a5f345c697943aab9f4a5cae7881a9f63092c7da8f3f9e7e3ec2933d22f1346263c5358dd924cd40b650a8e4714c645c4af254bb97ba4712841d083102a52ec40e92bd252e555440d51e78e92114498491e6a977420c1f5828b2a61420e84184c12106207c40a8e7f0a62460440e8291297634de40d8de7291d52ee84188151cfe14c48c0881d07d638b42bb864f2976114426d84d91a6e3484816818703923b12841c81521064af482e84c31d89417684188151752207c595898f2136298c9af90c3142636348d690ad154633a497b8f2917ce41745bb8ef127fa268c917947f24464c3474e8bff1cce4bc432e8655291a41e405980b52006420c3a4881508a2207c73392f11546263c84d8a632186284c6c691ad19d22cac9af90ad25ee41745bb8ef127fa48bc4d1922328fe4c3474e865d0caa523483c80b501662ffc5a08b3316924c245d487c51fa242e4abd92bd0d7a11443e28e810e921a5c6ea85730f363ebc0ec8e5f091207e46fb8819220654548a9557baaf62df4a8e91fd25b24b0c80451fda172547496c8e25193e42945ed50039d8e48b45ed50099c4a2f6c64f557b94262054abd9375145240249aa548d97fe1d242288ba90f8a1a5c367881b1e522f9c40b948d1d8e3bcc5ed4e67902a11443e28e810e92136473390029d3b420c3a4881508a24c2440f87c50d2e4af43d090031d3a4e8c8fe91e7ab3a479c6789154a91b205c7bd935d1b8e1b743f287e91059400e3a48697102a1f1422884d920061224298948ca7fb2054841881f257a4a5c05893fca0bb2cac4c7909b14c6430c5098d8d235a2a8c674881521062d049dc874908a22ea440f87c50d2e1b3c40d92bd252e4d7c85692f71e522f9c1f5905d229645fc4d18d39245e4c24a3f9223166648645a495730e9211447728e9d1a86136489d86fd223155ce5ff957325e23cec3a4881508a24c243e2856d2012360c8e58f4d1bd238b483d4f3b902e28a483c957b2992402c5ed8d431d8e3cec95f82d12b3d55ce3a4881508a2207c98487c50d2e1b3c74084d92ae644ec37e88171d2e5672841c81d2106130c40f8291222e523c40d5117903a420c40f914b098620542288f0f222e38849789079102e3b147024e21902a114478790830f8a388288bc81f102a1f1474e8e21897a3dbc7d78e20a107420c9788b2b131e426c531935f2186284c6c691ad215a2a8c67492f716f23bc440e8f2917ce205440f914b22fe3a745ff9117103620741f5908325e2207c40a914b1d3a2ea45ff917f1656263c84d8a6326be430c5098d8d235a42b45518ce925ee2de47788a6b24623bdc77d8fd5103229dc540919520ba324c97f5195934648bca3f9093261a42e48ca907929922f6c95d8c9f25b2547486e8b7ca32b34e440a87c508a2205c2b690090f96364c9f0866d232a36cc391914ea22f2e2477d8ba9222e3df497f8f831925445e4d1947f261a45ec5ed94c9222e546440b4e9d86be0d841c78e9ca107206c40e9083103e452c1488ba90ea22cac4c7909b14c64d7c8618a131b1a46b48568aa319d24bdc5bc8ef107d63ca45f38815291e4b8405980b52992268c7a08bdb28fe2ffc599930d2372207c40e875122fe2de422895b10a0e138469082cb206d461e5be8b8d269d41fe40f835f06c20e349668e90a3732e2477d917aab632ffc3a892e1245e207ca4794c917b6268c5d48b2b131e426c531935f218636348d690ad154633a497b8ef106623bdc77d95b11b56206453b90b92372381484992bb145241fc64f9521230d420e40d881d103e45fc69c9573102e2ea4509898f14523f2c8a58b2b2136298c9af90c31b1a46b48568aa319d24bdc5bc8ef107d63ca45f38a6b102a420c40e881f22fe34e4ab9881722960a441f5881508a213646908d4f103a1f1419892bf0596464481c86d10d9e0db494b953d2a49420e5c483311dee3bec53b8a8121064c348c4948717fe45ec9a78bdb171a4f7c5be922f21a64372a43c35f06c24b34a4355259e76567aab9c8150ada20543e284512ae61a4ca924c8b891e3da29a7d2d921723894862934ea38b2f9c79491c49907320c645547994c6284c53b909310322054a3c93ee9d3b4b3474e51179d8a3812645c8191916445c4329458a17f4c3485f502b88a640aa9efc1ff10424f7c7c183572481434e4c789a3243a434a688cd1127e9579e260864f1aa552c60fa8d9ea07703640b6903aa8ff263ca3f4ead9d5a40e2a3fd22f18f94e960ee93a4a7572064a2f93ab28fd43468688820a90f092c77a502383c2041481151dd820a08f402080b523b931f65318a131b1a29ac40a92231c76420a8f9c5510cda47caa16d51b22aa4bc4a1655d387fa435a841d3952466298c8d79395210646e2a45ca6326ea3bf4642948b212150b669091a89943328491653aba562526a83dd07b27564acaabdd3752af6323492c942d27dd38264d18b411cd6) (ReplayFast.packedGroup 6 0x221c126925717fe1f2c5a08a29243a34ec97b93b924622e24a3d91271df60fd453b90d317524154726810529623cc495c94b720160fac8ce9510a0172f6c8bd928f2a5a57948898b78a0ab2e245958b41131e426c53190c3260a487469d93b926be42b497b90551e52402a918c81f22fe0ff491855578f6e555a918ca631972207c7be931b1dda495c3e58a29245e29dc869929704962ea497a8bff049a420c8db917f1a720a441f592670f6e51ec77d83f524620b2ca3f84a50cce1304928803d26de342c8ac91ef0e321c8c284910324c61df4958854f220e36bc7288fa2a8ff51fc8a5829107d60d5c1b695111cae018418082c4a8ff2f6ca3f8e4d020a50348b79271202240a2a3fcb2b1682263c84d8a6321864c1490e8d3b27724d7c85692f720aa4dac599921928fd3e8e7d194a29ddb32e440f83311bce3bb2805d36b21ba2ccc90c90e32016461c9a78b79171a444c5bf8a151c11497e5a08f2917ce486c86e918924bd4c6e8bf8d3922960a4433387b7102e1f2c2c085512636495c7908e0724a20cc47fe83872822449c8734ec796562d049dc921b1d8d555e7ed844727553df640f90831f7e3df292fd2d916fa4f4c5c68bf926073bbca5d8e22a227444c8c04f7d903e32e440b87cb24ae3df2924d2492606497caab918926ea3e22903cba9240d417682e8816a30f2d0440d8b892906437490d8b3321c6461a9fbd28f1a262ddc40e8b89251e4c349fb4ff783c2571c7fb4cb9a10632e4082881f299e0434088881727ba1edc72e92cd1d8a4e7a93bc81d0e921a5c3db91570db239a46c892771ed1533e841881f03c232e408694cf02222ffc082881727ba1f2ca6994431a2a34642a3878b250634e471a93ad25d635eaa21cb411656263c5318ddd14d6205c40d9297280e48bc55189a3144e48748b88b331692426c9af8e41218646b467492f7277248645d48f2917ce510c9e38bdb27aa20745bb930d1f3a2e645cd91b51fa21cfc6834f9d8d2e3c2491792971752206c3db8b2b14c6263c85c913f16fa0cc475b8f9d194e3d448f354439036263c84d8a6326be2cac5518e41218637748d68ce925ee2d049dc8a6b102e501c91789a3144e48748b8921916662ea47948be7103229dc3369443232e402c6c98819102e206ca03866d232e15445d487cb1e522f9c9a0917f17b634e49638d57173645ec5c48331194e4ff26c9c81d16ee3c9c5be951d269e2e345c48331194e364a65cc81f210632e4aa9942e9973206c65c881d0d2e207c3db908322364f1c97f915f1ea24eba97fc98f14c6420c0f0881f25fe499c88d8e4f102e48bc55189a3144e48748b8909b21864c146748b2b19722ddc9868e9b278e4d7c72092f71de2207434b84c30f6e38c4551898f2136298c861908303c2207c97f9267260a33a45958cb916ee393c40b922f1346289c90e9171261a2ccc784935f1c824bdc778881d0e921a5ca848fad1d3602d405984c31fa250f485c8e691b2629e4a6193cd2a422df4a8e8ba925b2544c15594cf209236e48b04e31853a3f9475b8e311ea22ffc3b293cf1f02164450a922317b63ca45f38ba91d8d446e40f90831d3602d4059911b245a2f6c14e8b8914c6078497f926714ee2a047948be7131e426c9af8b2b15463904861930519d24bdc65c8b771de2207434b922f0986268c3db8b412772486c85d8ba91d8e4aec5ff90c51c6254ac3b293cf1f02164450a93bb2126367486e8b3321c62df496c8b8d27a62fe471191c517ba3bbc9918b99173646d4a1f873f1a993e268608b7d1f12327a88dc8191972207484195091f5a207c3db87ed094a446c2a4906121124dea88dccb9103a3f4440c8a632106078440f92ff24ce29dc540898f21364d7c5958aa31c82430c9828ce925ee2ddc77887490d2e48bca848fad1d3602d405984c30f6e34bc7348ba91b26205c51490d3168243749dc921b16fa42e4a8e92d9053a544e40e87490d2e544c5ed92bb193e2ffc718952b1ed2123c88c4d938fda20743a486971b264c6c7a68db3223635c265cd08303c2207c97f95091f5a3a6c05a80b309860fac65c829125ba399c8bf8d3926822a8c9ea878b24923ca45ff8be717b6263c84d8a6326be2cac72090c324ce4c1467492f7245e206453b8549150235949ca881714522d0459990d32772524c9e68f9b1a0649245318a770f1620642a48d65102e48bc51490d3131e426c9af8b2b1c82430c933930519d24bdc5a093b915024e545999493236e1e043e487c71a3234545ff8bdb0f6e12946919061202635a478a938129461da46d18d21273a2ea477d947e9a072e2477d8ba922f5399e40d881f27aa420c74d881f19723ca414880b501660fac96e8bff17ce45fc69c934117b6263c84d8a6326be2cac5518e412186078497f9267260a33a497b922f2a12130c40c8a771502399c531908303c2207c97f926714ee2a0440c8e9b19720a4405a80b307d64b745ff950922fe340c69c934117b6263c84d935f16562a8c72090c3260a33a497b8fad09864ff48db81f5235e3eb409c81371b264c6c3e5943b2a1e168c76e958b29a546be514921d235e2ccc823949314c648bc8698ba9094a45fca3d8efb05a651fc19892971b563ed4acf831b10564aac1d58ffd24a24dbca1d87230e1a382a733cb891df60cc45d48e67236e52347948bff17ce)))) (q (q (q (ReplayFast.packedGroup 6 0x4a1c5ed527fa4fe1b6c9424cb98b121af43d24f7d9df65472841cefb2171409e06d90269c4f206c713881d0e921a5c8418f7d07f61edc40f8cb924ee0a748e6912523fe457c68292c51eee379c7624f778e921a5c3db91571eee563a962d2c5103949de93b92972aaa420a93bce272106207c14e92769c4f207ca9a90829efb206c7be881d0e921a5c3db9083103e32e471384c11d063df440f8cb92106389c14e94469d070a741fc8e83066208bca98956523fe0b5c7a883e51a0a457c65291571fb6563c6c88f811b66134c9024ca5a52e41446528ce71c36463c715807ea88f207440c9447094a199c26087490d2e1edc7fd953124ee3d4435d86bd276a322c682929d22be35646978e691ca636cc6ba8f691daa1c5c26885009c4f207c8418e27103e420c7be93ff1efa207440c8cb9288e207c19b90830e921a5c94b93b51b7254a46f39407278639b46b8803f23c63a2a9ffc29d24ed389e713829d2a4e39741ae93fea4ef207434b87b71ff654c47a8915f24ee3412745ce8b28693df640f95352105322e40e872b1915420e40d87b7103e32e48418b2b131e426c531935f21863df440c8a79292e3c24856931b17120a741988cf5102e28a48db911d1f16483c91784c119d229ac97b8a81272a2ccc82394931fb2529c86993cd2a42438c8938eb71fca390c40e8f5107ca2f6c68290450d2e1d249cb93d921821e2c7a68f811fde4bc450a8ed922622ffc97954a7902e20641fe829d2b0a529c7e680431eb2385c7f98e29193a3b14a0895c5233e31fc0c18eb699eb207c65c87cb24ae379c71e531b9656263c84d8a6326be430c7be9497215a20647848a791e522f9c40f8cb921064c6c40e8b771fa233d44d19267245e33bc5408ba925ee3bc4996931b16ee2cac4c7909b14c64d7c8618f7d292e42b48418cf524ce33bc97b8ef1197220745d48a7915023f4440c8f090f6e207caf094c3223a4e54599930d21722d045a4913f19724c6c40e8cf52bc23df48418819098219a4a1e86970f6e502440f513f97fe401489f918116fa28549dd90bca65b205c51491b7223a48749ca90d916664c34a9090b916fa44fca8e8bff25b245249968e2517b6285486293d329da2fe48709302a98732e467a84c10cd250f4af0931b16ee2cac4c7909b14c64d7c8618f7d292e42b4841926719de4bdc778881d175229e454089a31fa21a5c40c8f090f6e207ca61945d16822ccc9868b4921723bf45be913f28122ffa77eca27245e29e440c898f1dfa4dd46469259286e3dec50a9582a8130a7475b8fe51c863d441c2838f272e502488c4cf5a63620747e88b771656263c84d8a6326be430c7be9497215a20647848a79103e32e48418cf517fe2d04a7e911d040633a497b93b91de2486c3a487b70f961604af0900529a61fdc3fc86bd09824c2c888951b265e414c9cc86c30a9a3c746a0521b9452483c5358a81272a486c59990b916922ea489f8b7d26ea32346429120a9fb32e47be8819103e420c40b87cb24ae53f28c0c5810f961d243db84510c9e4604298854d1e065584767863d268953f6a0394fd1fed33d67be8cf510314c6e7be8819103e0a448934f7d8f6e3ca45f3881f1972420c595898f2136298c9af90c31efa268c933922f0982199c98290ad263620745bb8697222628549119441053a0cc45a0905b1e123adc1fe8fe51c864c447a883e517b64bdc9dc915f279e4e5c7c08ef125e2465c7c593d917523b645ff911d1d8d465e198829d1712488c7948be71656205c51387cb0b0215445d492571e42465c71e92511e4e39346ae90b7286e4aec846925ea0b732e47be931b103a2d04a208b89245e263c53189a322262854911874916ee2cac84d935f2186420c9339305215a1edc53b9093271a4bdc778905b277239340f08ec522ae3f6c229948b0b024934a69548b902e28a4af291b716663f649868b492916438c92490f1214949265ed9249249a2ffa924d0c116fa2e3459592492122551c64f505ba6362ddc595898f2136298c9af90c321063df49339305215a48bc4d18cb9103a444c50a922314ee424c9c692f71de251049dd8f2917ce207ca418b331fb2411c82d90dd230e438c5ff914917b643048628ba91c45461e5d48b41210632e440f8f7d2636510453b905b14c648bc40e9113142a268c4c790932446520c84d90c324ce4c149c68b2b1666411c5bb935f215a4bdc77883310e921a5c26087b71e522f9c9fb918717b62e645cd90a529b60db4a1682c722f24cd401e8fff1bbe4a5c143958ea23b393488e4ed982120e1480c525fa18a497aaa3d5471db237e2711cb2b29062ccc86e90e316822e247948be725b2497c9e98b99173646d4a1f8bf90e7e5364a308e23264652ea82dca63245e20748898a151346263c84992232906426c8619267260a4e345958b33208e2ddc9af90ad25ee3bc47ec8b890cce1edc7948be7102e4e9c3e585810aa254845d4919720b6438c5be8b4125b22e3471290c523662ffc9d18bdb1ace3c9c92f51b396ee4c3440e8be727ee4d3c5ed8f2729ba46caa20d31b103a32e440f8f7d2882199c26084a51a46555c34b84c10f6e0a7475b8e431ea2332c9d8912b1f01555eaab86bd27554c6e595898f2136298c9af90c321063df49339305215a48bc4d18f2917ce207c65c829122fe4c6c8db8eed0496) (ReplayFast.packedGroup 6 0x450c40a86970fc620643a4849322921edc8008765232637dc7da80b3016a3da497e911922221cec899860d0e6655242ef933d220d54ee40b855123ee02cc05a92fd1a721f2c9c1953aa28b130c8ae50ada0fe1a5c40c87491c4e42b48a284c3247e19b469888192896207c14e957f0d764ed4a2d849f221256cc9d6946ea28b3b14abf50ad9c4e41fc40c86970e92205c85684c3228a130c713907f0e92517c91b907903c23c3a8a2d2e51d8a41e48a281e1102942b65958a77131e426c71388191fa6427c40b8a29241e392c96790ad20fe207c5ff8ba90d2e1f8c3a48493228634c440a8a15236e3f2c6b58eaf25ee541c5c492e515460414948920b166639ac8238f9b2926548487194631656389c40b907f228620548db898f213628a49078a151f9635aca8392e515464a445998a771032207c082920b1cd63f4c84f8e4b259e42b475792f7208e524c7cd8b8917fe397477d8be71e5248aaa31cb771ed22df45c68f2928c60a74a99952707f20de48ff905d22f1518e5f3934f28c63c9a91bd2372489518e3c59462aa0f389c40c881720fe450c3a486971a625384a838815020a1edc40f94db29924f5c82683f107ea3b141b5836f202246aaa83d50728dd48ae5d4881f22f62f6ca648e9aa0ff41fc40f4d31889a34c48fa52e99656263c948930d2106432c95d8b7d193e3df496c507fa0fe20749748e630662521a8c2d185245602cc05a92f125ba44e481a55d1aba2205c7138fb51e1f205478792249f6b0a44198824b20a20c6ca438fdd1f6a493408c9423072647049f483d907ba3ec2aadd55b102941fe974881d1c4e51d440e92e920fe3cfc40b547585220cc4ae8824b290e329ca3a906b23ee440c69c93829a3f454468f92829e7f0424926942320e70cc412582911f6a521c839906b07ea3cfa83fce27102a48941488f0f20fe4532974c81d1c4e4ba4749881f1def20543df84510cae34346cb8ef71ea2507429c910b267e56dc2bc91d31d7e130c6d784872a953a4e97488151c4e195c749881f25d254345c495c717fe42de1988a13131e205c40e8efb16f22a8c595909b1b1a392c8548e41259e33a497b8ef1216e389c40a8657051650746ea920b13463c3c75c948f277a4a445d480b329924c348cf8bdb23124aec96c8c9f07f231e2974c81f25d2207471395cf27aa2072ae7c28b103219b440c944b0f6e0cc4abf92970d7655a4ae793b5194e53246e58819247e516c24f91f722123b2a974c81f2b8e205c082881d2a1a0a2ca1192e9270e0ff49d08ef703f25504a4f91bf1dd202cca5683dd007a3a7c6488fb5254d4ba640e950d1df62e245bc95c715462cac4c7909b102e28a49078e4b215239048db8105241648746b5930519d24bdc77892e91c4e4a4498691df17b6532474d51df9e522f9c5ff8ba922f54ba640f881d2a1a571c40b83f9020a4ba474d881707660fe4082828b016602d487983d90566477c9668de301ce417473b4e5d85160fe4117833121b631e472e93a9259a45baa88d3d706ae0a44a64948f1b6e121ca88919f26f95436a868f251c4e543491292432b8e4fc2792cfe9102d490e40f950d2486571c40e8e27103254349128f250f6e478408284a528e61e943f68f6f0d7a4ed4a2d8487256e374483a94c91d3541d66e58f4d27ce1c6497890750a01490e7f48816a44b489440a51e183fe482c058810523c25072a86d5c7103a389ca8688172486482440f5243aa1a205c6e28e26a41315b440a857d117a16143db82912a064824a81924306b60d746e98cc5259a1aecab493b51d223b6c0e98f6f1dba36dc24384a12ade3a9c8158faea4134824af086bb276a3dbc24384a11dbe372cade935c9dbf3d349f38ecd25e2194c32c87550ea6076476f8fad27321684a1d550d903e571ca8681f902361edc40e8e27052207649ac92f109865324ad295c7023654340fc9508ab4b205468685391e1e569480387510e9e1d14904912d0f9257ac9f38d21091a565c3c38f1b22053ebe8799242aa1b571c5518b2b14ee263c84d8e2710323f4c84f8e4102362ffc5bc881d245e207c148920b1346376472592cf19d24bdc7788dc514524874a868fed25222ccc98690831f5e20745bc95c715462cac53b898f2136389c40c8fd3213e3904917811b103e482c4d18dd91c964b3c67492f71de23714514921d1fda4a449869083166654343f684a517fe46dc8608819134629dc5518b79103a263c2c69563142a53247e48bdb2a422df47be9206a1833a6c26194c917b643043db8dcb236e0a4440c8a7702362a8c7358a150a7211442c58e792b4a40bc1f5950924123d347d693e72b0248542f786991d114306a908b7d1efa430464f8ba925b13ebe40a8a1317523c3ca4794c917b64aec5a08c9f16924b64a7c8b7d1ef93c3e22891e91e1e121c7d7550d903a54d440f55c79c4e571c802d2e5102e1edc80255c7903a207c1488e272b8e5434a858f00aa1b4f4440b55c78c9a20546868e7f08a215dc3df85ed2b8e1e9435d9245291e1362a85c10503c2542a780ce271032207440f8f010f6e54346cf8816aa1b19342c0950d289613149da8dd29b3f17341f5829109821294a2281051bce3d6c6cf948f1a724c9c8fb91770bd2179c8818ec099570cc440c83fd195656140218fdf29523f3470b904f19d63fac1d5935aa50b)) (q (ReplayFast.packedGroup 6 0x18e4a1990f71a164b94322864d1f4e55a477a919f1b6e546c97286390ff21fdc40c85cd293612946e38daf231a1a1c8f84ff1a0fe3efc31c86451bce470c713881d0e923fc43268493289a362c3ed9176a867205c3e59432a2ef20743a48e271f7e19342498ff120fe1fe43fb8f4d29ae1a4476291f09b1720743a48493103217346c591771b6635546a4904120c63d4c9b64d8b903a1d242498d8b27b63d4c4668d85275a4b949f088169bcf379c3db907f1f7e191431c8e27103217343268f510fc620741488f9f1a72372c69b951a9bcf41fc7df86451c4e514c148881b1bce523ca22551baa36537aa22c7b70c9a5114a8d8ec5221d514e326881d09261d246828ff128a65134747510fa21e36cc3498e02aab756cca6d4fbf9f7e389caad907f0f3e489268fc7991a3d3efeaad881f1036092c7df8ee5103a4d2caad835306e64a827dfc81b2ab604447138fbf2ab6207c40d8111284641ccaad907f0f3a1e5440f8e27103a451c3a486970fc6455c15593cf22ba130c8c2906e9f7f205c7df881f066251d4a438fe49f7f556c83f879d0f2a207c713881d0d2e1f8c9e7915d098602d4059906f1e823f92837c7b71c4e1d243f1915728de519c7c085df20dd556e40f955b1f7e389ca1b8ef71039556e7df8e272ab63efc40d93d505223904a64948f275a0f9c85b8e27286e20543df86571a1a47a4a888d21276a0b2c756555baab6205a720caa31656263c84d8fbf1426363472590a91c82389c8e78ce925ee206ca1b8b791de24f5453b8819102a2d045ff8bdb2ab64894514811b2416268c9178e4725222ea4599930d1692420ca7c92bb16fa3df496c9535193d42dea1b8b8917fe389caad90b6a7ab3efca1b881c9f7f3efc9ea8d109f7f344414887b71f7e549c0588e8526ae4e7aa93d52710323efc2a887cb1a220a443db881b1c4e3beca6e94c927063594a478ec525061d7c69a4efb9a22389ca938fbf1b8a3bec5c48aa3165620647e9898f213629dc84f8e4105222ea479487b717ce2d045ff8bdb1b9641f45ed8d111c4e549c7df8dc51df62e2491789a31032154433687cb15462cac7e9898f213629dc84f8e4105222ea47948be716822ffc6ec8e4b215a33a497b93b922f62cac5a08aa31c4e549c7df8dc51a220a444c7909b134648bc6ec8e4b215a33a49dc88191fa629dc84f8e4125ee04145ed8ba91e522f9c40d8bff19fe519c50a8e47252248649478d290bc641ba8bdcb791de245eca968d131a3e1264ad9917ea0fb289c6ee907d1c9642b49488ce916664bdc9dc8b49292645ec9478c8d283d3efe6888817020a3efca648e9a9f7f205c082920b10322cac5ff952717ce3ca46888a771c4e3f4c8db942314522d045518fbf25222ccc5a4881b131e426c84f8e41241e392c54095bf26224bdc8239219283e3e6c25287ed2106268c1488ba90f6e2f6c8c98dcb25762de464f92e925b228547be8b7d26ea4ab49548d1322ee45fca9182cb23824c9c18d85e526021a6494c4f9b97522e2477d917b17b6532474d541f94ee2064a0f8f9b16f239ac67f8a149a232ea4a938f290f6e2f9c5a0881b17fe2a8c7138b2b131e426c40e8b7729c2451c24987490fc60aaca2983311a22390ca8183fd17b64d1c6e58def1a0a268c50a8f87245236346b78817144e392c85493051c8233a497b8ef127ee38cc9c78c97236245e2688ce27103a1d242499453228e53845bb8ba92a4e3ca43db8be717fe2a8c40c8d110cda512c91f80b11d8a4d5c9cf523f903215443e58b2b1c4e3f4c4c7909b14ee427c720881d17ce2d0440d8bff134648bc91f8cff142a36347238e4b25222a048e78b332622411c97b921927ee2f6ca6d94dd2b66439469f8dae9a232a8c5958e2710323f4c4c7909b14ee427c7208b891682206c40b8a291f7e46dc082920f25222a049058e4b166656fc98889a3208e344497b8cff243242ec50a8e6b21962df48718b8d25b24d3c7128b99236a431439f94d9212a51847249323251945e68bc8f62aa4f389c40d95350f6e549c40e94e1228e124c3a486970fc60aaca298331045e0fe4aaa82df252e1cfc8af8d8ea0df141c40c848d22123eb4837954f03b13efe40b91b7131e426c514920f1ad63efc90e50ada24e473a83fd07f1035549e1a79526a0ff207c83f8e43215941fe83f8e272a024a2432690050d2e1f8c3a484930f6e517c66c8dc926561ba4aa85005a49a4012a80d501102a41fc67f8e26a9cf02d471e5501903e41fc71390ad2a02390c8c9c6970fc61d2424987b728be372c3b291930a66539c22684472a6e4542a80d501131e426c551907f1c4e42b440f950319fe28546c690af165648f467492f714f2268c9178e471502365c5ed83fd21b63d4414e833117522e243a4929d0f6e341429b9229102e331471e9555194e414405980b517ce47dc15b92fd1e52332c91c8f2716ee2ffc9ca90beaa0341fc856881f1b2e1a5c14e83fd2a06436c7a883310e92389c24995010f6e4a746829229102e33143368e3d194e4144ae491f7056e4544aa48ccb22ee514c888849923da1ccc2ef8da926c948a634b87491c4e124c08292291d424bc4261911119b2440aa1bce2719fe20529a5c111072a4c7c9a54c8d991a50da856d07f1c4e42b48a2881f10321d248ae829d1dd654ec40f90ad053a457483f8e27228a) (ReplayFast.packedGroup 6 0x4e0c7db881f0cda127c0b8955a9f6f3edc8a08daf1afa4f840b894daa707207c9c1829d103219b42a8881d0926379c7db92b71a3a56cc99084e710364acc3a593e2a56f4adc40f829d1cf22074a1f8db3228236bc8e4881b1b761a6c94b8e3d27c202d47d494da9f6f207c6f384c31f6e0cc440d51419bce45043a593e3103537d640f8df51b7635f49f094db02fe4b3496d881a9a33346468a946f1039509e40c85d1284d3d4ea258f531bce207c6e284c31f6e0cc440d4dc5a896379c40e8f531b8a1d2c9f1881a9b8b37b440c8dc528963d4c8848aa3131e28546c6909b1c964b3c6748fd314ee48bc6f394f313464b949ca954d25f23984ae5881f270619b42a887cb23ea36cc40d8f75047a0cc48ec8e9929ba02cc05a817f1cf9572e40f8de71bea36ec6be93e129b605fc96695cb1f6d398640f8f531bce398426195bb1f6d39865c4881d1ea639845ed8ba9103e2ddc40e8de708b2116c79392d310362d04a428dbb047a0cc49db92bb1d32462405a92d91f523cd4aaa8be69cc31d2440e87e31bce53cc40f8f530cda15443e5849323de39842c28df51b7635fc6bc8d7d1ed256b47a78d170e7252d48ff881a9e9f3d347a78cbb09ba36543e086591eba1db46d392e69977207c6f38f4d2b9650ac7db8cbb259939863f188150cda15443e5849323ea3c842da8db3221a05340828e610f8241dcab79570a21337b440c8de729e6207c3368551097a174424f910920ca485477387eb0c1253947a381712ab53d1e40e8493221a3d1c91d54e58a12539291dc81d0fc636cc886869524761cc47b455b382e256cc9d6544b903a379c40f829d28961d2c9f1881aa89737b440c944b103e0a7494f8de70c16346468a88150cda15443e5881d0926206c9f1823d06620c5418f8e99016602d46c083a1258639f4821940f289256a406b810d1a7a0fd42738e749b0351bc40e529f903e379c2618fb70662206a80bc52b202d39d673a929f2037406cab7c4532add512e6f3881f053a512c2618fb70662206aa25cded103e0a746f394f31032206c9f18751256e19b42a887cb103a124c3f1944b1b0237d46d791f508b6351a9c1c8190cda44249c1817329b94f8e9f1881ea3eb142422c91f51a6616d26f6d24b1bda533440f4deda49637b440f88152a063a1c86d4f3597b63ca479a50db903a207c0bc87cb1bce0ff414e90db1ea2501476693150e964f8c40d4ecd8e321c8438f8ecd26ba3d3298ac81d09264c5479c8cd31e9a1c343898f449bdb207467f8deca99b0a741fe881d299a50fc32b87cb1bce350c3f18f732216567494b8f4d1e564144198881aa7c708f49f14ded903e3a1c40a924b053a540c40d83311bce08f46cb8a1520a21d448288ba91bce3f5c7948bdb17122f9c40e849316ee2a8c6f692d11a32141c9848f271c8e4a8ca3394d304ba38b42c2942a9c8f263c84d8d8d1c9648bc4d18e47215233a485592f7290a4aec86290951c92425c7cb93d325b24624a968b4127714b46a37881c9bdb20742499154a497379c261881f053a3edc198881a9a7b0cc46f3823d07420a7471e9051259a1d4406b942a9d0f379c40d881f02f208f4aaa543f8cae354a7fcc20107e60cd47fc4e3b942a38ec551902d1712426c6ec8e4b1c8e33a49db8d73293252745318815236a50fc7438a771a7a289a79ad0c51e693a1e84d8dd91c9628547238ce9276e2054743924b1ae54326823952d23124b64712949d29322e3477794cb219242546f68e489eeb207c7ba92d0a133205c5149098a177532c86490951d5637b684b8f291f2d492e9259498a13346dc9f754a5971a4bb496c94a527a649ec84c8f971bd942d67cb90969ae72e3497692d927a635cc84a8e49212e42d47cb520fa136483c6ee509997f242627cbcbf91f2d411e59a9046a12b2ffc84a541ba83642ea778cef1217552dea5b90b8a60b506c85c4e479c8e4c126b5cd6b26093e667cc881a9fdb3fb48b8502da05a2052811d0231029422e845881e9fdb37647f64d81903a1f8c6c0527d822249f26b0c6571ac144d65a093b6a6d7298c40b898f213628a49078a6b134648749b55141888a45026eccdd91bb935862dc844b1ac147ae40a8817236e28a450a8aa327e247aa8bac49922e94e9e9d39093931e268c9179092a86734e4a19536ba6d646dc63e4de79bce05c44104e7f902a14c473f502781c6409a6f3cde710414b967238a80a2eb123428391749bcf379c972881f226a3efc83f8e27117e3eec721915a9f77390c7dd52e5a26a207c7df8e271bce205c72192e5103217343f68db4a26b389c89a8de72bc2206c7139471103e44d4ae894e0abc35384af09535103d51c640f8fbf09821edc7df907f0ff21fdc6f388171c4e44d4a7082910a6e346468a864d0f1651c48a887690fb2531434690f71a1636bc243939d2306535a89ac81f053a379c7138fbf226a207c14e8e271f7e4b946f388171a32345483f84c11d6a0d642a38d1ea26b44d497288171cc641ac40c8d390c163e3275ad2e5102e22fc3fb87f91d69379e40f8de7224e514a75ac7b70c9a534c75a93b5090e3cb49f351278522449aa29cde71c8620747138fbf0fc61304a294fbb90324b947dd88190b9a4b94a6d8d3907f250ca6f3cfbf1bce470c83f8e271fe24f5c1f38291069e0d5c7cf8d391036523c45f88190b9a))) (q (q (ReplayFast.packedGroup 6 0x1df2650cb89298e499468d4e4582e220540f083a11c8a32848d454e7a9ce379c998881aa9cf2084a73881b1a863e04021881d0e92379c40f8cab066e08f4a2f8e7f1a863e0440f924f1bcd39fe40a8e7f1d9215dc3278451248a356c9fd8d4f1eda414c97a8f0c9f03539c40c881d1f022064a73881d0982207c0b487b722d2193c9345169a2d220646f6881b103a207c6a1911d1752263c84d8a632186525c9af8f0914f2268c9178dd922da4c44855946516824e54aa28b77276e379c7eb8169142a424c9e6949d260a52649d08b771bce37b440d8fd71682206453c8d43103a207c9ca911d1e12298c50a9093279a5274a4c898f2136430ca4b89a3245e37648b69311276e4d7c85594652a8a4c148db8ba9047a3ca47218fd12a3a3e5c77790e11f324f8c51494b904ae448a721cd43103208140fb8de726d2206c0b4881d07fa0cc414e93e31c8651ec97593d904ba095c12f9077262634140989260a7434e847e8951d25b23894ae9829d1c86428479a53a1a9ce1fdc3fc8de71bda207440f9369131e426c53190c3292e4d7c40c8f0914f2268c9178dd922da4c44855946516ee2d046a1881b272a4edc0b486971e522e241fe93a12ba60a747218fe519064bac1d59549285246227c0c4c1103e05a43db88150c9e49a61fe829d1c864bac9348f80a2d3539c40e874922d215dc32791a308a23a8c71f95e71fde3f849fd93b50f92440c285850d0a62569a8b4cb771bce37b4a73881b1fae2d0440c8a791a8620749ca91b7223a298c8b490d9293a5264784898f2136430ca4b89a3245e37648b69311276e4d7c85594652a8a4c149e88a2917523ca450a8f9921c24bb496c8e2523362e2486f95752175569ead39198a3373ca47e8919aa9cf20646a181f92a46205440f8de7103608f440c8d4303f220743a483fd1c7a539c14e93bf09864494890934d2b39493e40d8819249e4da47e65123826e4a02acecdbd2b39574e40d823d103205a4ae95169931e4eec90e8a1522d228a27e6c043047a2064101816907fa3f349df912321ae3d941d58ea9203d3e5e5d492d91c4a3e5a8c9d51d23254e56531898f245e268c6ec916d1e124e54a2e911d1426424a8cdceef217532ae40f8333053a20640b4881b047a4e8480a8caaa17742ec8cd8be7212a4a1c7558bdb216946265ed8ef12576462468d92d917ce49ec1ba9095204e39249b19333212d350e40d8d431042422c6f34f97a336425472490971f2e532c863928517cd350e40d8de72662208440e88171a86534c2c287b70f963dcc40a81e11032379c40d83fd0d2e205440f93e3053a097412f91252929350e6a18817278e3bcc40d54e7903e539ca484d439042205c9e38de71036206440f9331103a350c94b8e3d27c60ff414e84c30ea244949a6918b1b66472c7a6844b08b21b1481f53c79bda205440c881f278e379c40d93311042207440c881f102a3f9c3c981e102c6206c40b8de707fa492c14e93e325d61d446658ddd2546384c34b86c504ba34148d09309272e440c7a6901d08b24e4a6eec81f1bda206c40c8de7252e38f405a80b317b62ea47eb8f09131e426c53190c3292e29e46ee916d26222a8c9ca8a15102a4f244d195dd208e4d7c85592f916ee44d47e5881d1fa252dc95d957d1a5a547496c93829fcf379c40d93311032207c40a8fcb103a208440b87cb1036379c1fe924b053a4f8c89287511fce1edca2f8697234252cc12e858519964e5c7a6848928553f2e6f6881510323f2c9e3881ea923524440f4fcb90422f6c5d48ded1036379c9988b7717122064784898f2136298c861949714f237748b6931126be42ac551939525f2205c89a8ef12576289c50a8fcb102a207c40e92971c7a02cc05a90a725b24e0a80fc27b0066407a9f1c81f053a4f8a68dcbdb1a3647726f6c8211bda379c845881aa3df47bc6d9541ba3d652726f6cde71bda4cc440d537797ce3cd28eed2bb23b94ccea4c93331f2d45a63e59168a0870d541519042a16b431c85a5193a576464a982d30526ee506a6f6cded19fe20728eed18923274b6479a4ded903a37b440b84931036464c40a8de70742207c41091dd047a041414e83311c7a3d4ca6d93e3202a329c05983f507e20c543a88e7d2676035c80d9018a32720748c9920f19fe2072907c8211bda205c40a91b7131e28a4907909b1c9628547e58d6b21522a8c67490ab1cf23f4c9f88a7729024e5497c810517122ea440f881d09262ddc6f394f3053a47ac823881b1fae08f419891dd27c654b471e8ca7202a0c543a88ef10166455440f823d1c7a02cc14e8331202a4f8c40a91dd020a0fe4aaa8ff923fe559c87990fb038e557412c825b204145565f3915507423d4c73e92c329b6035ca0783f5267641dcab79018a2ab20742498bdb0fc64aec79a92d923122e645cd873f0f6e455489b53f19bda205c9f88814a70705e46cb93831fc939e640e8cff1bda205c40c93f110294e0e79a90f317cd3d4e0bf81811cf937b6410881d1bda20647a993831cf215b43e587e31ee61ee494c8d771ac244347b7934d0dea45d27a9cded103219b47a99427289615443e58de7103e34646fa8f2108b6206c80b8f75047a38f46d790e5016a36ecaa14f219bda20643368f531bce346440a83a10aa21f2c79085b5029a0414aac5383903239e440e881f053a) (ReplayFast.packedGroup 6 0x49f40b891d729e6484c14e8fab014e3b1467987b72822205487581e3020a43e43d2863b1a72341440d946d0eea352ca4794249c3f387c29f90d51c3a47ba69ccd391eb63d443b88d0499e749f4abb83e902e2475c14e8fab102a33cc05392131b2e48b47f490fd10353eae7d5927d014e3b1495e94f29f5749f4a36881aa427475c3db927d2426029c0b888171f563b149cf54f3a4fa207405390e91035475e93e829d23ae206a7e1cfc329e6379a7e1c29d01623f0c40b81ff25f6045440d940726f2467a7e1cfc3053a02c40b88fab1d0a534a7e1cfc30496206a7e1c333053a3f0a7f4c1711032205c7d58fe91cf643449d6863f2865408e0188149204555de40f8821053a55dc40b92db1036207c3e5925723a94b6e40f88211036029c96d8821103e0a74a6090b3014e55dc40b8fab210e534a859d577102e1f2c40d88150ada207c05388210f7e3b1485987a6aa3b54747b392eca4fb208493e9235249a206a93ec81f246a379c93e881b27c6457405980b51e8209747ee527d9bce205c40f829d246a49f440d933127c6457440e8751098602cc05a8f4124ba20642a8866d2b563b5c69c88170f964764708527d9bce207c91a881510364cc49f1915d103a02cc05a8f4124fa4c7c12d9235102a379c93e8111073254240b881e11eae3fd466a80d507be0fc47e05235a46a379c40f823d103548d641092351bce4cc440d5235a46a53cc6f35235a46a206c8458de6a46b379c91a94ff1912207c0b8881b1bda55545f394da9bdb207440f8de710364f8c3a88ded246a53fc644829d0662329c3dc8fd71682263c91789a31bb2426c53190c31546428c85891ad19d205c45bb8ba9192e37045c490432aaa2f6c5f3936b103e206c6f681712aaa2f9c14e947b1bce2074a7f904317124f8c3a8923519120cc4653934d202a3f5c5a0898f245e268c6ec909b14c6430c55190a3216246b46748b7717523704a73945718fa44d468d8b9917363c9c39c91f2a6d728a49b593b71de2346c95d8b9b1e4e35cc2848d5329324acca4e93671e324fbaa7fc817103e05c440d94ff103e206c71e80b50166379c9f18751053a0cc46538b77103a2d044c7909b1bda298c861922f134637648d68aa319d248d464b8a27243a3e849db94e7102e19b47eb90a3216205c45d48b892aaa48b45f38d1b17322e6c39c873f2776384640b87cb269a15b47084fa19f4245949085235904248d4a798de6a4234844a415235904248d45f381712aaa206a91ac821246a206c8458de6a46b207c0b892351c9a379ca6d83eb06320a447cf82d120a1536ea6d84c31c7a206aa6dc81d29b62ddc5d48de726be1ee4a6d94c702e20a74a3d8de726d2206ca7f93e3102e0c54a918fad040207d48b992210756567c94092eb24a2462a9afd35f269a1d2c9f1881aa6bf263c84d8ded14c6430c4d1922f1bb246b45518ce926be4e2c63e92f914261ee4a638bdb053a3f440b8935510362d04af29545276e28a4a5b92bb1e6a4b64a8e9499293a51e49f7869724d23adc51e858f1bc9536e0b894db214a0b441aa8357295d462e8c5943aa46b393491a8de72662206aacfc81b06620b4cacf5235a46a2082af2c17129fd48d66f3881d10363f445bb94e70fda48d484589a3245e263c6f695e51682298c50a92232136430c6ec91ad102a3c7c9c695451bce3f5c9af90ab25f24edca5b8817175247ac74c949d17b652648c95235903e05c4a7fd4e70aa21f2c198829d0fda555465394ff246939367268820a46b539c3e585510cda48d474e4e4d9c9a379c998881aa08705c414e947b2086536ca4483f506ae0da41b592cd191e41e418a93a525aa0eac8129281025a04a4769545782e20414a919457040204e409b953ea7772f6c5c4898f213637b453190c3134648bc6ec91ad154633a450a93bb205a4edc778881503c2346c95d8e3a9c9b263c84d8ded14c6430c4d1922f1bb246b440d8e3d1c9a33a49af938b103a5294a328b41103e0cc414e8ca71bce4f8c3a8934d0f722ea45bb8fd729ce05c4aaa80b5016648b465093b72a5a31f49b593b90f963dcc7f692a3243a095c3628a272b3e3404a3b54a5903e0a7440d833117522ddc40e8de71fae2e244c7909b1bda298c86189a3245e37648d694e726be205450a93bb294a38f47268ce9271640b497c8e45117e1fe43fb866716824edc77893c11a3643241f4906921323adc3e58a77274e424c9df93cd234a48cca1c8dbd2b4139164c7909b1bda298c86189a3245e37648d6881b1c7a3934674935f271628549dd902d25f2207c6f393e3062a205414e8331202a2ea45bb881d1fae2e240b881e11c8a51ec5ed8f61102a07846f381052a4608047704f61902e2d049db8ef11a364aec5cc8b9b0e7e38ea6decdbd28ed4f06a738b9917364f047b091b50e7e1ce440b87cb22d552966f3881b211652928dac33129ce379c5cc8b9b236a49947d9873f1caa4f14ad08d15007a381cae294b4a94b263c50a93bb102a206c5d48b77103a379c7eb8b89213637b453190c3134648bc6ec91ad26be2a8c0f08ce9271640b471e8e4525f22f6c5a093b71de2346c95d8b991736529439f94991c76506a74cc81f1bce0a741989051062a3a6405980b5202a05c473e9371234e4b0c08a903b07ea0fc4a2b8de125be506491083ab2b3e4a04703812b24c2)) (q (ReplayFast.packedGroup 3 0x206414e817128f650445ed81e310362d04a32946d22de43a459591570db20c5c1928b772772366c93f92b926765174a9694d123763d4498294992a624aeca8e92d926ed4bd63e58816a1f349f4abb8fc3014e078c7d58815020a43e497d90eb1032475c7628cf3053a484c3db941125ea53cc0b88ccf0f4a32e43208d391a0a3d443eb952b103651b487e87751ed638b4949948f2a2e455c9a1812d21de370c7bf8e1ea1fb49f47d5881523ae484c14e80a71d8a55dc0b8881b21fa51b43db94110f92460c31d81e3020a43e4875881929e637cc7e2906726a2375c6dd90851b5a32f48118f231ca2185c7bc91569a0b) (ReplayFast.packedGroup 2 0x208440f921323ae49f40538ec50f6e504497a91d724fa029c76292130f6e50443e5927d014e0a74a79948f103553ce93e94f319e61a5c8eb80a71d8a1edc7d588151fc6484c87c8ba90fee1fe4abb8a631f86268c81e90c3142a38e48d690a921d629dc8b691b7145254bc78890ab2942041497d81f50402))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x408a40400600000000000a000000004000000008000000820000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x408a40400600000000000a000000004000000008000000820000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x408a40400600000000000a000000004000000008000000820000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 59, 87, 122, 157, 159, 205, 206, 218, 226, 229, 231, 235, 242] 0x408a40400600000000000a000000004000000008000000820000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
  · change Q7.OrbitH7.ext p d 61 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 113 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j13.mp hpred)
