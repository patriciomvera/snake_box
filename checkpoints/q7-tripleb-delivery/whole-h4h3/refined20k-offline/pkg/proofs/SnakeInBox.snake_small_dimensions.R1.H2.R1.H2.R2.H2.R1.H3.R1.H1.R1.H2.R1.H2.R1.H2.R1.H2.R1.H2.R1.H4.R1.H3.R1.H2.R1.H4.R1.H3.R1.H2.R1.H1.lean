import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x104a07) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x12a824)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xb4d62234)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x11de34270)) (leaf 0x1f636c6989b)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1aa2d44a815) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x106605262)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xd45a1246)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x139e6c280)) (leaf 0x1ee39c63867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x5a034)) (.fork (leaf 0x19a2b44688b) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xfb5ef3dc)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x11f80e)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x12d653278)) (leaf 0x1d6394718c3)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ba3544e895)) (.fork (leaf 0x1b627c4d88b) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x110e1a432)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xe05b9370)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x145683286)) (leaf 0x1fa3b4758e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(inc h 1 3 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 31 3 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 24 5 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 10 3 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 39 3 (by decide))⟩,(up h 115 [123, 99, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(prev h 21 4 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(inc h 35 6 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(prev h 27 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 13 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 42 5 (by decide))⟩,(up h 118 [117, 114, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x13224444809) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x12c8a8)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xbdd742e6)) (leaf 0x15629451883)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x125643484)) (leaf 0x1c237c6d89f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xee19c2b847)) (.fork (leaf 0x1722844c889) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x1338b6)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xdbdb024a)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x13f677282)) (leaf 0x1d239464869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x12222408809)) (.fork (leaf 0x1a224447889) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x130830)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x121892)) (leaf 0x1da2b4558a5)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x13466127c)) (leaf 0x3d0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1a233c668cb)) (leaf 0x14227c4b88f)) (.fork (.fork (leaf 0x10aa13) (leaf 0x1368bc)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0xc611c21803) (leaf 0xe5dc4250)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0xfe1dc39857) (leaf 0x149e8c516)) (leaf 0x1ea3cc69873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(prev h 3 7 (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 33 4 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 12 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 40 7 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 37 6 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 79 [80, 75, 71] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(pinD h 29 1 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 49, 1] (by decide)),(inc h 15 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(up h 59 [57, 63, 43] (by decide)),(prev h 43 7 (by decide))⟩,(up h 121 [122, 105, 57] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1fa3ec758db)) (.fork (leaf 0x2022043c861) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x12b826)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xb8d6a236)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x121e3c272)) (leaf 0x1fa3746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x7a0ec1682b)) (.fork (leaf 0x16e27c4b817) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x10960b414)) (leaf 0x1e234467891))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xd7da8248)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x13be704de)) (leaf 0x1e23a4738a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x2402803004003004)) (.fork (leaf 0x11518d) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xfe5f525e)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x120810)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x13165b27a)) (leaf 0x10f1e3)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x63e))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x113e2043e)) (leaf 0x1ee3646b857))) (.fork (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0xe35bf24e)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x147e88288)) (leaf 0x1da3946686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 2 4 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 32 4 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(prev h 25 4 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 11 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(prev h 39 7 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(inc h 22 3 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 36 7 (by decide))⟩,(bitC h 48 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(finish h)⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 28 4 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩,⟨⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(inc h 14 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 43 3 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x2023c460881)) (.fork (leaf 0x15623445883) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xf75e725a)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x11e80c)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0x12964b276)) (leaf 0x116a2b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x2023e440879)) (.fork (leaf 0x1762744d893) (leaf 0x15687c))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x10e615266)) (leaf 0x1ea3646a8d3))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x12681c)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xea1cc31833) (leaf 0x14267d284)) (leaf 0x1f63ac718ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x1035ff3fc)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xd0d9a244)) (leaf 0x1da2c45688d)) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x13766727e)) (leaf 0x1ee3a4738c7)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xb0d5a2b2)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1378be)) (leaf 0x1f23646a899))) (.fork (.fork (.fork (leaf 0x9e12423843) (leaf 0xe7dc838e)) (leaf 0x388690ca18c31061842)) (.fork (.fork (leaf 0x1021e43a859) (leaf 0x14ce92522)) (leaf 0x1ea3cc6a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(inc h 20 3 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(inc h 34 5 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 26 7 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 57 [58, 49, 25] (by decide)),(inc h 41 6 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(prev h 23 6 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(inc h 9 3 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 38 5 (by decide))⟩,(up h 115 [116, 123, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(prev h 0 2 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 15 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨⟨(up h 60 [58, 64, 44] (by decide)),(prev h 44 6 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ee39c5b877)) (.fork (leaf 0x2022043f87d) (leaf 0x1478de))) (.fork (.fork (leaf 0xb214424809) (leaf 0xeddd4254)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xb6d66234)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0xea1a432845) (leaf 0x11fe38270)) (leaf 0x3786e0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x15a29416825)) (.fork (leaf 0x16e27c4b893) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x132834)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xd5da4346)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x13ae6e4da)) (leaf 0x1f23a4738e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x72064)) (.fork (leaf 0x19a2b44e88d) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xfcdf225c)) (leaf 0x1d633c658c3))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0xc758723e)) (leaf 0x1101a7)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x12f65727a)) (leaf 0x1d639c718a3)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x14227c4e89b)) (.fork (leaf 0x17a2844e89b) (leaf 0x2b9))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x111e1c436)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x12789e)) (leaf 0x1762cc5583b)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x146685286)) (leaf 0x1fa3b4758ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 17 5 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(inc h 1 7 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 31 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(prev h 10 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(prev h 39 5 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 21 7 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(inc h 6 5 (by decide))⟩,(bitC h 18 1 1 (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 36 3 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(prev h 27 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 42 7 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x2023fc78881)) (.fork (leaf 0x19226444809) (leaf 0x159eac292))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xf55e3258)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xbfd782ee)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x13b846)) (leaf 0x1fe37c6d8cf)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x20238440861)) (.fork (leaf 0x13e2744d893) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x10d613266)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xdcdb224a)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x108a0f) (leaf 0x14167b284)) (leaf 0x1f63b47586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x7a0b40e80d)) (.fork (leaf 0x16228448889) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1025fd3f8)) (leaf 0x1a233c6388f))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xced96242)) (leaf 0x15a2ac4682d)) (.fork (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x13f84e)) (leaf 0x3d0760e81ca388620a4)))) (.fork (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1d239c728e3)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x117e2826c)) (leaf 0x1c23646a899))) (.fork (.fork (.fork (leaf 0xca12422843) (leaf 0xe6dc638a)) (leaf 0x3045f0bc1702c050040)) (.fork (.fork (leaf 0xee1cc2b837) (leaf 0x14be9051e)) (leaf 0x3d87a0f31c434859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 19 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(prev h 4 4 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 26 5 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 12 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 41 4 (by decide))⟩,(up h 117 [118, 125, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 23 4 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 8 6 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(pinD h 38 0 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 29 5 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 50] (by decide)),(prev h 15 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨⟨(up h 59 [57, 43, 27] (by decide)),(prev h 44 4 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x18622c41803) (leaf 0x155ea4290))) (.fork (.fork (leaf 0xd613425843) (leaf 0xf15db256)) (leaf 0x38c3986b0c818e30843046))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xbbd702de)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x13a844)) (leaf 0x1c23746a89d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0xf61cc1d833)) (.fork (leaf 0x1b22644b889) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x10a60d418)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0xd9dac248)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x13de74282)) (leaf 0x1e23a4728a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x11620c05803)) (.fork (leaf 0x19e27c4788b) (leaf 0x14c868))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xff5f73ec)) (leaf 0x1da3346288d))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xcad8e240)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x13365f27c)) (leaf 0x1da39452865)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1722dc5a8b3)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x114e22442)) (leaf 0x1c23646b8d5))) (.fork (.fork (.fork (leaf 0x1021041e839) (leaf 0xe45c124e)) (leaf 0x3783f0600bd1742b04e03c)) (.fork (.fork (leaf 0xf21dc39857) (leaf 0x148e8a512)) (leaf 0x1fe3bc758cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 18 5 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(prev h 3 3 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 25 6 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 13] (by decide)),(inc h 11 7 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 40 4 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 22 5 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(inc h 7 5 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 37 4 (by decide))⟩,(up h 114 [118, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(prev h 28 6 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 14 7 (by decide))⟩,(low h 94 [93, 96, 86, 78, 126, 30] (by decide))⟩,⟨⟨(up h 59 [60, 57, 43] (by decide)),(prev h 43 5 (by decide))⟩,(up h 119 [117, 127, 103] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x87)) (.fork (leaf 0x15a2444688b) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xda14426845) (leaf 0xf95eb25a)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xc357f2fc)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x13c8c8)) (leaf 0x1d639c728e3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x15787e))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x10fe18268)) (leaf 0x1ea3646a8c5))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xdf5b736c)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0xee1cc31833) (leaf 0x1438d6)) (leaf 0x3b8760eb1c43285506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xee15c1b817)) (.fork (leaf 0x16a2744c895) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1318b2)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xd259d338)) (leaf 0x1da2f45688d)) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x13866927e)) (leaf 0x1ee39c718c7)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xb2d5e2ba)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0xe619431823) (leaf 0x11be3026e)) (leaf 0x1f63746d85b))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0xe9dcc252)) (leaf 0x1ca354628c3)) (.fork (.fork (leaf 0xf61cc3585b) (leaf 0x1468dc)) (leaf 0x1ea3946a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 20 7 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(prev h 5 4 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 27 3 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(prev h 13 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 57 [59, 49, 25] (by decide)),(pinD h 42 1 (by decide))⟩,(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(prev h 9 6 (by decide))⟩,(up h 86 [94, 70, 118] (by decide))⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 38 7 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(prev h 0 6 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 30 6 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 16 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1021fc3783f) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xd212423809) (leaf 0xecdd2254)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xb5d64234)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x11ee36270)) (leaf 0x1f636c6585b)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x14227c1081f)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1508f0))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x107607262)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xd55a3246)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x13a66d4d8)) (leaf 0x3d8770e81ce388630a6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x6604c)) (.fork (leaf 0x19a2744888d) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xfbdf03de)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xc658523e)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x13d84a)) (leaf 0x1e6394718c3)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1422744d895) (leaf 0x2b5))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x11161b434)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xe0dba372)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x145e84286)) (leaf 0x1da3ac728ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 17 3 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(inc h 1 5 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 31 5 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 24 7 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 10 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(prev h 39 4 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 21 5 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(inc h 6 3 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 27 6 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 13 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 42 6 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x110a1f)) (.fork (leaf 0x19224444809) (leaf 0x1498e2))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xf45e1258)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x11d88a)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x126645274)) (leaf 0x1be36c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1a233c2884f)) (.fork (leaf 0x1b22e44c889) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x10ce12266)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xdc5b124a)) (leaf 0x16e2cc53897)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x142854)) (leaf 0x1f63bc768eb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x15222414809)) (.fork (leaf 0x16224446889) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xe214427849) (leaf 0x101dfc260)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xcdd94242)) (leaf 0x17a2b45588d)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x134e6227c)) (leaf 0x3d0760e81ca38852064)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1b235c6a8d3)) (leaf 0x17e2844f81f)) (.fork (.fork (leaf 0x1021842c851) (leaf 0x11762726c)) (leaf 0x1b235c4c859))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xe65c5388)) (leaf 0x17e2dc4f83f)) (.fork (.fork (leaf 0xee1cc33857) (leaf 0x14b68f28a)) (leaf 0x1ee3cc59873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 19 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 33 6 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 26 4 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 12 5 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 117 [118, 119, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 23 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 8 4 (by decide))⟩,(up h 86 [85, 94, 70] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 37 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 79 [80, 95, 15] (by decide))⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 29 4 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 15 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨⟨(up h 59 [57, 51, 43] (by decide)),(inc h 44 3 (by decide))⟩,(up h 121 [123, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x12622c41803) (leaf 0x148860))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xf05d9256)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xb9d6c236)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x122e3e272)) (leaf 0x1ba36c6a85d)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1622b41882d)) (.fork (leaf 0x1422644b889) (leaf 0x1528f4))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x109e0c416)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xd8daa248)) (leaf 0x1722d452895)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x1418d2)) (leaf 0x1d239c54869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x19e2444788b) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xfedf63ea)) (leaf 0x1d636c6584b))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0xc9d8c240)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x13e8cc)) (leaf 0x1da394628a5)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1da3ac568ab)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x114621440)) (leaf 0x1ae31c4b857))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0xe3dc024e)) (leaf 0x1fa2f45a89d)) (.fork (.fork (leaf 0x108175) (leaf 0x148689510)) (leaf 0x1e23bc758cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 18 3 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 2 6 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 32 6 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 25 5 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 11 5 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(prev h 22 4 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(inc h 7 3 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 114 [118, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(prev h 28 5 (by decide))⟩,(up h 107 [99, 75, 43] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(inc h 14 6 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨⟨(bitC h 57 0 3 (by decide)),(prev h 43 4 (by decide))⟩,(up h 119 [120, 117, 103] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x85)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xf85e925a)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0xc2d7e23c)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xde19c31847) (leaf 0x12a64d276)) (leaf 0x2023846c8a1)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762744d88b) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x134838)) (leaf 0x1aa34c62895))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xdedb624c)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x142e7e284)) (leaf 0x1f63ac6586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0xbe15c0f817)) (.fork (leaf 0x1aa2744a893) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x109151) (leaf 0x103e003fe)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xd1d9c244)) (leaf 0x15a2944682d)) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x137e6827e)) (leaf 0x1d239c63867)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xb1d5c2b6)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0xd619431823) (leaf 0x11ae2e26e)) (leaf 0x1b23544c859))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0x1298a2)) (leaf 0x1ca324628c3)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x14d693524)) (leaf 0x1f23d46a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(inc h 20 5 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(inc h 5 3 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 34 7 (by decide))⟩,(up h 112 [108, 128, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 13 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(inc h 41 7 (by decide))⟩,(up h 117 [125, 101, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(prev h 23 7 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(inc h 9 5 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 38 6 (by decide))⟩,(up h 115 [116, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(prev h 0 4 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 30 4 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 44 7 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x2023e47b8d9)) (.fork (leaf 0x2022043f861) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xd216424809) (leaf 0xee5d53a8)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xb7d68236)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x1398c2)) (leaf 0x1c23746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0xde19c17827)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x108e0a264)) (leaf 0x1c234467891))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x124818)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x13b66f4dc)) (leaf 0x1d239c728a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x2102202402803004)) (.fork (leaf 0x3183305609c1202344200c) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x12f82e)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0xc7d8830e)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x13065927a)) (leaf 0x1e63ac71863)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x17a2d4568a5)) (.fork (leaf 0x17a2744d88d) (leaf 0x2bd))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x11361f26a)) (leaf 0x3d06e0d81aa34862094))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xe2dbe24e)) (leaf 0x1822f45a8ad)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x144858)) (leaf 0x1da3ac6686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 17 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(inc h 2 2 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 25 3 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(prev h 39 6 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 70 [72, 66, 78, 86, 102, 6] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(prev h 6 6 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 36 5 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 28 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 118 [117, 102, 54] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x2023f460881)) (.fork (leaf 0x11e23445883) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xba1442684b) (leaf 0x12d82a)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0xc0d7a2f2)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x128649276)) (leaf 0x1be35c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0xee1cc33863)) (.fork (leaf 0x1b627c4e89b) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x10de14266)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xdd5b324a)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x141e7c284)) (leaf 0x1f63bc758ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x13a2340e80d)) (.fork (leaf 0x1a22c448889) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x102dfe3fa)) (leaf 0x1a233c4784f))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x122814)) (leaf 0x17a2c45688d)) (.fork (.fork (leaf 0x107169) (leaf 0x136e6627e)) (leaf 0x1ee3bc748e7)))) (.fork (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1de3ac738e3)) (leaf 0x17e27c4d88f)) (.fork (.fork (leaf 0xce19431843) (leaf 0x118e2a26c)) (leaf 0x1f23646a8c9))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0xe75c738c)) (leaf 0x1c631461883)) (.fork (.fork (leaf 0x1ee1dc33857) (leaf 0x14c691520)) (leaf 0x1ea3cc728b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(prev h 4 6 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 34 3 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 26 6 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 12 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 41 5 (by decide))⟩,(up h 117 [119, 125, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 23 5 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩,⟨⟨(bitC h 51 0 3 (by decide)),(inc h 38 4 (by decide))⟩,(up h 115 [116, 119, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 3 (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 79 [77, 71, 95] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 29 7 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 15 6 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩,⟨⟨(up h 59 [51, 43, 123] (by decide)),(prev h 44 5 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1f63cc758bb)) (.fork (leaf 0x18624c41803) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xf25dd256)) (leaf 0x1101c7))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xbcd722e2)) (leaf 0x14227448821)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x124e42274)) (leaf 0x1ba3546685d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x20230440841)) (.fork (leaf 0x1722644a889) (leaf 0x1538f6))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x10ae0e41a)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x12589a)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x13e675282)) (leaf 0x1f23a4728a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x14620c11803)) (.fork (leaf 0x12223c46889) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xffdf83ee)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xcbd9031e)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x133e6027c)) (leaf 0x3d0760e81ca31052064)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ea3946a8c5)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0x2bc3783f0600be1682701e) (leaf 0x115623444)) (leaf 0x1f23646b8d5))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0x128820)) (leaf 0x1161bd)) (.fork (.fork (leaf 0xf21dc33857) (leaf 0x14968b514)) (leaf 0x3c4770ec1d034058070))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 18 7 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(prev h 3 5 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 33 3 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 25 7 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 40 5 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 22 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(prev h 7 7 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 37 5 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(low h 47 [48, 45, 39, 63, 15, 111] (by decide)),(prev h 28 7 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(pinD h 15 0 (by decide))⟩,(bitC h 29 1 4 (by decide))⟩,⟨⟨(up h 59 [60, 51, 43] (by decide)),(prev h 43 6 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x4f01e)) (.fork (leaf 0x15a2744688b) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xfadee25c)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xc4581300)) (leaf 0x348390560a814a28842024)) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x12c651278)) (leaf 0x1ce394718a3)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1be33c4f88f)) (.fork (leaf 0x17627c4d893) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x110619430)) (leaf 0x1ea3746a8c5))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xdfdb836e)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x144e82286)) (leaf 0x1e23b4758cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x105e04262)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x123816)) (leaf 0x1da2b44682d)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x140850)) (leaf 0x1ce38c638a7)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x11a804)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x138840)) (leaf 0x1f637c6d89b))) (.fork (.fork (.fork (leaf 0xce15c23843) (leaf 0xeadce252)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0xf61cc2d83b) (leaf 0x14f69728c)) (leaf 0x1ea3545a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(inc h 21 3 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(prev h 5 6 (by decide))⟩,(low h 82 [81, 84, 86, 66, 114, 18] (by decide))⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 35 4 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 27 4 (by decide))⟩,(up h 106 [110, 98, 122] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(prev h 13 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 42 4 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 24 4 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 109 [111, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 16 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(up h 61 [57, 45, 29] (by decide)),(inc h 45 4 (by decide))⟩,(up h 122 [106, 90, 58] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x15069928c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x12a8a4)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xb5563234)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x11e635270)) (leaf 0x1f636c6985b)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1422741081d)) (.fork (leaf 0x16e27c4c897) (leaf 0x150870))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x106e06262)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xd4da2246)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x13a66d280)) (leaf 0x1ce31c53867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x5b036)) (.fork (leaf 0x15a2744888d) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xfbdf025c)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x11f88e)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x12de54278)) (leaf 0x1d6394718a3)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ea3545a895)) (.fork (leaf 0x1b627c4d81b) (leaf 0x2b3))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x11161b268)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xe0dba24c)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x145683504)) (leaf 0x1da3ac728cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(inc h 1 4 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(inc h 31 4 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 24 6 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 10 4 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(inc h 39 4 (by decide))⟩,(up h 115 [99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 21 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 35 7 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 27 6 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 13 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 42 5 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x10ea1b)) (.fork (leaf 0x15224444809) (leaf 0x149862))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xf3de0258)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x11d80a)) (leaf 0x16629451883)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x125e44274)) (leaf 0x1c237c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xa213c2684b)) (.fork (leaf 0x1b22844c889) (leaf 0x154878))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x10c611266)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xdbdb035e)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x13f6774ec)) (leaf 0x1d239454869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1322240c809)) (.fork (leaf 0x14224446889) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1308b0)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xcd593242)) (leaf 0x15a2ac5282d)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x1346614c0)) (leaf 0x3b0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1f63ac6d8cb)) (leaf 0x14227c4b81f)) (.fork (.fork (leaf 0x1021842f851) (leaf 0x116e2626c)) (leaf 0x1b235c64859))) (.fork (.fork (.fork (leaf 0xa612c21803) (leaf 0xe65c5250)) (leaf 0x1fe2fc5b89f)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x14585a)) (leaf 0x1f63dc79873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 19 3 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 33 5 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 26 3 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 12 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(prev h 40 7 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(inc h 8 3 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(prev h 37 6 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 79 [80, 75, 15] (by decide))⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 29 3 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 15 4 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 121 [123, 125, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x20220438861) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x12b8a6)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xb956b236)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0xea19422825) (leaf 0x12263d272)) (leaf 0x1ba36c6a89d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x13225c4a889) (leaf 0x152874))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x109e0c264)) (leaf 0x1e234467851))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xd85a9248)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x141852)) (leaf 0x1d239c64869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x640a813024043084)) (.fork (leaf 0x13e2444788b) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xfedf625e)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x120890)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x13e84c)) (leaf 0x1d239462865)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ee39c5b8a7)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x11462126a)) (leaf 0x1ee35c63857))) (.fork (.fork (.fork (leaf 0x10b13f) (leaf 0xe35bf37c)) (leaf 0x1fa2f45a8ad)) (.fork (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x148689288)) (leaf 0x1da3945686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(inc h 2 5 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(inc h 32 5 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 25 5 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 11 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 22 4 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 114 [116, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 28 5 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 5 (by decide)),(prev h 14 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 43 4 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x5)) (.fork (leaf 0x15623c45883) (leaf 0x14a864))) (.fork (.fork (leaf 0xda1742684b) (leaf 0xf7de825a)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x11e88c)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x129e4c276)) (leaf 0x2023846c8d1)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x2023f44087d)) (.fork (leaf 0x1b62744d893) (leaf 0x1568fc))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x10e615428)) (leaf 0x1b235469895))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x12689c)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0xea1cc29833) (leaf 0x14267d4f8)) (leaf 0x1f63ac7186b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x13a2540e815)) (.fork (leaf 0x16a2744a893) (leaf 0x14e86c))) (.fork (.fork (leaf 0x107151) (leaf 0x103e00260)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xd159b244)) (leaf 0x1da2b45288d)) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x1376674cc)) (leaf 0x1ee3a473867)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0xb155b2b4)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0xd619431843) (leaf 0x11a62d26e)) (leaf 0x1f23646a859))) (.fork (.fork (.fork (leaf 0xae12423843) (leaf 0x129822)) (leaf 0x1aa324628c3)) (.fork (.fork (leaf 0x1021e434859) (leaf 0x14d69328a)) (leaf 0x1f23d4728d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(inc h 20 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(inc h 34 6 (by decide))⟩,(up h 112 [108, 104, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 26 7 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 57 [58, 41, 25] (by decide)),(prev h 41 6 (by decide))⟩,(up h 117 [113, 125, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(inc h 23 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 9 4 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(prev h 38 5 (by decide))⟩,(up h 115 [116, 123, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(prev h 0 3 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 30 3 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 43] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩,⟨⟨(up h 60 [64, 52, 44] (by decide)),(inc h 44 7 (by decide))⟩,(up h 122 [124, 114, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x112a23)) (.fork (leaf 0x2022043f879) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xd214424809) (leaf 0xee5d5254)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x11b806)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0xea1a432825) (leaf 0x139842)) (leaf 0x1c23746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1518f2))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x1328b4)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0xd65a5348)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x13b66f280)) (leaf 0x1d239c728c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x79072)) (.fork (leaf 0x19a2744680d) (leaf 0x160eba572))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xfcdf23e2)) (leaf 0x1d636c678cb))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0xc758730c)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x12fe5827a)) (leaf 0x1e63ac718c3)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1f636c5d89b)) (.fork (leaf 0x13a26c4a88d) (leaf 0x2bb))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x1358ba)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xe25bd24e)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x146685508)) (leaf 0x1da3ac668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(conC h 8 (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 17 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(prev h 10 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 39 6 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 50 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 21 7 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(prev h 6 5 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 36 4 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 28 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 42 7 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x2023f478881)) (.fork (leaf 0x1922a444809) (leaf 0x159eac556))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xf5de4258)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xc05792f0)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0xde1a433847) (leaf 0x13b8c6)) (leaf 0x1be36c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0xea1cc32863)) (.fork (leaf 0x13e2744d88b) (leaf 0x15587a))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x10d613424)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0xdcdb2362)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x10c16f) (leaf 0x14167b4f4)) (leaf 0x1f63bc758e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0xba1340e80d)) (.fork (leaf 0x1a228448889) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xe214426811) (leaf 0x102dfe260)) (leaf 0x1a233c6384f))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xcf597242)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0x104169) (leaf 0x13666527e)) (leaf 0x1d239c718c7)))) (.fork (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1da3ac728e3)) (leaf 0x1be27c4d897)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x11862926c)) (leaf 0x1c23646a859))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0xe75c7250)) (leaf 0x18e31461883)) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x14c69128a)) (leaf 0x1ea3cc728d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 19 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(prev h 4 5 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(prev h 26 5 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(prev h 12 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(bitC h 54 0 5 (by decide)),(prev h 41 4 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 23 5 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 8 7 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(bitC h 51 0 1 (by decide)),(inc h 38 3 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 1 (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 79 [77, 75, 111] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 29 6 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 15 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(inc h 44 5 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1f63cc758db)) (.fork (leaf 0x14624c41803) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xf1ddc256)) (leaf 0x10d1c7))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xbc5712e0)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x13a8c4)) (leaf 0x1ba3546689d)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1722dc1c837)) (.fork (leaf 0x1422644a889) (leaf 0x153876))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x10ae0e264)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x12581a)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x13de744e6)) (leaf 0x1e23a472869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x12620c09803)) (.fork (leaf 0x19e27c4780f) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xffdf825e)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xcb58f240)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x13365f4bc)) (leaf 0x1ca31452865)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ba354668c5)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x11562326a)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0x1021041e821) (leaf 0xe45c1380)) (leaf 0x10e1bd)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x14968b288)) (leaf 0x2023c4778e9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 18 6 (by decide))⟩,(bitC h 34 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(prev h 3 4 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 25 7 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(prev h 40 4 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 22 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(inc h 7 6 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(prev h 37 4 (by decide))⟩,(up h 114 [98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 28 7 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 16, 64] (by decide)),(prev h 14 7 (by decide))⟩,(bitC h 29 1 0 (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(inc h 43 6 (by decide))⟩,(up h 120 [119, 116, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x4e01c)) (.fork (leaf 0x19a2444688b) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x12e8ac)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xc3d802fe)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x12be50278)) (leaf 0x1ce394718c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1da3345688d)) (.fork (leaf 0x1b62744d81b) (leaf 0x1578fe))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x110619268)) (leaf 0x1b235462895))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xdfdb824c)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0xe618c29833) (leaf 0x144681286)) (leaf 0x1e23b4758e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1aa2744c895) (leaf 0x14f86e))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x105603262)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xd2d9e33a)) (leaf 0x1da2f45682d)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1386694d0)) (leaf 0x1ee39c71867)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xb355f2bc)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x11c63126e)) (leaf 0x1f637c6d8d3))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0xea5cd252)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0xf61cc3583b) (leaf 0x14ee9628c)) (leaf 0x1ea3945a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(prev h 5 5 (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 35 3 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 27 4 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 13 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 57 [49, 41, 25] (by decide)),(inc h 42 3 (by decide))⟩,(up h 118 [117, 120, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 24 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(prev h 9 7 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 38 7 (by decide))⟩,(up h 115 [113, 123, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(prev h 0 7 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 30 7 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 16 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(up h 61 [57, 53, 29] (by decide)),(inc h 45 3 (by decide))⟩,(up h 122 [114, 90, 58] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14785e))) (.fork (.fork (leaf 0xa212422809) (leaf 0xed5d3254)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xb6565234)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0xea1b434865) (leaf 0x11f637270)) (leaf 0x1f636c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xda19416825)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x10760740c)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xd5da4246)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x13ae6e280)) (leaf 0x1e23a4738e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x6a054)) (.fork (leaf 0x19a2b44888d) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xfc5f13e0)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0xc6d8623e)) (leaf 0x34c398570a814e28843026)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x13d8ca)) (leaf 0x1d639c718c3)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1422744d88d) (leaf 0x2b7))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x111e1c268)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x12781e)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x145e84506)) (leaf 0x1fa3b4758cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 17 4 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(inc h 1 6 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 31 6 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(prev h 24 7 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(inc h 10 6 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(inc h 39 5 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 21 6 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(inc h 6 4 (by decide))⟩,(low h 83 [84, 81, 87, 67, 115, 19] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 27 7 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 42 6 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x15226444809) (leaf 0x1596ab292))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xf4de2258)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xbf57723a)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0xd219c31847) (leaf 0x126e46274)) (leaf 0x1be36c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xee1cc2b853)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x10ce12422)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xdc5b1360)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x140e7a284)) (leaf 0x1f63b4758e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x19222424809)) (.fork (leaf 0x1a224446889) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1025fd260)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xce595242)) (leaf 0x17a2b45582d)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x134e624c2)) (leaf 0x3d0760e81ca38862064)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1ba36c6a8d3)) (leaf 0x1be2844f81f)) (.fork (.fork (leaf 0x10218428821) (leaf 0x11762744c)) (leaf 0x1c23646a8c9))) (.fork (.fork (.fork (leaf 0x9a12422843) (leaf 0xe6dc6250)) (leaf 0x2023045e8a1)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x14be9028a)) (leaf 0x1f63cc59873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 19 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(inc h 4 3 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 33 7 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 26 4 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 12 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 41 3 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 23 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(inc h 8 5 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 37 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 79 [80, 111, 15] (by decide))⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(prev h 29 4 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 15 5 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(inc h 44 4 (by decide))⟩,(up h 121 [125, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1fe3ec758db)) (.fork (leaf 0x14622c41803) (leaf 0x1488e0))) (.fork (.fork (leaf 0xb613425843) (leaf 0xf0dda256)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xba56d236)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x12363f272)) (leaf 0x1ba36c6689d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1722644b889) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x10a60d264)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0xd95ab248)) (leaf 0x17a2d452895)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x13d673282)) (leaf 0x1e23a4728c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x19e27c4888f) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xff5f725e)) (leaf 0x1a23344684d))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xca58d240)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x132e5e27c)) (leaf 0x1da39462865)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1f63ac5d8ab)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x114e2226a)) (leaf 0x3d86f0d81ae34863096))) (.fork (.fork (.fork (leaf 0x1021041f821) (leaf 0xe3dc037e)) (leaf 0x17a2d44e83d)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x148e8a288)) (leaf 0x1de3ac738cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 18 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(inc h 2 7 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 32 7 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 25 6 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(inc h 11 6 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 40 3 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 22 5 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(inc h 7 4 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 37 3 (by decide))⟩,(up h 114 [118, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 28 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 64] (by decide)),(prev h 14 6 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(inc h 43 5 (by decide))⟩,(up h 119 [117, 115, 103] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x7)) (.fork (leaf 0x13a2444688b) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xf8dea25a)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0xc357f23c)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x13c848)) (leaf 0x3846f0dc1b034050060)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1b62744d88b) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1348b8)) (leaf 0x1ba3646a8c5))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xdf5b724c)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0xf61dc39863) (leaf 0x142e7e4fa)) (leaf 0x1f63ac5586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x13e25c0f817)) (.fork (leaf 0x1aa2d44a893) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x131832)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xd1d9c336)) (leaf 0x1da2b45282d)) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x137e684ce)) (leaf 0x1d239c53867)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xb255d2b8)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xe619431843) (leaf 0x11b62f26e)) (leaf 0x1f63746d89b))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0xe95cb252)) (leaf 0x1aa334628c3)) (.fork (.fork (leaf 0xfa1ec3985b) (leaf 0x14685c)) (leaf 0x1fa3d46a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(inc h 20 6 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(inc h 5 4 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 35 0 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 13 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 57 [59, 61, 49] (by decide)),(prev h 41 7 (by decide))⟩,(up h 117 [125, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(prev h 9 5 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(prev h 38 6 (by decide))⟩,(up h 115 [116, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(prev h 0 5 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 30 5 (by decide))⟩,(up h 109 [110, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 16 3 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x2022043f841) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xeedd63aa)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xb8569236)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x12163b272)) (leaf 0x1ba36c6a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x620bc1682b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x10960b264)) (leaf 0x1c234467851))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x124898)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x13be70280)) (leaf 0x1d239c72869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x610a212422843084)) (.fork (leaf 0x11218d) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x12f8ae)) (leaf 0x1d633c6588b))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0xc8589310)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x130e5a27a)) (leaf 0x3c43c8730e41c630851062)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1da394568a5)) (.fork (leaf 0x1422744681d) (leaf 0x2bf))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x113e2026a)) (leaf 0x1b235c63857))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xe2dbe37a)) (leaf 0x1822f45a89d)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x1448d8)) (leaf 0x1da394668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 17 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(inc h 2 3 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 32 3 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(inc h 25 4 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 39 7 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(prev h 6 7 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 36 6 (by decide))⟩,(low h 113 [114, 115, 121, 97, 81, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 28 4 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(prev h 14 4 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x2023e478881)) (.fork (leaf 0x13623445883) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x12d8aa)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0xc157b2f4)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xee1a433847) (leaf 0x128e4a276)) (leaf 0x1be33c4f85f)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x2023c440871)) (.fork (leaf 0x13e2744d81b) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x10de14426)) (leaf 0x1b2354698c5))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xdd5b3364)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xee1d439833) (leaf 0x141e7c4f6)) (leaf 0x1f63bc7586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xda1341680d)) (.fork (leaf 0x340580a012223846010) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1035ff260)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x122894)) (leaf 0x17a2c45682d)) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x136e664ca)) (leaf 0x1de3a4738a7)))) (.fork (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1f63cc758e3)) (leaf 0x17e27c4b81f)) (.fork (.fork (leaf 0xce19431823) (leaf 0x13783e)) (leaf 0x1b235464859))) (.fork (.fork (.fork (leaf 0x18a19426845) (leaf 0xe7dc8250)) (leaf 0x1c631c61883)) (.fork (.fork (leaf 0x1021e43a869) (leaf 0x14ce9228a)) (leaf 0x1ea3cc6a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(prev h 4 7 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(inc h 34 4 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(prev h 26 6 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(prev h 12 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 57 [58, 59, 25] (by decide)),(prev h 41 5 (by decide))⟩,(up h 117 [119, 125, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 23 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(prev h 38 4 (by decide))⟩,(up h 115 [116, 119, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 4 (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 15 7 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(inc h 44 6 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x18628c41803) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x12c828)) (leaf 0x1111c7))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xbd5732e4)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x125643274)) (leaf 0x1c237c6d8cf)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0xde19c27847)) (.fork (leaf 0x1b22644a889) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x133836)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xdb5af24a)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x13ee76282)) (leaf 0x1f23a472869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x18620c21803)) (.fork (leaf 0x14224447889) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1005f93f0)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x121812)) (leaf 0x15a2ac5288d)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x133e604be)) (leaf 0x3d0760e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1de39c678c7)) (leaf 0x14227c4d88f)) (.fork (.fork (leaf 0x10915f) (leaf 0x13683c)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0xa611421803) (leaf 0x1288a0)) (leaf 0x1822fc5b89f)) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x149e8c288)) (leaf 0x1f63d479873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 19 0 (by decide))⟩,(bitC h 34 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(prev h 3 6 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 33 4 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 12 3 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(inc h 40 6 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 22 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(prev h 37 5 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 79 [80, 77, 71] (by decide))⟩,⟨⟨(bitC h 46 0 4 (by decide)),(pinD h 29 0 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 41, 1] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(inc h 43 7 (by decide))⟩,(up h 121 [122, 125, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x5702e)) (.fork (leaf 0x19a2744688b) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xfb5ef25c)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xc4d82302)) (leaf 0x10f1a5)) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x12ce52278)) (leaf 0x1e63ac728e3)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x17a2d44e895)) (.fork (leaf 0x1b627c4d893) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x110e1a268)) (leaf 0x1ba35462895))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xe05b924c)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x144e82502)) (leaf 0x1e23b4758ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1aa2d44e895) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x105e04406)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x123896)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x1408d0)) (leaf 0x1ce38c63867)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0xb4561234)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1388c0)) (leaf 0x1f637c6d85b))) (.fork (.fork (.fork (leaf 0xce15c27847) (leaf 0xeb5cf252)) (leaf 0x1ca354648c5)) (.fork (.fork (leaf 0x1f61ec3983b) (leaf 0x14f69752c)) (leaf 0x1f23dc6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 21 4 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(prev h 5 7 (by decide))⟩,(bitC h 17 1 1 (by decide))⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 35 5 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 27 5 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 13 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(prev h 42 4 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 24 4 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 115 [113, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(inc h 1 2 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 16 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨⟨(up h 61 [57, 29, 125] (by decide)),(prev h 45 4 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7860f08249058d114625484708493211422882490cb511460f0845088cb31641ac8c5a88c7328c17a8ca488bb117441d41f383e607c42d8446182fe067a0b0c161107d078e0f18209058d117e33f868110ad10ee21d884488bb134c46484d0848f21140f38425058e091c32d4451848e0b1a227c67111c219ba20fc41f108d11361a488a1069510ee31a84378bee1972219c215041e0a32218c481108d01ce424831b064601cc1aa82ac8833087c20c442f85c214bc2ab8528885b0b840bf818b1086151429441a9835222640d1442b82b620fa214c5cd0ba6215a213c67311be19da212c6830cfa0b1a211c4d710750f9e1f383c0883b1b6c20e44218e221c2c42b428585060a14146441f84c21b1c20ec6df058d106e26d883a8833086414644178ffa1fbc1e4441587d20f02209c69b0d3e0aa2208c3c1081f09fc13e828c84c3211c36182470d8d096e12d8261055910366608cd086bb0d7458b440b86ba2c52204c35d162510161ae8b1088030d74587430d861a28aa1fac30d14510fce1868a2687e30c3451243ef861a288a18bc31714390f8e18b8a1a87b70c5c50c43d5862e285a1e9c31714290c9e19389fe877f0c9c4fe43bb864e27ea1dcc32713f10ede19389f68763002c4f743ab86c2265a1d4c36113290e9e1b08992874b0d844c84397864a25d219cc33912c90e4619c8962868b0d144ab4369868a255218ac94706d20c5449c438f86d224d21c3c8390c310de641c854686db20d429e41ef83de21221b1c2d5016509ee13d828c816f02dc41e435d96160004586433582ae20fa025c83d0166012c05c406d892201b4421432793e60b844fa43179422284c07fc0ff107d0c46500888914050c3e5168a2f024f049c41f430d943e0b9451040af93be27744d88883136502b64e380ad1391002e00589d9138e2724182800b06be0d844ec80af130e265c4d4800b06c20c944ec80af13b626fc4e089b1136626944ca836d13090c164cd8881133902be4e489c712fa21dc4bf400b86f202bc1b0899906be262c1ae897b067225ac187830d06220c5c19383050016333c66688fa8017002c4844305860a245a193c32712410c5e18b892e86230c4449f430d861a253a187c33512b902be1b0835f064a0ce41a289ad135e266c4ce8997130e26244be897f12ee25944ab80af062a0c3c49b89391266249c0c78924815f251c4a08943015e0d8a1bcc36106be0c944e189c5136226cc1b589a9132e26241b6c97512da21cc4b7436b936626c44cd887d13390da61b4892305ba24921b4c30f124d0d8e274883c86c32634171898e86bf0c941ae8978864b0d7c1b08325062a0c3c4a4894b128624dc49c8933124e05f44924361868a25621afc33912cd0d761ae8345066a256a1aec33912d10d164a8800312a50ce64af82df12c10cd6186832512990c36188830d12790c4618b831112590c5e1938317123d0c9e1938335199a332c47c43358016241a193c30512290c96186831512750c36188830d12550c4618b831112390c5e18b83251996332447b43258016241218bc30512250c56186830f12510c36188830d12350c4618883151992331c47a43158016240a188c30512210c3e1868919061e0c446628cc311e10c4600588fe861f0c14486430d861a0c3c6638cc511e50c3e0058900861b243c182c8371215002e41988fc8013002445a800a86070024459800a85eb0024458800a85e70024457800a85cf0024454800a800f002444e800a800b0014433800685cb0014432800685c7001443180068007001443080068003000442f800285c3000442e800285bf000442d800285bb000442c8002858f20e441a8852855b20dc4198850855320d441c884e851b20cc41b884c84eb002c418800884e7002c417800884e3002c415800884bf002c414800884bb2034005424f8e6a002a125c733001509263178006848f18ac003423d8c52001a11cc625000d08be3118006842717bc001420d8bda000a105c5eb000508262a78006840f153400342058a96001a101c525000507ce291800283e3147c00141e9894a001a0f3c4a3000d078e250800683c3127c00341df893a001a0eec499000d076e24a800683b311ac00341d788d2001a0eac467000d074e232800683a3118c00341bb88c2001a0dbc45f000d064622e8006831f10bc001417d885a000a0a8c007085600120a5c0070852001209cc007084e0012095c00708460012094c00708420012090c003083e000208bc003083a0002085c00308360002084c00308320002083c003082e0002082c003082a0002081c0090826002a080c009081e002a079c009081a002a077c0090816002a076c0090812002a075c3f3001103a61f8800881bf0b9400440db85c6002206cc20d000902c610380048143080c002407b83c6000203cc1e1000101de0ee800080eb076c0044073820e0012038c105000901be081800480cf0404002405b81b6000202cc0d90001015e03d800480ab01dc002405380ea0012028c0710009013e02b8004809b0154002404b80a20012012c04f0009008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x2f345e7852307610e5e00086470c2617c2170c3e5072d037617082ef01c603721c9c2dd0a6d079600081eb05da07921adc2e1023e03e406e42df85be11420c5c17f031509961c982f306b609941d64297853621d414b441b90761354460841a8b43068444981a4879721042d188c30b410436172835701ea0594072810c878b212c1e5889907890f261e4884a87830f0442546018796212a2d7c5af108516ae2d588428b3f167c420459d8b3a21022ffc5a3108116b62d688428b5316a442145e9800e17a22fec0010be1100e17987dc85eb0bd440743038606100a269c4d310751346268883a894f0b8c25345f98d92211a2fac6c5108d0de607f83788bdf00040f245ed8d8e211a237c00308dd17ae17387368bcf199442245e58cc6211218dc31b1091177617080dc8aab0b942aa405d85be0172054c0a91075028e051883a814b029441d4245848a21122e4c2dd004d05760ae883e8487090c42243238646212218cc31910910c7e18f8848863b0c744244321864221222cdc2f3075905660ac883e8a530b84294424d849a211227cc65d108913de330884489eb1fa442544f38b36210205ac0b5107902ce059883c87870f0c42544f189ee20f2238c2df08e112a6278883c880f13e441e43bb89e620f21b6c4f5107900260048406868b2124073820503e20db2182c3bb060a279c4f489df13ba02bc254830513ce02bc4ee89df13d2141441e89c9139a26dc1a2899b012a2672254c83b017e20f44e389cd136e0d141d3c99b09862672182c5c9074e27244e38305074e271c2ee85c909520d144dc899f074a15742c7839106d216941c7893110da24ca2eec3a7138e172441d89b3136e12a41a24305936226dc18283448953266c03f899c844f2f342548bce8447088c113828c811b0244046828c817302e441e45db8dd21bc442b45a58b4a25121d3c3a713a10f461e88c988bb30f4464b45c9874e274a2c7c58f12e115762ae89808b8b05b441f41cd908601a40e6818c8b83210423e85b08b7b197c42245b1908216dc2cf45a7873a0e4c42a426396fa098c5bf4551956a16ec55b44dd908216d429985a2898b2f343708bce89030014156445b95e20714577443595862b1455a8ab71552226c55043e796fa1a145bf43b18dd6215a1d4c5a710850e5e0ff834c8093012422d883c86d710942a882c682bf057c41f43618dba1b6442b435f87ce212a053c47f090220ec054886b014d0c9e1cd811506f5072e2ab8559055107160e281cb1086179441e4325835e068218bc1af03420c460c4818705190c361d08520817b0b7421a40ad9086150c2da85aa81571a9435082a8813720f405b88750179002e18885b1061a0c5c19c8a0f064e0ea41cb800b064a0d7c1b089ef13ba27c44cd836b015626744cd89df13ba25b44b7809b098a20ea055c975131202b44ce899b13be27744be897f0156137441e40ad932e26144ca89ab137e02b44ea4397872e26941d880af13750ea61d880af075226fc4eb800b13e116c61878a388623292c52485b1062228ea2d8c33914160f8c1fa83bf861e28da19cc3bf0b620e9c4eb8339075227022d8c9ed074e27444e389c913d6277c44289dc874f0ce44de89bb06d60d1618a89a086730c541cb89a6862b0e9c2d885bd06720d142d283148b7b163c4b945b18aba260a2d2c5a5107a250422d89428b4b250402489428b332bf40038afe8b2f2cdc0028b388b2b2d1432a8b468b27164c41e8c0905b2301a2c9cc070e5e3022258c84918e60e3463a43d1896232541e88c92896312c4425459199620c0c65943ab9972002465d43a9872e26ac1d5855d06be261a1cbc3a90b22163c1cb45918aba26122c7c96d108210c44b7458596560804594418d831a210a2bfc83f02d200f4215455d92fa01ac4bf415b93ba277c28e8517058d055e5bb8b8b171a2df45bf8b71114a2da2033c83f02ae019c0ad455b858e154e17182ac8aa317ec332454f8b6e16d4212453d8002085c29e454d8d22215a2a5c66f0cf2115c29c82c70d12215a29cc6870a71151e3ea87bf0f7114f60f581e48a77168442045398d1a0b1a29bc4ab087a10d2136c26d0d0a211229ac2eb06b20d1a298c8410fde1672103c841040e08142ce41dd907a07740f384f28a4f1664420452584de099c1564523979a2f3c379884684f709dc13d43d187a221221e3c3c7109514860ff834283b720f427a81db0a3f13fc16344d989b220ea28dc6490c9e0aa2024c049107d0d561aa83570559146604080830519076e41e84f503b613c2287c6c3108d143637786f5058d13ee4658708871b0e343e6884489b721241ab80e5063d135e424835701ca0c82267c1c7099b04440d444bd83ee0d5425ac34d111a0d1a258cc93192a1fc442344a98dca1b8c16344a58e921d1c1544281850209e425684948947299c53e44a1890616b205dc0bb107907ce0f98842848f1b2c42341e19076078412384d0893b127441d4161907e0584446842a893f117c32f449d89c213a426a449b99060bcc6424499912e068224bc1c108c1125631b87088927316462d87930f2a0b1a248c2c70bf61b2a036c4ad107901ae035806d1079122e5d08bb488eb30541738c1688d3327c234446d85f60f02235c5b11085118e2318ca888d3118c6534467895a13520c5c84303162104124c5b50b61)) (q (ReplayFast.packedGroup 6 0x22841a4450d908e109416387450cf107a65e6850d179d077e0f481df0bd914fe42085330b9a14ea1f1c1fd06850de61bc83e30a7d1d762fb85fc87470e8c41f43dd87ba0d4c1a34225844a088414641bf837e068a3adc4570ce51d6629782a88eaf06bc08881a28eab312423286b518a231843964753963207bc58d472986a61ca2295c52b0a5113d647784f48e6f1a5c362869f17de1ab420587368e7716cc39d474d858e0dac2fd874b917617923a2c5fb0472091a375c8430b6a1baa06bc43108fe028a068c9df13ba034406b82ac8e8707f425a473d8e7a20f23a0c1c90e7f0e7c004417182e2166a305c2c7083a182c36b473d838e02ca39dc5b910ad017e5e28bda80bb017c02e473997b62fba230c1c308c11cde35a8c2f0e5a1cd6620873398a23182398c6170fae19e2397cc7b074631f2396c62b0c52118c2ec83bf08d20eaa394c35110a91c8e0d784ce8e4316dc163471f8b6e129a38ec1c910a91c66112822106211c465498aa88e0b211422387018f9616f62de88db09ed1bfe29984f28df70d441ca834a8df322fc26c41a5833e22440d246f789f207542f34491908e107c20e847d09211bce22284ff09b11bc620e82c70bf617e2193c37f064d1bb641d871b08920fae41d847f0ba2134a0d6c1ad037a06a207ec84307d603f40e646938ffa211a347c6930d1e215a36ac6d510851bae2a185ae8dcb04f444381428dc710fc05e45e983ce07a42f44441888202f2177c2ef05da0a32180c74d0602212a124c8430a860922370c2c7084a183433c436b86d6211236dc84708fa167c0f485ec8dab120c2db86cd88d6234c2d646cb8bee0e5a042c02b010a044c2e4405b83fa17ba02cc05b00b20f020c2c18503060a32364c0f70bb91b1e17f82fd051908ae0b28169055908a6114822b0519180e38a884683df07bc30188448d8b2f74313cbc1174a2eb2312c8470e1e143a311cc39189d10266148bfd081118865e98be68c3f2ea45e1461d97522ef230dcb83173118661d28b6c8c0b2d645b6459596b22dca22dc45b0b2917c655d8ace8b4b2aec56a45a3951e2a922ccca8f15550fbe1f78a7c861f0c3c52c4597947e29622c9c30f14a5164651f8a528b1f16143138c4a8b0b163c2c286251855163e2c98c3a8b0b1614204862317fd16162ae862117d115762ad861f17a9156e2ad861b177d156e2ad86191755156e2008605173510061ed859917090f6e1d2859716dd0e962ad83a507b61004590455b8b0a2d6a1d2c55b074a17c4573455b8a9a1694568454d8a92168c55e45498962164455344b18962163c54844b187de157453f43ef87a60fbc53443d3861e0f4c52a430f876e0c3c5204027801e003416e80430866009a137c26f0d161a54133855a8937209430e43e3904a152218ac31507c50e3e18a89cd071e15344f243b7862a0edc25889ce87a3126c1e8462d893618b2315c62b0c591b0e62b8c668d83315c63246b598aa3192357cc31188d1ab66188c448d3f2fcc291469797962f82348cbc917c11a365e58bde8ce32f245ef466d97422eda333cba3176919965bc8b8e8cc72dec5c7466196f62e4232fc40516c90d7656d835c8cbb2b741ae465b95662b1a32bcab1158d19265598ac88c672a1454d4631950e2a72005c00b14e90fd60058a7287c727341db431587c60c544d143e3933e26e21d5ccab07550efe6558cae860b0c1452e4391860a296a005c3050016297a19cc39114850c1631883bf07ea0f8c1828339141918c61c88a468c5f0e4452243ab995a0eaa231cca108c50f4664883d08c5b323c1e845d9991a176224dcc71093518ae637849a8a6f31b429b462998d614da313cc370b2718946134523980a148a205cc03081511d660084750b26303a23ac47518391896311862517f6164c605462588ea3062311cbe50c432f4430fcbbb0c372e9c30ccb970c0b2e042cccb6b0b2f16145ab4405964e10121f9cb2507e50fc659183f08b2b2c7c1ed4585880216542cb8b1d0b0a2cb22cbc597167516562ca8b4886bb2bb41ae43d595d60f521dccae90771116e57283a4880317c4200859915c6116c57945998b322c022f8cacd0b4b2ae42d1caa30b232a342c7ca7b0abb29941f7ca5107a70c3c51e43b793c60e3a187c54d061e0fbc1e98a0513c20eda187c30f146115364e584b1933e26d21b4c93306d110364988368875710341d58591196d0eae1d58cbe881b10342588591196912c61d58cbc8937126c64084b118f1126e24d8c888a6f14dc63f84b118ed14de24d8c868a47148c2c98c128a4711d4610440b8816164c608440b88ea307a204c4090b263032204c4751835101620284090b0a2cd2204c597168510162ca8b5087e70fcc2028585166510162cb8b4087e716545a743f187e20fcc2c28b3087e7165c59f43f18b2a2d321edc3db07e2161459743f18b2e2cf21edc59516950d761ae83db08b62bea1edc59916110f5620583d508b62be21eac599160d0ee620483b908b62bda1dcc59916090e9620283a508b62bd21d2c59916050e461c883f3060a28241ed4391861e28d21c7c38f07e20f541dc8a06871f0c3c5194369874a15742c7839106d20e3c2d244d597f22fdc38a884685b31cbc16c883c88a316cc2db85b90b6a152c30682c708ae19cc29c854c8823212c1f284108763212c1f48410875b) (q (ReplayFast.packedGroup 6 0x7660ec81bb080d148e29186ae87e3148c35643b987720fc21c8c39114dd0c161828a708d5f1efc35748298f7e310a202c47517a62fb21f9c3f30de210145b3482587e62d8a3e0c3f316c111d623a87c088172fc420545d7812e20a2257c095095e20f2261c095098620f20dcc8410bae06e441d478b802a20aa36dc6db10811d7641288408c6b18d43ae434982a605541a4878c8d97172c3c546518d421b2a254c121095117d634585250d2a132a2dec5f5108d0bb62de884484ef0bb413b81fd0a79165e317859689f707142f081a887530ea442144bb8ca6194415440898e1213ec0d184bb011220ea418cbef081520be091882d808a1722415c6c70a1113d627a884a8b1721143e5844909f113d634e87ef0b1613d2414c0990519209e42483030ec1209629685b50bfd208e25482a8903b0bdc17c828c81ab210406a84f28953042c0838587095102ee045808f051902e641e80b910e202ea34fc69f0d5902a601b80a890332d545ae426d84d209b442a481387a60fbc25187631499203e5eb880d8f822fac23a480b9076108c45b84d88187008400f89df13ba0344061883b0a0a20f239ccbc50e72102a136cb7d04da2dfa134cb7f16fa09a4402c3e710891ff65be88a516fd188631084088ff70a3c5dc47f98d4e211a38fc84b0786229c1e440bf817e145c41d46938d26210203fc07f0976267405789c9138e141403e89b1076d01fe41d89b300fe267438f4471896611cc2c484708a4f046408d828c81ab236429340cf8e52033c06a83548fe7210c54f855115522afa3f8c83b13661c7a3f6c6290e6b1efc39a47eb8e5620f20edc1db108d1fa642085d109b91aae42085b5071d1aa635486ab055111c6355848d08e110d65628435153e2aa23f3c1a710f6067a3f1c28d0a3217222e1cab50b862ada0bdc1af027905e60bc817b10a91f7e15e88548fbb2f6c6308bef18a2102c3edc7bf18811f4e29982c68fa3000c15182ac8f9f03e41a1415f8c2a17f20aec83f02ba21c40af4025804a026a3e6c1c50b5d1636073813e816f02dc02880b281cf039c424407f80fe130c41e418196d22e1c5c483e716aa1812051c58d0302210a02ac0a300aa029220ac84b02fe105228fc4fd0a3d01c609d807102790db641e836d118a101a3a9c0d905591cde017811b02751c7e05783b70f32271a220c4590881132e17282c6898f111426584c70e3e0b1a361c8470fde1e4a206c849081a1b0a26ac40d09aa1d4c5c68b9f170e1cda19cc72f149e20fc51d87630672295c5354755881a1d52396c40d0e59163e26a875306d21bc4397858e8d3f135434f44098ea6135420445858e5e1d4c26a83690de21614627447589aa11d2317c72f0c5d116e378845a874b1cbc3788369074a2dca1f8c6f107e1153639783690a9a2b521f9c6f107e5197e378865e87231cbc1c847c58e5e0ce2187c3690e5e0c3a182c72f06090f6e39786f106d20f6a30cc3690e5e1bc430c45498e5e0da42a4455b86d21bc4397855a88030da439786f108022e622c9c3690e5e164a3e1c3690e5e153456743ef8e5e0da41f743d38e5e0da41e943b78e5e0da41db40af8e5e0da405744b18e5e0da42588aaa8c67002c3194631801618c2315c40d0c550f4620683d08c5b10343164537881a14da314c40d0c511abe3a986ae8d5b1d4c356440b89aa102a291c4d517ea148a3e0c75318591efe3a98c2e83df07bc42340fb81f617723ddc28d04f61ed60fe82948f4f047c091828c8b8f10d45448a928b87171c2e182c68ebb184c3ae45f58bea236c2f6426f96fa09bc5bf41db8e26076a218c43110811e8e10b821d051914164ef850513b91e860e081a68f3f0da43978a4f07dd1da630182b90e11114e229843901790ea62d488d9075116362c6884087eb18e43dc400b8e5e0fd400587631499002e1c8800a8ea7308c1808c248e5f212450080e714051036397883e86d31d4c1b487691076112c2064753908a103401c83688de31d4c42344bf8de2211a244c4bf091211c23cec07d038e1d5a0a6c123035e05343ab479b85820ac2391c07d0e451e664ef80bf13b91e5e020872b10791e560ff82cb0535063e25f84c1055105360c7802b029a1b92254c2a9094a1514217418f805617220bec18f02fa12a2278c4f1036e12a227ac84b100a13d2379c6f310751e4e42381ef03b711fc287403b907a0b1c22b81da805300a401d85c88f1f0e641bd478d82aa054c1a546f9908a17942f3844b0baa04ea16fc48905bd17561c6884889c3173c2ea845e893b20ec27084e90df212723c5c5d70222068a104c4f30412167a37fc8410ba21bfa284c1fb0bdd075601785c880c307640ea84d080bb018402e45078a12141c42b478988ae20fc0e3883c8e9b2114212874c8e6f2e745d98bc50e6d1d2e3a585e68d87314c361872d0f0f119463047858be617f23c1cc4d18b905ce530817314c51df607a835708991de60a786e48eef21042db847d071d173642085cd0b660f2a250c42f05510e3e420859d119a167a18ac843084a153c25040af862a02bc1c7476f8a1602923b4c40d006e0da23b3cb5d16e11606530858114c51d9608880308ec729840b68a62854f2f341538bce80630ab411580310dc91d863948322868f0d1c44f834a8ebf2a2c54947058d061c123a2c1c7034514ae0e5852a8693) (ReplayFast.packedGroup 6 0x2f345e784d50dea2df45ba866109162d544228bb916ba15745b882a710de1352481c4a31529240625185a291ff2f345e782a7099523f62f8845b11f71814438861a91f32d7c5b844cb8dea132a47bc5a3110923d65c388cf175923ce256837491e32dc426a48ef987a2f0440748ed95a60ee2475c4a3152a2aa23a9c29b00a61d4a1ecc0cb10a907e60fc85ee81d70f64075829a8e671ad43ed87330e590dae212836a91d3188c62e48e7975e2f045d287be836b06d409e46358e8e18d2409c59f0b3a06e440946c983061b22472c5330795238646883db0c36098c5a948df810e130c1ba48dd8c0a186a0afc5f702bd1bfe2c385890551065655a8195156d075e0eb84d08db721042e886ff0db60b1a1b4c3690ab62ee4262862091b72df43478b7e8837110c27f841a8c1318243c248a986460c7c34988a886ef07143f343758c960dce395870883a30744211409f813e20fa1b8c84b07ca016c1b7c3110781027e1b9837106de0dd41bb878e813b027c04e48bf854e0ab4151cbcd05462f3a04ec09d02751f465e68bcf054e1f440f4436b85da11141b548bd84c21c8244dc2e3058d22463f7884083bf09840ef82c689b3202c26c844b0275218e45f82c690a7234430d42818e560a02428cbcd053e2f3a0dbc1b709a1204e0738140887f12dc21f84d28e6b109439a47f18e8e19423cbc51d058d1b8e33a88bd0cf10b7e22c86e280db162416f40418f2e010403687088d131a2c16341ab835606f40d1424d8d321c9438440db908a0acc42a824d01b60ac20dfc1ab037d0f5e42583cd07ae18022ecc5b70b6a1cec34482c688d31764234475591c61cbe38986990c311bc61e683cf10a9186625687270e1102564488095136220ec41e89c70a0a1862333c0950fe11576428889b0ccd103644d8829081a1d54431447591220254409440990a2224404a847486d3214404a889110a6102437883690e5e15745f348d99136103226ac851113613523cfc891012a1e7a46bc89b0ea91cb644d872c8b1f224404a885110a6163a2c2c8511122025442985848c37214430d43a59122025442983a48a9b0254448854c8cdb2144336448b90a2122a187c095061d234604a88910c31152604a88910a91156e4288891012a214c2ad4401812a214444884008b2702542c947c3812a22443e143ef812a22441f743d3812a0f4a057c095015d128e44884a28963224404a84b08c672244319400b9122002c5428a9c88c7226c2314469913611a2467c851173923364488a829197224454048c190a22e7a45fc60d0dc222f433a48bb88b219ba45bc84b079a0f6430048b580c21074163823d0bf10ca619183290c0122ce104841e83c709840f147218b6a1c82013c02f004d22c607185dc90bf167c1e5869310bd22be01780909153039c27943db9122214404a83db0c3622742004007800e2152452c5a30b4b16941dc48a3806a038c450c38b02750b4e1698008913f0c2c1a7489d8ffa2da244dcc9b07da3272318c891150618c221acaaf0869225e41e8355016e0b141688728832b16ec0ca88428eb310f43ac41e389e6078c2cf46c981c61b22449c8470d321c4c2f6489194ee028c53c45c790862a8455685c691170fa443fc84b10fe0f02027c04f055922263ed8c508c9b191c32682a8910b17c422d46a9838602ec0d245fd8c1a19d20c9cab503262ada1dbc2a90d5217f21d3c095076e1fc204ac99b133a0e9c04a883c90cb2a545548864831b01a40c648838f822dd2440c8310fd9191631f8645055121fe45583c6876f0edc05785051391091e423870f048d21f624786d690f3238c3dc47cf8d8e07fc3e7435b8d8e0d6a15bc4d90846202c01c81b902750ace15982b689970a8c37784ca90ef039c06a452596fa14945bf48759716055c5be8b7f0d2a2d7434585c310e70ee455f8ad290e32df4437c5f516fd20ce23782c68d5b165435645b18b6220ca021c049008619d223ac85308ea1cbc37883690aba2fb21dcc8530771116e429845a87ab214c1ea465d90a619721aec85306b90f6e42983da8c33214c30c440190a61002265c4cb05590df61be837a8b9307040cf4091812201042e4406f83fe0b8403783428f131a9c42340538536014c14a4735884e1e24370466796ba2ddc0ab8661173e199c5d88671178a1a7c5ed86b510621cd4396486d898a2ee23afcac3086a15443af486b9082153c1e547cd907a011c04d4499834612643e64867854e07a40018354888f2114212836b088e0bb22c1ca610b06298a34acb7d0d2a2dfa432cac11512168a431cc33187921861968c488c87063c15486430e11217e073831a90b71c3c42d485d837213ca0c6c1c30319216e392849490b303fc29447df857e1f7a2d5c5b90b55214e57081b915bd0c161828a4f14ad21465ca8b930d4e211a427c5d109e50aee2858511058d0ad615882bb056a2152426c16b02ce21522bdc8570b721fd42cf45778aee15ec2794839862220742ee483797b620c43ed48359476165c5358a6d0ec629342c844998932068a38ac8470e2a17b2419c209058d20ae2fb80ab0bf916b60e281c10b591efe5eb8bd9098a2ee430e439382120e4a15bc2b710a91abe62e85368727072c1c946ad970e098c0c0465b834221fc0d346498cb6192455a8ab7155a2a8444d8a9e880f20f44e383a7015d)))) (q (q (ReplayFast.packedGroup 6 0x23345448a970c922b2c1ae88411086154454f8aad15862b5c1ea83f316aa1f045ba8661108a2f8c5dc883b136223cc1d389c9106a232c54987f315522b4c43a83b911822d743368b711236233c5d98bc50d2e1b144188523107e293c48287630b4617c422d86050386239c4068c6907fe103440d8c8a8387100430d89df13ba030c5be8b7f0a2e17d20c6c3a1107d036e06d818d066e0ff413c881b0829063606d817f067e0cdc1f28841053e070c0c683ff082e0694047807d107611fc40d84110232196c2ee429f81b605fc14f83ff067a09fc13e852712490cf619b80db07fe206c20a429f907a23cc41d40db87b2036c391883e81b70cf41f284cb04f20f6404980db07fa0a5c1968337108220ec23f871b10920c7434985ed053e20fc1ca839f022206ac37846438bf61bbc12343d981b6132c1fe8843065a0cdc1f28841074620f41ec83a1107d0f6631c883f072a0e7c0888643010e06bc4898757035a13ec051818703121b543958849063a1de4378802b05821eec03583d88c872104421827907fa20fc3b18a3b0f8a0c1431888cd15122a5c3248acb06ba2a7c556855115862b5c1ea83f3080e20d44658a930fe62b4c1dc882507ce198c5b48b751716230433683e5177211d42d185f108b62d7c5b88b87119e2ecc5e286970d8a30d41f88ba5063a1a4c61a8849107a210441d847f0a0a26c41f3863916d2271c2a88a89147631a4395881b102e20445278c8b0782114404a80a30c36167447380e708160c7c3ed838b11b22d4c2048c3c8b9f0a7c14d40db8996211406d808707fa0cdc41f81110eae055440d85c481b7210441d847f108a132c1fe827910860cb419b8849063a0e2c34983cd079e0c7c07380e301aa025c0dc883f072a0e7c08881ab0b42248406d45c587fa09e41f283c1030e062404b87a303aa0dc2265c643107a0ffc4438b690b8a132c391883e899728ec3e283050c6223345448a970c922b2c1ae8a9f155a2104421855115862b5c1ea83f3139202bc41a88cb15261fcc56983b9104a2dd433083e717162304336883d17c62ee4634883b136230d440d8c8b174a2ec45e286970d3e20fc3b18a4f120a168c2f8845b16be2dc45c388cf175a1b145e088310fb6236461e880d11ce132c5eb45c58c8620f42e28723107d171640d8c8b1022205c51d87c5060a18c44668a89152e1924565835d153e2ab442088430aa22b0c56b83d507e6190c4e480af106a232c54987f315a60ee4412888716d22dd43308aa916aa21d4460866d16ba2dc442283ff17c60cb419b8bb918d220ec4d8847f1236233c5d98bc50d2e1b144188523109230d41c587db174a0c7c26d832311b22eb40738693187a2f0406a880d0372173c5eb88bf0fa20eb401985b50a861e442aa85c5125204f218ec31d1091132e30d8bcd179e0a9c26588d091df2ee43e8826f17b62e1c41888cf0fb62eb447788d89253044441f491f827a163448f4887874220fa18ec323110e0c72265c9df13ba147406384ca8cb7196c073891e804f023c013464390862a244208bb9074611dc49481af07fe205c40888e31036190c1d0883e8c8723cc39589b30cce114441f811112561c3c31a88df06ea190c27d85870a8a11ac2d784e90f0219ba495c843107e1e744e3876314761f141828631119a2a5c3248acb06ba2a7c556855115862b5c1ea83f3106a232c54987f315a60ee44128b6916ea19845548be316aa2d7443a88c10cda2d545b48c8b153e2b2c51d8c69149e24142d185f108b6134c30288cf17662f1434b86c51062142c29188e7101a20a446c8c3d1869142e5aa88450c3610045be8b7f13be2774061850b0be924a6479883a8a1f1a4c28743d984921cd2064c9dd01920f62462c69303c5202646280ac84a72d7c129815716ee2304330866c84a72ee45af8b7707ce13545b8859516d2094c5a948039012200c356457b8af621023bcc111032e1de2356c84b04f221fa354c4990372167a2a9c7210b5d124e0bf86a901ee24a21b3c55115410d9662c8c5b09260d9c1b2855284af1f9c0d480830621094e129825703aa1ab2494c08b011e02ec071883888eb26c441d8a3b107a271c28284748d93043c3644927909605fc1fe887e924b06bc0d381c1107d06d60b381b4924720a4628492183121e8a0bdc087006a1d5c0a7817a8d5b06240c38311103a1ab248fc1b901a916260888035035e16243f348ab863e22ac18c491d903a14f248dca3b09a6246c22d8139029617c40ad84750b45246e4228a3b09a62e1c22d8b7d16fe17c42fa85a3018611d2344cb7d16fe1a5434448f38e2623ca356c40f03f1134e5aa86ad10890db622b836c83a307442694919880e0e9c39189b0920b28ec41f8a4f0ec6241248bc1af1141245628c83248303233c3fe81809227021c192491196e22422487cbcd179e0a7c152885491e32da41f388f0914300d445040d381a6033a39bc38b0e6d1e2e08d811904f61e2c293490d95ae0f523dac3e5051a103c3da490b94d6232a04bc0970bae1e2e3d1805a891310cc3c5447788ee12223c5c40f0f160a32484cb87119d241e01a817a85cb0b9415d49058b22128a437c037006a13e22c4c14f027912262c4848882f32f345e788bf054a0a7c0bc436b8e360daa0e6c0f703991bd62da85548abb2dd4330848b16aa2ee45ae855d16e2) (ReplayFast.packedGroup 6 0x2e945d64509953e142442141cd80fa073232ec48308d5196e41b88d6888b20ec22e844510c516ee2dd84008c8b1ad45d6872d178e1f72321c71306e5169623f883a8b0f21042da85870a5a16721b3c6930fde0ca2064c0c913bd0cf62d28367067918f621286e108ae109a31dcbd7081518c608d840a8bf320945ba4599918e11aa0e6c4c303990dce2568372839b1fac384418390860fa40c181cc877f1c841e540e98b32055206fc0df01d10eae1df83aa80ff0e9c03f8757136117d63f988ec8577277c15d89dc8be311f424384a68bbb0cec19b83c0878722b41e145cf815e16422e2cb750b632e2c230454d84f215320ecc83d1086123c40386170e6202b436b81d90839157608887a0877720f415d872108ae0eea2a6c3e50781145e48481f30d2a18142e188848a132104544855111ed13665a984a281f703ec42444d3978e2f6a265c201096912ae3ff82f4894716541f38908848f1c3c12388c30bf1127614185088027004c00787ce86b7005c0098838849f061c009835a84971b9c12586e9049e20ca249c63d024220aa16fc63b09560b7a1f9c65d07e50d761ae83f2890b197432f446386ba197a1dfc463077d11de460866c88e723045d9446191822ec21c8c39111990c1618288cc87ab2b641ea445b94da232a21fc49308c1106e26c883a882b098436d4407916a211a1b5c36b10890a0638b828088030e3c40943d9883620ea1dcc43f10750e4e082839285d30ba408a837f0f1d0c06180874e870f1a9423b437185f21b22036c47300d9046e4738846804f046c01342b1894a0ac210ec8ab1091044e10e8112867f1f0c22d4113822622ba0aac15510c90cf62a683b886731c3c393829e85ff1c9439842d9896612dc15442c18bbe1082159c485094d0ac6322815f05510abe251859885571c9c0c7829f91c61c22003c851000e0eb214dc307061604fe0a08869027d0a5e01b82ec83ef20d446541f39712233a0d3c7db11ad03ee39480fa80d3207c034418d835e0464451415586ce2afa074c0e910a9050e100838681d720fc527876307b5036e0d78111097a00c204bc1f7052d01a6034881b1095021620383a70f3a26c2034c069010a025c1fe817f05fa0bfc2eb81a5038220fa04bc3fd04f2206c20a408580d20ff4075883b010e06bc41f81110b421d5c04281fd062e00ac3bc8848810b01a41fe818d012e03ac41d8087107e1d5c420814307ce2da45658a890cce20d44658a930fe62b4c1dc88430aa22a7c48285a30be2116c5af8b71170e233c5dc8a3b0f8a0c144668a97155a2b0c56b83d5104a2dd45c588c117662f1436286310c920d741f986650cda1a5c0aa8a4f1366036c634881b07ca12d439189c7107a04443b183fd04f22b2c5dc8a3b19160f142e28b530c0a186c473840b0a461034042869301b2190c5d282e50811021614d82ab010a0dc20a1c2eb109103ae04b8069031a210c1fe80eb028620f404981f3014620fc08884cf035606e440d8111073e0e54420847f0c7209e41f283a3078a1a4c104859f0b82153c0d38201065619d402485c506d6175445441f3834a071c41f414380d2063404b80eb108211fc421806d053e028c0c38189107e0abc100832b03fa175c1468143076a0c720a1c2dd108621041d186390dc6153c33e868302221c6c23f83fd04f20f941e286930b6216740dc86cb01ce13ec0aa814f0b8a204c0a185d50056112c21d872b0552113c24e81f2855f21041f28069012e03ac14f883f02220e7c1ca83fd0562061c13c85d7055e17ba158c1ab1036069e23f8279078a1a4c42486f10582173c2de40eb85d6212204bc06904f2211404b883d034e03ac0c381890f161e8c02d8311115e20fa075c06907fa025c41e8093034a071c41f4097834e01a40c6884504f20e8c16c81870312025c3c587a300b61cac18881d5009203ac100864b0cdd03ae422806904f2061c04b81890f461e2c02d831103aa0ff406d83e5107e0e541cf81ab02aa12d40d181b101d60b04394884881d709e415880eb05650b660d3806907fa09e41f2881b07810a7e1fe83e504f2206c1e041a785d621220c6c3a1107d03ee378831c80d306340bf83e5108220fc08881c10c960ffc2e487e7034e130c41d81b908fe1c4c4798709107a0b6403480fd0116023c3da86c701f6094e20b8876831b2f8c06d8c4914761f141828631119a2a2454b864915960d744208bb918d2210c54f8551155a2b0c56b83d507e606343878849186a119441f8339074204444658b6915261fcc56983b9104a0ffc12983e714761f141828631119a2a2454b864915960d744208551155a2b0c56b83d507e619944128b75171623043368be318d223cc4e480af120a168c2f8845b16be2dc426a881b1915094e41d86670e46241441e85a31036237c2f88c8b064a116c12940c793be031c4ee41c399162e942ae418d94761f141828631119a2a2454b864915960d7442088430aa22a7c5568ac315ae0f541f98b550f8206345b48b750cc20a7c333883511962a4c5548875118219b43f98ad307722d744d980db03862f8c5dc8c69107e293c48287630e46168c41e89c70be2116c2698605119e142c5d988e7178a203434b86c51062148c1ff840d1036322a172c9df13ba0b94068429f81b606345b481c311e620f4391883e838728ec3e283050c62)) (q (ReplayFast.packedGroup 6 0x2f32194c54906790b4e550833e85632d4c2ec41738ff21a8c1f2860081e32984531883f02e603c2038c06b09de02ca027c6e500e2013a13dc5610abe13e20fac35503ea0d32134c83b0e361124268425b859600fc022827b0ea509164228639093d085e28f880a83b3122c338416f837a1c72078c16f0559038607080f106b5070e156825b007e09620b1cc4908ca1e0a0abc74b108901be1f2806e81d303d40b140c9891e107430788070dad02c622982a881430f84169401387ca004a04ac0a101620962042c0f506ae0d1a03fc047059e1a1412c407b95122a4c074884080d32afc1ea40318f82171200ec6cd1085006e1d1881f003a0ffc4218841107e0e6400d401d803a1c0c0188c49003a1a643518be31772322c56588431082154454f8a3b0f8a0c145448a97155a2b0c486883f0ec602142cb890b15261fcc47688250016195c1f983a116d22dd4330839918d2212461a846503862e9424588f116be24142844031907e007434c86a3191601a400e80310e062f8a018c843107e0e64420801b003a1a8c34c83a11596154454f8a3b0f8a0c145448a97155a2b0c4868763010a165c4858a930fe623b4412800b0cae0fcc5b48b750cc22aa4018801d0d46210c41f839910821a9c34c8bb91596154454f8a3b0f8a0c145448a97155a2b0c4868763010a165c4858a930fe623b4412800b0cae0fcc1d08b6916ea198463483e7186a2e2c23b8ba508c22f1434b869f01922dc45af89050a1100c65aa8b5d10ea2dc423b86a707ca0cdc30086930bba028c1968bb91916210441f839918d20e7c0888843109230d445b83cf07162e9426d821d08c2039c5e286970d3e032447782690b6a2134018859c80d301a43818be280d32b2c42188410aa22a7c51d87c5060a2a2454b8aad158624343b180850b2e242c54987f311da2094005865707e60e845b48b750cc22aa45a9887508ee0e6461a8b5d177231a40ab89050a1100c648385a4803b210c41f839910820e845658551153e28ec3e2830515122a5c5568ac3121a1d8c042859712162a4c3f988ed104a002c32b83f316d22dd43308aa918d201a44248c35098a00744228b5307ce2d7443a8b7108ee2424239868d00f620fc1d08a9f15121d8c51d80850b2e242c5498aa91596210442185510f8a0c1454b8aad158624343f988ed104a2da45ba801d16a621d442283e716ba2dc448484730e1e0e6400d884905d601a439284c50c96044419688070c2e1cc418e866f0376153c349849110362e942a18c8b0cbe2f6c03f8031107611c423f85bd0b0e1b74158881709c20ee203fc069098a210c4208551153e28ec3e2830515122a5c5568ac3121a20fc3b1859712162a4c3f988ed104a002c32b83f316d22dd43308aa910ea11dc1f38b5d16e22424239868d186a0fc45d68c6917c620c43ed88d9187a20345eb861f0bb22414284407b9036322c32f8bdb174a0fc45d688d70fb6102c5eb861f0bb224142844031835e244c04380a309310076421883f0732210400d884905d60e840348725098a192c5658551153e28ec3e2830515122a5c5568ac3121a1d8c042859712162a4c3f988ed104a002c32b83f316d22dd43308c690716206c00e807f10762e94389847f09160254051854c803b20fc1cc80690e4a31a400e883f073221241c5806918d21624051807a803b20ec3898755053e20f426181c7034a028c03d401b909613d435180688033006c00c801d0061068e5c5847682f722142a8884082af21145a984a30bb211cc08d8bc5101a1a5c3628c3d0d3e20c43ed88d881f70f9c5aa40c992122ee4362883110960f944208c8b109230d423282eb071621fc3ed84d5174a136c1b380a311b221844778bad187a08742da8bc1101a039c5eb867d0b3902565d28849071601fc41d82eb108621042a88a8907422da461a8acb0ec62a7c51d80c901f611d4527850916be055c5b884610d1a025207dc1c70226024c424838b05d60694365831111520a0c10b832b03c9025664589b1159620f44e3809503e6197c5d68bdb07e2235c3ed840b17ae187c30d83e70a150326420832d0c2e1cc418f831d0cde039c34981bb117a167203fc11102f501ee421883f0742210440d8c8b17c621241c58acb0ec628ec03f859712162a7c3e2830515322ab43af890d15122a4c3f988ed104a002c32483f316d22dd433084f505d61544392864b098a0e7c1ca8111149e24142848b5f02ae2dc423b80c9159620fc3b18a3b00fe165c4858843153e1f141828a99155a1d7c486884115122a4c3f988ed104a002c32483f307422da45ba86610a122d7c0ab84771036322c5f18849071613d417587250c9613141cf8111035e1e74483803502ce053c044825703461c3c30184c316aa09140ec807b0cce0f5c19483cf04d9032641d89b108fe1c4c397829f107a272426181c70356133c36581b1115203ec196835304d2032448488d108e6186c5d7865a80ff02bc03f81c7138d00ee256803a8b1b1b942c6885c8cd7211431b866b0bcd1a1e0c4808b034917665b483e711b90a9634385d8800f2f3c15280068d2b04a40f4467d8d662f3a33aca930fe519b6422863906d5196e61a88490d1a2f1c32d449d8442127232dc69f0cb5199e61a884916ba2dc448484730d1a1a7c46b87db10622f6c5e38baf0c361424302465f978e) (q (ReplayFast.packedGroup 6 0x184c0dd45c38fae0cda2dec2eb097916be0bb8a8b067d169e1fe8590817f20ec05f847909a1169611482e88b4707142f0819e87831a9c35183c08a43148442340678742019a1c0c07d0e89086e1c0821a82372ee408d432b87ca0caa292c525100916660d1859708ed11862d884610b2f22745b843d590960fa41ea449d87f60bc41bd445b82fe0bf2225c44b093909c6138845b149e15722c8c093038e067a2c7c355043901ce26b807282b3056441f432995120ca4420458d9202293c2e7432990e60ca42a88aa1120116161c5858c8aff21fc4244067907e011c0e380668abf20f44e385050b2514ae3b1890a85431d8c48040978456025c14ec22b053a0a844264105820a193445d45178aba24021b1c04706c50a96152872089eb2aa403440af815e116c52785ce817302e4481435f8c660d7a1aec00b064619240bb835c861f0e4c1874461971a1182239cb8d08e511de5c6847689df2e2c23944b1904a15fa1d3c82516ed0cbe3e0857e86532b044764305860a2a5a191c3051531002e182800a84eb1e7c2d14271874e165a12fc3a70c5d02be0578596830b09c412f8275108a117c31b81568243061442540f38242157a076c0ed01e5083e32684f482ab10cc295407982aa0ca203bc07900ee0cbc191413b8276211201cc0e7007107e610781f8842b0be4277410f9002145a070c21501c1042e090810a81bb043c06e4181890e06020afc63f02bd003e08f800e86bf19241af435d921a0d721afc35f06b90e462588a4f072112c60058a89152e1924258846282f3193c0bc44b1903e2b2a1c9c0af0c5d05e622c839282ef210c54f8551096105161c5814482eb05e40ba8177121d15260a4844c85a7202418a40dd81f203720bdc54902f50ac641d88410ba211fc1f5875909e506de1588844834f30d4346869f0e72069a0c8c191036d05ee0bd82d289d713ac274866e8903030c063848102b5160e2c2858f18bd148630f87be894f16042c1874c873b0f94290436f86de212a0ddc1bb0cdd060623e85b70dbe129a05cc763107d01460c08908809b20f4031805101710096026802485b7130c25c819e83e724240f9889d0c09002616d839d00110a36423869d0d8500be146802f06991256403887c87f31cac24a421b84360fe41bd433582260a320acc1590669162642388910bd90d7e19f890c85fb206c4254185830a0d7a0fac21b03e908fe0f7823e802f005c008884b05fa10421dbc615076d15fe3308663113a2dd22b0c6f10641157e39586130c9a19ba2aec3a70b2107de0f7831a80f701ec41f881f123101ee0fb890500f513de56584f711d9138652b890a80f72104544807b02fe13822a6c2190bdd119e0bf855c80ab20ec28f8466809f029402a804e80270e8400945418e260932258caad158511d65b483e712210576261869910b5034e069815c8203160c080442b909611d41f2884707821c4c3c4829e838710ac42540d981b2070a21bc457096104f6019816902790c26184883e837706ec33c430987420cd2159c47b056504ee38d8436807300e42b9813a807f20fc0b4803e80b7016c1848742856713f436f82b2856f0adc20d8844817b194c05e42678d0a099c42244278cee109c26543c796e2065648483c716fd000e0ca80028a572074146840f03f307ac0fc446d81ce14bc450442b87ca11b21c6c46b085616a2134c84905d61ca4190419390761bb42e8847f119209a2001c5510b86210c001819305590dde1c683770751149e29986f4883b1c8420e85f1058d146e23e84a682bf1d1c0af451790960fb440383c902fe210a285c4870dbe1b5a18ac6d50dd60c5443140e1810600b407041018b02226c07840f3820203cc2d380a08a131f5c28d87b889ef05fc4208a890ce90c0e0d9830289eb0aa430883b689df061c45844e190862a7c2a888a489b31f543ec873a89ab1a4c3f086008787212c18883c2899b0e0420c844e89631a0c213414582ca03940a2449f8d061d6a24bc527064911563d38496887310e422a80bc803f007c13743c79212145c3458b7c8787212c1e183c6847f112c11f85e487af21141eb85e6893b00e4422449381ca059409f444f822a1e3a1f7c14b02721e6415d883c87c31dc43b6844e834306e42e581a087230e4453083050f8a28ec44a8a6286530ca4420434782ae1be2085c10b07c105561f7815481c300441a3400f801e038223ac54d1095073604381cc82bf1a6c0af435b801e0d6a0f2c20f03c9017613f818901020172237c8430b3216ba038c1c500e1114e17e849c849f003c12744238212124a00fc023003e03c220dc4230372106a0d3c849186a069a123c247108d111e26c88448857028c1f687e507810eee341846e807f00fc21540d3907e071c2bf40cf8b6a0eea066c0cf01a603341aa440b907a0b3c02380b687c3150429543d7917213da0acc88f02b107960fd81e487ab212c13c892683eb19541b941ed83ea0ab2039c849055a07b403943b997b220320aec83f04560ab407a815c871b210c2f083a88533211431b844680af212c1f286c70789014602b805105310d9e0d784cc869b0a3421983478f4e20b219fca930b8e2abc3af433d907611fc3898422866f1c9432586170cdd05061c687cb02810cb6165832b83fe014a0aac3a70c5e295c4858a95096205544204007800e) (ReplayFast.packedGroup 6 0xdc07986990c16066e5dc82c881e71cac32583750ed21c2c06b860481531f2c2f4881f113206bc1f280a303122124175817f108608f442383870f96192c220864f07021c3c5658a8907260c140bb890d0aa22a7c23483f301f62e9424585bd186a1df40688647038a07240cd834b01520f94051884905d6211c40f817f108608f41c3864b08820d2c0d7870f03121f2c3278647033606f40e4889915962a241c9830502ee24342a88a9f08d20fcc07d8ba509162da40c3837d07ea2044527834109ee17e40798693079e194a079c81f072622641f280a303122124175817f108608f442383870f96192c220864f0702271c0c3837d149e0d0427b8c6906961c3c32385bd0efa03442a88a89153e2b2c08b827904fa103c1408be3005a26cc2c982a1110a2d7c079884906fa31a40de81c90846080430883431772054c16487e310a208dc1188235104d03ce154852f021614a443380ff059212841a140a9806203cc34983cf0eee033414c864d02161aac2e882a9086202a421d40f387ca028c175817f10860e1c32584410696271c0c487cb0c9e22645d2872b022e05cc13c828117c626cc40888170c8a13dc1ef8bad081a100c387864b084617dc100824701e6055c30183430cfe19a407f81dd09320a6412e8654881b0aa4297810b0a521734433829901fe1a34269877706861a7c41887f504020a44206845f18d21ebc33c465588521932250c29117710d2e25a834b040203fc21184a08ca71ca406682e7014e13641c746479132028c1f281a904ae07341f186470155193e09287a707ea00040fe83a305520d0c323c52f10b117a61d1839907e9176e3748811102e176c1db85e88c07211415286030e750e4e1c98723138d185e63486288c172f3c0f486b30d5502c625d80b08bc712a425d81cb01610dde4218543015a028c1bb45379086130c0c784fb0a8a0ea21dbc5df0bc6215a161c537076d040e08182c305690c9e11183268bcf212461a84650bcd15ae35783b684372a7c10d8900888313042204403908a18e438243b7876e191a0cac56b080500864848021032915de34f8576891b13ec05280d7019e0e3a235c6ff0552080c23540b1831e02c21bec39908320df211ec81f0e4620f20e7c11f030e1f9a0ddc0ab0c961f5c30b88070e4a0bfc28581bb0c160b1c246823d039d18ce2fc8b5d0b2e2dc434f89090d6a186c319450b8c2e1c94285457790622f042bb464d8b6a2392277c4ef08e60f9c40c4577901e0f4216bc2d70e7d0f4661a83d0839f12940e742ad81ae15da039c849071601ca074c22b01d20ab2324c76309c1191e10a83aa8c8b1d8c1874637876e058c1d5853704290f4661e83d08bdf19c402f869f0bdd18ce227883107561fb410a45d98756017c440821487a330d442485d90f0e18a410a83ab07a218b623285f08ab730f42ec40fb96d2199407d832e8813156c5ec8408880b2f5c202462b90521b02307c82918a517c63ed86c08bb31f6c62944f5978a1a42242cbc517b911a631986568017002c324444f991618aa1dbcc8b0c5908566458468839f0edc154405980b2212a0c2c647039d05160888144823317c442141178bb2212a033c067107d0416083810481e709cc0c240ef822e03ca076c0ef01d9038608c8214801b003407042438d1e090a0d3cc8b1086154454f800b0cae0c8c0bb84850cca122c0d385b1110613d45448a92810b0e8404240719086201c03843d386fe08a4227430f861e242a0cac909032a183c17283d287bf21145a98636839f1c94308867a80130f7c0e780088b57210c3ff85aa8c071c340ab45cb83de083a290c18701b913d64218a9f0aa213d223acc351916212c5d78bc717b620c43ed85cb187a20345d2852086c731244248465186a322c5ae8475108e13145d2860280cb01941b1451193be27740618510853321143e5829880632d4c4228b6907ce00c214cc8450e1e0a6231bcb5d08e918be31088e88c4f03840aa461b97721b142398bc48b2f2ee43488bc5174a17821e9c3d3054111ce277859708e518564ef851d13b90fde42583f7079e17622fec4250bfa0b1a2e5c3ff11b10ff642583fd04f20bac2e5449393be2774063851d11fd0a5e00c8845054e0a8c45f88ff0456124c34186e50baa0a5a302c73b071d00f601e81608a4b2da42fc860485df048c3d382ef07c5144628880db07da14922a9c2eb05c114963be81af0222006442183550eca113400280ff0aa501465af8b7100a105160d7803502890cd607d8852804709dc19a402180460084292460f8296054434446058b6203ec2f0459596a6111c2ca8472881b322c5dc840d101a189c5eb4071867601c4056411b823620321f7ca4f136620ec2ae80eb1202030c1f788fc8c07122c2f0868d0d3e1912133c9b3107624240ca8b7d16fe2404133868b05ca164a2f8c5b70cb917be41885e799161cca2f2c2fb0999086e52785ce822b0e6417d81150435016602c824e8a570504437434194ae14aa19dc843100e1baa0acc34106760562042c08503d9007e5aa801e8bc32d74230401f803e0f1c2c08900803f2d544228b71078e242400f89008bbb240c15741f38b2a07ca2ecc3e505d61802230c3a708c1172e1f2827706dd0b2664581a7174a1182060c84b07ca0bec30040b5907a018c06082c90169171e20c837a8b8b))))) (q (q (q (ReplayFast.packedGroup 6 0xafc120823b0ec103ce0bf8843070e0aa410180a30232192c395870f1132045c3d5849f102e2044175817304f20fe422f867309d211ac0c587210bf61cac32582eb02e6091c40888170f5608e42a540cf88ae109a058c087005206a201dc0cd099500a60e482eb0312061c1fe82770f460ae401687e306a20d22003c84902fe210c051823d108e0e1c00388d50aae072c25d80290152211438784230bee09ec37b815709f208bc2b283be805305fc421823d108e0e1c00385570976072c46a80a30076206c014403b908a1c3c2fb827b0876055c2b2886a8053212440f8899000e049c0c3817f108608f4423838703960004188802d0a3206b405180cf0d260f340d78257039200a41ca87df01ae159c2b184f28053207c1c98007149e2264093823d1092211c0bf8843070e155c25d81870396000428c872b15962a241828177121a154454f846907e603ec5d2848b00522d540678693079e06bc1c0834109ee095c0e484fb079a0bac0c4837d18d20c4401681ad0ab202ac05183e5007603fc0a981490fc61e8c05882bd045a08cc3ef87290b35033e40f8acb02fe2a241c9830502ee24345b4802916aa220c4218551153e11a41f980fb109222645d2848b05d606240038127030e0df4634823d108e0e1c0e58001062200b43958519035a155c25d85590156293c05183e5022e09e40d7838104ae13ec0e48341051213dc25a835306a21f7c05880ff06860e2c14840b197c6210c08c81dd091e1d54308846f014a1e140674029903e2b2c0bf8a8907260c140bb890d1086154454f846907e603ec4248899174a122c1758189000e049c0c3837d18d208f43958847070e072c0008519035a0c442ab84bb0ab202ac52783e50b7a30d421182010c0e184425a81011772138427b852509ea00a434983cf035e02c40e482568163108c2fb82010c4a12d406680a6805311941f28c49022e09e45f187ad0d3e127c35a844f075608543148c61111220c402f8bcd10a223fc14380290e8208dc11a83030e51001e0bf8843047a211c1c3884905d6028c1f28007061a03fc21784bb015221143e588450e1e110415484230bee19aa054c189030e189a003c81b0c96207c565817f15120e4c1828177121a210c2a88a9f08d20fcc07d8b69047a211c1c3884905d6061c44c80a307ca2e9424581af015221145aa80b107460e541cf8399111a1ee463485470baa1f2440b811105221a4c1e683cf000e0ae45f180f30986146400081fd0e8614d41ab80390a5e042c2e68a4f04de0d040d38bb9049a0d8438584210e7612aa079c81f014606b43ef8035055902c640f8acb02fe2a241c9830502ee24345b480a916aa220c42281af1086154454f846907e603ec4248899174a122c42382eb030e028c1f280f303361a4c1e683cf016214bc29480ff089a1bec1f185190622095c01681c902de033415e80a7109e0292058c0a3103e05fc421884703361a4c3bb8849079e0ecc32582eb113206240548845030e2b2c5448393060a05dc4868551153e11a41f980fb174a122c0d78b5516d2220c079837d0a8e31a41c083e50b7a1df4068823d0e560e1c05889c70e5605fc421884905d6226405183e502120b74260817908b20dbc1fe89b3017a0f8c5f188170c8a03fc27b81dd091e1a642d582ab058205f2058c0ab0552000428c831104ae06b427d802d039200ec07f815302921f8c5308a4f0f4613845f184f703ba123c3aa820f08de0ea42f986d1091a033c053871480731f242ea872b0c960aa40588459017a19cc2bc8039054a14ea15cc3b30312061c44c808705721e8c0d6879b0de10a4644c839918d222341cf839516d2220c325884908ca0bac61a818707ca31241c9811702e609e413e840f05122f8c28c802d096a0f740d68a4f068213dc3ef8303019a09b405286330e26186201dc7770e5611341a18729019a080415e80a70f0a0294355803a83372124175881f113206240548845030e2b2c0bf8a8907260c140bb890d1086154454f846907e603ec5d2848b035e2d545b4888301e60df463480a307ca045c144834301fe10bc40f817f1086212417583e5047a0e4c5658a89060a05dc4868551153e11a41f980fb11322e9424580a916aa2da444181af108a03cc0c4818706fa31a408b8289068603fc13e851909f6028c13c8be30232095c527814914c2138427b81dd08de16cc247818b0b56205c20782dd108e192c39583870552066c3e486110f4a152a0cdc81f02fe210c11e8847070e061c44c8849022e103c16e82a9035e2b2c5448393060a05dc4868551153e11a41f980fb174a122c054884516aa2da444180f304fa095c0e4851909f606b4016827917c60bac0b9864b03120df42a38c6907021cac05183e510f2204440b8a4f068213dc5ae819b096a0d0c07f811903ba123c3aa820f052205fc051811910860e1c154872b0c96123c237820f0c22062c39d86b90d7a14e42f5837509be19da148c5f30ca60afc246428984f22f8c44c819b16ba293c1a084f683bb2d745b488831092119461a8c49177218cc16482a710e1066e1448291179a066a079c64b103e05fc421823d108e0e1c4248189030e226405183e507260494091819d0f4e0bbc6348547081e015c1fe800101fe051c3498be3085e293c53082a9031e02c4270845909ee02f4408881716ba) (ReplayFast.packedGroup 6 0x210c0c48187014608f40038847016221141c3872b0c96205c3eb84a901a2020c43d819d0986146440e80010bc6072c411803b020a18341f283c50d261ddc01c82c70f72150c326876b0ada149a068c843019a0624051823d000e211c395864b0fae034400086a10e8e184c2e283970c121e9c39083e505d61f5c42183c50d261ddc1c782c70d7e150c0d7837509f613ac1c640d190860624051823d000e211c1c3872b0c961f5c2f181cb104600ec16e8105103a18341f283c50d261ddc16385430c9a15e42b687b90ed6149a067c8430eee1b5435e84ed06e903360c48187047a001c42380b1108a1cac1c387d7095209e43d1802d00020bdc29e80bd90460804082402d8312061c18887a705ba00b415487e3009203ba058c3870fe2192c0e58441104502961698842807712a4411818f0075001e40d881f000e0ffc00b80a504fe1e9c42480a78a422452052c00707fe005c1f2881f00b214640d785a08077116405e40079036001a014c6990671001e40f823d072600a442480a91132211432082eb108e00ec38787cb0742154c1ac83e5061a03fc003817f1086028c05286930fee1fd44618173039a205c3d581ad014e211438787cb06b205fc4218899014606e40d981970c9a03b414c87290b6e046417385ff0bbe0edc122845f0329029e27d8119053214cc32685270b9a15b412240a5909200a405482eb108e0e842a9817f10860d641f2830d01fe028c3bb82990c9a15bc293405b8312061c44c83e5010e09e41658225035a1d0415a403b82fe2a2418281771086154454f8469159624341f98b53065e212444c8ba509160e842a9835905d60f9418680ff0312061c051812502461e9c0a3840f00ae016c5278a610d2608842708be309ee2d741d3877718d2211438787cb053216d4326853f0d56149c2e9856d05da13e435d8bcf102e0b2422f84ab177100a640d8029108a211c3878b53047a192c40f8acb02fe2a241c9830502ee24344218551153e11a41f980fb000e0f9442485bd05d62264051803b0c021a4c3bb8299094e05442da864d035e14fc17285d10ba626cc0888381138e0c3c27b80b11092207c44c8ba5136608f41f285bd02a20b94175860102fe210c0d78381138e0c3c27b83df175a0f3c5658a8907260c140bb890d00622da45a988830aa22a7c23483f301f621141f381a308ca30d46248087035a06a40e487b318d2271c40b80a70d1a134c1f886b5089e0eac10a862918c2222431d861f014a06da058cbe3006e1ecc634403796d2220c1f381a31092119461a8c49006d02964428a4f0149029e48782f3075900ee014881f159605fc5448393060a05dc4868849113221145b48b531106210c2a88a9f08d20fcc07d83e70346001c1f285bd08ca0bac61a8189189208f413c827d05022f8c3d389b30f6631a40d78381138e0a2425a835701a2191427b803786c618ca014c81b000e1ec440f8acb02fe2a241c9830502ee24340148b551086154454f846907e603ec4248899174a122c11e8847070e001c1f282eb0312061c051811106fa31a401d8693079a0f3c3bb81af070202c45f180cd09861464000874303d6204440b87ab06b20c1c05387770e56192c08384590872041418080bd0ce61d4401b822f054a126c16381430a7e1a6436986cf0ed20bd412140a78552080c29785cd019e271c40f8acb02fe2a241c9830502ee24344218551153e11a41f980fb174a122c051823d091e16ac52788db014d033e0ee84f7149e0d02066c8990702271c42482eb0312061c1be8c69035a06a40e4826d149e029e5b48883109222645d285b117c60f942de8c35151205fc54f839315960d0427b8b5d03ba2dc43aa84c5121226cc346869f08ea23743b18145110a0344052c593120100ee42482eb103e22640c4818706fa31a4565817f15120e4c1828177121a2da40148b551106210c2a88a9f08d20fcc07d8ba5091608f44238465186a0f94624811704f209f42078be30a3200b40d68a4f035e095c0e48289068212d427b835706a60d443ef803b17c62da409c826f0c661d543b78180807707743aa80a5019a0e241814029800e1ec4423870f1092226400382eb030e0f9408881af005200043508213041a1464123803b103e0c44016889904ae061c28c870f047a1cac325817f10860624051827907f2205c3d5867909d619bc340854f0cfe16b4024825d0fc610a411b8231046a035c42f403b8c020f3c28782eb103e06240c383e50352072405380cd0e861e34188802d01ae08d43f14029903e226411e864b088204446248acb02fe2a241c9830502ee243461a884905d6119400388471086154454f846907e603ec5d2848b0312061c1be8c69035e0e044e3870f070e1cac1f285bd01460aa407986930eee00a434c8bb901622f8c01d812b02a2193430582e50ba219c44d9869f0c8a1ad427b844f0a4a176201dc72b0c9611941758899084a293c1a084f70a4a13d434f86b5089e0eac10a862918c22224418805f03d2219c0674029879e1a4c101881f05d605fc42183e5047a073427d81a9039200a41fc87ab093e14342c3818b014e00ec27540f38146211c40f817f108608f41c3864b08820aa429785cd10920bac00388990222061c0d7870f0e56045c0b98279081e0734044802d035a13ec0e480f30fea16e41c780d7057a)) (q (ReplayFast.packedGroup 6 0x28ec39189c7015e0c8c0d7846702ee24345448a930bea2e942f0823d003e021c42384c300522ee4088829700be0d741978b5d074e16642cb8be31062148c4218551153e1d8c1e8880f17822eb422388851202293c2e7404f82220dfc19381cf01c2038c0a4813e803f001c40f8111064a08f40d78467108613ec01c83670112211c3878acb072628ec39189c7015e0d741918177121a00745a9832f15122a4c2fa8b5d074e16642a887fd052e1cac08b8693009e2e942d88c350d1a016c38788430d32007c0af8807091e029c248405b9772017c1f88bb9174a044419283af079e061c0c4832718d20d9c0e481ad151222dc0d78467153e1c8c4e3876314762b2c0ff80c9149e173c4808885088e2eb45e0863b07a2203c5f187190206016c196884d070a09943b2409d90861a6419c815f091e14da044c3e503fe045c18684b502920a6a01cc849103e02240438847047a1cac0ae8bb917c60f9c5658393000e28ec39189c7015e06bc233835d064605dc486801d16a60cbc5b488830346210c2a88a9f02221d8c00c8297151219c454985f516ba0f7c30d88310a4600e421b8365174a2eb4066880f0c5630d461e860f0f0e0b0c62e86230c4218740db88851202293c2e74039810e057430d8bb90ce22f8c41885231512020c1f38b69035e119c54f8723138e04443b18a3b1596312405e83e5022e119435a80c306de2e943a18bad186a0c2c1838bc1111202744078c611366293c61e80388113212411e872b108e207c00381af08ce210c1c38111064a01ec00e8b5315960e4c51d8723138e02bc1918177121a2da444183df09de2d7454480a309f60f9c1ae832f0346154454f8763052e1a3404487d70daa18f4016801f1772186c5d28bad186a03341f8863b016231a43bd87810ca20414154852d0f6e10b2058c3d1080a18740db88851202293c2e7408987ce207c5658393000e28ec39189c7015e06bc233835d064605dc486801d16a60cbc5b4888303460444192807b07be13bc42382970d1a2a240c48187108615443b18c4908ca2e945d684d3186a0fc435a808918d20f4c5f18831111231841618163187a203c30f80b1036d02262328c4907ce207c5658393000e28ec39189c7015e06bc233835d064605dc4868b53065e2da444181a302220c9403d83df09de1a345d28bad09a60fc435a8a89108615443b1844f075608543148c61111218ec30f81b704362212027c1af0222006c3bc814f03de0c4c295401d803a003400380890102013c4244089903e044419280a91091013e0c68154803b211c40f800702221c3c01a81af08ce210c11e872b019e1a9c13f88a704f209f41408089039a0dd418b84971022205c0e280a3009e1f5c21b8635062a1b54228818f11a6212439a801d08da1b94275816d0ee21552027c81f000e212401a81af022216f41c5804f046a0532067c23d103e1cac0d784671086033c06b80831022205c07787d708a2212411e881f000e0444395884701061a4c0d78467006a245c0c686e501da039c189851902da006c1f2841103fa028c1a7859d01fe11f4016863d0ee61552077c00702220f941b78743109203b6185891681af1a4c11e881f000e04443958035035e119c4218847035a0d9c19284fb0392028c07687d70daa18f442485b5116e245c37280e702d616743ef80d681db001c40f8111064a0d9c42480d1806a06bc08889170dca1de41858548819f0f9430040cd9086154454f861f11ba163444240c981ea0d5c1a740bd87ca06bc08880190a420d543a185188163086c44240a78a6e13c2016c437014a18f2010cb69103e2b2c010400787fe207c00381c102fe1f9c09181cf081e0fa440d857e800f212440d8006803f210c247880706ed003e39386990191001e1ff800f1086007c11e8007108e02c4422800d005901f6403850a805b0f941d081ff05d6104412780f9113e0f2200fc847000e08f405480b11089003e40f8843000e12a4423823d0fae003c09283fb070e02c4422801f005a029a01dc2c30c3a18ba01cc583058500b60c38189083200b200fc72b05e21f5c000827d03d602f42a6400f87fe001c11e872b0c9600ec52788470d421d1c1cb86130002033c5f18039108602c45aa8391186a31a45d28b69153e207c1c98acb15120c140bb890d01f6122c007858109c20f94549887f0bea09fc2928b5d0f4e2dc43f381c7138e007c0e687130d6e099c5e78495175a1a342698bb90aed007e40f8039007600041f2887f04fe125a007cba5047a001c4238843016221145aa8391103e2b2c1c9830502ee243407d848b16d2220c3eb864b00761d1c39585c50d42182452780010212033c5f18039186a31a42548551153e07a40dd82bb177219c434f80cd00fa14640e689c7001e1c4c1a0826f13662a4c2d885930bea0a845ae8885003e237423a40cd903e06bc2d0403b800e08f439587d71086211c1c38823020a1dfc42187d7102e192c395881108a20e1c41181050c1a072c01d85e3095214242a385790ae615c406682c70a861dd429340cf80720f9435640cd9022120c23e80d50fea141c2ed851a807308f4395864b108e210c1c380070fae12a405181870312033401c86a704fa103c28c87a705ba129415486130b8a03bc1cb8609019e1c84163864d037213ec00e84eb06ea1afc35e838e8073) (q (ReplayFast.packedGroup 6 0x2845d283f706561e540648295053a01ac01481c7008e0582014cc35159620fc4d8825f149e192419185af121a035c17e84f716a62d741d3800b08c60cbc2cc859717722a2444c88411086154454f808718d204443b1883b108e11fc422871b107a03d40c984ad110a28ec37984470052186c5d686310c3e18741f883d1080a22fc0f4803f0a8607140c5400f9086201c420883b08fe211438d80d70146123c25680ad0de600f4007841c80ff20ec42280d71082211c043884310920bf440d86410e322b2c41f89b104be293c32483230b5e243427b8b5316ba0e9c0058463065e166454481871132154454f8c690ec611fc0518c4901be13140808193095a28ec40b88110aba240444284470b2a1a3461a81030052071c04984cf0d9601fc19e87bd0a0614042bd410388ca2ebc26983f10d6a113c1d582150c523184444863b174a187a080c2eb107e0e8438c8111107a071c0498067059e011c00d84cf0816058400e81ed06aa04b40988095075e0c6206fc2eb107e0e840888553059609e41f281ff014201bc1a8825b0ea60fdc08b879504b200fc0de80de803b20fc1d08111107a00740694087907e0e6c08880d7020206240c38223010e2122080c81b1095021e1bf849c80ff20fc0888719008e071c03f8161010e0c4207fc4af0972133a07cc9b1107620f44e3850504e903d65278039107d03ce3b1851680ff0e84422845303f607bc03f83d681af035c40d884a81df1ea41b540ed907614144218551153e2d4c42289b1108e046c0c98a3b01d502f605e883c81af207c06b40e38fae17f206bc81b01ad03860f387d281bb183c3c386230ad502860e480a081b704440e385a705b6093206bc0d707fe005c42480c7107d035e1ff83e51076211441e828110fe2122068c1c70f4e067a063c0dd018d033e0e881de819b20fc4d8825f149e19245448a928037044400d40c78176071c0d24005818e056c00280e8818b04d409b81f70b15023641d883d0a0a271c4d88a930c8a20fa01cc039054101763de824480a701740b1404d907a0b34026805303fa0232044c089110902ce422871b0c7219b42128141068e05b42fd8659058e13fc05940bd89fe0db2059c457077502c604c85d7050a0792057c84508921c02054c351070605c2022c1110422011404c81d4814f211431f813a813b2e94204409190620f42044c0c704e9021e097809080cb20f40e3808b00c9020e182800a810320ec38d847b09fa106a02ec11b1879016e12a82510165013e4248269064203141aa403d801e147a014c9b1107620f44e38028807326c42af883a806b28ec010402d80a22eb2015c9c9107a26c441d805f090a2f045d68051092605ea014c50507b500865b4833507b5007e40783b9054e23ec30e4007800e206c425401d907a071c205401b82d2071c01e401991b616fc344400d8d3201f2003c84905d60ffc325881b10920074422881f000e06bc0c68019015200342d0808102a90066003801d108a06340148519002e007440f8007108a06340148083081e14640f5823d159606bc2338a3b0e46271c0578a89152617d41c9832302ee24345aa8b5d074e0d741978599003e210c08888170fae1cac04388471022114461a838b0102006c2e38c6900322f8c5b48b71122e039c0a288bf0aa22a7c3b180a307ca18045d286930bc21674346847f0d3e26cc0108bad09a620c41e8880f07de187a014cb69103e08f4003801d159606bc2338a3b0e46271c0578a89152617d41c9832302ee24345aa8b5d074e0d7419785990222211401a8019028a22fc1c5818d1086154454f88470ec60d9c19287790312293c2e78901078e13bc34685c718d200a435382790c862f8c5d283ef175a187c269863b101e148c1e84029903e001c088801d108a06341c58035064a0d9c3bc81890b8e31a4565839314761c8c4e380af035e119c1ae832302ee24345aa832f15122a4c2fa8b5d074e166400c8145117e2da454f87630dca293c2e78901078e13bc34688430aa222140e4816b036a22dc61a83e50c020f3c15c826d17c6237434f8474803f211400f83e5031a04440418519081e1d0c0768116803f2114088818d028a0f9406d805d06fa31a40d780350dca2d541c98367064a1de40a480d106860a24300401d9036212400f88470e1e1a9c0e6801d16a6207c5658393000e28ec39189c7015e0c8c0d7846702ee243400f8ba515122a4c2fa85e116ba044400c835d065e122c13e825704f22f8c13f88471086154454f8763047a0c9418b83b300561b943bc8165029222fc527868d0b9e24044428447175a134c41885230052013c1ce8c6907a2203c5e08bb9021e0272014c81f000e04440d78019003e09f418b802b0dca059445f801d16a62b2c1c98a3b0e46271c057832308ce05dc4868ba515122a4c2fa85e116ba210c2a88a9f0ec6095c52785cf120222142238bad09a60d74197848b0d1a09e45f188310a4605b4192877905ba028c423823d0e1e205c40881c5070e1a9c5b481b707ce1cac1ba82810c3e26cc40780290c6a1b543eb82a9005a18f422885450a5a09242aa84e907c100a640f8a89000e06bc23388430aa22a7c4238723138e1d8c51d823d1596312428884650d6a248c1b48c61187e18da00fc8490072207c003801f0102013c634801d16a6207c5658393000e) (ReplayFast.packedGroup 6 0x6dc0338884808f003c4e44025807a015c04984cf0362210406b8899038e20ec3658279001200c43eb80a302fe210c4238849022211fc422871b0c72206c0c383e505ae045c34985c1041213cc1b58425088a039c2ea87cb009a025c48f8025047e163a018c83b01ae028c4208009007a22640bf8843108e30d442488450e360014634881b17720f9c5b48acb16a626c412f8a890106118c332830502ee243444181a3189211945d28031008e210406b803d1132206c41d80a300ae211c42481c708fe211438d82790126045c36586930412167c3818707019d011e5f180370bde01ec5e784490ba21f2c326840303c100ee06b803d02fe2b2c42080cd0be9001641f80d7007a226440d883b01462104004817f1086062402b8187108e21245d28465159626c412f8a89060a05dc486884507ce2da45a9808308c6199444181a3008e00a403d8597186a2d741ef861b07e228ec02d837f08fe04745dc85510b4a071c5f188310be2001409585b5007600f406b817f153e2a244d88066807722140db861d023630f43078787058631743118621179a0a9c15188ff045610043498117081e0a2c143808f00950016423883b01ae2104004803d02fe210c0c48057030e212461a805b1392011c0148a3b08ca226440d8ba5177201ec1ef8bad178216945f18b5316d22b2c4d8825f15120c140bb890d11062d7430d8831108a0f9c04184630cca068c2cb83f10be200ec1cc81c70ec604742a88a9f00a630f4035863901861854002804901c501ae06e83e716d2293c1b440539082035c01e817f1086154454f8a89159600244d8883b0236203c0db81e9110a185413a403b90362ee442080d7007a05fc4218551153e2a2444c8acb001226c441d81390252052c0f4815b101e09d461e88850c1e1e1c0db803a808f20fc422800907ce2da45658b531362097c06b803d1512020c2318665108205fc1828177121a220c0d18bb91132206c41d80a31086062402b8187108e21245d2803109ea1194624805b13920bc461a847f0aa22a7c2d2839917c61df434f86b5008e00f402b884907ca0bc425e8399023a0b8c069404780a604ac3f48a3b00f62d741ef861b175a20c45e0888918c20b0c0b18c3d101e046c02388fe80a7312441d80d71082002401e817f10862124232884507ce2da45658b531362097c544808308c619941828177121a220c0d18bb91132206c5d2803109ea30d434f86b50aa22a7c3e884810532017c51d807b106209d41ef8889110a31840db80530585016e41f80d7007a20ec420817f1086211c42488450c72016c2da85b701dd019e41f8a4f01e5015e004884510362ee41f38b6915962d4c4d8825f01ae00f4544808308c61994420817f060a05dc48688830346210c2a88a9f113220ec41e89c7011a14142fa8b5d07be165c30d805718d2211c0c98a3b186a03e41f88885036e2ebc3188bc107a220fc3b1806680af002442080d7007a05fc4218845107a211c42480570fae18e440b883f10221cac228805a80cf293c04e405b907612b4422803d05020dfc420847f0e36047440d80d7030e062444c80a30182169434983f90b3a167c3db80e703720b7c04080b30a5a02aa02bcb5300122da4565884101ae00f40bf89b104be2a241828177121a220c04685f516ba0f7c30d884507ce020c23186650346165c41e881b1772210c2a88a9f1132312402b8c69108e064c51d80f9110a06dc31885230bcd015e5a9800916d22b2c42080d7007a05fc4d8825f15120c140bb890d110602342fa8b5d07be186c42283e70106118c33281a30b2e2ee44218551153e20f44238193147603e444281b70c62148c5d78bc105f6312441d8505138e206c0c381891132212461a846511122e942f88c610c3a0b0c0b18c3d023610145f182a705460f4c0788a4d0139011e04481b6807f211431c80ae807b206c4254009903e0022007c83b095a1bca004c00901ae05fc40d884a801320ec42280d701462104423808710860bf4007803d103620fc3aa883d008e071c4248c35139213145f18acb1362097c5278649064616bc48684f716a62d741d3800b08c60cbc2cc8a891132154454f8c6902221d8c1d082eb00ce006c004830902c205ac0b3803f100e00a40ac8333147615744808885088e1654346869f174a11d45d683db09a6277c4ee80c3090220c406580e9015a0f44378806b101e0f1418e815d00b62f043fd8094807f20fc007883b108e00f43aa883d008e071c088816102ce05ac17e80d71132002400d88491036061c0c482eb107a011c0e382d507ca021405b80b5011e1bc42078056807b2b2c41f89b104be293c32483230b5e243406b82fd09ee2d4c5ae83a70016118c19785990b2e2ee44228849001e2f8c54488991082210c2a88a9f010e31a40888763108e20ec1d082eb07ca07fc064881b174a178461a869f007a071c023801b02c222fc02f883107a2203c5e08bad09462214480855d14761bb409980fe807b21044218551153e20f44e380f5110a111c30d80ed012100a642088451076112437687cb0952029c16c401d8d1a040a007c2fd1092035c38c883f0222211c1d082eb00fe00a4007883d038e024c16780470036133c205801d02c20d5404a812d02620c7a014c07f01ae212417e881b05d620fc1d0889902220b2c13c83e503fe)))) (q (q (ReplayFast.packedGroup 6 0x20ec423884108fe00ec018881b07ca002438985d110920bac41f881f001e028c00b86a70d421a9426a801a802f2104018803b108e20ec23f881b00121744424883f103e003c0c3818907ca071c16b82eb000a192c38980170d26180413e8279081e1e9c05d8373008206a404d807510920bac1c581b1026a09a405a804e802f20ec423884108fe174405184dd0c961c4c0ed88110bda098406a84150b3e14bc22181d1032200f4030805509a2130c16c824b0a3a000410584d90136010c188400f838e0bac1f28841082e005c43f80d504fe039c3d3824f0176067a004c9b104be2a241828a3b04e20cfc01880091772206c01d88411076211c23f8ba51892001402586a7107e207c565835f121a071c34383e505ae01640888849186a1194175838b003a045c1e7802309aa133400780a300f62f8c0248c69008e12c40f5848b062217bc0138524809726c412f8a89060a28ec138833f006200241f28bb910362e946248005107e207c0e3811115960b5c343835f121a01343498849186a1194175838b0a4200740118117099a135c03d8be304fa31a425880bb005e122c26781bf0a4a17bc0d8890f009622fa026c9b104be2a241828a3b04e20cfc0048841107e207c565890d06be00c441d8847000a1c4c5dc881b08fe2e9462487930091012e1ca826b015101260e3868707ca0b5c0888849186a1194175838b0a42136c266802318d22f8c00e80a300f612c424580490a4a17bc45f8047036204f2023c8bf02ea00cc2c2401d802e031a004c8470d3220fc40d803b108e00c441d800910921c4c3258037008e028c0c3801d0d2600fa023c83b108e207c01b883f038e00c442482eb1036067c091811f082100fe08b8279081e0a3c14987550095007641d8847108211fc2e884dd0e2603544498811083e167c29786d9032201840e884d90099006e06a82b10a5e0b62004c849006220ec3258847103e20fc38980db00f62e944d8825f15120c145278649067e00ec420855115261d8c51d855d055e01a4565817f153e24044428b5f08c2020c1f984b1091600dc0e386cb0036061c0c484c510363124002846505d6133463480090d2601cc61a803f17c61d542f7811700c6103c3fd804a801300c40c38189000a0bac2668c69071605fc54f8111014620ec42387130ec61314420855108fe2a2462489b101aa0824130841f0f260024073826f02b60744023831b186a12b400e83b3139200840f2802e809b061416c404b80821cf2024c0270911011e4d8855d120222140f9890916aa011c1d2403f90920e2c1758113007e0c4430080770a7900fe0898521050900f60e981d68077210c018817f01fa20fa01bc093095e192c2a040319036212a014c43d07d50096322883e801f028c004c1650b760432002c81f108a210406b803d02fe210c00780051132028c41d883f004a002419d81c50062211a004c005108220ec06b803d02fe210c012847117c620fc4d8825f149e192427b881b0012211431c800f0b6a0f9c5b48acb16a62a2404184630cca0c140bb890d1132028c424803705d631a41bf884708fe1cbc0ae8541107a1ecc25b81c70d9600a2018c63908fe05742a0815f0d961d7416c40298eba172c42f40258012210406b803d02fe20fc08888450c72210c007812b000a22640518849004a201c3eb80a5107a024c0d584cf02fe210c40381b102561f5c42286390146029441e80930676071441f811105d6006c19b804902c201c444b816b026204b416882c50ac1009641d80d701462104004803d113205fc0c48187000a003c41f88490b4a31a45a98b69159626c412f8a89060a05dc4868883149e192427b83df16ba11cc40d884507ce020c23186650346210c2a88a9f189230d40128a3b00ce22140db801d098a211a012c5d10c9a211a007c009108a18e400283e716d22b2c5a989b104be035c01e8a890106118c332884102fe0c140bb890d113220ec0128425108e19b401f807b007620ec42280d71082002401e8005004a211c33685d50f7a1f1c01884c507ce2da45658b531362097c544808308c619940bf830502ee243444181a3084a00fc03d83df16ba11cc3468a3b08fe1c6c61a86391092210c2a88a9f030e062444c869905fe12fc6248615001e00a44e48c6901d6040a01dcbe310360bfc3d48c69006d00c623f871b02fe210c05183b5077a1a74146831b0b12039c36c8531102a1cea014c5a5107d00964228639000a035c01e817f10862104051883b029611e424388470e361b7c0c085150a26009441d80d7108200f40bf80051092211c40d88430b6e0acc41e814b02b604a4113800916d22b2c5a989b104be2a241828177121a220c0c381891132024c01d8b5d07be11cc01482f106fe0474114809f06f500a6634884500120f9c5b48acb16a626c412f80d7007a2a2404184630cca21040bf830502ee243444181a30d1a001442185b710760acc4e4883d0dbe1c6c23c8c350c72154454f88990d3201f44498c490d260bac08181b7110a09d441f8a3b018a133a012c5411022205c26384c90af609cc02e4005907e211c0028c690012211440d83e716d22b2c5a989b104be035c01e8a890106118c332884102fe0c140bb890d1106068c4218551153e226461a8031004a2f8c0148a3b00f62d741ef85970c361a7c41883d10236) (ReplayFast.packedGroup 6 0x4e41d884708fe1c4c001880b0012005c42184a9003602ac00e8be3102e20844d8825f1596293c024835d064616bc48686ed16aa0cbc2e881d107d6206c4258811174a2da400980a309ee00a446281e30bc21d9c0f487f5186a00ec02f869f008e15d45e083cb003223d2009c003108e005c0048843095220ec389801b015611fc40585d103a2208441f8015038e212440d884b0046067c08f8123081e004a013c2f704fa07e2011c84b011e022c40e871f0d26098406a80e10bd9007641088470012000c00b8843095220ec389801b015611fc2e881d11016206c425884904f2004a00bc01d002a000c41f884910761744423847f002d007640d884a802f0fa40bf881b1042005c0c1811f05f203dc129835a802f0fa40bf887f04fe09f405d84548023000c00a88491076211c389847f001212b4008801b1016139c27184e5002e206c013884309520e1c05583ff009a129425d829f0c12007439082490a86008c2d4402782fe0fa41ea829f0d4e208443f401d907612b410b40179036212a00ac847107620f425680030ba21c4c23f845d0afa212400d8569107612b438980090fae206c43c8749094a02ac036837507aa210a001c821103620fc0188849000620f44258005004e00bc00e40038c96212440d884b107e00c441e81c71076211c389847f001200e4051818700061a6401b85c30d9606444598693007d000e00a8be3108e293c4d88a3b0aba012412f8323107e1d8c01a800b159624341f9881b006220f454485dd065212c40198a9f00ce210c2a8888500862e942928b6911f2008461a869f005a272441d8bb9178200ac4188017101e124c0014039907e206c018883d003a2122019c849107e00c441e881b1096044422d85c906e210fc04782f7076100c600a8be31036212c52789b114761574024825f064620fc3b1803500162b2c48683f3022220ec423871308fe2e940028505095a1d545dc80390d4e212401e8843153e15444758873096200c40ec80451512019c44280430066098c01785b1004e017c4e388310096148c47a8bc1101e005a019c83b0eaa2ee45f18525005a017c5e08831101e148c00b4031800a0e2c5e780310d6200cc0b4891e808b211c40d80390d4e212443f83e5109500f6425845b111500e600a883b108e12b43898374802b001441f8015008a206c4258039005e212201cc81b10921ab41f2884a804300e4436803c802b206c425883f022220ec4238005004220f40e380930226164434386cb0622028c141883b08fe00240028849071620740f58015066222a2010c81b0042210c4258847001209e441d881710221f5c395864b08a211fc027884900a21a4c08b4051800a028c13c859f0b3a06e40738737062207f400a404f9092206c425827907ca21fa010c3d51091007e5d2802d17821214418801f002d000e3b18a3b15962a245dc880f07722f345e782a30c3a1bbc0018020809b0024254883b0e260b6400d8822808f212431d8017101e2f8c13c8116808320f403280d0805f061c0c48154803f00bc09c801e805b2da40164017909230d400b4031907623fc45f84ff01ca0ada017cba5108e203c34a801f96d2007a011c0a31005005e2ad862d00820eac10a8465008d004641d85d107b100260088843001220f4018883b095a206c0bf872b10920bac1ff842a8023206c008401387ca21fc08b80a311890046423883b001220f442480110eaa1c1c004883d108e210441d847f109200442478755002620fc0188279000a008c1088847009e20ec0f280170d260f0c04c882f0e2600ba00bc847001220f441d85d107b211fc06a85330a5e1c4c00d8016805f112c1f540178826107a009c03110920bac420883f009e008c004883d000a20ec2908111008a02c414281e502420dbc18883c307da06842d18693075203541a2820503e20de2008c03105d6008c41f804f001220f4002883b07ca12b438980510e56004400b804d053d004641f80130312055400884330742154c17580df005e0a7c0cc817306161cda026c2790099014641d8009107a12b4395842a809f0ffc018404d87420b2c0ff83e505c201bc1d082110f2a0cb406c4023908e00c40118009107a001441d883f009a008c41f8031022a0012026c72b095a1c4c026829f0ff20f940e1805903121792026c3fb0061012e03c817b16be0e9200ac011002a2472024c25f0c9220fa023cc610c2d010e5af83a6808331a4227403d88ee13d201dc48b09e900e623b868c806b240c21a402191c20082014c64d1081008e40d8022804b0fcc07d4023907e00c442488410046009401480a30312061c01882eb1076002441e84ad0e5602f43258005108e1c4c2a0881f0d3211fc1f2827904ee0f143d385d70d26107c10388930b6a1b443544029801220ec41e802500622124175872b095a10aa012c3ff0061008e4208551006221241758465186a20ec004883d095a1cac05e89b104be271c28280250646293c2c980b9086a20fc6348b69001631245dc881f07ca16f45658847174a24341ff847f07e603ec215848b1512028c0bf84f7153e17e4292803909ea22145af80510c362eb41f88bc10d6a113c1d582150c523184444863b0c620a9c0f480f10fd200d200dc0291075005e41d88410ba21c4c23f86a70d421a941e084d50146006a004c03107fe)) (q (ReplayFast.packedGroup 3 0x2ac000860910421c1c37e8be3001601943e680410146061c014834d0896134405f879680172b2c4d88a4f00922a243888873186a0024423883b096e12cc252884b121a1c4c12f8323001620fc5d2800516d200943eb86510c260e5c5aa867903de220c2f0876700421a7c0068a89107612bc41f81c7149e00144d88763034a0e2c07f81351202028c10e859300520d5c240400d910a007c5dc800d080e1374051800e802700240018017108612a4423881b002220fc00a884910761744389847f000a0fac00d880b03a2112c0558821003a0a7c009884b00ca009c00c818701760d3200cc02301a1004e00987251771) (q (ReplayFast.packedGroup 2 0x212a000c3e5107e0004002881f07f620ec42482f10006087c10c8311108e1c4c1e081f5018e20f2001c001107e0fec17488488003210440f883f002a071c41d80030ba2211c38989b104be293c024832308fe002400288490022272400b8843153e16bc2a8881b0952212c00984af096612dc16c84a50976) (ReplayFast.packedGroup 0 0x4208001000e20fa000c0011036))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x800081008008000000040000000000000000080009000000810200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800081008008000000040000000000000000080009000000810200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x800081008008000000040000000000000000080009000000810200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 52, 59, 84, 87, 103, 174, 207, 219, 228, 235, 251] 0x800081008008000000040000000000000000080009000000810200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
