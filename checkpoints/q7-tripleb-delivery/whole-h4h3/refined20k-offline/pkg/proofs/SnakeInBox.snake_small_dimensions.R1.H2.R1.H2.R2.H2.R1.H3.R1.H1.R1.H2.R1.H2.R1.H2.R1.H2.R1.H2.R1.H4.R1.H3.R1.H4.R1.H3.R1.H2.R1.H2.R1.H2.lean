import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1b616c2984b) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1d639471863)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1c234467891)) (.fork (leaf 0xde1ac3384f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xd212423809) (leaf 0x85)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1a232463889)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xd259d338))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1422744d895) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1be3746d8cb)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x105603262))) (.fork (.fork (leaf 0xe615429813) (leaf 0xa213c2684b)) (.fork (leaf 0x17e2bc5588f) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x19631461883)) (.fork (leaf 0x1be17c2b81f) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1d239c728c9)) (.fork (leaf 0x1ae27c4b893) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12e82c))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xba1540e815)) (.fork (leaf 0x1d62b45588b) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1da3446684d)) (.fork (leaf 0x1d61bc35863) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x2023c4768e9)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1c23746a89d)) (.fork (leaf 0x15226444809) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x17a2d4568a5)) (.fork (leaf 0x17a2d4598a5) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x17a2d44e83d)) (.fork (leaf 0x1ba1742a84d) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1a625c49883) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1b2354698c5)) (.fork (leaf 0x1021c437851) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1722a452889) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1d636c668cb)) (.fork (leaf 0xe21a433865) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x14227c4d897) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1f61ec3583b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x2023fc4087f)) (.fork (leaf 0x1622bc56891) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1aa33462845)) (.fork (leaf 0xe619431843) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1762744d893) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ee37c6b857)) (.fork (leaf 0xfe1dc39857) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x7e0dc17827)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1be33c6384f)) (.fork (leaf 0xfa1b43584d) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xae12423843) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1c22844e891) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x15a2744888d) (leaf 0x13683c))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x1a233c668cb)) (.fork (leaf 0x1722d454839) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xba16c2a84d) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ea3b472865)) (.fork (leaf 0x1a224446889) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ae354698c3)) (.fork (leaf 0xfe1bc2782f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x6604c)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1d236464889)) (.fork (leaf 0x1ce1bc33863) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1f637c6d85b)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x20238440861)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ca324628c3)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xc758723e))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1f23a473869)) (.fork (leaf 0x1722844c889) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x240280300400420780e018) (leaf 0x1be35c69857)) (.fork (leaf 0xf21d432855) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1d62ec558a3) (leaf 0x160eba572))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1d61ec3584b) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1822844f899) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1c237c6d89f)) (.fork (leaf 0x15623c45883) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 14, 12, 32, 48, 80] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xc217c2b81f) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1aa2d44a893) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xf61dc39853) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x15222414809)) (.fork (leaf 0x15e2b45588b) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d633c6584b)) (.fork (leaf 0x1d21c434865) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1de3ac738af)) (.fork (leaf 0x13e26c4b88f) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x14622c41803) (leaf 0x10de14266))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1ba3544e895)) (.fork (leaf 0x1e22c457891) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ce33c648c7)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xced96242))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1d632c5586b)) (.fork (leaf 0x1b627c4d893) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1f23646b899)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xae15429843) (leaf 0xf61cc1d833)) (.fork (leaf 0x17e2c4578a7) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1a233c668c9)) (.fork (leaf 0xda1942682d) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1f63ac5d87b)) (.fork (leaf 0x16629c51883) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x2023846c8d1)) (.fork (leaf 0x11718d) (leaf 0x13783e))) (.fork (.fork (leaf 0x108159) (leaf 0x1be36c6b8d3)) (.fork (leaf 0x1f62fc5d8b3) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 125 [117, 93, 61] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(bitC h 43 0 3 (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,⟨(up h 93 [95, 89, 125] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ce38c51863)) (.fork (leaf 0x16224447889) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1a233c48851)) (.fork (leaf 0xde1ac2782f) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xd214424809) (leaf 0x5602c)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1b232462889)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x2782f03e04007a0e81a01c) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1ba2844e88d) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1f63746d85b)) (.fork (leaf 0xfe1ec3986b) (leaf 0x106e06262))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xea1cc2a853)) (.fork (leaf 0x1de2fc5788f) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1c634c61883)) (.fork (leaf 0x1021842f85d) (leaf 0x11f80e))) (.fork (.fork (leaf 0x102139) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1b22644b889) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1b235c63857)) (.fork (leaf 0xfa1d439855) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x13e25c0f817)) (.fork (leaf 0x1d62ec578ab) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x19a3144684d)) (.fork (leaf 0x1d61ec35863) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1f23d4728b5)) (.fork (leaf 0x14227c4e891) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x10b12b) (leaf 0x1ba3544e85d)) (.fork (leaf 0x13623445883) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1622bc568ab)) (.fork (leaf 0x1722d452895) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 26, 14, 62, 94] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 5 (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1822fc5789f)) (.fork (leaf 0x10815d) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1ee39c63867)) (.fork (leaf 0x13a2644a893) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1aa3144a855)) (.fork (leaf 0xf61d439863) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x14620c11803)) (.fork (leaf 0x1d22e454889) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1d633c658c3)) (.fork (leaf 0x1d21a433865) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1e23bc758af)) (.fork (leaf 0x14227c4781f) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1021fc3b86f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1e22c4578a9) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1151c5)) (.fork (leaf 0xe619c31823) (leaf 0x121892))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1f23646b8d5)) (.fork (leaf 0xee1cc2b837) (leaf 0x1308b0))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1622b41882d)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xe21b43284d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x15629451883) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1be33c4f85f)) (.fork (leaf 0x15a2744680d) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x1de3ac678cb)) (.fork (leaf 0x17e2f45d89b) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(up h 93 [94, 95, 77] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1822f45a89d)) (.fork (leaf 0xfa1742d81d) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x340580a012223846010) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1b635469853)) (.fork (leaf 0x10a16f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xd613425843) (leaf 0x2102202402803004)) (.fork (leaf 0x1622a453889) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x1d633c668cb)) (.fork (leaf 0x1ce1dc37867) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1da394668ad)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f636c6985b)) (.fork (leaf 0xf61cc2d83b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xf61cc35863)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1aa334648c5)) (.fork (leaf 0xce19431823) (leaf 0x120810))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1de3b47586b)) (.fork (leaf 0x13e2744d88b) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ae34c4b857)) (.fork (leaf 0x10c175) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1422741081d)) (.fork (leaf 0x1622b44682d) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe21b43584d) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1822844e899) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x19a2444688b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1822e45a8a9) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x2023045f8b9)) (.fork (leaf 0xbe16c2781f) (leaf 0x11e80c))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1b235c698c7)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x13a2340e80d)) (.fork (leaf 0x1d62b4558a3) (leaf 0x15ceb2294))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1a23346288d)) (.fork (leaf 0x1d21a432829) (leaf 0x12681c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1de39c678af)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x18628c41803) (leaf 0x1348b8))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1762d4598a3) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ce35c638c3)) (.fork (leaf 0xea1b432845) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x17627c4d81b) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1b235464859)) (.fork (leaf 0x1021e43a859) (leaf 0x103e00260))) (.fork (.fork (leaf 0xb615429843) (leaf 0xda19426845)) (.fork (leaf 0x1622bc4782f) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1a233c66851)) (.fork (leaf 0xe21bc3584f) (leaf 0x129822))) (.fork (.fork (leaf 0x10c147) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1ce394718c3)) (.fork (leaf 0x19e2bc4888f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xb0d5a2b2)) (.fork (leaf 0x1762cc4d83b) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x11a804))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1d639c718a3)) (.fork (leaf 0x12223c46889) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1e234467891)) (.fork (leaf 0xfe1bc3584f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xb212422809) (leaf 0x87)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1d232463889)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x123816))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1e23b4758ad)) (.fork (leaf 0x17a2744d81d) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1f63746d8cb)) (.fork (leaf 0xfa1ec3985b) (leaf 0x105e04406))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1a233c2884f)) (.fork (leaf 0x15e2ac4782f) (leaf 0x16b6cf29c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1c631461883)) (.fork (leaf 0x1be17c2781f) (leaf 0xc4581300))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1d239c72869)) (.fork (leaf 0x1422644b889) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1be3646b857)) (.fork (leaf 0xf21d439855) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1d62bc558a3) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ba3346288d)) (.fork (leaf 0x1d61bc3584b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x2023c4748b1)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ba3546689d)) (.fork (leaf 0x1922a444809) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x16a2cc52895) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 53 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1822fc5d8af)) (.fork (leaf 0xfa1742681d) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1a626c49883) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1aa34c62855)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12c828))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x11620c05803)) (.fork (leaf 0x1722c454889) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1d63346588b)) (.fork (leaf 0xd219c32849) (leaf 0x12589a))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1be2844f897) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1622bc56831) (leaf 0x1766e55c8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1ca35462845)) (.fork (leaf 0xe61ac33863) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1762744d88b) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1c23646b8d5)) (.fork (leaf 0xee1cc33857) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x620bc1682b)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1646c1580))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xda1ac2682d) (leaf 0x1288a0))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1822844e821) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x19a2b44888d) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x1da3ac668cb)) (.fork (leaf 0x1722d44c839) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 56 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xfa1742d84d) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1da39462865)) (.fork (leaf 0x1a228448889) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1b6354698c3)) (.fork (leaf 0x10616f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x72064)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x19e334658c3)) (.fork (leaf 0x1ce19c31847) (leaf 0x124818))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1da3ac5686d)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1b634c6585b)) (.fork (leaf 0xf61cc3583b) (leaf 0x10960b414))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xea1cc32863)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ca334628c3)) (.fork (leaf 0xe619c32863) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1d239c54869)) (.fork (leaf 0x1b22e44c889) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ae34c63857)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x12f82e))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1d62ec5582b) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ea3945a875)) (.fork (leaf 0x1822844f891) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1c237c6789f)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11462126a))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1ba354668c5)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x17e2bc4f83f)) (.fork (leaf 0xbe16c2b81f) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1aa2744c895) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x7a0b40e80d)) (.fork (leaf 0x15e2b45582b) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1d636c6588b)) (.fork (leaf 0x1d21e434865) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1de3ac678af)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x14624c41803) (leaf 0x10e615428))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1be35c4f897)) (.fork (leaf 0x1e22c457831) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ae33c638c3)) (.fork (leaf 0xca18c22825) (leaf 0x122814))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1c23646a859)) (.fork (leaf 0x1021e43b869) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xae15429813) (leaf 0x20230440841)) (.fork (leaf 0x1de2fc588af) (leaf 0x167ec829a))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1e2344678cd)) (.fork (leaf 0xfa1b42682d) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x107147) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1c62cc51883) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x15e27c4888f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x1da3ac728e3)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 52 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1822f45d89d)) (.fork (leaf 0xc21742d84d) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1da3a4728c5)) (.fork (leaf 0x14224446889) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1151d1)) (.fork (leaf 0xfe1bc3382f) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x5b036)) (.fork (leaf 0x1ca2d452825) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1b234464889)) (.fork (leaf 0xde1a433847) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x10613d) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1ba2f44e895) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1be36c6985b)) (.fork (leaf 0xfe1ec3983b) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xf61cc2d853)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x19a324628c3)) (.fork (leaf 0x1021842e851) (leaf 0xc658523e))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1722644a889) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1b235c4b857)) (.fork (leaf 0x1ea1d439865) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x4207c0e81b)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1606b9296))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1da3344684d)) (.fork (leaf 0x1d61ac3182b) (leaf 0x12781e))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1c22844f89d) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x19623445883) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x17e2ec578ab)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(bitC h 39 1 4 (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(bitC h 29 0 2 (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xc217c2d84f) (leaf 0x11d88a))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ce31c53867)) (.fork (leaf 0x16a2744a893) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xf61d439833) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x12222408809)) (.fork (leaf 0x15e2b4558a3) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1b633c6588b)) (.fork (leaf 0xf21a433849) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x17e2844f81f) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1c23746d8cd)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1de33c5788f)) (.fork (leaf 0x1822c457891) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ae324638c3)) (.fork (leaf 0xe61ac31823) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1b62744d81b) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1b235c6a859)) (.fork (leaf 0xfe1dc2b837) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1622bc558a7) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfa1b43284d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1c629451883) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x2023846f8a1)) (.fork (leaf 0x19a2b44680d) (leaf 0x11862926c))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xfa1742a84d) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1a625449883) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1b635c69893)) (.fork (leaf 0x1021c43786d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x2402803004003004)) (.fork (leaf 0x1d22a453889) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1b6334658c3)) (.fork (leaf 0x1ce19c23827) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1da3945686d)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1f61ec3983b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x2023e440879)) (.fork (leaf 0x1622bc568a9) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ca354648c5)) (.fork (leaf 0xd619431843) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1be35c63857)) (.fork (leaf 0xf21dc39837) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xda19416825)) (.fork (leaf 0x1da2b44682d) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1be33c6588f)) (.fork (leaf 0xda1ac3284d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1422744c821) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x19a2744688b) (leaf 0x11562326a))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x1de39c678c7)) (.fork (leaf 0x1822e45a839) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x202304588a1)) (.fork (leaf 0xbe15c2781f) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ae2644b893) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b235c69897)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1d62ec568ab) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1da374688cd)) (.fork (leaf 0x1d61b435863) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1de33c5786f)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ba36c6685d)) (.fork (leaf 0x15224444809) (leaf 0x110619268))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1762d459833) (leaf 0x17d6f32a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ce33c63847)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1f23646a859)) (.fork (leaf 0x1021e434859) (leaf 0x131832))) (.fork (.fork (leaf 0xb615429813) (leaf 0xbe15c27847)) (.fork (leaf 0x15e2ac5388f) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1e2344678c9)) (.fork (leaf 0xe21bc3382f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xa212423809) (leaf 0x2023f460881)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1d6394718c3)) (.fork (leaf 0x19e27c4788b) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xb1d5c2b6)) (leaf 0x1762ac4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 58 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(prev h 0 4 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1b616c2981b) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1d639c718c3)) (.fork (leaf 0x19e2bc4780f) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1c234467851)) (.fork (leaf 0xde1ac3382f) (leaf 0xeadce252))) (.fork (.fork (leaf 0xa212422809) (leaf 0x7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1b232463889)) (.fork (leaf 0x390360680ca18822024) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1ba2744d895) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1f637c6e8db)) (.fork (leaf 0xfa1ec3986b) (leaf 0x105e04262))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xda1ac2684b)) (.fork (leaf 0x17e2bc5582f) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1a631461883)) (.fork (leaf 0xfe17c2781f) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1d239c728a9)) (.fork (leaf 0x13225c4a889) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1be3646b897)) (.fork (leaf 0xf21d439865) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x13a2540e815)) (.fork (leaf 0x1762bc558a3) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1a23344684d)) (.fork (leaf 0x1d61ec3786b) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x2023c4768d1)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x19226444809) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x1da394568a5)) (.fork (leaf 0x1ea2f45a8b3) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 90 [89, 94, 122] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x17a2b44e83d)) (.fork (leaf 0xfa1742a81d) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x16626c49883) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1b235469855)) (.fork (leaf 0x1021c437831) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1d22a452889) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1b63346588b)) (.fork (leaf 0xf21a433865) (leaf 0x12581a))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1161ed)) (.fork (leaf 0x17e2844f897) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x102a03) (leaf 0x133836))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1ca33462845)) (.fork (leaf 0xe619431823) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1b62744d893) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfe1dc39837) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xee19c1b827)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1646c1298))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfa1b43582d) (leaf 0x128820))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1fa3ec758db)) (.fork (leaf 0x14227448821) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1be35c6789f)) (.fork (leaf 0x19a2744888d) (leaf 0x1368bc))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x1ba36c668cb)) (.fork (leaf 0x1f22e45a899) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xba16c2a81d) (leaf 0x11b806))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1da394628a5)) (.fork (leaf 0x16228448889) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1ae35469893)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x6a054)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1ce1dc33863) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1da3ac6686d)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1be36c4d85b)) (.fork (leaf 0xf61cc3585b) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xda1ac32863)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1aa334628c3)) (.fork (leaf 0xd619c32863) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1d239c64869)) (.fork (leaf 0x1b22844c889) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x109121) (leaf 0x1ae34c63897)) (.fork (leaf 0x1ea1d432855) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1d61ec3582b) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1c22844f899) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1c237c6b89f)) (.fork (leaf 0x15626c45883) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x184f02602)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 4 (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(prev h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xbe16c2b84f) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x16a2744c895) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf61cc31853) (leaf 0x12d82a))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x19222424809)) (.fork (leaf 0x1d62bc568ab) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1d636c658c3)) (.fork (leaf 0xf21a432829) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1fe3bc758af)) (.fork (leaf 0x17e27c4b81f) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x18622c41803) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1ea3545a895)) (.fork (leaf 0x1622bc48831) (leaf 0x179eec2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ce35c648c7)) (.fork (leaf 0x105163) (leaf 0xcf597242))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x17627c4d88b) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1c23646a899)) (.fork (leaf 0x106a0b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x17e2c45788f) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1c2344678cd)) (.fork (leaf 0x1da1b43284d) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x101147) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1662ac51883) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x202384688a1)) (.fork (leaf 0x15e2444788b) (leaf 0x1378be))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x1d239c728e3)) (.fork (leaf 0x17e2ec5983b) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 57 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(bitC h 48 0 2 (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xb5563234))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1da39471865)) (.fork (leaf 0x1a224447889) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0xfe1bc3384f) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xd216424809) (leaf 0x5a034)) (.fork (leaf 0x16a2b452825) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1d232462889)) (.fork (leaf 0x1ce1a433863) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x10213d) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x10b127) (leaf 0x1f637c6d8d3)) (.fork (leaf 0xfe1ec3985b) (leaf 0x107607262))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xee1cc2b853)) (.fork (leaf 0x17e2bc4782f) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1021842e859) (leaf 0x11f88e))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1e23a473869)) (.fork (leaf 0x1422644a889) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ee3646b857)) (.fork (leaf 0xea1cc32855) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xee15c1b817)) (.fork (leaf 0x1762bc5582b) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1da3746684d)) (.fork (leaf 0x1d61ac3184b) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1822844f89d) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1ba3344e85d)) (.fork (leaf 0x15623445883) (leaf 0x13583a))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1da3ac568ab)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 5 (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x17e2ec5789f)) (.fork (leaf 0x10915d) (leaf 0x11d80a))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1ee39c53867)) (.fork (leaf 0x16a2644a893) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xf61d439853) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x18620c21803)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1d636c678cb)) (.fork (leaf 0xe21a433849) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1e23bc738af)) (.fork (leaf 0x1be2fc5089f) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1021fc3783f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1622bc54831) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1181c5)) (.fork (leaf 0xe61ac31843) (leaf 0xcd593242))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1d638c5586b)) (.fork (leaf 0x1762744d81b) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1b235c6a899)) (.fork (leaf 0xfe1dc33837) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1622bc1882f)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xe21b42682d) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x16629451883) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x116a2b)) (.fork (leaf 0x19a2744680d) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x1f63ac6d8cb)) (.fork (leaf 0x17e2f45d83b) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(bitC h 45 0 4 (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(bitC h 33 1 5 (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x17a2d45689d)) (.fork (leaf 0xc21742681d) (leaf 0xb956b236))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x12e25449883) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1b635c698c3)) (.fork (leaf 0x10c16f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x610a212422843084)) (.fork (leaf 0x1722a453889) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x19e3346588b)) (.fork (leaf 0x1ce1bc33827) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1da3946686d)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1f61ec3985b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xb215422815) (leaf 0x2023c440871)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1726dd2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ca334648c5)) (.fork (leaf 0xe61ac32863) (leaf 0x120890))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1da3ac7186b)) (.fork (leaf 0x17627c4e89b) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1be35c63897)) (.fork (leaf 0xf21dc39857) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x14227c1081f)) (.fork (leaf 0x1da2b45288d) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1be344678c7)) (.fork (leaf 0xfa1b435865) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1c22844e899) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1be36c6b89f)) (.fork (leaf 0x15a2744688b) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x1be35c678c7)) (.fork (leaf 0x1822e45a899) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 55 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x2023045f8a1)) (.fork (leaf 0xfe17c2b84f) (leaf 0x11e88c))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x16a2744a815) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xda1341680d)) (.fork (leaf 0x1762b45588b) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1a23346284d)) (.fork (leaf 0x1d61bc3686b) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1de39c6786f)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ba36c6689d)) (.fork (leaf 0x13224444809) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1762d459893) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ce35c678c7)) (.fork (leaf 0xea19422825) (leaf 0xd159b244))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1b627c4d81b) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f23646a899)) (.fork (leaf 0x1021e43a839) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xea1942a845)) (.fork (leaf 0x17e2bc558a7) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1c2344678c9)) (.fork (leaf 0xe21bc3582f) (leaf 0x1298a2))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ce394718a3)) (.fork (leaf 0x15e27c4788b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xb155b2b4)) (leaf 0x1f62ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(prev h 0 3 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1b616c2581b) (leaf 0xb4561234))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1d639c71863)) (.fork (leaf 0x14224447889) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1e234467851)) (.fork (leaf 0xfe1bc3582f) (leaf 0x12a824))) (.fork (.fork (leaf 0xb214424809) (leaf 0x4f01e)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1a232462889)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x123896))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1ba2844e895) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1f63746d89b)) (.fork (leaf 0xfa1ec3983b) (leaf 0x106605262))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xb215c2a853)) (.fork (leaf 0x17e2bc5388f) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1a631c61883)) (.fork (leaf 0x10aa13) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1722644b889) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1b235c63897)) (.fork (leaf 0xfa1d439865) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xbe15c0f817)) (.fork (leaf 0x1762bc5588b) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1da3346284d)) (.fork (leaf 0x1d61bc3582b) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x14227c4e899) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x1fa3746a89d)) (.fork (leaf 0x11e23445883) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1de39c578a7)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x180efa2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(inc h 59 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1822fc5d89f)) (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1d239c63867)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1ea35469855)) (.fork (leaf 0xee1d439863) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x12620c09803)) (.fork (leaf 0x1d22c454889) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1b633c658c3)) (.fork (leaf 0xd219c32829) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1be2844f88f) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1021fc3d86f) (leaf 0x10c611266))) (.fork (.fork (leaf 0xea15422815) (leaf 0x1da3345688d)) (.fork (leaf 0x1822c4578a9) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x388390660c818a30842044)) (.fork (leaf 0xe619c31843) (leaf 0x121812))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1b62744d88b) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xee1cc33837) (leaf 0x130830))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1da1b43584d) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1c22844e821) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fe37c6789f)) (.fork (leaf 0x19a2b44e88d) (leaf 0x11762726c))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1be36c678cb)) (.fork (leaf 0x1f22e45a839) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x17a2ec5689d)) (.fork (leaf 0xba16c2681d) (leaf 0xb8569236))) (.fork (.fork (leaf 0x107131) (leaf 0x1ca31452865)) (.fork (leaf 0x1a22c448889) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1b635469893)) (.fork (leaf 0x108a0f) (leaf 0x12b826))) (.fork (.fork (leaf 0xb613425843) (leaf 0x79072)) (.fork (leaf 0x15229c52889) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1b633c668cb)) (.fork (leaf 0x1ce19c31827) (leaf 0x124898))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f636c6989b)) (.fork (leaf 0x1f61ec3986b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xee1cc33863)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ca354628c3)) (.fork (leaf 0xce19431843) (leaf 0xc8589310))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1f63bc768eb)) (.fork (leaf 0x13e2744d893) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ee35c69857)) (.fork (leaf 0x102175) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xf616c1d81b)) (.fork (leaf 0x1da2c45688d) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xe21b435865) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ea3545a875)) (.fork (leaf 0x1c22844f891) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x13a2444688b) (leaf 0x114621440))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x1da394668c5)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(bitC h 23 0 3 (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 61 [57, 53, 125] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x118a2f)) (.fork (leaf 0xfe17c2d84f) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xba1340e80d)) (.fork (leaf 0x1762b4558a3) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1d636c6584b)) (.fork (leaf 0x1d21a432849) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1be27c4781f) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x18624c41803) (leaf 0x134838))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x14227c4e89b)) (.fork (leaf 0x1622b448831) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1ca19431825) (leaf 0x122894))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1021e43a869) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xba15426845)) (.fork (leaf 0x17e2c45782f) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1a233c66891)) (.fork (leaf 0x1da1b42682d) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x109147) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1d639c728e3)) (.fork (leaf 0x19e27c4888f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x1de3ac738e3)) (.fork (leaf 0x1762cc5583b) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xc21742d81d) (leaf 0xb6565234))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1da3a472865)) (.fork (leaf 0x16224446889) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xde19c2782f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x5d03a)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1d234464889)) (.fork (leaf 0x1ce1a433827) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1be36c6585b)) (.fork (leaf 0xfe1ec3583b) (leaf 0x132834))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1b23542c855)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x16eed629e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1aa324628c3)) (.fork (leaf 0x1021842c851) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1b22644a889) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1be35c698c7)) (.fork (leaf 0x1ea1d439855) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1d62bc5582b) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xf61ac2582b) (leaf 0x12789e))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x14227c4e821) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x13623c45883) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1de3ac578ab)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 54 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x17e2ec5783f)) (.fork (leaf 0xc217c2b84f) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1aa2744a893) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xea1cc29833) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1322240c809)) (.fork (leaf 0x1762bc568ab) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1d633c6588b)) (.fork (leaf 0xe21a432849) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1be2844f81f) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1c23746d89d)) (.fork (leaf 0x12622c41803) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x17a2d44e895)) (.fork (leaf 0x1822c457831) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ce324638c3)) (.fork (leaf 0x1c61cc35863) (leaf 0xce595242))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1f63ac5586b)) (.fork (leaf 0x17627c4d893) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1c23646b899)) (.fork (leaf 0xee19c2b837) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xee1cc1b833)) (.fork (leaf 0x17e2c4578ab) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xfa1b43282d) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x15629c51883) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x2023846e8d1)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x17e2ec5989b) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xba1542681d) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x16625c49883) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1b635c69853)) (.fork (leaf 0x1021c437869) (leaf 0xf15db256))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x640a813024043084)) (.fork (leaf 0x1622a452889) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1d6334658c3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xf61ac2d83b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x2023f44087d)) (.fork (leaf 0x1822c4578ad) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ca354668c5)) (.fork (leaf 0xd619431823) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1f63b47586b)) (.fork (leaf 0x13e2744d81b) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ee37c6b897)) (.fork (leaf 0xf21dc2b837) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x15a29416825)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1be33c6388f)) (.fork (leaf 0xda1ac3282d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1822844e891) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1be36c6789f)) (.fork (leaf 0x19a2b44688b) (leaf 0x115623444))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x18e31461883)) (.fork (leaf 0xfe17c2b81f) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1be3646b8c7)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1762b45582b) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1da3446688d)) (.fork (leaf 0x1d61ec3686b) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xc611421803) (leaf 0x2023c4778b1)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1fa3746d89d)) (.fork (leaf 0x19224444809) (leaf 0x110619430))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1ea2e45a8b3) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x19231c62889)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1b23544c859)) (.fork (leaf 0x1021e42c839) (leaf 0x1318b2))) (.fork (.fork (leaf 0xe615429843) (leaf 0xee19c2b847)) (.fork (leaf 0x15e2ac5382f) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1a233c64851)) (.fork (leaf 0xfe1bc35867) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xb212423809) (leaf 0x5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1d6394718a3)) (.fork (leaf 0x19e2bc4788b) (leaf 0x138840))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xb255d2b8)) (leaf 0x3e85f0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 90 [89, 92, 122] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(prev h 0 5 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x112e1ab8e1085fb0bf4698444985fa34ba222c2fd1a5910ae17e8d2a88530bf46944305860a348a213c3051a41108e1828d1e88330c1468e4415860a346a184c3091a09103e1848d02881b0c246804409861233fa1fcc30919f90fde0058cf487e70d0c64f43f1868632721f7c34319350fb61a18c9887870c1c63e4321864231b21e0c32118d50c8e1918c5e86930c8c62e4303989e0d241818c40877f0d2461e42f196060bc20c1cb03030505be57f816e877b267c5f389a2877721ec51743b5960e02ac21e81288767275c4ce43af8e221e5a1d5c79d0e061d9a1cec6d50dae2c8a1c9c85b1482287a041c083057d0e0e1678631122e189a096c12d160d0d66715887d1c590d5e70680011c1d00c65838129006204ba1a9c08d010d00f65888335007a0cf21a2cb090ece2e8c3b2432f98ea31dc185c63b161502b60568b0c861333e416d8cfa860b345c38a8d188603341c5af8d0885ff34cc69a81b183621cd458442fd9a4a0b7c69342fb99ca338c5ac8cb88233333408a8cce8017002c66f8ccd199e050400583310686337c08c8c8f193e32c40058343060e337c08c8ce1198a331c65c8cad193a0d4c646414199462d546524119999e33346428b49190d002e1ab8119068632841988c93065e320c1908c7302820bf417f8301060a0bec0058ff71fea300a005c00b18210bee17d8c1e860b0c246144301860a30da17fc301188d0bf617e8c5682830c2c632411986860cc41838321064632d465b8ca3194a327c6478c91190a321c63f8c6d18be046418182ff187e310461d8c2f028230b208ccc4f1892312c08c834486af0d0c19883071992332c65c83511962327c648835398fa31d45a18c7686a332e46518b5119490d261a48c2b059230b21a4c2ff185d0d163588b068687325416e8c9686630c1c1978c80860f0cc41a1830706060bfc6288c53189630fc6208c3b185e04f4616434386463182198c32118dd0cbe19783230616318a197c32118e10c8e62c800318b50c8663382cf18d10c2e17e830718a90bf618082fd18890c06182830118690c161848305184d0c26184830b1fea3fcc600430b8016303a184c2fb18390c1e17e830318850bf618082fd18650c06182830118490c1618283071fe63fc45ff430780163032182c2fb18350c0e17e82ff18610bf618082fd18450c0618083031fe23fbc5fe43038016302a180c2fb18310bfe17e8c2105fe0c047f68feb17f10c060058c0685ff0bec60a42fd85fa0bfc7f78fed17f50bfe0058c0885fb305c17dcb031825002e57f8c04801300245d0800a85eb00245cf800a85e700245ce800a85d700245cd800a85c300245c8800a800f00245ba800a800b0014599800685bf0014598800685bb0014597800680070014596800680030004595800285b700045948002859f00045938002859300045928002858b2c145808b1e85872c0c57f8b1c85832c045828b1a857f2bfc5818b18857b002c57e800885772be400542b995ea002a15bcadf00150ad6562800a85672b0400542b1957e002a14bc9f100150a564f7800a851b27b4005428b9122001a144c88f000d0a1e4468006850b222c00342839112001a13fc887000d09e6442800684cb220c003425b9102001a12ac8490005093e423800284972114001423d9086000a11dc83d001508be41d800a84531ca400342178e4e001a10ac725000d081e391800683f31c8400341f78e3e001a0fac71d000d07c638d800683df1c6400341dd8e2e001a0ebc6f100050756377800283971bac00141c98caa001a0e3c653000d07063288006836f193c00341ab8c9a001a0d3c64b000d067632480068337191c00341998c8a001a0cbc643000d065631280028327188400141918c3e000a0c7c61d0005063630d8002830f185c00341798c2a001a0b6c613000d0586308800682bf183c003415d8c1a001a0adc60b000d0566304800682af181c00341558c0a001a0a6c5d30005052e2e88002828f173400141418b92000a09ec5c7000504ee00385c5000904c600385c30009048e00385c10009043600385bf0009042e00385bd0009041e00385bb0009041600185b90001040600185b7000103f600185b5000103e600185b3000103de00185b1000103d600185af000103ce2d5800881e315ec00440ef8af20022076c44f001103ae183800481d30c1400240c18606001205fc301000902f617f800481770bf400240b9858a000205bc2c3000102d615f800081670acc00440b183360012057c197000902760ca8004812b0644002408f831e0012044c18d000902160b080008107057c000408182ba000203fc159000101ee0ab800080f305540004077817e001203ac0bd000901ce05c800480e302dc002406f81660012036c0b1000901ae057800480d30214000406781060002032c0810001018e03f800080ab01ec002405380f20012022c077000900f603a8004807701cc002403980e2001201bc06f000900ce0368004806301ac002402f80d20012016c033000100ae0188000805300b4000402780560002012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x29ca38bc71718990fbe1f78cd68de31bc47db47418de23ed239fc3ef19b10cbe1978c788dd71bac64440559622012402a83368e772c3405582a704591ce64698b108e6f39fc1b18e808e6b3b444b68ed281832c4419a80c1066d1cb645b8325133d1ca63d98211058a1c9e00282c28e4b37cc14f8df08e47371c6d28dac8e4339fc47c8e808e3f25d4591433986722c4238ec9b713622c4418983348e372c4419e8b3706711b5e25286d705891c66070859904e91a8655a85f114e5123e2478b168d0314240d284d48bab1ce43a082c0853f0a7c58643f784f609aa1f8c27b04d60f0e1138225057d0d4655884b286871d443a982c086630b242ea43098e9a1d1416043079622226454488d8860b1c043e64301922e24541604133960e04b45a3813285fb2a24500861c82330f5c1e98b20822326845f7899c80170c0438c82fd060a0c8468a830907e20f0c005830706620d0c67a8ce319ee328c1a88111194a33943408c76822331f46488119194a328c6728ce3190a321c08886a1160d046664f8c8d193a32cc662811919b50f0e1e18cad07ee0bec66043f187ee0bec1f88cc519ba002c67b471985fe34fa180cd531aa21c646a083011a851c661908d11084e1124207c2ff1a790c86207871907de337419083f1198d1c6667983ef19ae33346678cf119ca2d6c67143ef8642330c660835106470c0c654432186060f0c657430387de1c6438d832106461c5c181471b865e31ea38cc6eb19151c5e62486031895001e6ff80071c011c2e71c80051c751bfe72388b71c911bd637a8b071e16110478446f59e1227a478546f38de63e0c54d8f808de72c443798f81153a3e0a379cb091f0213dc7c146f19f6218347d746ef9fb20bd47ed43f39fc200247f143f1878632cc1f986eb0662323a1e1c3f10dde0cbc1e146ef8dd63232116c22d16191bb638487cc8dd732140568c868dd3338c67286e30dba0b12373ce791d1a3a3c73f8e811ce62e1473546e59622228c4dd85dd11a1147e58885e71376147a370c2c50dbf0b7416146db8bc21da236cc7110f291b5e42c88d88dab23b447382790bee0b1235ac8fb0d451ace3e98b0a8d631c243e946a392020b12343ca8b14f11a0e38a80ad045919ae583860b0cc3195c32c82c08cab22645448a7886d70dac47c8b108ca712cc16041f79616061c16281f7042a1f3a328c7930c8a061c162464f943e2f64510464d960e06740e386bc8c9724ac58946498f962c2a323c213164119163c781ef0f25190e1b68365058518ee5868235045a028c161823f04722c82315cb1100920db419b462581460b0a311cdb71b721f9c58546219da23b4c1ed897d1625187e5868233045a02540c14237846e2c3230eca75179e29f229dc53b162d186e58386770c3320ac35d4617878a02f41e54615961206bc27281e08c2727f44ff82c08c231d8c584460f83ba07dc3c8460d95aa2c2a305cb070d7e0664304c6c90589138626c84e11641181e20b89b70d3518160bf822c8be322a445782c08bdf033406882be8bb711b423582be8bb32c4c4988bd91265066658386bf03321aea2e9c45d066d17464968b128b9f1b7c3708b228b9b290c51f8a3d14820b1436c86db1645172e7af8a451ec117264bc897f0589171e4d28bbf134d17165038a728b870a842e0c1a1095d14b61b9852c8b7f1b943738b228b7b227416045bb9f7215c47dd45b98e260b022dbc79717521e522daca0514060b022d9c38d070a19742c145b1913e23422d7cd6d1b0516ae39684b28b532eac36245a7926a2c4a268c87b157213422cbc713145d162e7cb82eb1f3116265b6826a89a706742694585853213ca2c1c89713490f6e76883db1da516060998b068aff0dcc29d457d8e6629e22bdcea31d71092e12582c08af33c5c1708f188aef2ad453f45539f7e154a2bac4650a69156e5c4853c8aaf116c29b451b8a363f2a2a9c51b1f91154651f8a3d1645153e45088d08a9b20ac41a84f3161914ce3608ba90d8514c64f486010a2d14be32b86268a5b152c29c452b8e0a0b12294c7b90ded148e3cf87968a431e7c3d18b228a3f2c444688be1119d14764b88b228a373f0c1798fc48a2f145c5834519937613ba286cb070c02143228bc6bb176e1af2286cb071056196c35d44ff8e7a29ea27ec6630d2913ce10e826889df1974276c9df134107e60e081f9058913a63c78bc90f21139e34a8bb70d25138e584876117921d7a26dc87511c5134e14582c489a323945f088e2893f127c58944cf95de228453b44bf8a722c5a25cc85311a112de4dd86690d2912d618a830f057d123618f848c89671c4c3c744b185b61bf439c86f6895f09cc5b8826c89530f641ea82c2894f239c5ee88ea894b23dc47882c48947165411281c304d112864588aaf11c5095612a82c113f5123e2b385348723259c247438f871e0e4415f449f850624c4247c96b0589123618c82be890f1e645e38792890b2c342b480a90459120e56b853c890315a429a447f90ba290450e447d9222244c16044798a6a11d61c58389057d11be586823716c608ca141cb13125a0a0c498437d8a9e1f321bcc37d06f20afa22fc38106fe0afa1d9c90f076511761ad8361058500de1678b07010e022c161803700a604ca22bcfe91ff10d5e1ab8e1888a70d5c70b444f86ae3852226c3571c25) (ReplayFast.packedGroup 6 0x108458947ef937a2c423f4cedf1dc20f6c7628ea71d611f5e58989b10ba11ca67568ec68e4b3ab476047179d0a3a6a003c0071cdd1c3672d8e6e8dff396c73a444b88961bfa385cdbd1ba11bce6de8dd68de3364c6d446ef9b2636ba214c4291b050bfe17f8d5e8dd7351c6af46e185fe356220ccd471ab10f061ac87251d0d0d66003870b1ce1001e1ac83c10832001c711435986b239721e0c5a307821fbc6f445a38ae61fa46e945738ae61f5c6df45738ae61c5c6d545738ae61c346ca457388521bcc6c24429882a10a46b7441585fe10546ad4353859e004c22f835285ff0fe417f8d48806b003c00682c900ba12d401a4087859e0334046821b010d14a61b688ff12120d9437044478f56082439442af8e8627ec16d87130e0214a20c5c2af03150266157809885ef111c17b4153888e054a04bc447012d11ce2b984728493168c12443038606200a1a4c30319a60d243778cea87f30c0c1fc86eb19a9162e2c586f08fff162c3ff47f18fe21ffa426cf5b1ee1212e7ae8f6e90933d6c7b748479e663d22422cf331e8d210e77a844e90833b3c772483f9d9a3b9241ececf1dc520ee7668ee290733a8c75d48379cf63a4241ace7d1d2120be73e8e929047111473343579bba0d5a40bcddf06ad20566da8dc89013362c6cf48079b1a3682005c00b1af520160058d789007334c1fc430390060c0c6554803994e32fa1f9cfcf07e511267e683f2884f3f3c7ea440f9f9a3f52065c0cb1ac50efe0658d608017032c0058d6486430efc6a540cb9006103c224842701960c846894803877e353a400c3bf1a990fce7e883f28a373f0428d46f19f5a1bc23ffcfab0de11d067d387408b173dfc2c547f19efa162a229cf7b08a51bd67bc8452889f3c1c227444d9e0a11322bccf030af21bd478845798af23c7a392ce6d0e170d6472c44459c521112215ce270855108e71284228dff388420c4359800e1bfc3858e1f06b238ba385c70b1c791bfe37f8e4a86af37bc1ab44099bda10221f6cdeb07d9112e6f383c0800f1fbc22580071bca1c946fa4007800e380a3f7cdcf0fd336ec3ebcda70e2f3644386cd810de735ac214cd57082b0bfc6a243f999d20d2217fc6ef05fe10a420a8d0b19ce0fe217fc2ff1a6d1bbe66886eb994e32ea197cc3b065d115e61c832e87e7115c1f986ef1fbd0fce1f98fe688af115c37586ef1fb91bae1f98fe48b17162c7ca86f31f15162e2c58fa088a7114c7c986f31f11114e2c58f9e889f113c37a8f14889f15e4791444d889a1bd4789444d8af23c82222c445089a0d6471b444d8e163912222c6ff1ca510ae215844506b238d2222c70b1c8510ae37f8e508847108c21583591c6510ae3858e4088471bfc72744198832108c1ac8e3088471c2c71f44198dfe39321abc35708321c946fe4419800e382a204c45308121c946fd4409800e38221f6c44f07da1c946fc43ed800e381a1e0c44d07821c946fb43c1800e38121dfc3bf088a032c6878422877f0bfc69d4349869210ac20c84091a190d2617f8d38865f0fb4375832f07820d241df871688831c34585433793d21104583413980722c4409c805302920cdc4db86988d7f2c1c41486bf04761e4223ccb170aca11e23eacb170ad211e238fced11da6188438f47d38002229c43b884a8fa306bc1fb46d9962618d44b9893088b31e7436c416385b611640b481628db72c243d086da8a7f0b3c06180a5010d14b658b83730a9614b45b8853e8f9f14b458b45cf859e02a404345cd947a28fc2e785cc82fb0b6c0da817d02c514be167852e8a6314c458343ab87562c221c6cb17071a12023e5c67d0f760e0a3e4c3cf168e0f223e3c69717621a723dfc99f177a269a3dbcb0b0faa2ecc3e94539962e14fc5b885388a7b14f458b45358a6a2c5a3d1c53f162d1e6e3e88b0a8f331f3c58547698ed22c221d8c3b116251e5e000884a85d70bac56342f385e62b822d2c00511250bd617a85a48f1b24cc5894789925e2c4a0c1c71503050b1e00082c68f0f24c4589478185c227d23bcc8d916211dd646b8b108ee70b6c0b143b987722c4a228c2e108a10ede1db8b128e570b7c3954771859e021a19ac33516211d9e164803486670ccc588430d800a0c32292c2eb0a49079e0f38b0883c30784584407d800601f20f1c1e3161107960f28b088def0b6c37b423184622c32119c233161908d611a8b0c867b0cf4588433b86762c423b2c33716211d8e3b28b088ebf1d7c58447618ece2c223adc76116111cfe4688b108d8b0bd457b46c391aa2c42360c00915f51af63e68b0a825704ac583412982522c1a29bc537162d1aee3608b068c4f0b3c31345ed8d8a2c1a2d6c6bb160d12b63618b0689571af4583440d8d7e2c1a1f7c0090b590c8e25584ad1641013e54c860d14350136027804d162217b458440cb881a032c67682fb19c6339467786cf160e333c6698cbd0646328c0718ca48283328c33d8ca481971cfc1f78ccf199a05041f78ccd0e7e032c1918cbf194e0fb4375832f07820d2438b83bf18722ce461d4141997232f40a083228197328c0658ca48eb30a6c13a41df83be2c2206fc9b50cd20ef206dc0df01b60afa3abc8110c721a623aacd670f4a35a22c7c0090b1e16b2097c12f160d0ebe3ce83ae890f121c32287a105891d4e4b9897b16451d2e5588a7b17ca))) (q (ReplayFast.packedGroup 6 0x1bd2423cb41108d21165a08844889b2cf4226444f967a3bdc2274b9d96823cba5cdcb411e612e4e0bf877285db0bb41e241b990222dc201dc1df007607920dac1b503720afa5c8c27116ae09ca32cc6590e9a24b25c7c1c3038a0afa5c6c7231b1e365a5bfca81150e2c8a5bdcb07021a17d43054b798fca1f841624b75858a22444388a34825b2c1c21e812f025a029c02e82be88a32d242288b2096e72c2413d81af03bd2dc6415874910152b0e43b8ac296db1e245ea878681d30f7c07482c28ed32c243b48bc30c212d9e73f85291d012c6e4da8b1a92032c44020890087cf180455c88e287bf0f7c1f38b2096cb0c5c18e82be8fc72c2c31b87e30c912d8e0d483f696c333943678ce296bf06ec5aec29904e12d6e40d875a84df0a6c063826e96b30cbc55d84150eaa16ba5aac9b50cce267a5a8c7ef082e26925a4c35d06be2c825a3c9d713512d1639b8e731caa397a15ac89511360b02158c2b1056a28da2cdc59b162d2ce65448a7c900b203c585400b957620145a28d5516862ce40054b45877e002a5a1c2051a812d067928a071e4d2aee68384411a11115e55a8f8c865f2aec19785e908ad2aee5848abb065e17ac22b4abb9622115c028832e953f2a7c55d8b10967b3bec2108ef896730c840654675835e140628084d48bbf19d42fd85de966f1d546a14b3585022aac35e403f835a00fa599c97f0c9506560ca81930b59221e0fe88868b87031c2e14b3185820c24597c6750bf60cc2172c2e507aa1f22596c4130815035e06b80d5133d2cae33886750581294e5738a52807f00fc3b348d396220b14469885b05121de2594c30b0c720eda593c6c902c21a6a592c6c90bc627c458fcbaf0d2d2c7636586cd164521965898865163718e42e84b199762169a58acb07058a17dc3054b0f956a18041848650960b140c26a4b039036179c2734b0196122a6438484e293972ad430088e293931ce413f873e85d30ba416344219392272c2108b10939327245894afd80861d9a349c17902c21a4a57dc79d0e221e42559c1f10f211b4e36986d11645065e0cb8ab295f30a8458348599622129442c4af79d3e210675b8ec910812bd6584879d0e060eac5d3876895e7023429f4303832e2bc41814a9385322a4a578c19b038212aa575c79d05892b963cf87928f330c7418b8ac086db0db41994197834e065c25543499d8a3b6a181cb0b0f322f043cd42fb86060bec1a44aab84f62aac5854ae19cbe39ca102cd67040a35a256fced107d63b4a56bc78116452b5679f8f52959b2c1c565c0ab025129c65388762958f359c3d98d688b933b442e48ed2958b06740cb8786839307240d58786836f169c0db85d09587214c3cb4ac18432086c15f4abf9ace1eac6b44abb9c36218c70e4a6b9b6e1f846dc484190821fa44218ef1108a11345354859858a1b5c42c8ba70ee92ade3008b06956719343c343079622217c1834aab8e122c22358c27b16120a043588b0a954f2c1c150812895473b2476f4aa19dbe3bc254fce1b05b2387254ac2a1152706ec1344a5794ba295c3c941a380be068a542c29b09e52a0e3ad815f0ec129c65e0861094d721247988a551e86296e7ab8f6a94ab1fc437a851b0e82103c2a9844894a72acc36045c384f6170a528c87510aa27f43cb4a4d85362c1a525cd971b591b0e39c8bd50d8529262fc8ab511cd134630084d0948f2c442f18739130a05e45d7869a941718b43134a099436081c5114a0184d22d9c13749f596222a2442f89f38e7e05843bc49f18bc61b2434d49ef951227dc4b649ed960e1b1c31f86ba93d7137c34049e99626217c56985d093a7190431344f989f213524e1c9c50bce18e440d8694937b1ccc3a783f7161126ae586856f03021cea4c9cb0701c20a6c094498d962618dc3eb48c191762304511498582f2058434b497d8d7a06ac3594907920e240c59149718d8e18cc34c496d9122234a4b2c9290789255629a80d38ad22c32067c0cf01a60afa16cc86505b22c4a482c9af137e1542351c6a30fc21f9448246a38fba1f943f387e10d462c8a482c9050589254e5538a8114f9253e510889102ba05b43af4943962213940258334926b08c45b08232926708744494931901e1cbc405492f961207845ae81e685ab2c4c16a83d5077124b62ee8330925700f42544929815a02ac2d640c9886a03242054827904e20c42a8490d833210340bc88908ca3238c473825b0ca1177e2ef833092171d2455a8a7292031d945bc833a91f30b7c25448eb962618c456987d691b719dc40886c70c6626ec34c48d98336070435d48d795a6217c50e47d79626217c3eb48d58c6a1b1c34c48d39446288442d88d18e0e0b12142ca21050a286a467c9ad13721542465c9f913f60b0245ec8550f2d22c6407873d10151b5e36b8b10915f2c4c31b879b03921e1a3e9c8530fa522264fc88889127035443048919482290c162488f90aa1f4a446cb0d046a2d2c11b488b8e7a2a2c53f488990ae1f4a0d1c03f01a6068c3b3488782d6079203dc07f00f614d2442cb170ad214d4441c22304420afa440cb110086219a43fc1fd040212a2437c17b0ee521ae2348467057d21a60fe82010585219e58882d709e20cd2430c29904f6068413a484f9612012410081e2837f01040df87668cdf19bc313480390ea1e5a3f7c7ef136e) (q (ReplayFast.packedGroup 6 0x35c46b982051aaa1062515ca2b1e95162606a827b04db16241364c85962626dc3c34bfd86022ff2641c373185e2ff4589496f86121e3a39acedb1dba1cd475e872482b32c242f081588a3b25bc28e4c7d956213a23cecb090f3a1c143b04a55866224b463e476990ba29520acc1590ed1320631a86c70d3531fe7448737179131f60288b1098f709ac5a9827098f32b241794815902a36946d84c778b2a176c29a4539988a152c29c41a78d2e069c34a4c75843a09ba639cab90b552e6e5838ccd02820bea4b2c17902b612b2423c55116462b2450e48458ad22592400c801108d113e22788468847113c42243ed87da108a1dfc3bf1ae92a7e0658d76908f2e6c423444597363d12215c42b153e11147344c658856399262ac42b1cc51136779844c8f63039462a47ad87b62c4c2e487b10f5a1c7a32fc0e30cbe2c1a33dc0e30cf62c1a410c821161519e60718679160d314e0858c52986f040461b4c4f81f203d445a8c188373196c0dc48af915e2c2a237cb0d0ade028c23780770791304e2198337087a31c45834b7b938a3192561c101189d2a761c28c128e63139454e45df8e62177a443c88716110a0613d828115561d82528c10b16f5225644a8ac2937b09ec1408aab0eb5255644f8a5092671d244de47bd8b3224ca337cb170f7a2552318c7bb0c6219ba3e9c9150fa5223e4fc888e837f0c7c0df4353801a0d4a2aac60d0aa91966452865885d3119c17449d3923a274a5b6c8ff0c86242455d438796da2c4a01fc0d1007d086e10d80e5070e173a361c6c31621222648a888895ff1674306853a81270c2c57f80928dd715cc375437186e20f42638c9b50cba268a637c29b046531b62a885cd10321a62635c8b511660b024e4ca91139131a642f8a890e7d319e2f0889098cb18e463147758bc61dd2631c85f15a624da630cef10899317e300878e98bb1ee46284c5b940e14da62ccab10c891d9e02f876698af055434d4c5581ce0afa629c8910e0e2872628c7010ded19662fd8658989f03e44888879186d2c3e58789ca989b2c5c2cc853a961f21d45874c4b8f421e52568cad10d89312614f8a00988f16742cc89a6988b118423182be887310e42054c4381b2037415f4c399002211261acc3518722c8259fc415085216bc1028d548b0313945a485d2825f2c1c0978b3f0b012ee64fb8aaf11152e7676d8579973a3bbc2bc472d86262ee43964935926a2c325d1c69917461a6a575c7a115d5085e10b82c498833394671814316c22c1a615cc2f133e26d46154c3f9156277c4ce4c3d985e0ef44d88c2a95433b24550844c987722ac4d34c399cfe0dac7404c378c26215c3cb4c359d0239fc1b38c338e422c425c2ce7f170a3a02617c919185d30c60888c2f86e62c4a616c8b3068530ae1b98b128b7b228c2de4c29962e14dc5c5853c984f277c473c60111cd19fe33f867d0b69309658389df0b59308e4ef89b51351308658481e71676079260fcc0b058222cc4ce466d8cda329417d8ccf199a2d840638cb907f13076583829b025d0eee55783ba983706a40d682be98332ac460bc30914e530563848a8b1435304e1b98b131232037a608c0eb0585303e6d68dc096b72c242f38b5a981b277c5834bd38cda2f4a5dcc9b11621269e4d38bb913392c6e58d8b129817246c48e82c085d30dfc165830f05d130260e2800d063e01046014c0784e22d3c1344c05912228da299c533160d2ffe40d8bfe98070afc2f7876698030cdc4ef803097ff26ec2f3869697fb26d44cf4605961a15bc3024bfb9b6e2de46dc4b77961209ec0f045d396220ce45bb8764841f2c4426e85d28417082c1078b208837029c3b840c38186031415f40c188362c8202ac0c100aa0b0a5fccef11eae11345f4cb9b1e852a5e05588629027204c54b86c497cf18d41624be58c1212b25e3c67f0cfa0b025a6c129169a04aa5bec87d0f91218e1e58b7d07910b6616c8863162128ce51c8bc714652f8e05583ca97c302ac5834bdd902218e434a4bc3943a2f0c5114bdb8096077a2e9cb110626174a5ecc97905892f5643c879697a726ec4cf4bd18416083c08c4bcf8882078a5e6c0ab02552efe5df80310c2e0b0a5e4ce6b1d123a2c3908e570e192f063bc89f3050e0b124e9c67113a5087e10f8b0c977f2c1c09b80a1025d2b964148ae489af135c27c4bbd962e08742404b2d86de03542198b2c8413359c6b4820904220b0a5dbc43d176302ac1e246098d8e182204ec1df013a07825d6c897174f26ec4d04ba196220b4419e4b838c02103254ecb090e122a743ad4b41905624c22abcb170a96155a59ec65f0d312c66588833317060cea57bc9df0cee267255dc2df058929565898b190f11115e22b8b3d16823a3c7508e8915ed210622b8b3d16822102421c45714a9200659e88428af32cf42bc457395762002225ca9f0895108e54f8422865f2aec19785731bad10ae54f842a90472a7c41143bf95760efa190cabb06410bfe1978abb05fd032e55d80ca86b32aec54f832f06b1001e1978abb153e001a1e0c32f15762a7c1e08e9a8dc30cbc55d86e08b472aec19785a2973f0cbc55d85731ba110a655d832f0851105655d832f08290fe655d832f07f10bee55d832f05f520260058808900f002c40347f188ae1fc22c5c4570b151ffe22b87fe88a7115c22946f588ae) (ReplayFast.packedGroup 6 0x2e8c34d85eb03bd014602886069b0309dc1478270800f001c38b45b393be16ca6bfc16916e51a9e35386090d5631626bec9190cbe26944ef838918862c1a496c8a10e9a24b26bdc6670bba1a525d5c8e9175623b2148c277052209c26bcc857163535de47f82c49aeb243c4eb89a48e830f6c75345538e82154a693c5bb17d626d44878b3e993714145a44543962e150c2ae853c967f19744ed89a48b77243c4ed8c708283349c0a08b3e88af326c2dd845696b3349c0a08b58908316ec42048438b76210a38bcc9b0e2d0cbe0a08d27065d20e664d88388af7326c2bd42ff82820bfa003c1411a4e001a370c1410dc1168e0a08d270b452e7e0a08d27173d10a60a08d27085110560a0841485f7050417d45af9a4e16ba404cd271011002e693800b1b16368228dc5bb0a35154e2dd85529adf326c74f4d6d9a4e36226b5cd271b0d359664d8ea08ebb0dd43ae81de9ac727144f44b4791562d1a2d4c5a90d752dbe4f185fd11c51e8e58b87a316de14da0fcc28303f135863888a43146d357e4da8aed0cd2267a6adc0430069356621083348ee705a43b942079a96192410381dd146d355e4f189ca9aa72bb406f417382e61dca6a8c7111a9628d41038648968f26d45768669168d353e576866910153536583865b13c627b458a4d4b83e208a451a43c19622105c4a143599a4e326c0a083590e2e34ac1e048939582224a5edca8916222a6c5458bdb161135263008d47833219426a2c9df1a7f22ac4d04d3d8c022ad43c946f38de60fb269dc7150f1d34e6584804b1a6934de5c083329a6b2c240b484f103bd34ce5458a7a9a6302bc4464c11960e277c5c1405380ea014c608443b88760fba697c5e5058905d60cc8c1c82cb05d40b287729a5b2c4427883329a572e1473545bb8b762c32403cd271b12201a391cdb30e452e9634c8ba50d391e6e1228b0c83f31af40fc879a90df05a44374d299626243c4da87869a4f35f410f8d7e971b36946d88b8c9a4b2c5c2a5837b0a6d348e58b83850ad233ca2abcb170b260dec2ab4689881a1a241984cf3962e33cc29a4cdd9ece3b147a98edb19b9346e27b8d1a9a4301241b085d2804b0b5c62280250669347e5f48f56915b229c45682c09a3b2c5c22d87cf962e15a43e74d1b89e234522beca910af934665768d178e921d2a68aca411445344e3998a7a9a231c2c22545e996220b0c023820e86eb17a40288b08810f02a41ba80869a1f0a6c6218a009a1b0afc2f784750b9d2f0e5208bc296970f345a583ce9a1736dc1208db8981f09146c78db91b2e303a684c29b01c22802683c29b035e09ec063859504e9294e4f08a529a0b0b046058796994b15a439d4ca382822c1c6668b6108290fe61fc8141994632940a080e3160d340e6cc8dad17e5340630089e311dd33fe5008b088aff15a42bf4cfd8ad20dcc29c4cfb93be23ba654c0ab195133e662a8e7699ef2c4c4e286390c95229644f88a5058133d65448a2299e72e5429d4cf18f721eec1604bef9626192c5f7878887f30fe417d8b61199d228e58989b10b4d177e45185de99df1ec42198cc094f729ec5f58a7897632ac44fb8a7882fb21ac0be46f78ea21bda51bca3517be28da55dc69b0d322e8c028882103bd25e61f28979157524b62ff892c8adf15bc5d8492d8cce24b2676c2ef0ade2eda675ce7f0c863a02674ce8d0dce39fc7408cb71cbe23fc5fd8ce787da37046ea4ce19cfe2db47404033961201240f08045006604aa66cc37319b1337e040822c99bb15e479f4cdb965630fa5c3c3c5170e0f1a66cc4a905ca0f2c05082c298ff11040ef4937936a24da54fc6ff18fd01ce1d88073077124de31c893682c705fc0b143ed953e0fb2225ca9f0895102654f8408902f2a7c40b4357953e0d5a1acca9f06b1001e54f800687832a7c1e04c238cba308a1dbcb13058612a416883b699af19744dd89a899ab1c1c3044cd38c0a08645864ca181460f2255dcabb05852a6e54d8ca1162133465bc888c99972abc53e4cc987960f2419b887d11d9331e047808903c9331614c8268998715142a48c8c983b277c32842f58a920bd25a7c595169d305e58380ab18390dde55a8c1680cf0ddc48c8b1280cb0194033822c80df0f3c03783c4998310441b7840a997f27142f38694997b2c240258b728daf196c408880a8d872c4425286d70bca1b0a264c53b099212fa625c5f918952d7e5bc8b0a969f2d7c5a78a92997718044158644996f39fc4848e8097e7370c6c786f0842f2a0c10b8760946322b42ff88e2945f28bc5f98a308b8f26c444b85c6996b208463d4cb38bf21e843c94be797ce2c4a658caeb0e120d1204acb0d053608cc04a822c995f19042d64cad90420a7c1384be797ce127a3b4cb1312ce1da2655c89110e628e2654c29b045910964eb8582813f027c09740c1884a0302653ca4d14010ece45583b2994313dc5458b08993f02ac21a83c4993b2c5c6148b0b0c1a152c58d4a9f9bc620846f040cb953e032c5b58d5c8197032c6ba4b6b9ace35a45b58d5499373a5c74a837712322c4a64cc66512590e0e3318382992f1c2442f8a1994322fcc50d4c9594862c4c4488635093d324e5f589a2992322844fb8ab1151229fa061c0c306a5323e50e8bd71441323610181ff1641322e53e8bcb14e532261e18c450ee5321e6a186eb1612)))) (q (q (ReplayFast.packedGroup 6 0x2c1c055829b18f62a1468782331042038c23186990d2a2b4c64e815d05062de450b86489ba71c1c3274bc78b3208745e34d359a6a2f2265acae715c62fac58b859d1b1e2c3410e8b1116163af45848abd1e6a2b4c68a8841009609ec60383f718f60a7c14c867b160e368c3f784a094d736946e08bf31c1a2fea420c5cb1dce395c6a183210196201c6b68d9b102a37341ab8823162e2c3410e85691f4636947a58f73197218e44da8cb514d637541f68e5f0dce39e46b2882f107221046b78dd3160e32a463d8a850e2a208407186990d2a26942e6815d146a2fec4708e151cd639ca535cda51a862c246e08bf314d61ba40a04cb5999e333465a8ddc9c5b38b4331814d0b6a22ac1848d8c9c5b26d41de4e2b88961c2c122cdb71b722fec12282410e4d38a66db8db9048a090422e4e2791562fd2712caed1c4722ac5fa4e21888a3d5a6d9c433062236ca70fc27704e938766228d24953f2c4442084571ade39fc7408a9f11fe0d9422582dd1bd21c2a70dc21d0afd28464fb8a1114f538664da8a73133e2d5433185b49c2f2afc5b34e159a862c2454f8e150896048c098870b0dd205043784e159622350c5848a9f1d12112c73f8e810e162db43788c41028135de73f8e81196e35da709c3091c2321dc1f34e0f936a374a706cac70b5d2a7e72b8a9f1621382e30485329bbb19746ee89a49b3f367c34a4e0990fa2e1a5e4c5ef07ed2e166b78b85179119b664383f90cda24cc65c4e079ce62dda144c9b11142267a13cc28904f1381614982729c0737642044e01930e065a4bcc3eb12f13616588804b1b0937fe04e845c85db159415f847505d935c66b88d6a86830d0419a4bf594ee2fd45394dfd8d9225e46424dfb957e1ba26fcc1a902c537de1ad8ba09beb111c6b44b779d1235ba486c04b16ed1d0615383b486830d04199439d873a22421a7c347069e1c6a307c4190b5d12864558b0713be2af43008c1103321d041a784a1184e3074438890d02f2297430747418c0222ac4ef8abd06760cd41a387411536309c44888ff0c1f193c30782c48e7f0134025873e9be7198c5fe4471817211c2186c35b061937c60bd873a9bdf16bc6cc4ded8c2e0f14178c87d05e1284650a8a110ba137ae4158c5e9bd316bc3784de7895218926f2ced11da62b7c4bc4d3b9cc239ca4bcc97f12f1194e1848652846334ec1184de39d1235bc758403b80760b0a6f0c85f19e9377e4488a349bbb1abc34c4dd7816e0f1216ecd671ad2082416e87aa9ba719746d14dd18e9e0c2463d86631b462c1a6e7cec5173918961e783cb05c618926e5cdd507d9372617383c49b8f2c4402483610671371605580949b7f2a6c53d433b86762c42163c2e7058d2ce64fb8b3896770fec19a433b867a2cec19d45a38b46112a6dec0ad0a65296e4248be914b6210a6d4c9f70ca9351e503865499032c4432e89b5080e0fec1ff8335067a01bc1ba8c8116d92f1e58388ab13be272c43e8601070a1974138826b053e0ffc4228b0c92133d7c5228f60912b2f1c1d947419212292239ac29f1a8d06fe7598ec50e6a1d0476d40c580b603140df470f9406225237cc85f151236a237bc6f90e1e1bda437c22110dd36ee56989ee9b6b2b6451c4db3870a105c06a840a969b02ac5a64db1936222844d44631858219043184daf90be2a245698a1a995f0b6c587cb07161e18044f18cae9b57035433d8da29b531c1c5124da78e1a1c5a429c85317a9364606a80c70cf630fc5834d87903a1b126c2cb11082e0cd26a9c85d1449320e2f88b6e8ddb2c2c56986ec8f3736dc3cd8db889631c4c2584c738c0231ca5c4cca916191f1e2f086c90f8d2d4e1c2841701911e76584873315161e72243c3af058a17d424348df90e223fc47247b384fe192a240c3850901184642f864a898f2b6459144c5870a320a261c9f71115130658487a10bc21842145cad310ba0a2c49b44bb8982130c58684bb12322ef225dc4c3098e364458b84bb161a18144da8d531b461312302c6690cba13165428b06897713042618b0d097624645de44bb961a197c58b8d91136a130425d84c5098e130c55e8da71aa60ef44558a6f14d2269406e821d16a6031c63d80ab0ad230a45de8ca90faa2084585860d171205ec302863913ce0a0c2ec8d850d2a2c440e38d8702ba237c3d982c48dc335543704da78cbe36444da8b071b4722ac6d0c9df1349367e0ae8698860b18e456983049b2b26d434a4d91962e0e145868d91162e08726c8cb0d0982130c29a8569162d1b863708d909ac70e4431a85d89007215c40149e78c72358a489c79b0585014619e833900a22c42297c641122614ba145c28b144527564f389d50aa1364e544889914fd36462d78b37028127964f286c0968f243c5a34c79821a2c5262ccc7916fd1ece58587070e2231643ca829f042a1ecc1384d1590ba34526c6c85710ee1e5a5d5c76917cd2cce31a8b3284f309e45d54d8b9616042c09d8645053e09c466887b3904219223d5c7ab0f660b126c2cd85174a2c42528c60914a217d45dacbb50bd92c3e2f88b0e9b1336dc6e04d879b0a1a540e3815d058a22443888a3482db055c0b68792959710d45654c239156308a559c60f0c9208545594d858f8e0dd46ac4b0f8c02278c0cc8b0e9ab32e946ac86989b07207c40c8b2283930a0c0e482c48c0f) (q (ReplayFast.packedGroup 6 0x2c1c1d68599161a11fe10e8d08875b2c5c55e8051160e0d064da8ad313ee2c342b4821d19521c5451b8913126e215c5068a7b0612198c1a08371992626921a0c96112ba28ba0e5cb1700a22c2469383850b322c342b4806f177a0874684853b00a22c342b48d270b320e1431c8ad30a5e072c21988ab1089072e55e805113ee3584584834113ee01446938b1107420eb410d884308220b6c0e58b6508fe102c304865d13b61ec429980b7015a0dc2421c8d1020221ba1a0c7690c12276c1a081d7122634a21a0c3410202210a1a0c6610a6625343208c85068125163208532922725244a58a2e91a32c440288d2708222c2433083410c8222ac4228311067626d44ed8363135214cc5738ae30c1217344b3887310ba1692422c87b1aad14be55e805113ee35845698d270c722c44584852f108a26dc2088c851756210c4a689451292252c3648a2f0a661c4c33048458c7214bc422810510dd21164fb8309108a0d02437cc6b158521163898c5086830c2455e8661058217ec6358bb114aa2a6c1a0887b16dd210e0828c6b15850d261a4844c9083321c6b548079d1635ba3dec5991b651d0660d87588e6b06b43ea4717961209ec0d48d388cfb19f463545599cbe381a077c0ef164101460288b16813302642ac4531815a14c2387cb6d06751c2e4ef89ca8dcf0f14056865d1849126e2d78005181e08220a4cce50292338a0cbc197130e0662028c051161a126c2488599070a2ef224dcb0d043a014424d85651952383c58346a3983631ea336c0fd1be5145606e8d5a829b082c1614051962e14545768b0d00a21454336814d070a345c5038bbc8cdb053458b85988a2b2c24028814d0a2a19b4586827b01aa09b43a788a108e119b62cc8b168a2b053428a8a07162e0e142cc8bbd1619145628a8d1900a1166e544859a8a2b014455e84a116121d3c0a680510a2a2c1c0708b170b322a14586459b8c72271442f8ad316f6288c51e85cd174a1a6c40c85e30ea636ea28ac65d161627145928c230b36264458b8385161a15a410e806f1a1236ec28a8b7b0c4706742994513963a2e920a6c051029a2bb4144867f1a2d05360288abd0942053458b859d161a01445718ae714ba299c28945898e822c1a22bc21d1a1e05ec22b45159b76071c5bd4513962e0874584874f1362144c13d8c7507ee36ac5834513962e08742b489b1161618e42898cf306e627a2289c639043a26c442f8ad3144617343878dd1061220843318ba489432a244fb8a7a88e717fc2da447195122ec222bc0d901ba310c0b48c88829b01444508abd05121c3c70c88a1029a1d146f98308869f2d34583427990e209e451c43479b6e1a8c6dc4241809234b20dfcdb71b720904489419f948221c451c415d964e0b120a3c19f10dd038e468864e80a3014455e80e31c4903ce0a38cf081c71d24028406f962e08742cc8cf280a32c5c5868b1116122af410e815d01c60e142cc8d23177a281c02885890f7a03546d981a9140203cc455851314f2145454d847308e23612028ce571b9a350c19080cb1ada363c6cd8b09161a038c58b821d0b3234245cd8c871ad62e346ec840918aa348c2e58385177a281c79a8ccd160e15a4626860d02ba201c40a835710463e8c6d28f4b16163af455e8f73197218e45b081411a0637541f68e5f0dce39e46b2882f107222ac61189df14f626d432e8ae315ce2a6c54081bf0c1a2c44219831106aa0d1c6e3806f1696014419d83a11bf906fe73581bf10422f1c0d0860107ce309c43e8c810e6a28020dfce731b1e350c5848cb916c205043788b0b0c72395c34c89710d962c7438f862310761c2c70a844b1ade1c3475b8ec91dbe108c42488431ed63d5c5f4844d037e1c5c6bb87070fbe1922071c0e302ba2c5c586821d0ad22c2c55e8639136a0d3c2ce8cf306e628421a7c15d157a22ac70c426f80860ce2071cee702ba395c6a183210196201c6b68d8f1b3620546e6835710462c5c586821d1f4636947a58b0b1d7a2c2455e8f731e6a27dc2e58a7b1536038c13d866d0b3a2fac1378b071736321c6b58b8d1b2e37646d6840918aa277c1a78e6b1cee20bc6748d65107212840d08d5507ce10644388a6b1baa0fb472f8e7308ae211454f40e382ba2af44fb8a7b150e3cd472b8d430642032c6b68d8f1b36373458b8b0d043a15a46d28b0b1d7a2c2465c89b507f2321c6b58b8d1b2e37646d6840918aa285c2ce8beb15ce383c5838ca901560a6c38a8a0101c6036406e89a5066e0a2c42081a918361f546be8dd6942f2af44558bf4908b32dc5fd44a184f609bc58389df17d62c4402589f704e20fdc14f82990cf62d44250466d957a389a145c13b021a04c45ba415d962e2c3410e856916162c243a7815d070a16642c48cf3177a34245038b070c7226d432e8c2315c62b9c52e828b0cda08742cc8d09160e277c1c28b1108660c441aa834706760fec500829f0c022112336cbc710421a6430485cd1ba50576584874f162e2c3410e8dcd0ad2369472b8b111a860c840658d6d1b1e366c716859d14ba299c3368d6b171a365c6ec8dad0812315465a8cf307120574025827b1a69057658b8b0d043a15a4716859d16121d3c52e8a671b4a363c3368d6b1b2e36b472b8dcd1a860c840658d6d1b362e346ec840918aa32d4679838906e62c2c31c89b51c1e) (ReplayFast.packedGroup 6 0x1d5430745378b3a14da2cbca051562165a6e8c9f71ba10906588836104812f5642a8bd49bb326ec5924d01957234026ebc87d10f60f226bfcab9145d2e866d08dca900b0cdc4eb83ca89b7275c26d46bd9dba15e201cc30b100a1af2017c039005e04aa1f4cb1106b6277c08889a116261fbc5d0414d87d20532061c0770585029e05380c29adb35b458b4bf78ad22eda2a7cb1110be2c44544854e899f16742678a7597ee29d226fcb0909be35fa6eac82104f61a526e9c74f1ba32ac453d4dc18bde28041138c0880eb01d403583ca8b8309ec2e04767857e12d40da8766974f22845d34c0984f630226d9c7150459028600f8019014212a41e54db18c7226d434c4dab93ae22ac43d88e2927f2c4c4da890f1a5224fc1b84d33836234ca4e5c65d139536861fc85731aba35c45064af596121cbc57a4d8d8bce2a643b54d89960e22441ce85f708191dd647b877494a33694528463d93c618fc4b146278c7a189a475cb13122e23aa104c2090eaa2c2239dcb0d02ee1cea6c2c45d0ba535f61e5833711c535ce3d88ac1198935be43d89e311c519d6272867481f3229407c82c09adb159c25f4cbf8c5e32fa2e3c90f0b8d35ae5858d6b0f721eec5768ab1098535ae585880f0c721bb26b2ccd10c91356e541852a978721745e14d57815234d2382ca8b13ee1c126a7c57b1075351e56c8b1c8e0b1c14521864e97772b4c5dd47b790ae305210acb0b0e061d8410a87b6992f18e4376452b9122288468a852a842f085c5104bbb9532325a261cc6b098518c62068199073912ae2568bbb095508e611c8b4888fb11f43184bb995da22ac5dc439d947a28fc1ce45618ac210ea69cc0a910c534d65868567030208b2340c4e50d0104de37587551ae1027e5838137013d3486219840a9a3302dc17844099b82102267bca0714e519962f186c90d2d12663328498990327146404bed97da33da68bce8d1071014625d80509a1b1c8472b490d921a2c22683c22701b22802640cd7b06012d4e18d8b52984b351c29a426f96220c541374ab79d6230d45bb4531956e3092110c0c70441109e1b783a1079e1f2429883c887e7109c1f94a49949217e46404d039022353a677caed0cee244a674c56908ea150266bc9b50c0a35d2664c9b518191296583882b112e2c1c33b89df184e18042524cb78c1a1e8a1f6c38507d913464f184d0996b21ec4f183e6995336941974ca58c02066264cc5ff1931327643e887b193d169e43e8949079d0fb621a8be2836f06dc5e085a687cb042c1f6414d87ca0532226cedb0899324e3d88584901b203434c4175960e20ac4ef8174868320ac1a04c8998ca39da29fc2230a7d321e23685db083711d420d4c83859e176a2dfcce50b7e338a640c1870f292f8e2b48be2844319ec1104a1b8e02286a606c65d1b41112633d8c43044330344d240ef961a15a41108df081db03b407743c196220c6c1e0440f881e112263bcc430eb1126e24d8d888f5305b416247a78f4e1ea45914499938a17745ee44918932124429a4b97972e14da21cc31108710c1658587b910220c12401c9fd1005314e17d841898a33a345cf43eb870a0faa1c7c38f091d2fce052877097672b4c5d54b5d83422d721f5c5650a690f865bb8807196e1c345fd8d10829b0fac1f0814c94d70dcc08c83ca8b8f275c2e348a39d963b7a106cd67041a35a23c6c9b111462ecc3c6449b9b4a2c34535849b17e530ee5bc86488a1b02b42864c378246041c5f34c0f9bea359a604cc1b095d2f1e7af8a451ec11eae6b387ab1ad12ed6383872a82fb0894009817c8187004c00a80c28cdb03d433646f7940a1ee437b48178022003c604442b902e10aa1abc3570855208e40b88228a370d5c41144278a36109a207c51b081d20e66b288389763359475b4b9f9aca3ad21dfc3bf1ad9032e0658d6c8813376c2044b9b9ae635aa2b8c5711619115e22b8a84804b00945884741818e1d025b7c31119dd2db65608d0c96cb387458b49b7936e2c5a2d9c9bb0b652d464318cc88a7314e458b4b4d98ee2c5a598cc6b16612cee4fc8d8c9007244440146058cf6181256ecd2116212b0e6528b0c8ebb087468344f789ee1d722bfc57f162d294e0918c5281f303e461b414788c6051a4f3c9e71625210e4198a5282df11040b74515835a1452225c843089512960cc84a4957b31144db474184f61d0254fc5f508192a362e687810aa118d62e688910c6a2e920e5caed051101460288b4703950ece57683b286db01241b64a67946e28e456e868294a32e7c2254a1795da22ac5394a11845a01b411a4a0d9b4a340a1f6cb07021a2942197c32f07d927a610e829b0e31272e4ed8370936f152c22f87a2930f21ec6414967880e2cea4b0c6630cce0b020a5c14b058125762a58c28926f275c61d491393b636c2468cb070c122ed4305459b938a2a342cd486f988a1e8a2d7c5af0ddd211614d821d1401210e6c78b9e8b37207c56843418bf61e3a0e5c1cb00a20d04584859b162e0e142cc8a07177a2c321a0c051157a0d022cdc59b10862c322cdcb170b3611fc586459b960e2c5c2cc88a113b6197466b8ae715c62c3410e8d230b362c2a421cb170b32228406a821d126611c223fc59908fd14be4ed8b2b06e10d065858b171a4e2c1c1a041cb83962c2a1d6c8ab1089072e58b8b090396))) (q (q (ReplayFast.packedGroup 6 0xc2c1d88527045a08cc66380c2941b132c45b8a0715da221a034c6c70d922c7456489ee804b2c4c58882d7172a0094034806380c60ec2497cab11ac1037e06f892f162e281c3fb845b155e285a497c92f160e037406f80d9188a2c5a502caed140e221a497caed03722c2a05cc0b900560afa43fcb0909e221fc58448878e922ac4539487f910e21fc2548049125d05d630081748973271425c495d95321c245ad486792ba2c5a179c7e705e5140626e85008f9722845e940df962e037c589826704be1aac586471982ee34c2379cb11083e012c43346ab8a960dcc355450989ba142426a46ab8ad2150234bc33d08421a5a352ca4d1ab11a5e588833906ea1c6c34b44ed912e13b206fc0df161912c626e84bb09a90cbe2f3875a81bf097c1318b1704b2094c1978b070e32099c576838d01bd0cbe1338b0d065e097c691431d95760c74588432f961a29141338aed136a097c33c838d18e21efc45a88b3065e2bb412f8267071a31c44da86790d561d5c585432f961620446d88cf110161a943e58c2c826f1ee450284b0800b05046c786f107f204dc5068b0b0de60cbc3cd8bfb000a082271bc5dd18d132ee3dd8c6a948b03540638b0702e72bb44558e0c82cf059c0b944898a960b5c5228488967b18e459e4331916a0cc23d4ccbb0f5107c605680ab160e20ac33b853083bb07740f842b585820ad431444479ad2359c6db8db90f361f942234bd7962213941898adc8e732f5c39c41f183e21aca71ac199081a05e41624d579aae2c32120cb1105ae09020bdcb0d02f62b0a719cd2b16ed22a67398b7711523a0270cc79b1c3138c65848b110086244c02a81e09c5f25dc16242cd86e612a41e842c7859a0b1a2bac5650ae906ce0d9831f15f9127624e8f4a9c5b15c46794e279612179c5804e1997f62c340018d0b0585374e4fb8c149a5f2c246978a708ab7280c2ad4da1962e15c429e821d1619364e6d085d51b2622d453a4da1940622cc53e4d938baa16d453d4d6d8b1a15826adc733156229ea0cfcaaf033d29c6584873315d629c26a0cb090e122a2c66f85d5042d1dce14d834e844b08943b9477198161d1a04dc08b01361dc22c7c43f0b1d344e27d8507164102ee05d852482d707f40b581e899ff2bb448547a386f6164c3d14cdf8e122a2c1424c99962e152c22a8d6c8aef22ac2bb4c8595160a0261bcc1b07ed06d60da858497ab35ac3038b0891ff2abc53948a996ee0f8447f8e7e8af315e41ed8eda900722a44014b97962e2e5c29d4ba18e9237425b4c7331ba12d661828300961f15c42b28a2e960b35ac58446e1962619a44da88110c721b843ab44b38c022ae42594a7990fa21ec5a54a4d8d3a2e944fcc375162118962b4862493270694582460f87f2183a0a0cb5902822c224c3cc8505b20cd2489cb0900860272488cb070cba276c29948bd8c0618045268128910b2084408826a90a710d466043bf877e359c06583211a8635045b48d6882a32c1c36781509083356c58444c395da130a197c32f085310a46d0480d88522e8210ac21516111f5e48789128df32b4c37c4799820a386207ac0f5130d1e3622d8a07156215f23bacab51a251d1e4fc8bd48dcf1dd45884681835e374a314c7471931181e189868087d70fac58b422181aa08822e2c131186d156e48888528a7f2c5c2ad853489570e0429f432789562c1a0d1c327034505f6007817c826f04dc4204407843a3602202c01d0032082200fc023003e0822200c7330d0d0ff614f822c805b02a40168770865b19dc46d8dd913dd0cae365880c863b1a644108606862f2abc6c942fd89522d2a10dc78d162500b61cf83ca805300a4196840508020cac2658884805300a45888311156a0c5c18e83fd080a100420388b70f322c5c5de8569140e086c14f829b05322c1c385860113be21f417e86010e8a1d3c3a4865d00590bf62e28c1d1336066210dcab504361d3c3a48268843729e450b8a8b19fd00b670a8269198a0a7c58786e68053101420088b700522ef417e4029805218a410d84050802101c45b899b13122c5c5de8569043a2bfc037802d04da208423889330cca2c2c041c97113dd00b605c802d010500a6314821b07fa10142008407160e02ac4c98029162e2ef454280b9010518a6202840119be2ef210dc015002600342028ac10faa281c10d887d059e00540068405080222dc3148999151222f41848ab514f5086e10d830b002a003456080a907fa10142008b170c5215a44cc8aff07a231341cf87d699bf2bb445b8a07121518a645b888505f9189e31486268dc3367c0fc4085810a337a307c6e10c1d14ae545852a9c4b1f143e08ba49c332c242ea8a911c31052e0ea814a9c3b0b641d84cab826204345588caa8ce72c1c30482c50c7e12b230ccb070bf619cc30c4e198dfa2d6a70ac29b158209a24c3caaf130d383e27285d299df243c6774c8b955e27dc6454e0d8cee29de4ef811094eb29d453b4e0795162a24584804b16210f0e1e18c43152914fe046853e82572c1c21e812a83f70afc0da805f03f537f658b838500dd0996132828711c937d645b8c0c9be7247449b4df1955e22ac6454ddd802e004423a856907891e8e30687a2993f0cdc21a89a087db2c1c0708435070a2c3414d8c9f07da02ac01880bd012a0b0a6edca890c39183e6aa8b091a82) (ReplayFast.packedGroup 6 0x2f5c58887490e72251c56e46658e922ac453f4479938a217c46a866514120b12233c01700222c5c233847895771d245768c90946321e4682483590f62ae451842f584fa161c27a82f4905f20bc41a8d2b1ced2aa62b28cd8953f2e0c5834a2390f6340250fc373185e279a50bc9df10ee22b447148f7857e11d46e442e7887a02ac1738ddc88330fe420c485b96260c044f3473995621d246df46e790b6290427b449b8936372a2f1c6e711ee178c39c425b8e162ad412d8c26941735746b84a059b8a2c32240c5930901148e4148522819300a4064430d8046007418649c9843a2d72118c9350461257e1c28c9c879f0f3c1e4833712522c320cdc19b038214ca4a1c28f053a2c82495ca071779220e58b85931106120248fcb110bce27223eccb170aca1154296450186261402057c6ff015d08a638382290fbe1f645bf8a2090db13ac199485190da214468248b3936a35d2443cab51c451f2e0248bd100f91ed632f87cb17e22e9a33cc8a105e50f864508dda84c7246c18440b1951202c212cc91d061102be71983e080ef2c5c10e877080db01b403b83ca807b00f44fb8aed1156221a01ecb17007a21f4061826304be096433c8253116611ac2368c430f622c1c415874915622bb4648822f162202bc5838601033102be586856902e621c45dc8c1103e21ea4589822d079207b405747af9ace35a43d787b5164522ce133825f1166079458648b38cf22bb44598b1311560442459c25f04ce189c586488d956a317a445c42f07a62d2a17ec36f05f91856024807c89ff041c27f40af9612139430a80af009212a2413c2cb12851b7e5768d3e8d3f26d431c869e876f2c4c2548ca1076d1b4657684c880cf2c5c1f587eb0aca2c4c29a89b500ce0dc201dc0af007513fe0858c78815f02bc663888c87fb047c5c3403d92be030c133826304be19e41298b1709fe2c5c4af8a07007a0ff45208a3308ca283458544ff960e038406e80d90bb61b4438a80810172310c23a80b5016e2ac4587853b0f922c2c38a8aed174e281c27f84c90ea2317227fca0715da13fc58983951416331c49546d189262c5a264c111136a22d4180837089272c342b48b8887fb0ff4264803d12be281c12f82590cf22ac45198a3b09261c446d98b89123d0ff62648b1704be096433c8a430c122c342b48b891b7a08b2069c0d307f9132601e895f0e2a125c5588a2e845f019c1b986d0807b00f40738b1712be03942ed8a07141a2c2a01ec95f140e285c576803d116622d4502403d962e257c236846b188619e4576822f174e15c4061826304be096412989a1022230c43f789bf135e13245858ab108ca12f42658b0d140e19e44458a1f1022290c5208609104e2c245898b110d7602b4116803d198e0b441cc8b510c561b7c58a4a1f946a1c54032822d0bb6028c7184a1796162836576888703720abc65d4a0b95362e82502cb0b19e206e2117c0d1162e257c0668a070bb608ba4d1c8a116711b466388b1289ff2a2c27f42bd857a1b441ce46318c622c1a4c0cadd1bcd0c3625482d106190ff620684ad015a0ff24afc2670cf22c5c476838506e62c4c03389b506e1256e4d78370928f22dc1898bf48aeb15d458b491f815a382a476cbbd161923465898b0b16b21b823f5cb170aca14fa317cb0711220e7454f4627962e2ef45c5853e8a1b27dc44882c510b633d21d9c2d90d4907962408b168163381c54d8627162102be05780b103c9030e12f826701860ecc5868b170ad214fa1d9cb13136a243c1d9891f16262c3431780c304ce097c6938d5f160e31ac06e82db0fa90ece4768b130cf20ecc086850d0cf203540708d9f160e1fac3648c5711a1247e58680c3162e099c12f848091db2c4c286890f136a2eac5698b0a90632a6c2728a7a905b2bb449b432f865e2c22412c15b11d91fde55884c28a1b143458646279a6e189a1a0c7110681143628689f71049143612f826701861fdc58b85670186099c12f825901ce03841c78b0702fe278c286822c904b2abc6b047f795da24dc48f848e8ee32c5c2b3853e871f0e3c58b4689858216f43b846838a220fba313ca9b1c0e0cd2293caa9150229ea117c8ab19fd030e5858a0701861fec3dc87bb045e31ac44344f794462f1450f42f393422fc44cf422f8cf2030c3fd87f30fee1ee43dd8b1708da11ac3d88c43045d08de384876a845f2c1c4ed8c1f18d617ec34489a0818720445038679162e149c06189db17e22c1c06380dd01b2176c50289810c4e0abc63540c3962e1d242938d0309ee030c503825f04b219e41178aed037108be58380dd01b2176c4128aed1a0608bc38a882d189e2ac41578ba1161a307c6058a871416268c2e680ad0d0626bc53382370ae22dfc4a38ac905e520964168ab1174228dc54385cc8c4f18b450586271b3e257c4ad88911465149e576846908ce310c0dc8b0689ef1d24061867915da20c45d38b1101be2c5c2938b0701b203742ed80c7141a2044503826304a6340c412882d189e221c1578ba118d6302c54d8a8b150e2a0431689a30d4a2c2434e89af05b2285c27b4a45981624da50bc441108d27966c78ca89063149c58380c7162e036406e85db102219e450289810d3218b41578c6a8a4f2bb40dc40c381c22c1c57681b8807b0cf401e80c281d72b6c4188aad13c9030e3528b2901d6)) (q (ReplayFast.packedGroup 6 0x20244b543578dde1dcc40a8b8d06ad05be00d816f03c50bfe4e682fe93cb3a3c5cf495f9d1e2ec241cce8f107120be632882e913f319473c489b98aa20ba428cc551cf1204e6e18dca877f0efc6cd4799877e3672005c3bf0015032e0658d9a8ee7032c6ce46ef8196002a0a0c1410ddd1bc60a086f08dd705046cc43f987f21baa2b9c3f90ae50bee17d86ea8ed727dc50646e182461daa36bc851058110a621489e4859b1ee436b41639836058a006c00d059904160828a168c2315a44af4509862614222f6c6e1161511263d884488b63325c585458f8c222c4a08ec325023912062408b1681930dbc06444b989722c42187cdf716210b1e18782c6845f0e1411742a5854a163a2d4cacf102508962318224862f27dc18b455b8ee62c1a206c5a9160d0a4e2d88b1084472c5c2b4822307160a4a092c603053e04942064121853e02b409085ec883b0a4c58b42f5883a0bd2186c2e3061903ae57480ea81ef227c2ad40f581ee03d207ec0fd0f3118a644d862886a3042c1a847a983321ea20bac175160d26a64ed8c0b135122763978aeb046d1d1e44e891b0e8d1dae57587030ed52c162c98b5295af2ad4613496b902a25aa560c27b16350d5e701835692d725ac1ab49eb956a19524e9c749110d273617d8572932711944c949af88ea2d32488c0ad0d9e24424bacaaf1671256e4dd866905e5251655c8c4a8d07026c161444393d62c12156c2ad08861a0a49dc52906651c9e62081490e4e1ba21f7c50707dd032620980c882f7008c0bd4589960e01842c44939961a2c1c055829b140a2efa46bca0703c915ae2b583ee813f2c1c063829b013d220e45b831b13490af615e85508c232b4c308482585b2217c1e0475b809a012c3ad418f831e2c5a403c82511c5069e2f381a68f872e145bb47c1941206da3a1cc2f162d005e33d866904d1004e58b83851899003e00b800f00262c5c2ed88828e1b2ddc4038d2b0e190aa615485608daf1d0c36b47678d1a055425646b9857e010c3b346b7939a256a175ca3d05d5160e4ef85828d5b0c6c2c984d48d47030c6904691928a2c1a347c66917b9058e5608163057d1a3658f869a8d0b1b2c40c8b3c8c2b1c0446b45978ae214fa264cce519c6310436e8ce086a304ec5af43459da225d476942cd95822fca159cb0915160d12108c421082235120c7c4650ee100ee01d8811161505ee00e82e30599047645b83111bb62c4208ac21307bd00ee5868b171042087401d81af0b2a31ea01dcb17161a11fc342829b10420acc1a8859d0b2e2c5c2c685870b3a2c3410e8569140a124c14d80dd01b2098408f8b17161a15a405587150d1a23dc16d80790d1e0b8c01d865d162e30bc61f403b97c629fc0bd82c31562047408a865d007619741088bd11626132435b86b90f2100ee30a8ab10cba1adc35c86af0f1e13a43a68c210076079c5888a9b0bd626ec4508bd30c3a1a6c0c785b48c2b2e9c30a8b108d1f19745fb8c2f187d165e257874f110d0d46055829b043a21141a8811f05ce165c6ee461588ba1852346c70b13be21f411783c48b2f21f438542b99156332a159cb17161a0acc4dd8b110fde0a6c10e882105721a3458b82b3057226ec3f7868f0b2d1a366838c7b03520eb425a833b06c61a32347c017002a2c441d684b506760d8c346cab11156180443d8cfa8b2f2c5c2ce82b3161a1a3c14d882116522ac42cb82b30d1e2c5c586847f165216744ed865d05b637cc60f4597988612bc3a78c1b059e16d44558a7285732c3423f89bb162226bc15c868f1a4e2c4c14d821d10420b6416582d706a21a34410821d05360d442ce89f708fe276c32e874f1836149c1678b291616307c40c87010b2e211a346c4af18860b6c2ce89f70d1a1a3c4ed865d1652307c4e98b0b10321f0c3e08a1d120a165e56d884286a3341c35142b3962e2c3410e88211272167463d874f15622d6c5868b17104224e42ce89c9043a31ec0d489f717d632d414d8d0718362b9c5718685096a2cc4586847f1a4e2c4c1748ab10e9e29ec54d89cb13b619743898351146e0acc2cb88cd0d362ebc585459785d21a4434d83751616174c40c83630d5a165c56c893b15ad2cc65868b17104224e42ce821d18f606a423f8d27162627dc3a7829b1a0e2ac453d8a9b1836149c5f58cb505d212d45738ae31396247448d89db16620b0446683750bae174c1b18b0b10322d6451b871509252d6e58884a096b32a3428e889092732c5c586847f0cba3512356c93915191a465d78b0a86a31ab435483508d0b2c3458b88210d221a14585881108fe31d42ce8d448ba32c4c2e884ba85570aac1f74b2f98d22c422e8c2d90ba12ca63a688b5165d2c6e0d7826c8e1722ac385425b9156096a587c60d0f0d282e6aa8755141525ae5c68e028c7b19a46ca45b1951221542d844bf92d618f2149c53b173212fa133c2931c3d097e18d8df481872ca45ac8b130186097c1338b0d071a357c45a8b1b10ae30a43068b0f161633c43704b5984be099c061862716192c6e061825f04ce2c6c3138b0c9637097c13380c3185218345858b1b071a2c32594c0c304ce2c5c1c288ec962b1834614460f8c1e1bc2587c03d018e277c58340c3962e030c12f803d161e2c3424982e70102310a587c9df160d1c6638c8b0c8ac314442b04a7f961a028c03682328e73) (ReplayFast.packedGroup 6 0x1c2466f821683eb00bc5868181043a2b0c3008b0682fb1f84381864880f701ec0be41dd93f618520adc29904f6030c10e8274819f104c06783251a4105662d78b22805f00bc55d40af9a2202bc75841578e1a3ac20aacd5d05c5052e10f8d24827f042c091896c827b2bb44ad41339b4a283206dc87b155e28e40fa83ba81172cc43f3407593ee14aa029c1dd12fa0b12017c785161a19a401788110c06014c09e85fd160e0a9c03a8b07161a2c5c2cc8b1101c200a44294075962618e41a78d9480a72bb45868b170cd200bc3c588110c06202c67882990002180406d402f962e00bc02989df160e237419b878b0c062c34434813f027a19a457684c717f9014e0178669136a1b7a017cb0d0ea216543c2814b0ad22c4c1b98751162200bc001815b0bee2c1c0558155043e1ee43dd873b115a12a455c8b50805f2c4c1b987510c06014c337846b08da00bc19b89df160e02ac0ab402f955e2c4c3a88b11029600bc029821f0ad20dcc20e87bb0f7222b4337860302b20694272807508821c2438387c5109e2bb458884e5140e15a41b986691022268414c803d084206cc2ed80a9090a173c38a817701160e7c1d38b7505862d441b2833310061b1c09940758ea215a45898373043e10743068d1d0cd201d443b85ff19e105665dc8b0882af310c5534075940e087c2b4878b102201d4098863311b2192203aca071122295450e8715047a2eba029c78b1a0500be0a5856916260dcc3a88b110c0620b410f841d0a8a055c19b89df10a221a4583807501560a9c39d8be305860fbc1e98399072a014c017814509c20cca0abc82d0f761ee4456866915da26720aac81102aa1cc40ab856906e619a4301821d083a14d41be846b08da05641858c430366321a46ccb791a9624d416280ab11b120b63c58d02829721ec5d88a65105a24744ab891b029628ba532c75114ca2ec643d878b105a255c48d8aaf145e1c546818baf843e33c42fe8ac3160d2eb62b887e694071f9c51047518f1622ac5768749121617fc6818a0319e109065898b110772090425444c78f721d4468142bb8576131a5d0cb7712bd2e7e27b860d1c3926a645089a890df2c5c2a5886e92b722844ad407385ae152c03949e59912279204fce5f013d28366f78a0c971737bc2d74acd82ae2e2a401c04b149911f6401847c81b72c1c21a8b0d01de036c566409f913e027a50dc1c717811a3e19b8435134d0cbe5848709065d18f656989170602184c50d413f936a19a4408813f0d1d0dd602583750c792e6e3848d8c9717055434e4805900a2eb25a2c48d09a90ee658982d70a960ee253ecb7f14f90df61be869d08821c2465e41338dba04ca1d8cb1305ae152c1d84b3d8292091204ac21d01292bd67078b109597281c3a784cd14e529562328dde88730dec20884388f37369c685879b025104fe09f869e93cb31445a289e4941b36b4591434f960e10d41a7433f85ae0cfa505c877100d22d65578daa90a30cdc4ef89d717c2185a08acd671ad2083408a820880b3080402c807c8a13397c42843cd88b614221e3c3c717160f32121cb0d08ba090c5a446c1955a2b6c36048b18b322cf23d4cacb160d1e3e584880f15e91d0620c8de91a2239ac6d384c906b10fb6586821d160e0fb414d843514fd1bfe73086fe8e5b1c54249408f923214d2044c08f0112078a356c7ef082226920d1cd6b03462c22280ca9915c62b3c4dc8d8688871bc46f48c41181d0ed63068b96854b15b4152420f960e18043d48a9e83971394356412999d630ca081c3f91416350a07fcd551419027e62889e51a5639ca028c0510b2a2c5a028c051043a2c5a02ecb0700ba0ed2028cb0b16b634745898b17116a116c1c685690906030c5de853d07120e2c5c7809f160e15340288b0b162e116c5de88b50f761ee43fd8c6b098901462f6805103962c42028c45b062613742808b5315da22c4028847b1979027e68e8b13162e116c45a8749071a15a4061843d01560a6c6d9809f0fe61fec3968ab1088622f43c7409f961634745898b1708b62ef41c4838b0ad222d41c684830bda1d04584809f15da2d0204fcb5b1a3a2c4c58b845b177a0e241c58b8f01861d6414d80ab087a22d41c68129025e027c02e80ff02061f540b381cb041d22d668e8b1308b60e342b48b0b0906030c33b87f50ff22c1c2c485ed087a02ac14d875d0ab636cc584860318f9157e45a8a548487028c2af824304652e56588835b05a60ce25c2c5e109cd2e0e410880f04d516f614f882b04d1110e2218a9289732c442de84b905810f2e2b4838507952d6e58b85691bf92cfe4dd8b3e96b3087468e4b538b2a116c26a49f98e8615d2197cb0915320cba2f5c5eb13f10fe61fc8d7117362dac20c4b3d81c20a841344b239b1e204c6d28de88d0f14d450386868fcf183429d47dd96f21f743f388fb16452cc62b8856714712ca62ae85631691085610a897d05fb0b144488d5285c735c45a182fa803b10cc00e82e305f92aae6f48b430de121a658382a717990f8e4108aab0c910f7643483dd07c6323258fc30b1ba92c6e3b98b8c95d72c5c2ca8076887f206c71342ab887e0aaa574c33713ae2aa23bcc85f13621de20bacb070cee05d250bc2af10b50bee17d8d7117362dac6294a0d939a35745cd8a0b1a86314a4b5cb1310be2b4c5f689e69013))))) (q (q (q (ReplayFast.packedGroup 6 0x185209ac3f90dd5033e40382790589032617f8d70817f0b2c05840b59412234a029c57b107900be0178aed13a500e6278833e805f02fc0178593162d00be0018053005e03246778b06805f014c01c802f1ad62c2405f81a3161a0f0405a8892805f2c5c01c8465000600bc45a4053962e00e423580bf08da2c4c1bd80cf007204d4029802e826b22d400140399576032458380bf00062c4420b831b00722b4c5ea89e302720694412804b09ca04d43b2802f01ea2abc43d847d1ade239438086f714c214a450c827b02d504e609c8b0d017e087c0f2413980722c245458709101e2b4c4fb873d042900e605f8b11000600e409a8607005e22d201ccb17017e2c4c1bd866f162602fc5888b0d0f462c24384821716260dec20b814b00720ec2064c003027203244b54139962e2c4458280be826b072c58b40c9817e032458640bf800604f405f40f193ae21d447740c59816255416040bf817e2bb44e940bf961a2c5c2ca8b17017e03140d2815a81a72e7c51040c59612203c3848a8b0e7a1d8457689f7055e2ac43bb8665098619f43dd8930817f2c4405f8b1317722c2458b8b0d01a6031407784aa81a70abc0018b0715da22ac57b80f5181502fe001888915da0abc44a40bd830e1d7a05dcce50b7e17346da40999cd6333c3c5874080c3158c156405388ca2c5a001c70305c6000c2328b16806f239413287b28007000c1718703162e2c3410e8b9908d611b42f7886117722c22001cbb916122c5c5868569043a0a64171870308b611ac2368b99037600dc4ef803d04ea09f404c8b090e062c3458b82e3173200dc236845b08d602ec05e89df00c219a42b4821d03ea0dcc02980030d92034c1938177015a12a46eb88ab0269014e584803700c20b8c5038703162e2e6422d81f50cd22c3405d821d0ad20dcc3f3832d08da11ac05e89df007a15fc14c84e51022014c24280a90b9e1c541cf83a71bae04d445b8aaf0bfa2952029c70305c62c5c2368b0d043a2c244ef803d06e62e642bf85690fce151414c81bb04ea09f413b84e5102207d42ed848d059206cc0218aaf15ea237c05f88ab05c61c0c557845b03ea237c50388e3094e21dc1b58367120633c459086b312fa014c004822916e90266589888901e20b2415f80a9126a11d404c40f196262b4c09c4099962e15a420e85cf00e203c404c413999e2234209acaaf11c502fe381866903761c1c5e7860903d6034a05ecb17161a15a410e82990376030c35c8275071602a42e7822304fa24d4431807101e20e7c04c40bb8e0619a42b4821d05c62e6422d8b11143e236c3f3850680c31c0c3348811162e2c342b4821d053206ec1718b9908b611ac2368c4318ee02ac502827d126a02ec02d82bf08ea106c11187e7061601c4078832d017e13940558313152e2edc21e8061130202f409a8b1302720b0a05fc0990e060b8c236846b1886016c15f82cf043a106c23a80ab0ad207d41cf8ab90b5e0abc63540bb85c61c0c5cc845b1622287c46d87e70a0d00de3818b090cd22c5c5868569043a0a640dd82e31732116c0fa846b08da2c1c6218c770156099c13e89350176016c15f84750836088c3f3807101e200dc04c40bb962e2c3410e8569160e28140558811162226ec44b8a1f0bc60fb40ee8aed0c5102662aa8099012500de5868b07015624d4078807106160b3c38184e50b1228141528299005a0e8c1cf83a708620f246468b211a2602ec161803700922c6415782b507dd02ee05f80ba8c53225c4dd89a1100a30042544507962226ec54489ef1142291a171c2e31771085e4fb821685c718a42838b0911562c5c4ef8b0d177a08741b98743162a0b8c2f64629960e141c3818b0911562c5c5868bbd043a1d741b98743162a17b20eecb1303ba36c2283c7030b2a2c5a02dc05b036508565418214854b141c15245ed8bda19a43fd84c4877f002c40a8d8f077d184e58888eb1626217c56989b11512184c31e87c0895712ac20f848d104e0afa2d4cd8f02b112de1a38d1081c72b4c68a889101c5129642e864a856b22b455c82b510ee223c4c588e287df0abc4568b0d03e22ae431482b51196215452984a5135600bc2d482af115a2ae43348811137618a41f784b7056a23cc45f88b9119621dc27b88e313ba31b23c5cda706a2342c5b341dd962618e44dd81dd0b1e071c448463595a618d46f041dd9626279c31c81dd19011de63a189e6847308e422e47518b32188239dc7ef06e101b6051806d1269189619b843302211886219831119810d1631083450c491cc667286e319c51c0e57689d28dbf36947358ebd026637a472f88a91ce6257c76487e88d4b339467181490dc63792312c7a70f5918567358c89098d17fe05183d910c5016622e8059058517f636385f78c661a921b6c36d162116be6eb8d7c8b53129c47483371c110f7e7308e730f85001e686800687bb18941ef83dc86a336e41a88db68a57008c01081288217041c0858d768a0704c409d8d768037006400d8128898f3144686809e88431de458844138da61a421f7c9b90b510e56056837d86e612a4431436598c23e8c52d42eb954a2a04175434f810e205c5a643259622012c20f82d70de62e0469641cb8a0611940e542e3807a2182153c55d0a8108f6503853e842f2c24407870912fa085a0e5c1a50395085e584873d1516) (q (ReplayFast.packedGroup 6 0x219c1938b1286872c4407c8b090bce2c2c40d89bb09fa1552193cb0910362c442f389bb09fa18e46bd84b8860f30a44ac894d161d03e602880f8852724b444c866d0a6e16d43e9830881f303e458885951132193c58640f981f22c42028cb0b162226ec0288b091036179c27e829280a32c44028859501f101465888051112e26ec2778b07161a211432f80dd01b230f42b48b4d01f10a2662182a11401047658889bb1626184c2ee854e80a32c445858051087d03de75e83db0691014607b8b1306f601445888b0d08fe2c1c07c81af062e2c2c5888a8913ee1b9c44c85990ad22ef400787e7137611ac09f816b11a61ec44ef86090c6622147088ba50e8a198207cc89912e903de586847f160e2c4402889c5060e23c4544889910be2c2c56986390b320e145de8a071b5e282422087010c122ad46ed8acb097a277c18e8e110cc1014658884ed161603dc24c8b0d01f2014407c8b0d0b32348a028c289122a245c1a180510a6d03e658884ed161603dc24c811d162213b458580f7093203e4586411d90be0c9c14440f98b3215a41c281e50026281c08e86a3074a285a07bcb1109da2714585863901ee2c2440d85171af612e207bcb0d09da2c4407c8367121e0e0c2ca88a10cda2d5407b43838b762c1c3da884486cf03e45868b1109da11fc1b38b0681f313b458880f90b2a1664450866d1622228454485810c3903e65868569162213b44e28b0b0c7222843278ad310be2a244fa86e50c2618f411e83730afe0e846098c631b5e37845048a970b4e286c2698701160e03e432e8e25070519be67382cc8cb7197c32e85888c9f15a4679838b0712131460d860481ef03dc184853689732c4458480fd0bce2a4425c464b99ca338c62086dd181d170e42f8ad3138a18e442d864b0e020a5c6368a248a1b290c37c44ed96222c2c2e1850d13762c343278b130cb610fc0d786050c4e11b42358d0f09da2c1a332cdad0935196e55d8b108c9f170c2ca4629995a25c2286c5c316162c442c98b0d0a1a2c1c3148abb162118a6684843e8aaf15142ae841c8a1b2c34589837b0b86164c5858b110aae27dc21f8a89035e26ec240800f0ad211ac3f387b10c0a376409f850d110a25c2153c545054d17f632f865b1525178e58485d50b8110fe21f8b08865f27dc4f78bad18090a4e5888b090bce206c19782930ba913f631684fc8b872c444fb83e089cf0b1431984e68b83257458445bf90d61dc22d7cb110bce2c0c149862d0ba915e639485788b230f6c451458796662c4a17fcaa3089a0bfa2c0cb11138a27f44ff82c1114a38da2b6cb0713b627b217fc42305fd15ae6218a848abf2bb454e42cd813e0b321bcc3790822102a218c43114d515565578a911b25105e58681810532159c508405f83420c4402f80e715f90d9e32e87d686b7276c1b3432d91422e9c19689a70cc6246c2ea42fb85f6365c65c8dad19ce204c1a8841680bb037402e433d819607d2169cb1109ba0c4c169835b06790a2633482888aa71db46b445378b6a1d2a294c63f0a65145e3318cbe8873038421c443b9aaa32e45848d43083210ea1acccb9160e33341ac45118c06194a283c90f126d133e6b182c4856b3dac15a42ff9e960bfa255c90f136a349c1b88b070cf6211221dcde9166e10ea246c52b0a060b7223ece6b1c0633e42638c5119ce0d445b343df87be3ac2229cb07058a19cc31f865f1892145a222cab915f5110e6678b0719722a8c10a8ec51d620f7c3528a5082930524528443b997210ec6f4435996c20d6221dcabf0de2110c09886e882f305e434e40079cd6001c1ac44379a922c1a20dc5cb0451105e37486f087e31b1c5d243ef81ca039c5b241038ae6040a017c02f162d0f76588804b0b010d9621b85910ad5080e60a88571a810806235846d07dd07fe10081fd040607fc1ee40af815e3b12193ca890c7900be0178365064e27dc1f884170b3a165458485c301aa19ec11f8d450f061a2c6084417805e0d94584827b13922c321f8c02f06ca2c242e0829916190aae68f8f7305550fbe2f783f0867f2b8c19f42fd8e122a2c17e4365805e2c3414c821d169e08741b243c995162da2151c51105450ad666e82b487831ccc23843b18282339a1d3c5870a9214ea151c2a308750e8e7b986f4847f22ac47f4239847e08e21cfcf6b08a50dae2a584610a6d0d9e32e8ba6856b114c0ee82b486cb2abc45589f7191634cc2ce8c0685ff347c2e582fe867f26cc40e8ad0865b2a4445084ce864f0c9c0178b07018e0a842ca81bb09e62c3205ec16101790c9e4fb802f160e170c5848a8b0ee90bfe42482aa85c71f7447e8b78859b2a8c2bd8c61107a347c400822905550ad60e5840e81930bec5a180c8855b20ec5518c3906c90aae0f58f6b081e1bd40e542259e7e089213cce6b106e343444d4265888a212a114cbe9109508965f48f5884473b2c77042179d9220fa10acec91dc107d637788148017002c40a41eb9f461fc20eecfa30ffd072e7d1855281a7193c06941b390c616ba0d2ca310581068e407889c80db01b4586407b80f62c5a0c3c6670abd05f609d86e081e3229c078416b8bc62c42039c0731625056e0be8b0a812b0254586402390362e6a00ec0230039041641582cc801b03640064101820204120a5c56d0555050609a8140827b06a4112413993ca) (ReplayFast.packedGroup 6 0x175c2f98330879f133c58942eb88ca0baa1d8cb1315a624546bc41079b1e32e46a183f91b2e2c240838b0a872b2c4c4da8bef0b0e2f6200fc01f0e4d03c640d86db0bf21a4c6cf86fd01e225820e4cb0916162c4c56987090f3a07243244383843a11fc05a83bc86cf038432f88ab11650d2640d89b5062d0d0e5848b1315162b4c18b432f9ace35a41068646800f39ac225879b000d08de40d8236862f2c4c31c83ab0982127a0b1c51502c50bfe4c3878885f72a8c10a8ed11da62b7c762897f19c2303c758880d0ab10326064810285d70c4c33a405b81ba016a170c60b11f20f3a16ec01f1c2d09160118e29037e091416886c90d2d08de3d085e1046d0b3610f86ec856b206c2f389bb09f9008e0118b17043a2c320a4cccf087635546a18b0919720524398832680bb0174583417d8bce206c548873302f90ac6571859a8293350c6678cb91aaa10ec0a48e2a855b3af41ed8aa2849732e45838ccd16c21bc2105cd1f0569008e0118b16800b0014563842883df14140a541e19b4a32e46a183f91b2e36b45868b0919ce126c17d8415021a2cf20eac6391b2905266678b07080a0522083ccb9020d069e628809f0a56140c16e813282b315cc1fc8773026a1c8c701809f18a212344064107820e192c0ac416b9b4a32e41fc8ccd194604d43324141826a36b2098c13315c103f621e8a051bcd03e605780c5995a066205ac65f0cba329a028c65d15f2005a011c05115da008a057c63307e1022e4f980b4804701442ce808b015e116c433808b015e116c5888b0d00462c2458580510b3a2c4c4e18605038607143ea40af96162c444dd80231612206c58680510b3a170454c8709036218144e18bff034e2c4c2ce86270ad20dcc5038aff129d008e045802300a216745888b0b161a211406e80d90bb6189c1c689e680472c44011808b08b62c1c028859d161a16cc5de402396222c2c011896b160e276c32e8dd9011601442ce80af06e62c342b4892b15fe2c1c49789ef01f22ea44f640af88ca15d43f5877880472c2c5888b070cba37644dd808b035e01442ce8a5f14de29b45348a6315c62b9c17583730aea008c5868557177a15a425e8aff074e27bc31986c712e20c743468821103211042f582711432288404e81e1053a22e42a88ad705c2274410583950a65008e028859d16162c4440d80af034e008c0f7832e81172c2c588808b161203f440d85e7152226ec28f84fd125a092c3ba40af9622179c40d891f09cd022e028859d015e04c404589d7161a11fc42284ab01ba0364589837310dd022e09880af16222264028859d16162a244b589bb15c62b9c0b58b0d08fe211432f80dd01b20dcc21285bf123a2abc43d89f70942022c340863318f6375441085dd174a03142e681d5146d04c6028859d02622c340a0854b0afd0506586813116222c1c32e89bb015e22645898b5b1ae904c65858b11160e19746ec8051137602bc44c859d023a2a241b98aaf10f627dc3408b0d0262022e4fb89ef1122022a098c6290ad902be057837305d502be05780510b3a33cc2b48b0c815f01445738ae3162226ec0578ebd11323dcc6e6859d1616395465c85731e6a047454489f70b9605ac1ed86e70d022fec63d88211b1e032c19e851b0262040c5c68d971c06226c0a080af00a216745888b0b113204743f58497092505067a581411a122c320a0cee7161a36943028dad055a339c75482cc8263373472a8cb90ae602bc028859d13ee2c44544868118f6363c19e851b0196208458586e7113226ec0b58bfb023a0dcc1ed8aaf0caa172c79a8ae715c63af47b982a11162280468380171dce03740988f4b055a3aa4200877f1a860cbc1fc812312e22e343748ccf1c06050444d866e855b27dc31a413190d61faa057c0510b3a2c4458385b3015e33cc2b48b0c815f2c4458580510b3a0d247a58aaf160e19744dd8b2516c2333475e88991ee6373472a8cb90ae63cd408e8a8913ee172c32a83db0dce16bc5fd8d4307f2328c09a8773171a07d44118e0311360ab41588d551caa32e42b98b0b160e2c444dd89f7155e19542d78d4307f21dcc0fa8899023a01442ce8b8d10463734701889b0cba2c9454486e717f60f6c1a48ae715c62d846668ebd1ee626640988da51d5215ec6c7800510761bc472f809f015e0bfa156cee70b060d0c754857b055a027c6738d8f062d0ac672a8cb90ae62c2c5838b11137627dc55786550b5e350c1fc877303ea226408e80510b3a2e344118dcd1c06226c5b08ccd026a328c1ed85cb1e6a0d247a5865d1d7a3dcc1028367160e2c2c58889bb0cba2c9402882b116190d9e773858306863aa42bd82ad0b52027a1a4caaf160e19744dd8b250b662e5c2b2860d19e630944f7874f0d8e25c44108271053e30421a1cb11151226ec597885f0bba18f2193cd11088e112a18bccb902b237ec0a042eb961601445f58b1315ce2b8c58889bb15122cbc21089e711d617744cb85810b850ac64fb8a890dce11fc583899913ce0dec3408ae715c6266c4dd859d198a2d741fd882112e227bc44882c5178a2bfc56484f701a615c418586950a2622e417581ef056104c64fb863915a637845bd8dbb12e631b2083c1590eaa111c6a183b081f3041c098845280a3014458880f885ff3cd417f40f98e920c5a028c0f900a22c2c1a1845b0b2a))) (q (ReplayFast.packedGroup 6 0x15a40768b13136a368c3a18cf315621c2c1278917061236a472b8f35011e281c6a28aff1cd63b9c65c85731a860fe43b981f51d7a019c7a58b611d4e37346668ca3021604d45b58e03093233e46c78107098e13f416e40ed961219742b48067043a2ac4589863900460e1446b847f16b6004c3068139062210cc4da83b1052e279c43282830f0e08b432e821d15621b242fa8d9f0d1a20842f5815f042a0fec10e88d70046259c19d8a9b09d613d43408d8104e20a7409080ed079508b611686c712e21b64562897b103214cc4f0898f132229f214bc995122e266460c41d3997215cc1fc877316c2333409a81f51c0610ac44d8d4f187221240f5840f03960e8c68f8c61154605ac04f413b997215cc1fc8773199a04d40fa8e0308563cd47a58b131d4e36ec72b889b052e04ec2e4816b03a50a5e65c857307f21dcc09a81f51c0610ac5898dbb1cae226c2e58f351d4e1eac162880d14a6027c49084fd1da6147a0e9c50903a5088e6aa8cb90ae60fe43b98b61026a07d4701842b162618e47538ac713e2203472b882f013e13f461c82231bc61bfc6d2844a845b2ac416280e311221c4454d8a351b8e25e42d3413991ae04e458989950762245c4cc83768273004c3068b5b11ae2c24589802313ce04e414c8b5d1402208401489b511560ffc1fd886511aa2b5c036870e827318045898639136a308c455825b13be1e1c5718ae715ae2c9c14b81390d8e2b1429941399562038c1628a5d0e22301415b8794821718042e58f35199a350c5b08b131b9a08b465c857307f21dcc0fa8b61026a380c24c8e6b1d4e2c4c0858ac7101a04e427e8c390446378c5708e57138a2c92116c1591cae27ac5448de11b761d3c373847901f2207c40c89d482b332e42b98d4307f21dcc0fa81351c0612647358b091d4e33e4116815918c213f422782aa85bb172c61c884903d6103c0e583a31a3e1b7c63042b7856e1e9a116cd43197215cc1fc8773026a380c7358cf916123a9c0ac8b1305f6008a10ac26b0e9e0852033c65d00cd08560e88a0105321e4a033c3c91626019c31c8b091626349c23f8567043a2ac446b846707d6004c234860d0f6207441f2890f136a1da46948be7192a252c4a487111475019e32e83c916262c2411682dd136a3b9c6a18567043a2ac465c860113be368c6a28067122e1d0c48a8aff140e11542458497061233b47af8da9199a328c72b85271ba23cd45738ae3162626d46a18b090c7237346c78107042a0a645ae88211b6223546cf8b1d067e21745098d64867f2c4c5f78a531c5d085675e8ea7197215cc1fc877303ea146c5b081351c06226c04f84fd18722c4c6aa8da5067e0c9c37f81571d8a0854630822903d6103c0e583a3044a2e7438f83451052295a16ec2ef043a119c2b3838507d611fc2198469078a1ec405681d10a6108b6584821d08ce159c589822d0c022c2410e84670ace2ac4589863907d6004c23f84690c1a1ec40e88a010532096c45589df182218242858436845b26d44ef8da31a8a019c3a18aff043a11a46878497136a18e44558ad7164e096c2b3822d05322d7466888211b623354324422d8c022ac408089170612125c4ef88ab04b610dc14f822d090a02b460d886b0a660b2430483010df6362a003ce6b004632e400382dd1b4d142e559874f1109066e585863303361922214c30119910fd628583f4864734446c7824a819310540648133085237340018d54841b0834104832306190fd614e8d6c871f20845ae41d39a9e056461c8aa318c2347c42681eb081e072c48483a283a30a7c4158a0082ff2c3410e82991a6905962cc8b0d043a0c442b38a0101ca039c435838f091e05fc0d4816517260fd45088b9108ba074c0e887648af7166420180e701ca21ac29a442196122a2c3998cb08837206c3e341b99bc615942c8841a820b276c32e81b9020a1082269cba11a1a134a295c4c11a1a133a1a8c56d109234440f58db71b720d4420787e51aee14aa2b6c513098e159461c884903d6103c0e583a31a3e31842c88de31a1a055a212cacf084915961ed80528a57378c0e585910a55153e6a7854e872b2c4c162885d0729106e61c841a85572124155455995ce347c38f8aa08a3f30e428f441b9092106a2a7c51318a22a8c630844f1a76378c7628b9d1c4221340f5854f081d155e32e809f1d5226d46a245559c4221340f583f30a9f072c2e583a28a572fe41d1451f90922a8c20dc1eb18c2103c68f83a30395088e762822318c2347c20d81eb081e072c5e383a2865b167419643658a160a741b2415581fe27340aa41dd9ed6077228bcf6b0b150e8e7b583a28a27398444f41eb9ee607aa10bc839042d13f62bd821689df345c41d44ed907220ea273c839107904d609a872289a71c344af44cf8e1a3aca260cb771d6503f607e8b0c870f1d0c1b985ec85ff0e1c17f44b98b7e2c5a100cb99040112ae55e8b1685a70b4c2f4442595c61092175c59505d502d633480b48873166421c43ef96ae0fba1d3c3a7162d0cfe555860e843308646fc4015951e0cfa006c015001912662158278891b380c4048278888f16742cc8110887f2c344d5821c88770ea425d4425937e2a1c36244218f76307a202c2771c0910062b28ae9155212a421e8b7d11c50fc64dd867884c716742ca85991be624dc13188868663) (q (ReplayFast.packedGroup 6 0x126c4178023000e1cdc75e83db199a2d8412583270a2613bc10e856919e63cd42bf860d13ee1974014862101ce039409389bb07c237644f78ae315ce26443638633015e14cc34d8819033a230c4648a8d19e9049e1b98b0d0ad217fc00e82090046104439b8d431612369472b86ff17420ab4211809701ee378c2608ea906b20ea4714833a80e73b9c61c807313760f846ec89ef15c62b9c36386330d36230c4648cf518da2744311878080e73b9c0338373161a08742b48cf30b963cd46c7857f0a8a18345de89f700460bd439b83db1d7a36946e68e570dfe2e841568c61024208a47a581eb07ea0bbc245840f11160c340e5832f074608945ce8ec51bc613047548359136a0e941d488ab181a38640df8923124a21c45208d1b06da1692003c65d16122c3403380230e16096c455860113be21dc56b8b17043a0dcc2b4800715de166462384470422146409382d70a5a13c42a5807306da281c16a82c306ee0b7c502819317c9049e6aa83bf197215cc0818b1b1b9a380c24c806707b63af44558b1713be197400384471d52353c6a184191612166457785191cae39ac67c81a7055a3b9c630844f188e1634586856906e6008c17a821d15ae1c2c43b887d0c022d845588f350b9627dc443822906ee07ac1f981cb0746347c1128f4b173a3b140fb829b01562df404a856f08de100408b81270c861f2a0fbcd43161235546d28cb9199a05ac0ca815f0ede0992003c8ab15ae1c2c43e8b6116122c34033821d06e615a44fb8cf30afe363c30682c71b9a32e42b981031636380c7358b091aaa350c20c8da500ce0dcc586856913ee363c525849b191208742bf860d19e63cd44558ad70e1621f41df84990cba2d8475e802308fe333412583271a76134c10b82ad0846001c4558ad70e1621dc4ef860104b61974558857b145a0744298819912de1e440c8862d03ed001e7a5812101ee057c2958ea9000e18e44da84271cae20cc15888f318da2302163cee705ba373465c857302062c6c7018e6b161235546a184191b4a292c24d8c890b963cd41df849900ce0f6c75e8b0d0046333412583271a76134c10b82ad1872318409082291e9607ac513840f1182072c72b83a3000e0b1c11242dd908a02ac1fe42c7899e373a15bc47f0cba2c1a155cb070d8e14a214bc6ff02ad09966b4844a849f2c4c3828bb2845b11841c482c6836b2bbc0778569043a33cc1c58389188606d2111cad300e904c60988de2843327dc07142039546318409041d395a627dc40d820300ea195c20d4097843a16645ad81e5024221ac7a5406780ce0f22049cb0d092615a438a861f0312025c049415d90fa0f1a0acca3d1b0502661738d0e80cf2c5c5868067160e2c4c4fb83b1161211fc04c859d1156044e3368c188133019c5838b0d162e0264589863915622c2410e80b5162e2c3414d8d07108a11fc10e89f7162626d41b382e7092602ac6218c1b0e2a02046698c7b071a20842ec83711b3e1a640e388e11bbd02660ae88ab16262c5c04c859d0cda086204ccb1315a62c5c586821d00ce2c1c5898b09108a0d9c055856909263af465c85731a860fe43b981f516363734701849902ba3b9c7358ccf15623a9c2e583b10132246448b838d19e60c2424b80811e6a12847a58d0f1b1e395c05b81e119f2377430a811309fa338c61c841502b204845b586df18c102664fb85cb162e2c3410e8067160e0a6c5898b09108a0d9c05585691b6628140ae80b51972350c1fc8573163636944da8ee7156218e47538dcd00460e0c2ec83710506279c5718ae7066e273c72b8c6d1b1e292c0e9847d013210fc0778289146a21f46ee4219915627dc1d8837683a71ebc4bd87aa813339ac65c8d4307f237346aa841902662b845838b13161a2c2458b884506ce3af475385730ee607d458d8e03093213f405580dd0536341c6d280230292110c04c815718c21ca4392844f0d7a09940f5840f03960e8c1128e211e6a3d2c10c82ec82bf39ac1ef415d9612019c5838b1708fe2c3209dc7df149e1caa033c067162d04e66d28d431b9a0c8a01bc871006d019e0338b0c826b197412d815d15ad048e4fb86a10be22cec18440679626019c2ce85990cba26d46a2406780ce0f22076c45917520eba033c65d01da2c2403380019626243c693821d08fe26d44ed8b1313ee2b4c4978769079e000430486410ecd048679a85cb055500065898d27156218e4304849f0d321a342fa83e51042175c0af829f03a22d7413880e50e9e306c3ca80010b71047e43d860113c62a7c256829f106620a42a88a66821725444ac89570a6632ac30440ed879219740768b13136a08742b4810b19e61d0c6d1410b82162c4c07689b5161219742b4821d0046047c21e829b0156341c28a82e711ee306c13888211b621abc1b88085011d047e07683b116262b4c4fb85cb1e6a008c0858737136a3b9c584865d197215cc6a183f90ee607d475e80671e9608745b08ab11d4e37346668ca3026a380c2158121122e0c242508a7b0a4e395c543889b023e04e42e58f351d4e2c4c09185c903a504e609d8d55053228043428107013e13f461c884903d6103c0e583a30ab23512090cb13136a368a08fcf35162618e46e68d9f071e088a085cb1301da26d4584865d0ad21c2c6d1887d0e86042c42280ab023e0f12085c21d0cba) (ReplayFast.packedGroup 6 0x8c0338b0d1612001c58b8045160e007c23f8081010a2ac44fb8c4f00e622dc4a3861d0e8a285450781a5146e0b3c38a813d096901ce0038b09161a2c5c0228b0708fe008c0408067003e14542788add00e501e601184f10536341c62284ab027a05a403c4085843a3264174838102c5020645a80571be611ca00fcdcd197215cc08183571636380c72b889b16122c340038b17008a2c1c23f8ee70536333c033821d1a86369479a85cb13ee02145778beb016a211468380dd09723d2c497801f11663aa40408d8f029102164fb8b09161a001c58b8045160e11fc02b401f9aaa32e420c81031b4a126c099801f028101e638a8489146d01ce586821d06e615a4055843d140a14e40bd80d90d0501165848b0d000e2c5c022847f156201e432c88a1167e01cc2504079800e27dc0338b0d16122c5c0228023075a01e4577884502362fac4ed865d14460d8c03740818dfe15b2037cb0d00461454037829b1a0e08741b9856909262ef46d980810776343c25a895705961ab419d407993ee001c5848b0d162e011423f805680df0a6c10e8d07097101160038b0d162e019c02280a3008a001c558806f17d601e43a384a104b22cfa03cc06f15de172c79a8007008a349c7548ee71b9a32e42b9810306ae2c6c7018b0916c2350c0b5882f00460eb439b80671cae027c03c8f4b0372021437f40a38a9608740518aef0afd044e4fb892f14461ad4085cab1023e18240cf88fd1a8d028e02b89f6810b33346aa8da519720c9c6c7824a80f3019c586806f15de001c58b821d0ee21254245856716122d846e68d4302d632e42b981031636380c0228d271d52395c04f8ae715c62fac2e58f351dce0d5c417865d13b60aac66683ad00460bd46aa8da507b60dcc1fa857f061a014c6c785451872092c19386ff02ae1644630822903d6103c0e583a3044a15e4511807906b2303c1978115014610bc1e840799b6e36e470c810d05c501be4fb8007008a015e627823f0e8a2912022cb0d16b6001c58b859900ce0dec32e89db05562c3410e89f7008a376454489ef0dce0ed403c40459612008c00383ad161a2c5c10e865d13b60aac0338411062201145f58ae315ce015c0374079925e0b12037c9f7125e2ac40118a2306c61ad419d811f05b21b2c304839d09ee2dfc56c8caa808b008c00383ad06222c5c2cc806706f6104432e8b0905ea2c3410e8ab1008a0b5c2a5806f07de316c2ae85631402313c1478b4911560cec53989bb0e8a26a2039c7451815015e01183110b320dec20882f5161a0874558836502ca159c2bd8491091e2e5c147840b091615145a4842d1286180427585250eca084c0e68214808b373465c857302062c6c7018b0916c2350c0b589f707c2395c2848f350046001c1d68311162e1664033841106ae20bc32e89db0556333439b8b0d043a2ac46aa8da507b615a431080e701ca15ec6c7892f04960c9c37f8ba109ce01145868569043a008c1d685990c4215ec4fb865d125e042c61140459d52055c2c88423012e113439488ab047e0ae45118a9b150e1ad4315830f023e06fc36483590aa62dd2003cb17161a001c58380ab0536333c03383db1d7a355465c8d4308322c246e6857302062c6c70183bf15623694011821d06e615a423f8db31dce00c473584991156015c67987d90a5a2bbc7a58a0708c6118467b8c4f0c3e1d140c482f71b1e041c6f6814919121a3c69d830109da134c75482ad02be011202bcd55077e32e42b9810316363734701802300ce001c5848b0d160e11fc01884991cd63b9c10e829b015615a4249809506e6333c6a184191b4a3cd42e5805715de2ef42bf8d8f020e125c04281491e96343c69d80b70ada1f241d08ea880af32e42b9810306ae2c6c70189f707c2395c44d85cb1e6a3b9c1ed8ebd1cd633e40398ea91a9e069c61c82ad18c208a40f583f303960e8c68f82251e9612745ce82e508de3b141048129026101166308ec5089e07da018cb07161a0874249856906e602ac14d8b09087a0b9c07e804900ae00c409580d91886011460d808100f214fc12881e680e722ac4fb88890225001e58b8023000e019c5848ab1161a087417a83730ad217fc0398aef0b1a049c0558bb7012a03f421e8a9708ba012402b8bd100fa051453584eb13460d2c4c0412780e616645778067000e2d846a18b091b9a33340b58127114214620fbcb9d0aa9049e65c857302060d5c58d8e03105e1664773858d15de0dcc58685690bfe008c58482f5043a1cdc5b083db1d7a350c6aa8da51cae14242ab84ef055a318422781270fb214b41168f4b140e118c0c980a910c60f5408a844b0dfe07da093ce571dce0f6c75e8d551b4a2c340118cb91e6a172c4fb822903d60fcc0e583a31a3e08947a58b9d05de3b14445820d08961bfc093815683ef3b9c2aa8b9d1d8a049c6f14193961213c416b8539183612d4021826f172a2b741ae835f08ba244c044824d0c75049e75488891156044a039cb0d0ad2019c1b9821d000e2c245de8073053602ac042809880e7373465c857302060d5c58d8e03161235546a184191b4a019c1b98b0d1b1e292c24d882f043a15a46798f350afe18344fb8023000e1cdc32e8b6107b63af4666824b064e144c27780731b9a32e42b9810306ae2c6c7018b091aaa350c20c8da500ce0dcc5868d8f1496)))) (q (q (ReplayFast.packedGroup 6 0x341c1b380dd03c22b9c77384b91d52027c5708f4b017615943788c3906a101a65988a02806327240ec81db0669006e61c8202802f2c5c00b8007161a019c10e83730ad200c440d801b0cb600740348aef15fe33cc0394069802e00c454888a10e6629d2022caad154a14040344031961a15a40338373043a005c1ed8ebd000e0a646d28dcd197215cc0118b091a8608140d083f90ee62c6c0fa8e03008a2bbc57f89f70c4e15fc6798a0104e202d46c7882115121b9c09f86e900e62c1c66783ed01de10fc62180c90de23b9c7a580b70f920f541d08e191d523444018807a808b005c022407b9cd61264390854e80e726ec6ec8082808b22844fb8dda802f005c1e4403b9156322a00dc81b000e2c340338aaf11562c5c10e83730ad2322c5778ae315ce2bfc4fb8cf30d0e337c0de8bcb0e1218145108a430b9a006c2f082c50c6619245d187db1209006e5718ae70b9a22ac557881b0d1a1a744c186330c5a224450585d4802f2c5c0038b0d0036196c01180171dce373465c85731a860fe458d8e03161206841028e570532019c10e82f5003a2d8401d8ccd0192011463082ad013e155c7548aef17d618e44da89f70ac20a444e4857f199237545578545074a0ea448a89170bd62d241848831066501166e68cb90ae6350c1fc83571cae2c6c701889b0046006c39b8ebd00ce0f6c0038b09040a00745b0803b199a032428484ef002e3b9c400801d06e62c342b485ff00462c2417a821d0cb60a6445589df008a08b4679814715de16342238211032609040bb8484808b007430089df11562ac4586856906e6087432d8299004601b47a5850f030205fc17483f505de355c494888b0f062fd4577857f00f6330c0fd403b85ea2c342b48373043a068417380ef0a2a011454b8c4301320afc024836107a60f5c202858d001a2c841cd839710d900765868b070b120b9c0778c4280372c5c6e68cb90ae6350c1fc8b1b1c06395c7358cf911562abc00b8ee7000e2c245868067004608741b9856900363184156801d194602ac5618a0503da07cc04b8ccf082a13245d08ae11b1e078200ecb09040a37346c786de80372c342b4821d1b9a32e42b98d4307f22c6c7018e571cd633e400b8ee706ae226c0038b09040a019c1ed8ebd004600744d58ac3140a1c540398b0d043a15a472b8017003a2814055806706e6373465c85731a860fe458d8e031cd633e44558aaf1dce0d5c44d8b0907b63af432e803b022e20046a784ef1d52006c6d884a90d5206ca08bcb0913be19740038b0d043a26ac7a58569140a03bc011806705ea0dcc45580170342045c0038b0d043a26ac7a58111088e06d4090411780da0b5c67987cf15de1634230821118860ee420284a9023201241b48d2c80e7333c039880109da13bc57084c90191025e01189df0c020f9c47381b310fa0f642548b870c86012408b807c80e73d2c0558023161215a41b9821d155e0684036801f19e613c43e78aef0572283c23b8a35109e12a46eb406d9e6a172c1148d1f03d60e8c0e5806c803b3b9c5848b07003a27dc4ef865d161a15a40338373043a22ac0038639136a33244938447124a27246798a53104225c409a401d9b9a32e42b98d4307f22c6c7018e6b19f2019c1ed8ebd06ae226c0038b09040a2c1c5b08ccd01922b8427688010cba008c17a8b0d0ad20dcc10e81a11d52007467987d915de16347a582110aaa0ee45ce83d710fe3b1413b8ab6803b373465c85731a860fe458d8e031cd633e403383db1d7a0d5c44d8007161208145838b61199a032457084ed1002277c32e88ab155e3cd42e5822903d601b40e5801d074501b62078aef07e5007679a8b07161a087414c8d1f1e96047c0bf4017962e019c1b78b0d13ee00a401184111b9a32e42b98d4307f20d5c72b8b1b1c06226c0038b09034208141ed8ebd053208742b4859908fe161420383ed199a039c07283ff16c2032403985091e6a1f9c00b87370ac20074277812b02721bfc5d082ad0846008c17a8599043a104472b857f012e151407b8b4902ae04cc19d40179156373465c85731a860fe458d8e031cae001c584820500ce0dbc586856907da2d8423f8ccd0192142410e8599034216141ff806d139220846518299002e363c73586df13be2b840a080f707ce04a409c81308283019c5868599000e2c240d0858501ce03940398f351b1e373472b8205197215cc6a183f91636380c1b7856907da2d8423f8ccd0192142465186df07b63af41ab889b1cd62b842768423012d04ce1d48ea88263008c0ab84cf1d52369c4da897119c104ae0118d0b1c5238644c0833b05b2346a094c87114f20f5470c41279bc6057c7408503096d02f605e86d4823f02b40c0860107ce239c494853310e2289c51689650eee18246688bb4822b11543b8407986fe0daa003c007079101ce10e8c450d550116586821d06e615a407e401f940e2c5c10e87ce800f2ac458680671612001c58b821d008a2c1c14d847f003e021457780b5108a341c06e84b9014601e200fcb0d008a2c1c14d8007162e08745848ab100ce007c0398aef108a341c06e84b900f1028e0428ae715c62bbc4dd8ab1004627dc3a384a115121d343a2874f0612302c63d862d0d6e375463688c909ed0216450802307e2198c33385370b6a1d1430e88c7034901e64fb807880e7) (q (ReplayFast.packedGroup 6 0x2d6479a8d551a8610645848b0b1b4a292c24d8e030c2a0ab4211859506e608742b485cb035e181455c88ab0112132c235846d08ca15ac7a58b07199a092c4248b6104b61c2c61389df0c020c9c43e815f1d8a03dc68f807b1dce2e7456a8f67073e145c0e5840e811300b45898b0d000e16541b9821d0ad214d203dcb070fce001c0d7802309ca10443d888850b7a01cc31582e0805b033c016891906e626d43348b0b0c7220446cf8bdd0eae2b4c1d8838701e607e2016c0070b2a2c3410e80cf0046001c0448313161a2c2c069845b000e2bb43348b0b161a15a40118305018601ec04188ab17fa189429d82c9005a176a03dc3b1000e119423689b50cd21d5c58680c300f62b4c5768ab10e9226d433486391022367c5868569000e0fb45b888d50a7633c416483410bb6032469c407b8da20cdc04989b50cd21d5c14687490c7220446cf832b11aa2784353821916fe25dc03d4093960e017460b80ab0536321c0a1809281a718e44da800700462c2427280ae819f033c1b9838512322c2458580230112001c5868595035e181410e83130c7226d42728ad30ba2135423680991b462c1a067cb0916162c3410e8089000e165401184e5136a18e418980af08da026422d846b035e1814558856916162b4c5838023000e0c4c31c89b5115622244ef8601019e367c46a821914be18940888c230f62245c2de865312522acc164886306f20e52067cb07000e208444282710f620a7c6a2819909fe297c10c40af843a2c240d785950ad232dc26a838d0a8210ec2e84089800e16540578089161503261d08394811318e40118b0910220dd458681f10cd22ae44da8569000e13943a488ab15da157c0ba821d193e185c1e280c908da11942668d1905f2062c5c48089030503262af8b0d0ad214d2057cb0d000e165458481af0c0a087455c8b0b0c7226d42b4802309ca22ac0648d1d08b60e34241886505061e1c2e880af096226941de8da3063e14f419b8a69160e1f542a38c7b053602ac502814b19a605a44108dd5063a367c2f581c703c60b140a6815d1aa103264558b0d000e16540d78605043a2c2c31c89b50ad22b4c4fb80af018a2c1c63d8a8501b2037441085db169a36c46cf838d0c4e13143c38a5f038e038a062c0070b2a181445589f7043a2ae431c89b5181a309c4ef86011a8a0e345938a5f08d611b4071856b018a2352057cb0d043a001c0d785950ad20e1423f83ed0e16003c5de853b015e21f423584270f621532005c799001502ee0aa87988173001c22d8593070a2ef458640b7960e180400384cd0e0a1edc2a68c730cd502be5858b130c722c1c30080070b262ac40d7821d056e0794007846b13be1ec444281d1136a2acc01b860a800f001c58540a3936a243c1b8409797162c8a042c7450be2384a041c0c30ea1001e0038aed13a5014e4fb80eb162618e440887571b3e25c419585d90d9a038c4b48b7e80373cd4029801a81032b34472816102f101ee5898ad3094901be4fb8b1315a6358424f406d844e0364134406793ae20d202ec29b00b9011679a83db1d7a2e342468e030089018e73584ed09de343457040619cd634ec26940459a9e1854012cc39055a018200bcf4b0241001e012800711420f02003c045161a005c58b8025000e0a640338b0908fe018c0a3806d15de0212036c8451a0e03742554063804a018c5778ab11345018e0128017162e2c340228b0908fe087405a80a2808b009400b8b17000e2c340338b0713b601b415a8063065a009403389bb002e2c1c586800700da0ad403189cb162e246c2ea80450a9608742bf40458cba2ffc02284a080c72c5c03187470bc501b65838025002e2c3458b821d000e019c584806306b62bbc036854b0afd01b658380250cba001c00b8b1716122c34033806306b62bbc4e48821043a01cc306857e80c7068432e8dd9043a26ec14c802308220dec2cc8b910b0a20841f780af00e627dc5448891178a13dc06988c9163d015e586845d02ee08e411a402593ee005c58b80250b322bbc02b4025804a0f22030cc6100d900ae20d8222804b005c586800705322c5c10e8b0900562c1c011802500ce01844eb88ab13ee068420380b505ea15a40558a05048601ba015cb0d000e0a6400b8b17043a2c245008067016a272441084251156275c01180250056018c573807b023627dc511836300dd01ee58682ab0225018e00b8b09162e2c3410e80b5000e272414c8a010046019c012802b00c627dc02b4063802e22ac410842516122c3458b821d08fe018c573898912e2044a031c0071612005c58b8b0d08fe275c4558aaf084a27dc10e8a73125e288c15586b513ee24bc51187830d82042a015cb0d043a0a6428785670302105c174877100ca11a425c80b903f6010c0fe81cf1b0900961e48017162e00945778599010100960038b09034222ac5868017162e08740338023016a27242c2882100f60b5c278814707de045466b80250fde020c1798b0700f2115a012c54b004a00ac22f8063095500960128881136d020e07a887b13ae22ac55780230fde1ab44b88743123a095471680db019d01ee5848007002e2c5c58689c9104210944fb85cb1e6a0a646c781a10b0a39ac72b8dcd197215cc6a183f91636380c1ab889b10f62abc45a821d1b4a019c1d68785160e333c443852708fe) (ReplayFast.packedGroup 6 0x32240314003962e000c10e8b0c8007001c5858005000600cc004821d1619002600380090b2a116c4338b0b000a0024003859503762c1c4ef865d161a2c4c4da800708b6008c2b4838d0906220c43284b08013002410e8b0c801300f400480051616000c1508007037616540368a9501ba176c63d837300462c34077856901560a941538ce9126a1524059804909b210c427040099616001c0028595007a0dcc58685690fce24ac58381bb00a20074004870910362a2c0398dd319be288416c8a430c1200c415485ff0046001c1898b0d0532189c1d384bd00ae1a5a018cb0b000e16541b985690fce24ac66f87091516288452186091ba60b6440d88ab13be2abc31384bd0062132c2fb4031948602f4448401d803a0874586401d961600140018031003a001c2ca803d0046139417a82a11a0e06ec148804986e6001c00281bb0b2a008c58680ef0ad202ac15282a7168a344c27d8430806300c410e8b0c806300f41b980070b2a2c342b48031000e132c29a40319616001c00280030b2a00f41b98b0d0ad21f9c4958b0700121974384881b000e16545458cdf1ba601cc51082d9148600c430487ef0d1a25c4633403d80122c2c384881b000e00140dd8595162626d431c85b115a6087c32480511746367c0e08074806716540dd8b0d0b0a0a642b480ef01ba01b44d74009801215a4586401d800e11b423585950046016c1e14009800e00145858003037616545868585001208740038023161213940dd8595028e116c5ac88ab162626d431c8483071a00cc18c844880132c240038b0b000a000c2ca81bb161a101c14c821d0046139401e8373001222dc189831f06322ae400e8b07184e180402c846d0bb6121405481f303da05dc0d983d307b212a4321804902de01f40b8815302a101660038595161a00f410e853e803b2c3410e80ef051100265858007000a000c2ca8b0d043a00f41b987e71612272413e8821053206ec30280230012181c151801d0bfe01cc02b8bd715ea010c2ed8485015205dc1be4009800e2c2401184e516160014001859513263d2c586803d06e608743f383db0b963cd44e4827d104206ec2038da51b9a32e42b98d8f0196350c1fc8b8d1c06202475e827900122c2c0028003000e2c2401184e50b2a2c341b981bb043a26d431c80af08d611b41448c93018a2c1a004cea91a9e0164235846d0512324c5838ccd1946092c77381071872185442482ad18c2347c7738e6b000e2c2c00280030b2a0f6c2e58f35037618146e68ebd084a01cc72b8ae11c3607742a2840f03960e7c7b38ad5173a3b146f18127001230d202cc0070b2a2c3410e853e807b001c5858005000616545848b0d139220840dd85850532181410e802309ca2c4c4da863915a607546cf85eb007a22dc18d831f06322ae4038891913f224ac5a6848501521c540f6893505162f3c61d403d800e2c2c00280030b2a2c2458689c9104206ec3028b1303aa17ac31c89b51b3e36c4569827d0532087401184e513ee00cc235846d0512324c58388d50d9e038c466803d0546298452f862518560fa40ff8a7f00b21c640f14071889230340778b06807b2c2c0028003043a001c2ca81bb00462c242728b13136a18e4569803308d611b41448c93018a2c1a019c4d5071a1742002c007000a165200cc7331562337c2434005800a2c3410e87330ad22c2c40d8007151627dc384823700662c2c3998a8b046e2c3440d863915a600b458380ab053608cc0ad801880672c4c1b98b590fce0a1451088910c6619245af8033015631ba019cb0b0c6619243ed8b070cba25c40cd89e1120900b656989b50e662a2c11b89f71562206c076865d11aa0bf2010c46b08da13342b5401996161c244fb881b0c722b4c32487e505f9001600385950042008c0038019062600b45898373161a15a458484e5043a2aec56e803d197215cc6c780cb02062e3419e8021000e00b45898b0d0cd22c2c4088aed043a347455d8e5710460064584802309ca0c4c56e85cb1e6a0dcc2b485ff07b63aa46d28a4b1a86355475e8b61048a0bac04188ab01fa10247a58ee7199a226c00283e91a9e027c1048c39055a168c4248032807b2c1c07e403398c20a5c10540218046001c00c8313005a2c4c5868b0909ca0bd401081af080e08742b4843d013207bc055846d09f229aa010cb07005a3aa475e8b1307b632e40818d551a8610645848b0b1b1e36945258dcd093615cc0658b8d1c0620244178d4f161a08742b48373000e2d643f385cb1e6a008c00c82eb1e9606bc302873716c200847738c39109200cc2368099199a092c193851318a20ab46308d1f03ba103c0e5839f1ece2b545ce8ec5052e395c4dd8b2513de277c30080f880672c240118019000e00b45898b0d06e606bc20382f5043a0c4c27284f9054e13542828b2106aa222a010c007004608741b985690c4203940738b4c8033001c2ca802d16260dcc5868007125608742b48b09035e01ec0f886691572008c272874915da22ac0ba8b890536281438a82331bd600cc133803d08d611b4232861f051606240c282f7049237b419b8c9f14921fbc5af8e1b0a8a091c00c802100e20bc41db403d86e615a429a4033853600f4129833710a200cc05082c280f700b47548ebd16260f6c65c85731b1e032c0818b8d1b9a12346a78b0d000e))) (q (q (ReplayFast.packedGroup 6 0x2c5c58888a115321c240158b0d043a27dc01a8b11161a27dc01683c8806b2c4c56989b110be36bc0db878d071900b658b821d15ce2b8c576802b001200b401a8b070042189a016cb17043a1ccc54c8709004600b42b480871c36189c1b98b4d0c1a013c235846d099a132c01080d1191e09b42de8a3d147e32144de86d30a42013446288b913a2300c3c086030c9900d63848a99005e00240158b17043a0e4c531873315da00d44ed802b162e08740c7802f0012298c3998ae715c62bb438480370e2628dc2918a3d147e233c2a8851d0da600cc3c040378c7e276c2ef8747165600dc16089ad059e2c5c10e85691c36189c1b98b4d0c1a133401080d1191e16f415e86ba806f177c605852e806b121c697829f035e301a019cb17043a2a642b480871c36189c1b98b4d009e133406888b9137a09b2018c301036d00b658b821d15321c243138e1b16b2281c235846d0c1a25b414285ef0bca1e840d18a990e121f44580876303622e0a015c59d162d003e4d886390cba179c40d8283001d008e583805d018e0a6c63a82e7094604b407d8b6c803b349c583400f8c121a7a006cb17140230dc1a98381045633ca004cb59162d001e58380c700ba3852001c0c70cf629dc5834001800e00042ca8b1680032c5c003800300022d645864003961a00ac00384cd0c0a0874236846b08ca281c00780011616008c00e8007005611940018a07125e2ac458684cd0c0a12f410e846d08d6008c007831300022c2c17a8031005a10e4621829b0042002428a826715da2aec15787390bb6117c16780a501360034635830b05e61fbc18782c3012a15c45948cab15ea0b1452686c70dba04ba016cb0d0062008c00082f5000e00ac2328003140e24bc55884cd0c0a0874236800f06262c1c4ed82ab11220b1451b88730e2a1c4c598802d000600ac503800708ca32ac56c8adb160e276c25e846d08d6008c007831300022c2c167891d0d22176c36686cb00862dfc27b86e705b20cd45b7873a805b31ac36b82c90e9a19642fd81870bb6117c57a841d06be0d742a2894314ce019430c84f2803b2c2440d87091516138c2f5801d1886008401a82af19061fda00ecb090e121ccc1598a8b046e2ac400e8003160e276c155802d11222f7c56d8ad900d214843a1837b0d6d00c6003802b08ca000c503892f156213343028b0b003a0874236846b021a00c40158007099a181425e821d08da11ac5038023001e0c4c0008b0b000610e4621829b0042002428a8aed0e920abc2ed845f06620b3c052800d18160b040828c6b025e0c2c43c87970dc60eca018cb0707ca276c304829f1056074441988290d2214cc13887b1104200c40018905130a0dc449e8a8c806328dc53387130ef621e419882c0805b000c155800313ee32ac210402b800621ec0158001161a08742cb8d7f0e2a124c0158001161a08742cb8b0b160e197400e88ab0006275c58382ab1086044a015cb0d00ee0002007c00f1619007640f8424801f001c00784cb000e003c26680070056003c236846b003a2ee42b5401d80560074302821d000200c4583402b800e003c2658b09003b2c2c001821d000e06bc45a86030046003c236846b0002019c3008b071a1e310c1578aed15fa302c49b843506f1003e10e862700010026410881118f5000658b8b0b00060004584881b0e662c4c4da890f068500060048b0b003a00240008b0b161a000c58980e1000e1654011890f05d606bc4da8639043a211444286691b3e003a00ecb0d1626008c00382eb035e26d42ca860500062c4c05189d9121e1adc31c8ad313ee1764007893f12d225046cf81591465003e5588b130c7201bc00140099562001c2ca8b0b162618e4001887b001e2c2440d8733003a00245868b13000622d4301800106ce0a6c3d4401d8a0e26d448789d701e2297c12783ab062e116c1c8860d1b422c344b1821d060d003e589800100060d9c0038595035e2d1c5428b0c80130eb40014001962e000c589890f136a2c2c00380010376008c2ca8009079a2b4c2e28b070cba349c0158b09001e2c32004c0031626243c0118007160e26d412f8595000206ec5858d2700122d1c22d84b110ca2c3465b821d08062a4a007c0070b2a08742fe81bb00460f3458980030c0e017c235846d1ae626d40294009800621ec003859500022c1c5858b130c722b4c4fb800913ee000c5898b0b15a61da4557800f16190026584881b0dda1c2454581d30e0a0024586821f0c92288431f86c7097e271c4e085fd0fb628f415d840c801f001c000802309ca16544c9800310f62c1c4f18b0b162618e410e85fd003a02041038b1300061824007401d904220444e4400f949a0072004c003170a127a000cb1316162c1c000802d1611000601180070012003c2d08ab1160e2c2c00189f7162e0bac6b08000803b0e4417f400f8046001c0048003160e2c4c2dd859f15622c2c58b82eb13ee3584000cb1315a6000c58689b5121e19745d580010d921d5a004c003160e001c65a8a6d16160024584881b162618e40018b07161a0b345698b17000e16ec2cf89e3017208bc4958bc30902003c23587b1016d00265858003160e2c345898b17043a2b4c00381af0b76167c30089e3157221ec4728639045e24ac476800f0aea11ac3d88d61110a07444da8693006e353422940059cd6) (ReplayFast.packedGroup 6 0x744603871f019a006c60d84671e9500565898889156a0052018c03d162622ac4ef865d0221003e01e8b0d001600bc018802b001d00c601e8b13000e00fa007c0310e2e003a01fc8ab13be221c088874d0e8a19c41808122807b2c5c0038b07006a0f245844035961a0a6c063827b108a12bc015874f110d00c613d8b170ad20874679800f07160e24018400f962e15a410e8cf3071217bc00740318e66012c2788c1b02d204f40f4871515621e942db4021962e0874499826b16c633dc39a4019803200d2001c887000624ca00cc9971c0100566d488eb0611003e58b821d0ad230dc1c58cf28013034461b4007962e002c2ca8009000e116c235846d0bde003c20f8b0d043a2b0458487090996133425e893315162e0c3ad833505b2374c3068e1a801f2c5c003846b08da17bc22d8a0700121654005802f16262b4c586821d15822c24384800f06261ccc55884cd097a1edc5458dd304da13cc5c18a8310821d6c16c829f0c6e1c7419a81c902121d0c48b85cf16da300c1648510801f2c5c2ca800708d611b42f78b0d15822c245898a0708b62b4c384821d0012002c55c87330996133425e80151516374c4558577004209b45c1828105b22b9c58388410eb61f8c3cf833913be241c4734007961a001c58b8595043a189a003cb1300322c5c586800f0b2a2ef41c4838b171e349c00340239626243c1a44019801e2c5c2ca802f161a08745de838907162e3c603829f0536006458487d1179219ec6574019805e2c3458b8595043a2ef41c4838b171e301c14d8b070c020a7c2b48b130906003c4eb873311562ad44468651086e136c18181d71655003e0078b1706e616545de8b0c801f002c0078313162e16545898023162e165400c81c5038611d45de8b0c80472c2402584e5035e2dcc26a8441161a08742b4838d158230a424184bb05b211ec50c8a6114be26d406b4019805e1ccc589800f162e165400c800b001e0c4c0048b170b2a137426b8b530a0a2c3410e85431852301c2a3828f1286326c060842f0e361d9448080470faa059c16980e9029e114200cca8b15a627dc586821d00460e34603829f053600644ef8601032e15da007cb170b2a003c1b98bbd1619003e58b8595005e003c58481af161a0874560875d071a301c33d8b07053e277c300803511562ad46c88a6f0ca1003e5898ad3162e16540178b0d043a2ef41c4838b171e301c14f829b160e277c30088ab0e662ad460e84370c6e2bc433d83e304d90026450800f161206bc0048b13162e1654586821d158203441008626801f00245898b0d0016003c58b821d0e121654313856906e6021c70d8a0708d611b401f8b8f009e17bc5c188c91601003e5ac8b168013002400780091775003e0058b0909ca012c5b9844113ee36ba004cb170b2a002c586821d007a012458b859508b62c3410e838d006200bc004804314de298c07685690906003a024cb090e2e06bc1168bc880872c5c2ca845b043a2c1c0638a85038a070c3ea403d962e165422d8b0d043a0e3401889b1001600bc1108ac1161200f43008ae315ce096c56b8a6314de297c00488bb118623d4572821b0ea629c201ecb170b2a116c586821d071a26c41108b07150a07140e187d480632c5c22d89b10b2a2c3410e838d0f7e035c5838a85038a070c3ea400b962200c4450811d162e2c3410e804301be2c4401e80311626002c2b488a11c1a2c1c2e3890b136219fc61e8c9f127100f658888a1162e2c340248b17161a08742ca8043162200c458989b1001600bc22d838d0f7e267c58387ed0fea1ff43fc875d16121e3c5898b170b2a087422d838d162226c42b48483115e1b0c01e8858809300c45898b110086002c7068b070eba2eec5844043962e00c4588804311420472021c0431622002c01882931625010e58680311626002c588845b043a15a42ca808f136233cc1c4838b171e301c14d8b0711421efa01eca59196500de58b821d07ee2d8c56581ad136d00ce67e8b1680632c5c588800b19221ccc5848abb11422ac459c8b0d010e15a41b98595007d00b658b846515d5002e0168b0d00622bb40168b0900562c345738ae31622002c01e8042801700ac0168b09161a2bb40438b170ad20dcc01f8e551b9a00bc6aa827b18ea333407f800b0a3602ec5c68e031136363c10e8cf3047a0f6c75e8d4318a62c1c5888a8911423b9c23886e70d0224cc603867b01a20a7c25c8f4b00662c4445084710e9a1d144d883011b4500ce754801b013e025c01a87aa806300c458b856916222c4c4d88b091512228442f873f15a62bb40158a69158200dc06680d1011600fc26f847480632c44589885f13622b4c54488a108e200cc3a2874d0061010e13d8b1718ea2c1c4ed821d1512228455889f70e8e11c434083090e8a24cc60382cf123a190433880d1053e14bc29985ad097226b43be82bd146d00f6015803c807f2c5c10e8ac101a22d3201ecb170eba2c1c4ed84d1043a06bc043856906e6189c5a6846b08da0b241948bc9007e0abc30186890c82186a01bcb1313622b4c4c686371316265c2c78b17033a071c3ae8532806b2c1c4ef8ca4806727dc286402d805a05f4588402d962e2c444508a990e1200ac0168b0d043a27dc01a8a990eea2bb4384802b00122a643ba8b17043a1ccc45086270066008456b8b06805b)) (q (ReplayFast.packedGroup 6 0x228400280d512661f4423840078006001c017874911562ad40ba8b17000a09ec00489e9161900265868007000a22ac5768ab5159609740d681a90fa9001e5868b17005e2ad4002827b00060354422821d15822c1c49981d1115600844ef899b086d00160028b0900062c340038b13162e1ef45888b5b1775001e0148b2c800b22ac5868005043a2c5a002c003161a2c2455a8733162e0e142b48687000e000c58b8385161a15a41f68b0913be2c342b48ab500060354004861103ca004c266860d0e122e0c2a6800480130f9c4718b070c0610d42ad400780062c3406a8cb5160e10d405588bd116900160178b070c0216ac0808b2b000e14c445681910009001e4ef86011c220f9c4388b2b094e111471a4003800e000c004876a800f002c00683130006030c58b85950012001c0078ab115da19dc09b8b410f76130a007cb0904f60bd40d78b0d043a386c13a8545051e0a7455d83dc801b00bc55880030e9200244158677162e096c58689df111a083c10e872c8013000c3a48aed110e0024003802d1619002658380030e922bb45868887162e001c00d83730b2a00bc55c80c70006002c10e829b0eba15a40f8892b0fce0d3c5848db3169a180c3978945004e1164274875916ea1fcc59a81ab0d61001e00380030e922bb44434007800e2c240018b17161a2c4c3ae8173160d001e0018bb8800b06343e6400380062c5c586821d0016003c20f800707922c2413d8009005631d458383ad00220024015800715c60f245848003001e2c34573800b162e09ec63a8b0713b62fac00289f7156208743a7874d0e8a24cc52e8c07019a19ec068829f097235840068b0713b613dc0d28a3f147a104c31740119ba202c416580430022095c2f78bdb00fe189a008cb07009609ec20f8015186d00365838a230c0209fc71a40098016001c1e48b09009609ec4fb8ab100062c5c586821d001e107c4d18c4f00122c1c1d6800d002e000c58b8007161a00244fb8c4f0e8a004200bcdd11062251c05885d30596005c58383ad009609ec20f8261002a007200bc09d08ba005c2f782db0021005e0488b0713b609ec257810f0cba0044367806b05b604941a98c02802b02341a98911021d00466058b0713b619744e58c1f0d161a42006c003000e002c58b800f161a002458383ad1562268c1e48b0905ea012c13d89f7043a107c006800700062c5c5868009160e276c4fb8c4f043a1d144998c0b0cf60dc460f868b0d2100366e88831128e02c42e982cb06be0d7402189430a8a157429e853b070200745ed807f179100261e48b0904f60874063829b04e61d3c443400587922c245588b170e2e00244d186f3116e098c0024009962e087401580790bde0032002c019006d000e58b800f06e62c342b480030bfe002c00383c9156208741d38009005616344d180048013002c003800f161a00c4008808707922c24001801d162e00d413d821d06e615a41d38e1b0fce09b42038c070cf60a7c14e802315c62b9c584804b13ee107c4ef8601125218c44318399023202c42758c7f144100160438b09003a012c13d89f7083e0ae454d80b1121a0274168805505860d2c1a68bd11695000e0178b17000e002c0078b0d006200441e48b09006a012c13d89f71562107c38588ab13be180443b8ad7000628a45168843001200ac4d182b9110e254c1bb8a9b150e1d3c3a28671013a077c66d8d450d7e11040ca829516fe211c3b7813b05b224ea001c02f000e003c018870b10ee277c4558dcd00162c3400883c91a860c8458b8b09006a333407f83571aaa02ec5c68e0304f239ac62989f71e6a2ac41ed8ebd1dce3d2c001802b13460ddc72b867119f2111c7548d4f034e0092001cf4b005e001c007803111562b5c30089df1b9a002c58680110792350c1908b17161200d466680ff06ae355405d8b8d1c0609e412d870b1cd6314c79a856907b60dcc75e821d1b4a3b9c70d8d8f1496126c6448005008a30e4754801700060e846308ae315ce375c1568347015a01846888de9157e02d45f24009810e2c5c10e84b908ce0022008cab1010e2c5c2b483730066007c00885ff002a0c54020841f04f613c40d68325007222842be8dfe802b2c245458d5a80232c5c1b9821d0ad233cc015808700660344008801f0e16277c30080151be208fc43b8b090e8a021466d8c09053e0652018cb17160e00d41e48b08802b2c5c2b48373043a00546798b09005600ea011c65d18221a2c6a2401d93ee107c60d80bf0d01006e11380a68033033406884aa802b031c58b8373043a2bcc14d87cf08c23022007c007002a2c5c003800f1b4a37340178d55006a333407f8019000e0f2200ccd4318a6126c6c78a4a802b0f24584400f802a2c240078b1315a61ccc5458022802b2c4c0078b1704f62c3400a802b18ea007200acb13001e349c13d8b0d000e2c5c58380c7053612bc3a78886801f001c00783c91611003e01e802f0c02277c0038ab500622fac5738ae30056003c6e68b17006a33344e680ff06ae355405d8b8d1c0620bc58685691d7a2c4c569821d1d4e3b9c4fb8889002a395c04f8019162600f40188beb0e9a1d1421440199ba2149c01f888d1a7a12cc00c8645068a2cac00d8a9f1b1224a47a58a2b02da08ec1188a2d058a33ec14388fb05c63162021cc070352370201fc29f1052) (ReplayFast.packedGroup 1 0x5858001000600142cc8b16800b00143a48aed1922000c0038b170f7a2c42002cb17000a08745864005800e2c5c00187bd1622))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x408a008008000004080002000000000000000008000000810000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x408a008008000004080002000000000000000008000000810000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x408a008008000004080002000000000000000008000000810000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 59, 87, 157, 175, 182, 207, 219, 229, 231, 235, 242] 0x408a008008000004080002000000000000000008000000810000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
