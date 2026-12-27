import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ba35469855)) (.fork (leaf 0x1b61742d853) (leaf 0x1378be))) (.fork (.fork (leaf 0x1620c416811) (leaf 0xb1d5c2b6)) (leaf 0x1b22844c889))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1021c437851) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1298a2)) (leaf 0x1e22c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xd1d9c244)) (leaf 0x14227c48821))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x18624c41803) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x103e00260)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1f23646b8c9)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0xc2d7e23c)) (leaf 0x17a2844e81d))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x6604c)) (.fork (leaf 0x1ea1d432835) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xa212422809) (leaf 0xf85e925a)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1d239454869)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xdedb624c)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0xda1ac32863)) (.fork (leaf 0x340580a012223846010) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x134838)) (leaf 0x1ae31c61847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(prev h 0 4 (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 9 5 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 23 7 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(inc h 5 3 (by decide))⟩,(up h 78 [80, 94, 14] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 20 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 13 3 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfa1742a84d) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0xb9d6c236)) (leaf 0x1b627c4d88b))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0xf21d439855) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xca13424845) (leaf 0xf05d9256)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1d2394718a5)) (.fork (leaf 0x1d21e434867) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xd8daa248)) (leaf 0x16a2b4548a5))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x720dc1a833)) (.fork (leaf 0x15a2744888d) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x109e0c416)) (leaf 0x1fe2fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1be36c4d85b)) (.fork (leaf 0xea1b432845) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xc9d8c240)) (leaf 0x3785f0a013e2584701e))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1322240c809)) (.fork (leaf 0x1021e43a839) (leaf 0x160eba296))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xfedf625e)) (leaf 0x1141b9)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1f63cc718b3)) (.fork (leaf 0xe21bc35867) (leaf 0x144858))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xe3dc024e)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1f636c5d89b)) (.fork (leaf 0x16e27c4c897) (leaf 0x1568fc))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x114621440)) (leaf 0x1ae35469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 2 6 (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 18 3 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(inc h 11 5 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 25 5 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 7 3 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 22 4 (by decide))⟩,(bitC h 27 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 14 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 28 5 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ba35462855)) (.fork (leaf 0xba16c2a84d) (leaf 0x11de34270))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0xb5d64234)) (leaf 0x1b62744d893))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1e61cc31833) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xecdd2254)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1be36c6b85f)) (.fork (leaf 0xd219c32849) (leaf 0x1408d0))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0xd55a3246)) (leaf 0x16629451883))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xea1941a825)) (.fork (leaf 0x11e23445883) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x106e06262)) (leaf 0x17a2b44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1f63746d8cb)) (.fork (leaf 0xe61ac33863) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0xc658523e)) (leaf 0x3705e0a013a2684a01c))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x640a813024043084)) (.fork (leaf 0xee1cc33837) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xfbdf025c)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x2023c4778d1)) (.fork (leaf 0xfa1b43584d) (leaf 0x144e82286))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xe0dba372)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x16a2744c895) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x11161b434)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(inc h 1 5 (by decide))⟩,(up h 77 [78, 73, 109] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 17 3 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(inc h 10 5 (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 24 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(inc h 6 3 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 21 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(prev h 13 7 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 27 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xbe16c2781f) (leaf 0x125643484))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x11d88a)) (leaf 0x17a2744d895))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x85)) (.fork (leaf 0xf21d432855) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xce12423843) (leaf 0xf45e1258)) (leaf 0x1722dc598a7)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xde1b43582b) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xdc5b124a)) (leaf 0x34c3985b0a814e28843026))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xba15426845)) (.fork (leaf 0x15e27c4788b) (leaf 0x151872))) (.fork (.fork (leaf 0xe214426849) (leaf 0x10ce12266)) (leaf 0x1c632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xcdd94242)) (leaf 0x1822844f89d))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0xde13c1780f)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14c868))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1308b0)) (leaf 0x1f62ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0xfe1bc3582f) (leaf 0x14968b514))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xe65c5388)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x2b3))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x11762726c)) (leaf 0x1e636c6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 78 [77, 74, 94] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 19 4 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 12 5 (by decide))⟩,(low h 83 [84, 81, 91, 67, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 26 4 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 8 4 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(prev h 15 4 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 29 4 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1b235462855)) (.fork (leaf 0x1b616c2581b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x11a804)) (leaf 0x17627c4e89b))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1e61d439853) (leaf 0x14d693524))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xeadce252)) (leaf 0x1e22c456831)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1c237c6d89f)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x123816)) (leaf 0x14227448821))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1422741081d)) (.fork (leaf 0x19224444809) (leaf 0x1686c9590))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x105603262)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1b235c4c859)) (.fork (leaf 0xce19431823) (leaf 0x13c848))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xc4581300)) (leaf 0x1ba2744681d))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x79072)) (.fork (leaf 0xf21dc39837) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xd214424809) (leaf 0x12e8ac)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3dc3f8780ef1d43986706e)) (.fork (leaf 0xfa1b435865) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xdfdb836e)) (leaf 0x15e2b45582b))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x2023e440879)) (.fork (leaf 0x16a2744a893) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x110619430)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 16 6 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 24 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(prev h 5 6 (by decide))⟩,(up h 78 [70, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 119 [120, 117, 115, 127, 103, 55] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(prev h 13 5 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(prev h 27 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xfa1742681d) (leaf 0x13a844))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0xbcd722e2)) (leaf 0x1b62ec4d893))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x110a1f)) (.fork (leaf 0xea1cc32835) (leaf 0x148860))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xf25dd256)) (leaf 0x17a2d459835)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1d21a432849) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x12589a)) (leaf 0x15e2a4538a3))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1722d41c835)) (.fork (leaf 0x11718d) (leaf 0x1508f0))) (.fork (.fork (leaf 0xc214427811) (leaf 0x10ae0e41a)) (leaf 0x18e31461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1f636c6585b)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xcbd9031e)) (leaf 0x2f85009f1342584701e))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0xba1340e80d)) (.fork (leaf 0x104a07) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xffdf825e)) (leaf 0x17e2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1e638c59873)) (.fork (leaf 0xde1ac3384f) (leaf 0x148689510))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x128820)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x115623444)) (leaf 0x1b635469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(prev h 3 5 (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 18 7 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 25 7 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(prev h 7 7 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 22 6 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 28 7 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfa1742d81d) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xe60d419813) (leaf 0xb7d68236)) (leaf 0x1b62744d81b))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xee5d53a8)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1e6394718c3)) (.fork (leaf 0xe21a433829) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x124818)) (leaf 0x15a2a4528a3))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1962ac45883) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x108e0a264)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1f63746d85b)) (.fork (leaf 0xe619c31843) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xc7d8830e)) (leaf 0x14227c4781f))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x12620c09803)) (.fork (leaf 0x1ee1dc33837) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xfcdf23e2)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1f63dc79873)) (.fork (leaf 0xe21b43284d) (leaf 0x145e84286))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xe2dbe24e)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1aa2744a815) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x11361f26a)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(inc h 2 2 (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 17 6 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 25 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 6 6 (by decide))⟩,(up h 79 [80, 71, 15] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 21 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 14 4 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 28 3 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1be17c2781f) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xc0d7a2f2)) (leaf 0x1422744a88d))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x4f01e)) (.fork (leaf 0xfa1d432835) (leaf 0x1498e2))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x12d82a)) (leaf 0x16e2cc53897)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1f23a4728c9)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x1428d4))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xdd5b324a)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xda1ac2684b)) (.fork (leaf 0x16224447889) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x10de14266)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xd219c31827) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x122814)) (leaf 0x1c22844f899))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x16a2541a815)) (.fork (leaf 0x12622c41803) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x102dfe260)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1f23d4798e5)) (.fork (leaf 0xde19c2782f) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xe75c738c)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1f63cc6d8d3)) (.fork (leaf 0x1422644a889) (leaf 0x2bb))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x118629450)) (leaf 0x1e635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(prev h 4 6 (by decide))⟩,(up h 78 [80, 74, 70] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(inc h 12 7 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 26 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [10, 26, 74, 90] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 23 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(prev h 15 6 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 29 6 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1b617c2d81b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0xb2d5e2ba)) (leaf 0x13e2744d893))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1021041e831) (leaf 0xe9dcc252)) (leaf 0x1822c456831)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1fa3746a89d)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0xd259d338)) (leaf 0x1c22844f821))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x13224444809) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x131832)) (leaf 0x1822f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1f23646b899)) (.fork (leaf 0xe619c32863) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0xc357f2fc)) (leaf 0x13a2544681d))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x6a054)) (.fork (leaf 0x108175) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xd212422809) (leaf 0xf95eb25a)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0xe21b435865) (leaf 0x14267d284))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xdf5b736c)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0xee1cc33863)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x153876))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x10fe18268)) (leaf 0x1101c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(prev h 0 6 (by decide))⟩,(up h 77 [78, 79, 73] (by decide))⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(inc h 16 4 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(prev h 9 6 (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(prev h 5 4 (by decide))⟩,(up h 78 [74, 70, 14] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(filled h 41 (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 20 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(prev h 13 4 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 27 3 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1ba1742a84d) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0xbbd702de)) (leaf 0x17627c4d81b))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1fe3ec798db)) (.fork (leaf 0xfa1d439835) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xca15426845) (leaf 0xf15db256)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1d21a433829) (leaf 0x141852))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xd9dac248)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xea1cc1a833)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xe214427849) (leaf 0x10a60d418)) (leaf 0x1fe2fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1ca1d432845) (leaf 0x13e84c))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xcad8e240)) (leaf 0x3785f0a013e2684b01e))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x19222424809)) (.fork (leaf 0x1021e42c839) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xff5f725e)) (leaf 0x17a2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1f63cc59873)) (.fork (leaf 0xe21bc3582f) (leaf 0x147e88288))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xe45c124e)) (leaf 0x15e2ac5388f))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x114e22442)) (leaf 0x1e636c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(prev h 3 3 (by decide))⟩,(up h 77 [79, 93, 13] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 18 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(inc h 11 7 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 25 6 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 7 5 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 22 5 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 14 7 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 28 6 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfa1742d84d) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xe60d419823) (leaf 0xb6d66234)) (leaf 0x1b62744d88b))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xeddd4254)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1d21a433865) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xd5da4346)) (leaf 0x1c62cc51883))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xee19c1b827)) (.fork (leaf 0x19623445883) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x10760740c)) (leaf 0x1822fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ba36c6585b)) (.fork (leaf 0xd619c31823) (leaf 0x12de54278))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0xc758723e)) (leaf 0x2f05009d1342504601c))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ee1dc39837) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xfc5f13e0)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1f63d479873)) (.fork (leaf 0xda1ac2682d) (leaf 0x145683286))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x12789e)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1aa2d44c895) (leaf 0x15587a))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x111e1c436)) (leaf 0x10f1cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(inc h 1 7 (by decide))⟩,(up h 77 [78, 69, 109] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 17 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(prev h 10 6 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 24 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(inc h 6 5 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 21 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 27 7 (by decide))⟩,(bitC h 36 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfe17c2d81f) (leaf 0x126645274))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xbfd782ee)) (leaf 0x13a26c4681d))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x87)) (.fork (leaf 0xf21d42a835) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xf55e3258)) (leaf 0x1722dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1e23a4728a9)) (.fork (leaf 0xd618c2582b) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xdcdb224a)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0xde19c27847)) (.fork (leaf 0x12223c46889) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xe214426811) (leaf 0x10d613266)) (leaf 0x1aa324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xee1a433863) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xced96242)) (leaf 0x14227c4e821))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x13a2540e815)) (.fork (leaf 0x20220438861) (leaf 0x1646c1298))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1025fd260)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1de1bc3584f) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xe6dc638a)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1be36c6b8d3)) (.fork (leaf 0x1422644b889) (leaf 0x2b7))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x117e2826c)) (leaf 0x1b635c69853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(prev h 4 4 (by decide))⟩,(up h 78 [77, 70, 14] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 19 6 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 12 6 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 26 5 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(inc h 8 6 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 23 4 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 15 5 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 29 5 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1b23544a855)) (.fork (leaf 0xc21742d84d) (leaf 0x138840))) (.fork (.fork (leaf 0x760d419823) (leaf 0xb4d62234)) (leaf 0x13e2744d81b))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1e61dc39863) (leaf 0x1468dc))) (.fork (.fork (leaf 0xc611421803) (leaf 0x12a824)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xe21a433865) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0xd45a1246)) (leaf 0x1c22844e821))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x7a0d416825)) (.fork (leaf 0x19226444809) (leaf 0x168eca592))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x105e04406)) (leaf 0x17a2d44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1b23544c859)) (.fork (leaf 0xd619431843) (leaf 0x12be50278))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x11f80e)) (leaf 0x3705e09d1342504601c))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x610a212422843084)) (.fork (leaf 0xfe1dc39867) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xfb5ef25c)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x114a27)) (.fork (leaf 0xda1ac3282d) (leaf 0x143856))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xe05b9370)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x2023fc4087f)) (.fork (leaf 0x1aa2d44a893) (leaf 0x154878))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x110e1a432)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(inc h 1 3 (by decide))⟩,(up h 77 [78, 79, 13] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(inc h 10 3 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 24 4 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 21 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(prev h 13 6 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 27 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xc217c2781f) (leaf 0x124e42274))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0xbdd742e6)) (leaf 0x1422744d895))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x2023fc7d8bf)) (.fork (leaf 0xea1cc2a835) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x12c8a8)) (leaf 0x17a2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xdbdb024a)) (leaf 0x16e2bc538a3))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x15e2444788b) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1338b6)) (leaf 0x19631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1f636c4d85b)) (.fork (leaf 0x390360680ca18822024) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x121892)) (leaf 0x14227c4e899))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0xda1341680d)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1005f93f0)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1de1bc35867) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xe5dc4250)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1368bc)) (leaf 0x1e635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(prev h 3 7 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 12 4 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(prev h 22 7 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 15 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xc21742a81d) (leaf 0x1398c2))) (.fork (.fork (leaf 0x760dc19813) (leaf 0xb8d6a236)) (leaf 0x1b627c4d893))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1478de))) (.fork (.fork (leaf 0xca15422843) (leaf 0x12b826)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1da3a4728e3)) (.fork (leaf 0xf21a433849) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0xd7da8248)) (leaf 0x1ca2b4528a3))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1622b41882d)) (.fork (leaf 0x15a2444688b) (leaf 0x14f86e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x10960b414)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1f637c6d8cb)) (.fork (leaf 0xe61ac31843) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x120810)) (leaf 0x1be2fc4f81f))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x18620c21803)) (.fork (leaf 0x1021e43b839) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x12f8ae)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1ee3cc71873)) (.fork (leaf 0xda1942682d) (leaf 0x146685286))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xe35bf24e)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x111195) (leaf 0x185703604))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x113e2043e)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 2 4 (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(inc h 11 3 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 25 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 14 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 28 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021842f821) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x11e80c)) (leaf 0x1ba2844e88d))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x5702e)) (.fork (leaf 0xea1942a835) (leaf 0x159eac292))) (.fork (.fork (leaf 0xb212423809) (leaf 0xf75e725a)) (leaf 0x16e2cc4b837)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1f23a472869)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x14167b284))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x12681c)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xea1cc2a853)) (.fork (leaf 0x16224446889) (leaf 0x152874))) (.fork (.fork (leaf 0xe615429843) (leaf 0x10e615266)) (leaf 0x1ca35462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1c23746d8d5)) (.fork (leaf 0xee19c31847) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xd0d9a244)) (leaf 0x1822844f891))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x13e25c0f817)) (.fork (leaf 0x18622c41803) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1035ff260)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x108a0f) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x10613f) (leaf 0xe7dc838e)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xb0d5a2b2)) (.fork (leaf 0x1b22644a889) (leaf 0x2bf))) (.fork (.fork (leaf 0x109159) (leaf 0x118e2a452)) (leaf 0x1e636c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 78 [80, 70, 110] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 20 3 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 26 7 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 9 3 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 23 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(prev h 15 7 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(prev h 29 7 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1aa34c62895)) (.fork (leaf 0x1b617c2d853) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0xb255d2b8)) (leaf 0x1b22e44c889))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1021c436851) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1021041f821) (leaf 0xe95cb252)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xd1d9c336)) (leaf 0x1822844f821))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x13a26c0e81b)) (.fork (leaf 0x18628c41803) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x103e003fe)) (leaf 0x17a2ec5683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1b235c64859)) (.fork (leaf 0xd619c32863) (leaf 0x12964b276))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0xc357f23c)) (leaf 0x1ba2844e81d))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x6704e)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xb212422809) (leaf 0xf8dea25a)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xdf5b724c)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0xde1ac33863)) (.fork (leaf 0x16626c49883) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1348b8)) (leaf 0x38c398670c818e30843046))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(prev h 0 5 (by decide))⟩,(up h 76 [68, 92, 108] (by decide))⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(inc h 16 3 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(prev h 9 5 (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(prev h 23 7 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(inc h 5 4 (by decide))⟩,(up h 78 [80, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 20 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(inc h 13 4 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1b235c698c7)) (.fork (leaf 0xba1542681d) (leaf 0x12263d272))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0xba56d236)) (leaf 0x1b62ec4f89b))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1fa3ec798db)) (.fork (leaf 0xf21d439835) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xca15424845) (leaf 0xf0dda256)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1d21a433849) (leaf 0x13be704de))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0xd95ab248)) (leaf 0x1ca2b4548a5))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x7a0ec1a833)) (.fork (leaf 0x15a2744680d) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xc214427849) (leaf 0x10a60d264)) (leaf 0x17e2dc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1f636c698cb)) (.fork (leaf 0x1ca1b432825) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xca58d240)) (leaf 0x3785f0a013e2684701e))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x15222414809)) (.fork (leaf 0x1021e434839) (leaf 0x160eba572))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xfedf63ea)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1f63cc71873)) (.fork (leaf 0xe21bc3584f) (leaf 0x1448d8))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xe3dc037e)) (leaf 0x1622bc5388f))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1da394568a5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x114e2226a)) (leaf 0x1b6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 2 7 (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 18 4 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(inc h 11 6 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 25 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 7 4 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 50 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 22 4 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 14 6 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 28 6 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ea3746a855)) (.fork (leaf 0xba16c2a81d) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xb6565234)) (leaf 0x1762744d88b))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1e61cc29833) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xed5d3254)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xd219c32829) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0xd5da4246)) (leaf 0x1662ac51883))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x7e0dc17827)) (.fork (leaf 0x13623445883) (leaf 0x14e86c))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x107607262)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610f) (leaf 0x1ba36c6589b)) (.fork (leaf 0xd619c31843) (leaf 0x12d653278))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xc6d8623e)) (leaf 0x3705009d1342504601c))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ee1dc39867) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xfbdf03de)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x2023c4768e9)) (.fork (leaf 0xfa1b43582d) (leaf 0x144e82502))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x12781e)) (leaf 0x1762bc5582b))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ba3544e895)) (.fork (leaf 0x1aa2744c895) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x111e1c268)) (leaf 0x3943a8670cc1963084504a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 1 6 (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 17 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(inc h 10 6 (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 24 7 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 2 (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(inc h 6 4 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 21 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 27 7 (by decide))⟩,(low h 101 [102, 103, 97, 117, 69, 37] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1be17c2d84f) (leaf 0x125e44274))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xbf57723a)) (leaf 0x13a26c4a81d))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x7)) (.fork (leaf 0xf21d432835) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xf4de2258)) (leaf 0x1722dc59897)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xda1ac3182b) (leaf 0x13f677282))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xdc5b1360)) (leaf 0x1131a7))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xda19426845)) (.fork (leaf 0x15e27c4780f) (leaf 0x1518f2))) (.fork (.fork (leaf 0xc214426811) (leaf 0x10ce12422)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0xce595242)) (leaf 0x1c22844f89d))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x7a0d40e815)) (.fork (leaf 0x2022043f861) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x101dfc260)) (leaf 0x1f62ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xde1ac2782f) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xe6dc6250)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x13225c4a889) (leaf 0x2b5))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x11762744c)) (leaf 0x1b635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 4 3 (by decide))⟩,(up h 78 [77, 74, 14] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 19 5 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 12 5 (by decide))⟩,(bitC h 18 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 26 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(inc h 8 5 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(inc h 23 3 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 15 5 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 29 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ea3646a855)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xb4561234)) (leaf 0x1b627c4e89b))) (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0xee1cc31853) (leaf 0x14685c))) (.fork (.fork (leaf 0xa611421803) (leaf 0xeb5cf252)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1c237c6b89f)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x13866927e))) (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x123896)) (leaf 0x1822844e821))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x14227c1081f)) (.fork (leaf 0x15226444809) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x105e04262)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1b235464859)) (.fork (leaf 0xe61ac32863) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0xc4d82302)) (leaf 0x1ba2f44e81d))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x2102202402803004)) (.fork (leaf 0xf21dc33837) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0xd216424809) (leaf 0xfadee25c)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1131ef)) (.fork (leaf 0xda1ac3284d) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xe05b924c)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x2023f44087d)) (.fork (leaf 0x1aa2744a893) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xea15429845) (leaf 0x110e1a268)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(inc h 1 2 (by decide))⟩,(up h 77 [78, 79, 109] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 16 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 21] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 24 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(prev h 5 7 (by decide))⟩,(up h 78 [94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 21 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(bitC h 54 1 3 (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(inc h 13 6 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 27 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xc217c2d84f) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0xbd5732e4)) (leaf 0x1b62ec4d88b))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ea1d439865) (leaf 0x1488e0))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x12c828)) (leaf 0x17a2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1d21a432829) (leaf 0x13de74282))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xdb5af24a)) (leaf 0x16e2bc548a7))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1722dc1c837)) (.fork (leaf 0x13e2444788b) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xe214427811) (leaf 0x133836)) (leaf 0x19631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1b632c4d85b)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x121812)) (leaf 0x3785f0a013e2684b08e))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x13a2340e80d)) (.fork (leaf 0x1021f43683d) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xda14426845) (leaf 0xffdf83ee)) (leaf 0x1f62fc5d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xde1ac3382f) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1288a0)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x13683c)) (leaf 0x1e6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(prev h 3 6 (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 12 3 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(prev h 22 6 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xc21742a84d) (leaf 0x139842))) (.fork (.fork (leaf 0x760dc19823) (leaf 0xb8569236)) (leaf 0x17627c4d893))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x14785e))) (.fork (.fork (leaf 0xca13422843) (leaf 0xeedd63aa)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e6394718a3)) (.fork (leaf 0x1d21c434867) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x124898)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xde1ac1782b)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x10960b264)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xe619c31823) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xc8589310)) (leaf 0x13e26c4b88f))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x14620c11803)) (.fork (leaf 0x106a0b) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x12f82e)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1ee3cc718b3)) (.fork (leaf 0xfa1b43284d) (leaf 0x145e84506))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xe2dbe37a)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x14227c4e89b)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x113e2026a)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 2 3 (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 17 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 25 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 6 7 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(prev h 14 4 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 28 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1b235c6a899)) (.fork (leaf 0x10aa13) (leaf 0x13b846))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xc157b2f4)) (leaf 0x1422744a81d))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x5602c)) (.fork (leaf 0xfa1d42a835) (leaf 0x1596ab292))) (.fork (.fork (leaf 0xa212423809) (leaf 0x12d8aa)) (leaf 0x16e2cc53837)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1f23a4728a9)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xdd5b3364)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xde1ac2784b)) (.fork (leaf 0x14224446889) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xb615429813) (leaf 0x10de14426)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xee1bc34867) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x122894)) (leaf 0x14227c4c821))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x7e0dc0f817)) (.fork (leaf 0x14622c41803) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x102dfe3fa)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1fa3d4798e5)) (.fork (leaf 0xfe1bc2782f) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0xe7dc8250)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ea3cc728e3)) (.fork (leaf 0x1722644a889) (leaf 0x2bd))) (.fork (.fork (leaf 0x2b03603c0600b21582a018) (leaf 0x118e2a26c)) (leaf 0x1e635c69853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(conC h 4 (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(prev h 4 7 (by decide))⟩,(up h 78 [80, 74, 14] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(prev h 12 7 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 26 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 23 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(inc h 15 7 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(low h 44 [43, 42, 48, 60, 12, 108] (by decide)),(inc h 29 7 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ba3646a855)) (.fork (leaf 0x1b616c2981b) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0xb355f2bc)) (leaf 0x13e2744d88b))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1e61dc3a873) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xea5cd252)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x398370680ce18823026) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x105139) (leaf 0xd2d9e33a)) (leaf 0x1422744c821))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x13e26c0f81b)) (.fork (leaf 0x15224444809) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1318b2)) (leaf 0x1822f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1f23646b859)) (.fork (leaf 0xce19431843) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xc3d802fe)) (leaf 0x17a2744a81d))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x72064)) (.fork (leaf 0xf21dc39867) (leaf 0x14a864))) (.fork (.fork (leaf 0xb214424809) (leaf 0x12e82c)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1da3945686d)) (.fork (leaf 0xe21b43584d) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xdfdb824c)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x2023c440871)) (.fork (leaf 0x16a2644a893) (leaf 0x1538f6))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x110619268)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(prev h 0 7 (by decide))⟩,(up h 77 [78, 79, 69] (by decide))⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(inc h 16 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(bitC h 27 0 2 (by decide)),(prev h 9 7 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(prev h 5 5 (by decide))⟩,(up h 78 [74, 94, 14] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 13 5 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 27 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xfa1742a81d) (leaf 0x12363f272))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0xbc5712e0)) (leaf 0x1b627c4d81b))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0xea1cc32855) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xf1ddc256)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1d2394628a5)) (.fork (leaf 0xe21a432849) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x12581a)) (leaf 0x1ca2b452825))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x7e0ec1b833)) (.fork (leaf 0x11218d) (leaf 0x150870))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x10ae0e264)) (leaf 0x118a2f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1f636c6589b)) (.fork (leaf 0x1ca19422825) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xcb58f240)) (leaf 0x3785009f1342584701e))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x7a0b40e80d)) (.fork (leaf 0x102a03) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xff5f73ec)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1e638c69873)) (.fork (leaf 0xfe1bc35867) (leaf 0x148689288))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xe45c1380)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1622bc568ab)) (.fork (leaf 0x16e27c4b893) (leaf 0x15787e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x11562326a)) (leaf 0x1b635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(prev h 3 4 (by decide))⟩,(up h 77 [79, 109, 13] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 18 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 25 7 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 7 6 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 22 5 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 14 7 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 28 7 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xba16c2681d) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1660d419823) (leaf 0x11b806)) (leaf 0x1b62ec4e89b))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x15069928c))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xee5d5254)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1be35c4f85f)) (.fork (leaf 0xe21a433849) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0xd65a5348)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xda1ac1682b)) (.fork (leaf 0x19623c45883) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1328b4)) (leaf 0x1822fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1f63746d89b)) (.fork (leaf 0x1c61ac33863) (leaf 0x13d84a))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xc758730c)) (leaf 0x14227c4d897))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x11620c05803)) (.fork (leaf 0xfe1dc33837) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xd613425843) (leaf 0xfcdf225c)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1da1b43584d) (leaf 0x145683504))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xe25bd24e)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1be35c4f897)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1358ba)) (leaf 0x1181cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 89] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 17 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(prev h 10 7 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 6 5 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 21 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(inc h 14 3 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(pinD h 28 1 (by decide))⟩,(bitC h 36 1 5 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfe17c2781f) (leaf 0x126e46274))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xc05792f0)) (leaf 0x17a2744d81d))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x4e01c)) (.fork (leaf 0xfa1d432855) (leaf 0x149862))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xf5de4258)) (leaf 0x17e2dc59837)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e23a472869)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x142854))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xdcdb2362)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xa213c2684b)) (.fork (leaf 0x14224447889) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xb615429843) (leaf 0x10d613424)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xd219c31847) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xcf597242)) (leaf 0x1822844f899))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xea1541a815)) (.fork (leaf 0x20220430841) (leaf 0x1646c1580))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1025fd3f8)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0xfe1bc3384f) (leaf 0x14585a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xe75c7250)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x1b22644b889) (leaf 0x2b9))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x11862926c)) (leaf 0x1e635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(prev h 4 5 (by decide))⟩,(up h 78 [77, 94, 14] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(inc h 19 7 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(prev h 12 6 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 26 5 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(inc h 8 7 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 51 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 23 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 15 6 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 29 6 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ba35462895)) (.fork (leaf 0xc21742d81d) (leaf 0x1388c0))) (.fork (.fork (leaf 0x760d419813) (leaf 0xb5563234)) (leaf 0x1762744d893))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1ea3545a875)) (.fork (leaf 0x1e61dc39853) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x12a8a4)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1be36c6b89f)) (.fork (leaf 0xf21a433865) (leaf 0x140850))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0xd4da2246)) (leaf 0x14e29451883))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x15a29416825)) (.fork (leaf 0x1922a444809) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x106605262)) (leaf 0x1fa2f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1be3746d8cb)) (.fork (leaf 0xd619431823) (leaf 0x12c651278))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x11f88e)) (leaf 0x3705e0a013a2684601c))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x2402803004003004)) (.fork (leaf 0xfe1dc39837) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xfb5ef3dc)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x2023c4778e9)) (.fork (leaf 0x1da1b435865) (leaf 0x144681286))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xe0dba24c)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1aa25449815) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x11161b268)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 1 4 (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(inc h 10 4 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 24 5 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 21 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 13 7 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 27 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xfe17c2d84f) (leaf 0x125643274))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x11d80a)) (leaf 0x13a26c4a88d))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x5)) (.fork (leaf 0x1ea1d439835) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x109145) (leaf 0xf3de0258)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x104169) (leaf 0x13e675282))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xdbdb035e)) (leaf 0x16e2bc53827))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x20230440841)) (.fork (leaf 0x15e27c4888f) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xc214426849) (leaf 0x10c611266)) (leaf 0x1c631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0xcd593242)) (leaf 0x14227c4e891))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1021fc3b83f) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x130830)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0xfe1bc3584f) (leaf 0x14968b288))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xe65c5250)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1ae27c4b817) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x116e2626c)) (leaf 0x1b635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(inc h 19 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 12 4 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 26 3 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 8 3 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 15 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 29 3 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xc21742681d) (leaf 0x12163b272))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xb956b236)) (leaf 0x17627c4d88b))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x112a23)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x12b8a6)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d2394718c5)) (.fork (leaf 0xf21a433829) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xd85a9248)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1622bc1882f)) (.fork (leaf 0x15a2744688b) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x109e0c264)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1f637c6d85b)) (.fork (leaf 0xe61ac31823) (leaf 0x13065927a))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x120890)) (leaf 0x3785f09f1342584701e))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x12222408809)) (.fork (leaf 0x1021e43a869) (leaf 0x1606b9296))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xfe5f525e)) (leaf 0x3703005c8b61682a04c038)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1da1b42682d) (leaf 0x146685508))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xe35bf37c)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1be36c4f89b)) (.fork (leaf 0x13e2644b893) (leaf 0x15687c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x11462126a)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(inc h 2 5 (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(inc h 11 4 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 25 5 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 50 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 22 3 (by decide))⟩,(low h 92 [91, 90, 96, 84, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(prev h 14 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 28 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1c23646b859)) (.fork (leaf 0x1021842c851) (leaf 0x128649276))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x11e88c)) (leaf 0x1422744681d))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x5b036)) (.fork (leaf 0x1ea1d432855) (leaf 0x159eac556))) (.fork (.fork (leaf 0xd212423809) (leaf 0xf7de825a)) (leaf 0x1ee2dc53897)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1d239464869)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x12689c)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x20238440861)) (.fork (leaf 0x16228448889) (leaf 0x1528f4))) (.fork (.fork (leaf 0xe615429813) (leaf 0x10e615428)) (leaf 0x1ae324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xce18c23827) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xd159b244)) (leaf 0x1c22844f891))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x4207c0e81b)) (.fork (leaf 0x14624c41803) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1035ff3fc)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1021c43786d) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x10a13f) (leaf 0x129822)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xb155b2b4)) (.fork (leaf 0x1722844c889) (leaf 0x63e))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x13783e)) (leaf 0x1e636c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 20 4 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 26 7 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 9 4 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 23 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(pinD h 16 0 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(prev h 0 3 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(finish h)⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3ede7aa8b2e9e8b3d145944fb59e8a2c9a7d9cf4516493ec67a28b229f5f3d145904f439e862c2a7d6cf4316113eae7a18b069f533d0c5824fa79e862c0a7d2cf6715f53e8e7a88aa29f433d445504f9f9ea22a7a7cecf5115393e6e7ae8a809eaf3d5c5384f999eae29ba7accf5914c53d367ac8a609ec3294c7b08f4d14893e5e7b08a409f2b24d43e14f93926a1ac27c8c9310bb53e3e49885a49f1b24bc1964f8b925e0caa7c4c93303113e1e497816a9f0b24cc0274f8386521ef44a34f819206175c3974f7f86a613027bec623124e1dda7bdc6f10d421b727bcc67d0cfe2552726ce4d1e3d3dde79485cd0fce17127bac12712713dce60d8f2d18393dc60f0893c9edf01f40394f6d92820ddc712837e9ed724ec36e89cf0db53da653c8a7b1e93176404589449e872bfc7958b009e8b2c7458f8f539ea61abc0c3893e9ea7061449e4f4f961a263c5874f4b96722cec7a3c1ad037224ec364893c9eab2cac7998b2c9ecb2bac5748abd13122afa761cad301f62b527b3cf6715ca2b4c56a8f5b1ece3d7c7a88ae51d862a4c5518ab51ece3d447ae8ae51d862b9c5658acd157a2afc5588aa11eca2a427adcaa7130e2aa2761cad515a62a244be8a8a9ecf3d9c7618f51154a3d7c54b8f5b150e3d5c53b8f551e8e3d2c7a78f531e8a3d0c6fe8dfb140d3d0e7a18a149e8b3d145114f539ea628b27a7cf4f14753d2e7a58a4a9e8f3d1c52d4f559eaa29a2761cf511ebe3d747ab8f5915722aec5538aa915462a4c54a8a8915162a0c5388a631d863d347a48a43148a28fc5198ec514613b0e5298a4d149e04247614f679ea23d7c7ae8acf15a22af455f8f63156a2a8c54a8f65950229e44ba8a7a9ec72afc55e8aa713062aa27b0cf61145e3c9c5184f619e9228ca761c65b12713d4654c8f3115353d7e7ae8f5b15093d767ae8f5f1ea23d347a48a5514ae293c5218a45147e28cc7618a309ebf3d645324f5d9eae29ca7adcf5b1eb23d545334f5b9eae29d27acca5d1e5e297a7abca6b1e5229b27aacf471ea229627a3cf4b1e8e29227a5cf4f1e9628e27a7cf531e9e28aa7a9cf531eaa37ec6fc8a049eab3d0c5094f539e8a28827a8cf471e9a291a7a3cf4b1e8e28da7a5cf4f1e9628a27a7cf4f1ea237e46fb8a029ea33d0c5084f4f9e8a287a7a6cf471e9228d27a3cf4b1e8e289a7a5cf4b1e9a37dc6fa8a009e9b3d0c5074f4b9e8a28727a4cf47144a3d247a58df31be227f27a5cf4314153d267a28a189e8f3d1c7a48df51be627fa7a4cf4314193d1e50d8f459266285a7a1c92f14113d0600489cd00153cfe00489cb00153cf600489c900153cee00489c700153ce600489bf00153cde00489af00153cd60028965000d3cce0028963000d3cc60028961000d3cbe002895f000d3cb6000895d00053cae000895b00053ca6000895900053c9e000895700053c9649a893112a13c8e499892f129d3c86498893512993c7e497893312953c76496800a9e37234c0054f1991a2002a78bc8cf00153c563e880069e271f3c0034f118f9a001a787c7cb000d3c363e480069e171f1c0034f098f62000a783c7af00053c163d680029e071eac0014f018f52000a77fc6bf000d3bf635e80069df71aec0034ef98d72001a77bc6b7000d3bd635a80069de71a540014ef18d26000a777c69100053bb634780029dd7180c0034ee98c02001a773c5ff000d3b962fe80069dc717ec0034ee18bf2001a76fc5f7000d3b762fa80069db717cc0034ed98b86000a76bc5bf000d3b562de80069da716ec0034ed18b72001a767c5b7000d3b362da80069d9716640014ec98b2e000a763c59500053b162c980029d8716440014ec1800e163c0024ebf800e16340024ebd800e162c0024ebb800e16240024eb9800e161c0024eb7800e16140024eb58006160c0004eb3800616040004eb1800615fc0004eaf800615f40004ead800615ec0004eab800615e40004ea9801215dc0054ea7801215d40054ea5801215cc0054ea38ade0022750c56b00113a7e2b280089d3b158c0044e9b8ac2002274cc55f00113a5e2ae80089d2b140c0044e938a020022748c4ff00113a3e21f80089d1b10f40044e8b86960012744c34900093a1e1a380049d0b0d140024e8386860012740c341000939fe19f80049cfb0cf40024e7b8676001273cc339000939de18980009ceb0c440004e73861e0002738c30d000139be18580009cdb0c240004e6b860e0022734c3050011399e18180089ccb0c040044e63833e0012730c19d0009397e0cd80049cbb06640024e5b832e001272cc1950009395e0c980049cab06440024e53831e0012728c18d0009393e0aa80009c9b054c0004e4b82a20002724c14f0001391e05680049c8b02ac0024e4381520012720c0a7000938fe05280049c7b028c0024e3b8142001271cc09f000938de04e80049c6b026c0024e3380e20002718c06f000138be03680009c5b01ac0004e2b80ce0012714c0650009389e03180049c4b01840024e2380be0012710c05d0009387e02d80049c3b01640024e1b80ae001270cc0550009385e0028023000d38560028021000d384e002801f000d3846002801d000d383e002801b000d38360028019000d382e00080170005382600080150005381e00080130005381600080110005380e000800f00053806000800d0005) (ReplayFast.packedGroup 6 0x2a9c5758ae915122a2c07c865712713b0e5518a9115422adc5658ec315c13e867d08ab11f4a3d945634fa39f4a3d947d18acb15c63d9c57e4f4f9e962d128a4cb5916ae45245a38f4f169145267d68b171f6a3ef47accf4b16853eb67d68f591eae2b8c8a48fa315993d6657c8f5715ba2b4c56a8af715d6262c5744f57a2922b245638f63229b3e7c55651499f3e3e845594f9f9f3e45248a68f571eb2452c7b0514d9ed229fa8a4d139151d452e4a1914b229224e452785b31499452e49e8a4f009a29328a4ca4d216a293a79bcc0d1e6e303a8a3cc491e6a312a8a2cc5721b23162889cd1d1122346a8a1c9412286444c4a38d93118e36528a1c93b1b26137c6ca51139b26133c6ca504da09a36fc8828dbca09b251c8268dbf222636f2826d04d12913e6e6ef8f3f1bc145066f38f411bd13e8e7d08ab71f4644e47af8a929f433e848a08f691f35450689c8a909ed329e47b48937011229ea89fc943187a0cdc61d513d84ae24fa89dcbc105062f0a89cca8920362a2a89bcae915d61a243438f24a26b01fc0395133929223cc47a87fd207d44c649e81e11ca60792897c44d063a11ca896c94911fe1c44479512b8f76207a894c5a10dbd449e4a38f0f1e1622a2892c5d10e5d448e303859f0b3544863f685cb0b89447e30286071e4144766b8849b1ae53ba64a388af13de22c276fc9391dbe3ba4330511b902a251288cc93f02f6432a88bc94911d627cc479511584c224fa7bfc4e91efd444e2959111a20a251a887c5191291443649c862322171e7432f510992863f2c791803f2045441e36c893aa20b24042978948a20724e43318edd220319bc79250ff9282098c13282691e460ebc8758952a1fb081c1048f1ea1f7131c2688952a1f3194c49b50f792ee08e287ac26502be08ea879c0f101ee1dfc01a893aa1e33f7c791803101ed43be29a8269046d43b60c08256a1d7250426383b106fd43a61048072a1cf09941038159047543964a384cd089a11a2871c49109263c8a870c0bb017e3c7a86fc45f08ba3c7a86ec94307220e544b788971271436e47e90cea1b30d944a14e9d9e6a3a7c74e834ca1af251440d89ef10393b7649c86631dba197a86ace551cc6121a869cfcb06f1434615682b7135a1dda867c817128943364558946a0f720c483d8826a197099412f50c984ae097472a90c784ce3c8a862c77f0f0624dc21190c3810e03b2860c84b109a3c9285fc87713c221e285ec23512e608e285dc6e7127942e625f89bb097142de17581a3055d42d60258942a1672f041398bc2a1631a2c3468954a15f1c143848954a04b1ffc81250ad9232404c49f504d9b7a36fc8268905128942ae27484bca15321244218f24a14f14f41ef50a59326079a851c38f128542865ba8b8aa13f2f041358bc2a13b20c44eb882aa13704ac49c509988a2425e27484b6a12b207c4a2509388a2424627584b6a11f20c44ec882ea11b009c4a0504192264102845c6cb21131a7434b5087896e270425d505d89d24172842c443128d420e6d38f3b1b5140de3bf879120fe40da840cedb1dc219aa83fc9a7055941f649c82e5025941ee76f902ca0f304b449c5077927225ec093507591de27b447a501ba03617bc49c507399663322838cd291e7234aa834cdc920d141be4de851aa0db1d2c49f506b928613cc1c7504ba096374a834d04b1ba1419e305864ea0cb24ec37186e50dbd418e28e89a50a29417e82f8664a0c30abc4d182aaa0bf2744333505d888612da77cc93b0db23be436b505b928613a41c850598c0a171282bc52d0a3140a64a485512051415630b892710e9414e49e84f32005414637986f712a9413e6b884951ae541366de853f1b7d412e6e68f3d1b9d410e8218938a0931c9c3928f20a0771fe481d50478dee1bc48188f0d1e49411649f87f12022246478687471dea3c92821c65f13b61982820c91712a940fe39187211e4140f6308864ca0771fdc790503983d624f281bc791200940d67748f24a06724ec36b89e70da940c6488891512a940a64a4820b205140be41789f7105140b678a8f24a0572f041368bc29fdb3fb44a250298a52146a813c7ff0e4618442e250258ffa3c82811c943204226d41c750218726250a80fc71f129140760b486a7128d406e04a85f1127d406617582b4a02f0d541a78f1ea02b251c23484711cba12447915013927a060c2758f709fcb0d6c7f24f0d904e3c344165011927e24643a0500f83061202806c90311d9402e49f817704c1402649b82c100f603c2803c2c104220ac2802c2050569400e0f2893ca003252447989f911dd3ffe49b8087058203c27fec82d1fe6111428f4ffb8ca224da7fcc4511fef154428a4ff5910e22344aa4ff38aaa247449f4feb906e3faa7f8c87f10fa25527f7c3c107863c7a7f6cfd510363fae41d8f249fd3195449b4fe7927a1ba422884ed09813f961ab8f1e9fc7024c12b4fe18aa2154c3a34fdf825e04c47914fdd93521cba7edc90f1206146a7ecc7db0fbe3c827ebc93f04c2265412e4fd5928a205c788881a9fa70eec1db8f1e9fa30efc1de8f1e9f9f10c421c8fcd8fb221d27e5c399073e3c8a7e4cf2907b60f340394fc79bde37fa7b9cf73184d3f167b98c249f873dcc6114fc19ee630827dfcf73183d3d567aa8b369f7b3d5459a4fbb9eaa2cca7dccf551661)) (q (ReplayFast.packedGroup 6 0x45046f55083a10636948a18d9aa107420c6d7514ba296368c8a18d98a297420c6d64f979f2e36848a18d969f2f420c6d54f4d9e9a444c6934f4da0e234d27cccf99222634927ccd0711a653da67b491131a413da68388d2e9f533ea47b4913f188d3da68a38c549f5345146314fb19f623ea489f8c449f53451c6294fb1a28a31827d9cfb31f6244fc6214fb1a28e31427d9d14518bd3eee7dd8fb3227e31027d9d147189d3eee8a28c5c9ee73dcc7dd917d18153eee79b8c189f8b3f147dd917d18113eee79b8c169f873f0c7dd917d180d3eee79b8c149f833f047dd917d18093eee79b8c129f733ee47dd8fab162a3eca7dccf4b168144e689c8fb91f623ea458951399e962cfa7cecf9d22723da47cc8f4d1f2e452a949c5a3232a24da948cd9d22e2367a947c89b0d3e1c5c8fa528d9a1a342c9468d0b084a3432946c88312894a2e44b89390872250a864d0c9127d393625d84c1037e3932874cf29012643a2944cf2b036605f40ab528783563e92942cf290b9e1712941cf2900f601ca894c93b0dea44a2940cf290162024c03951219e52181489050f784ca057c87b90f4a2473c9c89150899e56422293fcf2921d1432e49f8177219549f679581b102fe055a93dcf2920b149e648c891b201e24fa813cf29204d3dee7bd893aa4ef0d4c4a152759ec20bea802c2c1200949ce4a488ff113223b27fccff9129149c637d81fd15d62ba433d86752302050c49b4f778c521c4c7bb4f4189de3d0421785709fd324dc32789d31fd149be43889df10f149b6156899905613cfe20a8f3f09a215b2935cf33092605e40f78161034149a628d8948a0ef41dc84d52679e6202ba932c6e91279498e377893ca4c3146c4a4525f8a2a252292ec51d1291496e3a4893ea4b31d1449f52578e8e24fa92ac743127d494e375893ca4a31bb449e524f8dbe24ea926c3df1289492e79687b2a49322b44a34f3d9e7a2482923cf3f0ad949160788936a487193449b52418c9e24da91fc81d128948f640c89449f133d4c7c4523ba03624cc04b52399e5a0c5291bc81b128948d679785c0a46711a44a352319e56055a917c3dd128948b61f08944a4570f8c4a2522987ce2512913cf39088148961f28944a4473ccc36052219e5201ca90fc0eb126d487607a8936a43703b449b521981de24da90bc0f3126d48561bb8940a4273c9c012521186ea2502907cf35069948362388946a41711b44a3520988d6251a903c46f128d481679981a0a4073cec282520183c624f28ffc1d3127547f60e6893aa3f73cbc03451f9839e24ea8fbc1d112753e4e7a98f92a3eb3cac34b51f384b624fa8f8c25d127d47be12c893ea3db097c49f51eb871a250a8f4c37f1281479e1be8940a3cb0de44a051e3915e251a8f0c8b1128d477e36d893aa3bb1b7449d51db8dae24ea8ecc8b3128d475e79f892aa3ab0e544a151d38716250a8e8c8ef1291473e4798948a39b23ac4a451cb9152251a8e4c8f51291471e4788948a38b23b44a451c3824a24e28e0c123127146fe28b8948a37b199449c51bb9e5217128dcc669127146de32f8938a36b199c49c51b18cc224e28d9c663127145367a085709eb7125c24e8952a32b00dc4a04fab9f5646545798af515d62ba47b28f5b232a2bcc7b28ae915d62bd433a893915aa2b64561914d154e03445544f5b926e04dc49c8ad315b22b0c8a68f57954e189c5545195a32a3d5c56a8ad31eb63d5c56991b3232a46c48a68ac515563e7489c8f691f323d348a58f97147a25ac51f51b39eae2b4c8ca8937157e2b0c8d8914c9eb72af45618f5b229946c655380b9155146be10291ad85ca0ada854cce12152338a8d5c1cb127546a61af83631e3d469e06680c91e3d469649e81b302fa3dc28d1cb6f0df22dc28d0cf610b66077c377519f889e3c7a8cecf410ae1466e0948938a3331bd4792514ba29629427abcf5715b941368268dc2a32f41346e051959eae2b7a7b4cf6914f944e689c8a8ca32725040198e2b06f143fe133826512823c8c19090ff06fd4646069820f2269463e11b89910475463664783a1192144d679483bb2269462e5e0875317854626670883d19c5461e7b088910cba04928c2c0932307223c49c4e8192820ddc7408378a3031bf41008f2522ff3cd4791517d98023d845ff517b979e2f445e08bc3176a26ac5d651798e8224fa8bbc37b128145d649b80ed12fe03aa8b9c91b066a122a8b8c4f5128545be0c18488a2db25041bf896906f545ae7f7851ea2d311548b3c4eb22c145960f4893ca2c73d843cc879b127a24e427c80491ee1458625f89b9096d457e4a18351086244228aec947064a14f4234515b907220d44aa51598fba1f847fbcff71291455e4a38321092211b28aac93701ea25a40785153927e098c12f515183560afc1595011927e17b4808514f89e606942614f6185d20bc449f87a312713e9616282ac9d87089c1128f1e9ec710c421989391ea317b432f5063a0c625227afc1ab05593d7649d901d059e072a7b3c3f3107a25127d0c5b31f470e444a14f43928e112c26584689e8b3c9c2cd501d82ce407449d4f55991e0eb46484f4f90e627c44375149a2923d3c7aa8f451f5a2c6c7a18fa31f423d9c7ae8f5f1ea22bec5748afd154e3d8c7618aa9154e2bac5748a7914f6036431689369d872a0454a8ec31552) (q (ReplayFast.packedGroup 6 0x43046714eeb9dd63b8c91b53d1828a3c8a9e7c165240d3bd692b8ef522f13b9684a8ee5219d4f3610d821d1e3d4f2e106820f1e3d4f260489266a78f0b140d182aea78b32e466053c396de1bec5b853c19aba413c9768d691afa4e5a9dfc5e5105a3bac92b5395891e4e529dec69923e94eee48c85ed20223bd492b53b995d62ba49dbc14302923c8a9dad1f51e414ece66c8ceea76301d491053af99de340a9d6c36126d94eae6148f8318554ea617593a7836e0aaa9d2c4e909814e8e7698ecd23614e867f5882c9dab476c76a91dca73f35549cecd691af94e6e0db893ca7333d9c7915397a5ea4ae482592bd1f7a41a47d55395891a254a9c9c383240542de16290b6a7231d44792538f8d861b1c790538d973e2ed29c5c4eb26dd4e2678a882ea06b24e42f6882d1e1a40d48de53878ea2495a9c2c5c923753bee8668efb23b14e0e49f86ab0e9e496a9c0d1b913ae46ca9bfc1ab099a42e29bec9390cda178c8de537b929208449bcc52d237d4dde266914ea6eb17a48dd537389c6130a9b8c9370bae1e24921536f836e12da9b6c1b709e612da9b5c2bd05b20ac29b4c77f26ad44462a09110a6cf24dc33685d11ff54d964a384d512761a9446391e0a6c702f40608f1ea6c31dec9a487769f073e0c1938944a6bf250426a803524294d768f9899323e14d6e790934f1e894d663bd93578d8a1dda9aac7bb23954d4e0a6814b12a54d462f0866d0cd54d3e36886cf1e414ce699c893d0da612e29a6c1a71e3d4d2e17182b6a6931b343658f20a68f3d8480d91b6a68b05fc9185343a3ca26cc8f35341926e174c3368ffa9e27478478990cca67f0b040618205056d4cf678f90fd25114cee22b844308a2251c801c8ff23893d267a48936a14b24f48529002a20b14b488291c4a67312e44cd84c0a33f11348cf50c3926e0b3c8615337929214b410c910ea66b1e6c49f533380f6486a998c45b08b23c7a997c1ef03e23c8a996c08724994416882853f128d4cae49d82cf02b646aa994c02b0376484a993c36706d23c7a992c89911363c82991c21702b608ca990c941110610944a2531f910622044a0893709aa00d48f24f839f06250298ec4cb08863dfa98dc3a112814c66265835309794c5e6ba8f96a62b35346b353139a9a35827b4cd3d1a223da2988cce719f54c3e65e8cd6a61b32f46685297992a32aa94fd14518fd3efe6358c7ea28f31ac6424f379e6e451a7ddcbc717b53f065e38be0a54b4a545d852a997362ec2958cb9b176d3e9e7d38b8a9e973d2c5b352b3969a2d9a957cf4b16c14ad65a68b60a227444c6bb92b51abd444e88992b51ac5444e88992af256634fa889d1131a9d4abe9578f692562344a957d2ad255e33f2956d2ab255a33a2955d2a72556334a953d2a7255232fa953d2a3254e32b2951d2a3254a325a951d145254632028a2d1451f823eec7df8c30a28b45146364fc1a53a3f0494f8bf2a53b4a6c94e8bdca5374a6494d8bc8a5334a5494c8bb2a52b4a5494b8b9ca08f1bcc37a9046a52b3e9c94a8b8c9f4f3ebc7d38b769f5f3d2c7d78b629edf3ca47038fd11edd3d2e7db8f4b169d4c2e7018e011e4e011480b8024a6133ca405d807d043a01ca8c0c6fb03fa460282cc7f90b923ca438c85e920b1422e795889b0e4a422a983c7a70b514c1646688caa60723343595301923e177297fc9290f894bf621d83fca5f710ec19752f98876026297bc4fd02e141362ad82869f37156c0c551438ad212ba7cfc56702d93eb67d68f9ea2733eb456c913922862bc27dbcfad1f6e3e6c56d5083a106413295dd2bb20994afe84192bea5eb4aec95f52f39ade360a978cd6d1b054bbe6b78d80a5db35b46c052eb9a8a356a974cd451ab14b9e6838f4ca5cb337c67a52e399ba33d2970ccdf19e54b7e66e8cf2a5bb32cc66552db996a332296ccc8b19414b5e6468ca0a5ab323465152d39f5231da89fd13f18ed3dce5f38f72a5a32fa47b952a197d24a82967cbbf17a54b365de8bd2a5972efc5ea52c997262e9a963cb95175145268a48b82a58b45245c04f9f95b23eda7d6cfad1f3e2aba7d6caab15893f1e6eb8fc69f5737547e34fb59bae376a7decdd51bb54b0e9618b6a9eb34b0c5b45149a58645245b64fb99f722d42961d2c31eb23ef47da8fab1f5a2c62961cfb916a94b067dc8b529f8f37647e3504b9b96412a826cdbb20994afe6dc904ca32f36dc8cb52bd9b6a465a841cd9121054aee6c79082a29736348a552b99b16452a7cbcd891f2d4ade6c38f96a56b352c889d2b31a753d3668c8f4c9f33345c7cc50719a2a41c48898d22a0e341c469852b3a5624acc68791131a3d4ace8388d2ca56333e4957cce5255b333c955ccbb255332a4953cc93254b31f4951d14518d13ea661b8fa8a27f30e47d44fb1986a3ec27d9cc331f65451e6178fbaa28b3efc8a29147185a44fc61f5147a28e31328a2d14518b53dce5fd8f72a5432ff47b94fc597f23f128becbf71f893f0e5fa8fc29e6f2fc47e04fbfa53e3efc79b8bef22fa300a79bcf3718214a7e5ec929d978a4a6e5d7929997324a5e5c4929596e63e9e5af8faf9e962d2a7dbcaef22713d2e8a18f4b1f6e3ebc5888aed1f4d3d2e7a58b3ca2872b5c7cdcaab15813e7651f8f9ca28328f47ce4fc79f8e45047cd8de4a28345046f64fc79f8e450c7cd8de2a287) (ReplayFast.packedGroup 6 0x4dcaa77cb6f16e207f41008f22a20319b488054ed92820c942659214a9d746ac72c91fca9d324e48d989d52369539e1198e5b046d53964a0831f23d1538e099813512a548c60ac817524614cde49d84cb128e1a9446391daa0831e749ac4f91918e12ec1a98940a60301344a14ef19ec20b948de4f2b9da6132c34f84d51276231c8668f1325264d944dc8f2b1d623ab47928efd116a3bfc8ee86cb1de23d1c361872f127a25e431c84eb126e3e3c16085a726023e44401936f2126114c4a491c520024384491941f22aa0ab449c82050d0a1a0c820893ea2bb251c265915ca9c32524a70845f266e437aa70c9490a5a498492e82151fa14cde7e89336a9bf0cdc4a154dd9f5a3edca1d8ad2a9b714a4a035211928248444dc91e6a9b314b492654d7a6424a2c1ff8878a8432514a10923ca72f4a446b592f3291a4e5a7dccf9d16ba24f449d8b4927d23ee45b28b78a7834a449e054d5a5224e5a95dd29125754b9e94692e69ed345049468f68a62f4a4498b52b7a5224ada838d28d20e14b067ce92c09e6f4eac79b51459f3a4eaca2a914519093ece9d58fb2a5373e74a2a929b17c13ec69d58fb0a5a74eac9694f599f3a3d62a69cf9d1f713d2ea2a8f9d1e954b0e7ce92c2a54f51549d58f9d254e334294fd4551f3a4eac94f52a59f3a515495252999f3a515494c52aba8aa4eac7ce92aaa54751547ce93ab254632aa957d4551f3a4aba94ecf9d28aa4a72a68d4551f3a4a6c5ed4fa79f3a51547d34faf9f3a51547d74fb79f3a51547db4fad9f3a51547d652959f3a515494a8bb6a5934b1496452c7a58a4b1a97ad29125e9420e9489082a57f4a4495f514ba522452a95cd29125714bae8a092eaa5d345049744f99a51a3e627a6d28d1a123d32a67d1411a8153368a08d42a997183c3098f20a993155c273843505ee4532a63c181246140161729004a98b18743ff886ea98746ac71191f6a98306c40da8f1ea97f24dc0618937082e3882a5ec18323d952ee2658359055a12e406980d5233d52e60de81bf1e3d52de84f8bcea96b24e475d85af2205529e49d91290b421bd4a5354b38eba1d6c79254b1a8f2489c4a954af92760b140d591aaa95b1fac3f68f20a9573a0c79154a99276493ca53c9e3220d4806900899b2071529627981bb096d528e49b841728a700ac90d54239102508a89fcbc105022f0a950c941073e00c48f34fc5a7564a348a09291127e2eb484f92a917963f045f28fc525423ec489f8c7325b2321c8398c9d25be32c49738cc525d233649768cef25ea340c8258f9928a6350c8348d55257a35a46be92b8a9432514043853d245d527e4a4871f12324732a4ec91929371794415526d858249b2a4ccaeb0cea2ba2a4bd01d0d4a08eaa4ac141027e43eaa49c93d0f3a498aa48d32528b23c82a47c1b705c60acaa46cd7f1aba3592a45c93b0b3e1e248ed54899ae250fc6b9548785ca02d415854859ae235cc45b88bd1fe9520ea2a8f9d1f5e42847d391a316b95206440861510e151fe26a81ab28fb12e44e184baa8f74794a3cc39b073a254aa3bc94304ce099488494759f960ccc8ea5473810e02248675471926e48644b99216a8df16ac2ce8f44a8db13540d284bca8d70204133823aa8d324ec8ef86f528663c92861c937006a108c8615467927a0b8ca32c18322c94f5629e93d4a8c70b8c15a546198f6250c64e8c9f28bf46346418c6518dd51765b793e90e0a24eaa2dcc99193646346328fbea293412c95e906928a5514606182c124d951664a388fd0f724332962cf9d258a51645ad945728a24522a2ccf592291515e9f48b46a28334dc22b8d389f3b2c3480e8b0ea8ab51547ce92932281515649d8941228200e47ce53aba7562502946d28d1281514e6ee8fc6a8a33ee4961544f8c3a179c8dd53c7816a0bac9e3544d9c6e38d4922544b8356512627484c2a88f24dc05f82c50052486aa22d1a31691510e2748480a88324ec01484cd02ca46aaa15c1a928553c2e01e908d24253c467888f0b105d50fe46088bf1e4942de05a90b6a87b18842d88f44a8772bac09b8ae8a873011c4a154378826102aa1ac61d0c423c82a19d42f224e41ec8e55431808a50aaa17cf111e1620c2a16c919123a4972a15c02924253b467688ed7236150a649b841d029a4912a13d1bd1d9e46da9c4cf0f27114e1e49f85e1270d5096338867312a9508e2eb90cea843274c84a527b8bce49eaa0fc1b705d64182a0ec4cf128d506e18e9416a83324f4023893d09f2060c0da8f70a82f0cd491c5415805a484aa09c9390bda410aa08c6790cee2552a07c2c503560abaa06c4cd0971502e49e86f10d56498a730ce611e4550261d38f22a80f154428f5405811e4ec2a01d111250601ec11f8236a74f0b8c9d3540186b225029ffc6f11e494ff648c85ed104d4fee3da924aa7ab021c9ea53f99dc23b6c8d853f796de07ec5b853f597821d545e15139a3462d7495a4f6589b614dc9234fad9f5a3d9489c53f399324fc66378c82a7df2dbc3818b70a7db1a847c0c7891f014fae6b888c11ae538869228e2124354fa65b781f316e14efe9df893ea7cf1e148ad53e5890a26d424453e39076178c41653e19aa235929efc7571e494f767de8faaa7b72dbc37e8b70a7b32ed49ebcb97173d4f560b28232a7a714a428f4ee397821d5c5e150c199c2)))) (q (q (ReplayFast.packedGroup 6 0x50bc97f8f94abdf4dc476387d2abd308d4aeb84b71c9657a2af6c2bf127557ae71d8e472bb2393c7eb559babc2566c2f68fd6abbf1154af455d789c613bcae455e1a85a3f5a7b2c94306a6250274ac98101a256aead589369d4324647eb4e4fa0f20b9449f83c907f257641f683f50fb2423c7208e3b130a488414582dd05de393c4a183531281393ea6f8e4f08aa114c4e18f1f09763a8474a8943008a416aaeec94921be46fa748c94121f612ec8f483870712426a727c4b9096e3a842708952abd3115c229844308a23c7c4a389491e4e23f481f91d0a0f357641eb83f907da0fd47208e471c760f2483c942d127e3f5c14692212bd21f74416855923e6060472791a91285393e14582d905ce393c74855e99292443c7f987d9105950b63ec942c9c9f270c25d90fb128141e64a18e3b1c8e0fd41f695d9127217b483c8941127e3f5c16c893f1fae13a4173828b21f612ea748c2e705b20a2c25c84b71d423a444a9507992820d4c4a155ab910221daaecc3d707f20f24102893f2bb217b449c95ab05120a3c102893f1c7639142f6919b20f225bc4a155d98fb250b2ad5c205127e0f541eb83f907921f64ad5942d0bda24e4aec8e4f2bd157663ec908f29be50b42f6893901960a8c14c80cf016a24dc44095d921b248e49e555ab87f2081449f83d507a20f5c1f683f5079225043ec82132b5606fc1ad821112922464ae285ed0bd624e4aee84572002473447e8927128e3d94157908705de0b74af08952abbb25240df8e031e4e380410995dd11fa575c4a355dd9292474499295dcab571f64ad587d9123220c4a6f95deab572524113822521be3b0c7f295aaa85b5714416942d129157a622995a8abcf23f44a455e5a64a4742af1c6170f321c7c9b455e189c6250aa16c4512859577e107820d27963f942299238abbb575c4a355db897213544a055d990ee42fc1578619018a24daaebcfe52bab132c25c55d38c2e249c43d55d188a6505aae7cd031f3157362ac91c8ab97011c90955c985860ae44a955c7819e571a90bc9370056485aae3c0b501a23f3449b5331a662505aae2c7dd123220b2ae1c0d51e3d57069499214ab7f030c07b55bd926e030c92251f58d3e47d2addd47923d156e61728fd6ab6f3b5c7679262a77b1aa49de55b5842256ce1608236ab63485c4c0921eaaa71734aa955af8862102aad6c0d3244156ae91c942d29be20c27e6c8811f9956a606380cb1e3d569e97392e8ab4b431ca8855a39f5e3e9c85093e916b5560eac1918912894c0698085b3127956863fa8fd1128a223cacfc88110e9567649c959ba33625bc83c55999c6a38e411b5597926e02048aa4f8d9f063e32acacceb2b27533c67f9070a6bb3854706893f218e02449ae5591916e35caac7c353128156367208e47046d38f671e8e43046d562e70a8e0d127e0b948645589926e3fec4e790f8a7ff1bd49ff55878f361ddaac2c71d0e363c8277ecefd1e494f2670a8e131c1a431c9e45563a03617b4ab1558399c20fe467155819c2a384c5758ae9277204e449b949912715236a4692b8aaff24248eb557d99b24ebe9d78f98a6234c447b4557b89aa12f4a3686d3127954be49e81b72a5d47fe49d91ff12da47daabcc93f0bca1d5c92cd25713ca4962a7ad4f50c322aa47d68ad515a6526405a8abd1f6d53d649b8abf29ea2aa4a6e55778c2217243879552a72b4e540a0814721c53a1e7438f22aaeb08cc71f8238aae724fc5d5918b2ae32ed45e5556f926e2afca6e539fa99a4e7aab6cd7d257155ae70d9218aad33dd4997556790f2277443754239206508aab2d423128940ae48c893ea16742cc8158952a7933f7c9e450c784ca431aa96d4792a59558e9338267127d55862408e7f0911557e4a386a32199557649e86f10d564942934c9490aa2082c934555b9b8e3fcc6e25559927e509c77a9034aaaf554c2e582c1126d55563f787f31e41554e3f985eb237555461de8319069e505aaa3c1bf1c020d6c0159546aa9f00ac90a4f5b826604d47ad8fdea2f72f448bd8bab1769553615989810555417e82f8938aa97250c19a905aaa93032c90955479e3e438490955458d8e550e2cf8f44aa834fd47718f24aa7f12844a9553d8fca220443851238d8e448aa59cbc129662f0a8fec93b058a47f2a9dc94122ee26c48f255399282132c8695343a686132c4a05537816202cc78f5535883e254a8c9ce8123263c8aa99d32110e954c6a668d54aa5f13cc7b8552d898e43eca71841f085a489aa95c9b1245554a62e98f24aa4f13cc98c55258c5618a4790534583664d12a91d01d2395548638f891911ed3e0e7c18940a2f31e6c8bc506b809241aaa8dd51b128d51de945888f28ee24e29a1d3431281547e01f90769e9302247a4551992761354a8c50ffa87e3cbc7915343a68600c487f551da1ba21d2a8dd24913c64762a8cc0352355545e01890d392820d4c8695515806251c2a89c15d0465544649f91ed12f647caa87c049127154360ad82cf0465542e4a0842326bd54264a080312a0f108ca7655058756254aa81c2d7046554064a083b5084653fe01891e4a9fb1e0c3bf921f006224da74ace8f1d2a254aa7dc7c1091553e60188f22a9ef0bcc7b84f759eea38dc8e054f58172189c49c53758c3a4dd2a79c9490ab21fc48e354f1a43638f490c5373898a) (q (ReplayFast.packedGroup 6 0x4b0e9618b7cac4f2dbc5b88b5d133e2d6a9dad3252769581e3cf9606ac4b174c7f65623857e033c0d591aeac433b5c792561fa22223f4915561d8cf61a0479254c7840e1154a63561b927224fc48c96198bda556299acf61056e41841029334ac2f24dc16094f0ac2b17b4a135613881610642078952a44b39e473e92249d173a2c7429224ac230cc491c500f8aa2403ab07c9491fa24de29d2c451274950c60d79430ac1b24dc211803522e9582e30d861f1e4158264a180490862474ab03c0cf1271581671e958d2b32499ab01c1b7056d58066628d7d19b235a467795cf2a6157fe5a492b312762de45bd93e916b64ad283fd07f055d4d2e102934aabfb18243bb55fb9af235946a895f9ab2657de8c48ceaabeb0b0487082aca16b24ec37886a323b9421647e9084a6034c0485a8938abe7021c11955f18f765082ad5c41512a5571e16080c3055943e649b85d30cda43e2af0c45308aa570a85fc23912ee08ea868c7e521a13d96067941e9c9f1fc4447886eabd32f0413e8bc2a45325149128977245157ae29d9246aba70ab44c282b2a1a323f4aed52cb80f652e2967d2cf25962f045e18bb9175a26ac5d55243904620944374ee1928e23fc8665241a4823b849214f2b8582084415b54bb843e521a934d11111fa49a2aedc949238a27ac8e44fb3924e0ab2a31c1b728c549f60ae927ca99b24e45698f571f5951ee4a090fb28f54b9e97394cc9e9b3d34a6652e99e9a4ba27e1cfc31f653d667ac8b7ca5d74b0c5bf54cda99a4baa7d4d4cd1aad41c68388ce71a013ec67d893ab1f5231e2af7cfb118e9533e7d88c72a0e341c4a674f999a0a3e62ae1c0d32b853a46068860d127150be48e8559127d577e0688627127153b6169893b05ae1e4449b537381a2189449c53319c124cc2ad0cfef2b4150b616093cb05615246a488946abaf0b0406181b726954dd63ec85cd26e9506e1ae83b728354cb64a2853d265953ce2a894f2a66f135499b4ea1923224fc2ac94bca96b3ae4a5a5431816650c29ddd3bb127d4d962659364a6530d6c994516f8aa245baadec93708263ffa7b7ce011edd470e8888542aba30d7cae8555188b25542891c5b1224554fe6b88d73223a54fa9a2c45526894806900893ca85702fca154e7b9cf63a24241519b84263d1c3b682aa9f173e0c7c5545da8ba2dc2959d2c12565409e2e585eb204d3916440860b10e939063dc8820aaa71c3caa955b9ab7224faaecd5d925160f541e883d707f20fb41fa8e411c8e38ec72283c91e62466c1fa83d707aa576494583d107f20fb47208e471c7639141e487d9111e250c49c80c7130a02d406580d1238624dc44095bd0196031c10693cb23525742aded5dd2b7a3a8414895d70bae240c3c69243104250b41a98940a85b50b48cf937329da24eaa16c9470f722504a1683d507a24a4c8f383891fae577c25b542d92761354a1655d785220f5c11a95d7285e0d4c4a0542f87aa0f2425b8e4b2ba256a2aded5d907920f441eb83d5111e24e44c287d91c8e38ec722958d2516223c4a189392386031c05a80cb01a224dcaee88811d42240cade81bd035652e48d4893b26e24a4cae091e709660e1491c55bd8566249c38a958f2132471a8cdc88f128624e484d80452336083cade820d235156f6ae893caa3374a2c4a1888f1272466c17782dd2b7a250ca178353128150be945888f128624e484d922123360bbc16e87d9285e24e417782dd05163a42a17d24512823a4487d942f070a47a2adec237051625041a98e90a85b00e490a5373a6e60aec16384cd12a613bc2614f95928e23f478954eda52653b283cc903238d57661eb83f907da0fd47208e3b1c8a3cc4aec90792b1a3e541e483d707a21f641ea942d07920f5c1e887d907aa56f4ad695ef07920f5c06a95dd1206033c49c860d20b2030c14e82a10bae220420488212bda12e4aed893b0f1256249b889410b3e52ec4a393250f723cac79055efab5a1f64af788810bae240c41090d121b24c9c0de95d30559434686895eb037e0ab44938715267557be4a48451237d50b6a1687d905ca0b9c16c89392bde0b64173829d2bd225041a98942abdf488492285d71102182c43b90d92bd206fcaee89032bde4342a16c93f211e50b4a6f89391c9e261417782dd248a22047b290d9217e0ab40de91a912853d96a1795e89f2b1f64aec83d720f20f541e883f91c82391c71d8e4507923e5484794df1eca56b4af085ed1272033c15b81bd29724c9c22992389ecb57842f689391c9e3d94ae380b501a24364ad555c79eca571c06595dd124e0acca5c845324713e56aec8e471c763f5a97fc919238d50be44085d7037e52e4aee9239120657beaf58820abd3250487d924712a612ec74991e8a85b17b4a1655ed88a6566e22a8f1eabd7115c48190df233e251c3dd95eb035606dc259893b127a57047a387892b3557ae15689271d2b1c548e2559ba7fe52a2868d0d1297248e419a8942a1a30ab4aed8617124e1df438a893b21a21b147a390911279393e06392209ecb491444082b7037e0ac482a95dca0f341e41e883c91eca393c06795af1285393e4a187d90792391471d8e471c820fd41f683f907ae576483c8e4f1eca566c14889812b8e032c06880c71d2a2144aee8ea12bd657b44188f0529be24dc1eb95e90bae240caf788210faa) (ReplayFast.packedGroup 6 0x31ec4a1918d22424c046ae931d1cee39cc28794431ea639d49d284d709aa13a4245909912763d1ca6e89472aae590c28485131c1638147f787f5077a3cb47cf908b2a4a46844938945128e23f449e888f0f3a524c16088750de61bd437b91871e924204407917304654686a3489389f3f31ec4a1918d22424c046ae931d1cee39cc28794431ea639d49d284d709aa13a4245909912763d1ca6e83bd128a251caab9643127a142428987f51cde0b04a348939111e3e7c49c888f128a251c47e93011ec2468437986f50dee461c7a493f904663c94a1f93549f3f401caef8f9f11ca2364471961b27c63f2c87f8ee9203a58ac1194f9f9c1638147f795df1272223c4a1931d1cea4e9426a8e771ce6143caab944322424c04b2185090a261fd4737887526424a847c2805100a63e7c7cd8f892c523f2cb15964d046547d647288d911c64dd49f191f51e41554e6578cc119aa33acac98d511aca35fc95c908320964f748349197256e35e46b988b7117a3fc2a19c93d24c63b7437986f50dee4ffc8188ec1286558b64938715208145cea1f9522a1ff128c87f5355a03a4d528c3c9451fd6223c47e8fed247a21fc43e87bb20624f8c79255a19c7a565aa34c2c1128658ec05a83991f960dbc1b68fdf1d8b020407b54ddac8624f449d91a3077a25144a38b471a8e143c2898e0b1c0a3fbc3fa93eb0d4642d446086f11dd2488c931889b11c623a47b08c6729ba53b449d86f10d461dec3a7875b0e560ac48f895df016a406c49c91bb111e4c9449d86c723be3b14763886ea9bb2e5ca6e879928d15376961964316b63d642898b8517224b1ca698b6516f22e3c5d292cf173e2eec8bd92d11b0a382c7028fef0fea329caad83bd128a46246668cb719ee3cb449f8bad213e2ed45e58be522fa3ec496c907325be569c97694cf190e32746588cc519b233bcae795311ad235f495c908320964f748349197256e35e46b28d512b2633ac66a8cc1195e32646418c6f1f862f7c7e08bd72552249ca9290a11552537495a54698f3e51a2ac5c93b0dea1674a5451219286143c7398e772242555ea2184e91caf395c2455649a99a4ad2a34d0072c8f02d449c554b9cba4832890c9431ce639d48908fcb20b554a6a948feca243250c89089432c8624f428485131c1638147f787f5077a25147398e751cee23f4aa590b92c8e51a4b2488e52aae562c49d9643127a1b1c1de894511fa3cc428485131c1638147f787f51ce639d4ad0953d1f9a167caf889391d924a2c9ff91d3295245c4a7692651c7a56648c3558b926e58a404082c1127e38f4ac69597016a24e444785b10f3e558c8db56499cea39cc7058e051fde0ef44a287f50a261424b21893d2c92552c73b89432172591ca34893b0d8e23f4798850f2b162364aab961b126e167caf893ff295253b4aba901d1ed6231c9d2558b9cee42e449d9643127a1b1c1de894511fa3cc428785090a26382c7028fef0fea39d447b8919274a13a449f958b09ae45ccad0962d126e3b1cb1486a526ca477c37a943ea2434c744a353c981024f22af8c945106e57c2b26d01d1f0d586eb148081058256d4140961b016a0ac47b0964d24b5586e49f8939111e1e7cb0d5557927a3cc428791f4a76b1bd49da51f592761a9436393a5263a13a426b93651e26122ca1f93ff276b16748ef546992761b1c47e8f311286238c46e93a509d2474c9458fcd10de24dc763946905821a9480e9574ac8f39dc85c893b2c8624f428785090a261fd41de89451ce63cb4b2393b523ea555c99251f5a76a555c79086c323e9591e28785090a263cb4472903f2c72591a85cc4d5035642e2aabd557224224fc3cf9010aaaf24e4ac590272aae17acaa989371c7a4a1405a9154ab1724e449f80912b154ed67a99442a24317a49ba91212c5224daaa5d6491286590c49e850f0a12144c7398e751cee3cb4aef954b11ca238c9da95df0c16184430a8f2120fa1ab48fa8f470d86592c25c53b5926e4a1c49d93b52bbe24dc943893b127a3ac4a1a8939126e0b04b1753b5927e41f4b148621286a187434d86c32c9a4ed2aa5c50f0a12144c796954b1db2593c38b87212c8d593eaef94351e4224e430a8937058258baaa5d5df1286143c7398e751cee3cb49d284e92132552ca3f836f06da12047a3893b1ea64224b2795df0c2224dc16094f0ac9f3c8430a8937058253c2b26cf53288551a649d84d7099651a437891de9d633ab475886c30d3a1ab49da564b89aa24ea8facf21276a42248fa901d12760afcaba507d927224fc04882e520fa390c8f85647927e58a449b95a12c8a24e2844c89b211159264a1850f1ce639d473b8f2d2c9254949d284e909aa1204b23893aac9339d47058e051fde0ef44a28927128639cc9d284e92132552c8e9836f06da4a2c7e68293055253c2b23cf5321155916048958aac8739d473b936d12855906134826312a558fe048959cab43382c702860b2b4158f649f826502f65442b1dc94323aa25bc7d154dd9c1638147d694dd15aa568455f56398e2e1c6479056378d421d3c3789222ac6b250c27c804923a558ce7b08799200d58c649b82c12c5f24dc0979596aa6b10a4a9a562d8c42393ab15c0e101be479ab14c267010256d29a0c93d05c606dc80950f9926e43e44e79340a5872fb4a768beaa5d74bac961962716c9))) (q (ReplayFast.packedGroup 6 0x4a7c94b53398e1e49eaab2c7b92ac94f76825906927b94af695e9068a78322043ec92db8c16223c43b56ab8fb2223c72256a9ad525aac96d5397ad563ea49cb93c126715a7eb4f8f572b454b0eb548f572d3e4b0c7b493ab28aa3e749568cfa9ee75aa4b558f729f8b5aa4b558fc4a9075a7c7ab9482a9ab5aaca6a5291ad525a7c7ab92c325223e748a0928d275651548898f96a52f5aa494b5145ad3e3d5c9619144a5373d5cb4f929aa5bb5aa496e5073ad5241ca7a5cf571e954a9eb548f572d3e4b0c953529f9eae5a7c94f52a59eae5a7c95252999eae5a7c94c52abad525a7c7ab92c325554abe7ab92aea53b3d5cb4f929ca9a33d5cb4f94d09f4f3d5cb4f8fa69f5f3d5c7d74fad9eae3eb2850d69f21414a56b4f8f5725294b26b4f92c8a58b5a7c9628b931751412eb55904aa0d35aac83456cbad5232bab64d69f17215b1eb4f8b8ea4bb5aa46584e89a3d23db474490c6a41b483423d925cad8b00ec90955bbab5656ea9c8c74f27215b0e016930aad8305942949232a41748cc74c920aad7f250420b935ea5475a7cb548f5718f64a8a8a4d6ab257e4522b5ed09f17553bcea198f31287d4d1e49f817b127e099488c934723e53bbe7778ef321995aee7c1916cad732f345cb92a8aaa7554cb5bc8fd010e2512b5ad43309055ace13c89529f833f047e14e95929223fc74a56b192823c8c7e5831723cd46ae26e91aa9f3f05747cf56af9cbe08eab56c1651f3d5aae6e2942f1b8d5aa665287f5194d45ee5dd917aa0d741ac4a156a7a69e1e743bb56a58ea609c449f56a3850209f479156a1928a1f644409236ad3f2e141098b86a96f24fc5d68bb9296d5a76906899124155a6e863918ead3300cc1cf953aad2f00cc869569590c6214484a5693aa6235a27f8cff12129553e211954ead230b94ad482b0ad13108cb444f43928e0c947a1534d835e4d32b47cfbb1e6d54e64a08f23006254e2b46d293007224eab45c32523d15a260188380ad0f4c349885685a18e3c8c042823aad072f041378bc2ad032e5c84f8b9f2ae159fe17281ab058a02d415b567d889614a49e7509d9e2a4272b3dcf5712722b54a1d8faeacf320ac4fa8828acef502425d56759e4255549255673928613cc1a991d2a513057494456719eae24e456994991f5d55be86391149f6f3d5c7db956e9eaf2a9c5548f5701a224e2b37cba1176a5892b36d4cf190d4f3e4a384cd279d59ae3b88bd6acd33f2c13b94789f6f3edc7d6949915a9599e8cf84c0accb132c22584c0acc706acb30c4d509754d4ea7193532365597e0db934aacbb3d24043923cacb700b449d9293295159667b0876720c1595ea7687632ba5586eb0d893eacab0afc1088f5ea2af251c190915713224832ad5c40d2b5558067e18bcb17bd45f672f8f22a0fb41f48e6521d926e51c490e932128e5508ea1189449f874b0c7e14f73a5864b3c5dd8f73179e4b4c5f192d922fa41cca6792df190e569c64e92ed19625804a6a4f37a5863cdab29d2c322f94b4696192d0aca34b0c7b9529fa5864a7a951d2c32545593e4a38527088a483283ec9e923914a1688891c8ac9b13a44a1562988462512b15c0c3126d586e17182aaa6ab03340219212a7f3084416095d2a51f1ab4947517388a212f2718ce2d1c6244f2840c94912061f748e8539f89e6421a96dcc6f1912461c96a8cb125b6331496f8cd92b4e33bc97695cf273e53528c3cc8928c140364a487e52019524e4a4892723431fc48e6508b928e058c2499206a7af2f3c8bd918b27ad3e7e29e8232aaa7444447f8232a867128c2528f22a5e74c8420b842310e21f944a24f9ba812132c774555789aa06ac25c5121a91e26049d3546996de1c1c5b85625a13e2f2a99ccd471aa1592e362964b267143fe25290fe9dfb3b5477e91dcaab718c431794a8a58f1494923540989ae250276dc83b1db620b27aacc8f19223d54a045643a74a265c84c4f899f122502928d26324a24c048b891d29f1339dc4a18f89128639d473b90b92c863d1c84c5643877a1fd4b21893d258e24dc4a288812ab623f4af8962528d2448498089430a1e14242898e731cea39dca219557274a13a47a984d724c63dac7b086a3203a54a4a5394ed0efe0ac4aba82332bbe3f2c7a4963b1f3656227c4d0b912753e6e8808938aa5354a44a256258de2251437a962527fd3e1676394a8aab7250c98e8946a3eb1bcc37b8ff4a9bb3cd47925469928651a41de89450fea39dc28785131fb64b1c49b88810bae48dc41d8fd51286590c49e8e75274a426426b84d512763d1ca6e5469a63a251aa6ed3ff0d4a3daa963d2c32c862d6c49e8e7512864e9426a893b23463d642898b8517224b1c5a394d316ca2de45c78ba5259e42647a383bd128a4c744a388fd1cee143c73984e90916351c26b94431ea6555c6ae9121231a31ec7058e051fde1fd46539189199a32dc67b8f2d29ba4a3c3529469127253344479435256a42845d08bbb22f64b44b168bd717c645f47d892d920e64b7cad391f52586382c7028fef1272223c1de8945128e23f46a38f532602590c49e8d850fea329caad9189199a32dc67b8e6f1cea21d4633932110fe21f4a6792a1190e3e1464e805319623e6c6628f8919b2427c67795cf2a6235a497994330f3e1e5c3d28bad176a2f2c5ef8fc318de320c64c9552a9bb) (q (ReplayFast.packedGroup 6 0x3cbcad152238d56488a7e3c3592aad5b9629c96e49f6b3ed47e357bf8186580a9c1c93f0f321c2c9c157499f825d2494d4ed79d723b5abdecceb1f314fd69fa9136af7702dcad757b9abde321abdbcced1f314a061119280a70724fc355874f27055ed60d58fb0af271494bc957b38d56496a858caeb21622ba2bd8c5d310762082a63c1a7298d5d4e0d59655130a5d4aa75d4eb1e455afe4a083592d7d5ebeaef86232c5e24e2bd6c70b27221cbabd5d11111fa46fa7decfbd1f555ea6a77972aa70741b44ec9382af4f5be47b9505795d65874574571bae3656b29bcd379138a415abd2c9c5237d5e8e1a895aeaf433eb495a579f990e5e7664e96c8af37333498657999fde3fdabcbc0932441415e1dc9056ae63321c64e925d25be5cc2bcac52d010e08dabc9c52329c55e46b479146adc7151cb71573199065b24b928cd92e615e1e6329786a51f423478f534f8c5254949a7928eaf1f51cc119578d807e47eab9acb97173e4ac4b9a578b99b633babc4cb6f03fe2dc2bc3d1472d9631ec7df5785972e4a64b4796bd29a15e0e41d882eae4359041d99720af030604a88577fa2225082b34d66904ea51e2bbece152ef7024486457799d7a3adca9456b397822f0c89d96b2aeef3f2c8115727ae4e2dbabbacd7121fe35cab8bcfd12e2d49962d79264aee756a487089392d5624dabb8c3c1282d3ec610895c69d633ad43908eb0a4fb1124106927caa8f38147019546a5a34b447d85651aca23ec2969d2d125a54b76b2892d29f6b412c7da4fbda0963ef292ed25d25b95dbe92e8cc6ad9349746624f599eb25b22975d2eb2d91594e5f29652ad8f2decb63552d89a254b27f3d4091fcd43cea7690f2adab5b5449b56f7adee24eab4cd6991281553eaa78940acff087cb3f550f92864a2c447950f214558b6311962ca663381499850d1a1a22522aebc2052bad3cde86c87d2ae331f9cb8c53398b924ce2b77c0b32ddd595e1099656acfb59f44a353bd8d864ef2a0dc44728353e1e80e8f86ae1b5c34b5c566facde5ae2b61c1a92d853eee7dd8f36ad532f8c5ef96532d51547e49c81312a3d5db610c976b80f608cabb4c07b25015d1e5758ae92e8e4ee28bcc93f0bda45e2bb3c529237d5d966778ccd19b15d8ea769574a383024c8e050e980fe43a2bb0c0c92dff0234b7f557f910a55faa68d4d11e6d5d7e6438c9cadf75bec6b85717999a5c5abaec70b0eed5d6e89e8e3923d95d665e58fc0a75f336c9d7570dae1a59bab90d721218d3f0e6668cd49daf24e475d8ed6a5374a6c7e157579eea3f2abaac6110c2a3c82ba9c2bf04220acaba8d0a125615d3e441842321ad3eee952909f1f754f76a988d511ad235946be8d7925724adc9ee574d8bd2417a8fcd1f712ce47e27dccfb92d8d57feaff96c6ad97326cb65570dae922f2a9f9d3f32e1946e62d791b8ae972bac09e8ae8ae472bac574972327715b0e06596c2ae93462c5d6573fae7e3cdaba3cf352c39444e5e08bc304de444aba2d4b51e495d0e17991c0ac4b589449f517f97822f0ca59827104de45faba0cfa91ad15cfe8348fbaa16f319c4a0894318f64634b7054cda99a3edc85b8abcae7b2d2449d893d16ba4fa4b8f573ba1c23e92b9ccc832e495cde16e93cb056d5cd6b5c909f179546ae49d803523555cce0a29394a2a724fc16f9152ae6333bc66095cf19aa3d34aca9396ae5f2f8cb29572d8422574a743cd71286635ca9a3d63d268d38ae7158e86ae572de4b6357298b96435aa72c39929c95c9e8c08b70ae331734b8c572599325b2a8fec03523f95c8e799961cae430ebcb20571fa56a4282b8ec21504323c7ab54d4cf1f865aa2b8dc23f04755c66387944ea00b02d4802520f8732483ab8bccb72d5147be4d091eeadf75bec6b95715846a263411b5713a1422e82834d0a12551465e8cb9068ae2331c4641570f99325c36b658cc0a8b7516cb65570b9e5a40fa8ffc93b057e068c8ff5709ab465c1e79a9540a7572dbc5b894ef1e624eaab5ccba1175655cc5da96b8ae0b3354aca570397be3f0ab80d0a117422ed2b7fc07724415bf629c8952ab7725041a895baa9ab4fccb65529da53a3cda9ced2ed2a624e74a6a56fb895212ac79156f99ae23bcc6b956f78de21a8c8ef56f59e2a4252b79c04301664ca29e8c13f27a15bc6a71959caddf00ac98556ed8056484a963c2d508524b1ab75d4e721e146be05a82c1235d5ba6485890712a94a7e94f92a3252e5b9e8c68c64ad835b044a356e58832491ab71c52324c15b867df9296adbf1c343878f20adbb038406f9214ad4b2f04b528bc2adb727949325687996e5a1a955d2ab23124c42b6cc0911e455b5e17280cf05555b562d0866f1fd15b4e80e91dcad3b5a744a3524f92761bc4350924eada344047f4549b9076526ab67c93b0dea1684883514196b6450449e56cd84261c7c15f82aca7e731ec4a1894118ce46349f95141a55e45027cbcfeb0ba6435a8a4d14b2291444eb528f22a51b0814a4753dda106465c9ee5141a1425114b4f545b98f6250c6388c8328b54ab69be8f249f3b098c88a527b8b9649eaa2ad5f12a514eae37d86fd1e49531e0ad94c69ed315642a891c8ab472f04b518bc29daf4404a5a85af13ae46e2767cecf1dae49929bcc94907724de2b62cf311e493bae7ea8eeb1e49423684696c49eaf) (ReplayFast.packedGroup 6 0x610ac30d4b9235d617eaf49746a7433bd49d0575d8c465d72acdd58f2b3559ce199848aa413058c2499208ab37566c221936ca467252447e9232a0d706dc25d50af911242bac19d7e92c0960963ce9368adcb132416a96e4ad675acc1d1913aa4674c948e2554baa9648cac2dcf1f2e3a54dcb7f575d8f365d72c2ac88f3085566e4a3959b128261544a4985b304a566cc2d98332d55609649c804911021f94c1282eb20d659cc1cf8399129223f497f893f03060cd4863985f113261841099049222a3c9c04980911e3e5fb422b8e70b0c34bfc49f8949238e0814750585f929247148e482131d4160ce4a39855129223f4acd983308ae617caed893f05c661844a39855129223f4acd983308ae617caed91c50426472449f85590306454c7a089151222616c304877f2afe2504c1884f31d42432c13382691f964a4c7f48f3b0efe1824b6a89471fd219b4a12943f1186546c77487bb0d465b4279dd42509063cec19995ab218e47a490880410966388c0f65293a52645dc908840d21f56186c2a8949128e23f4acd983308ae617caed95d7127d3cfe29d8f3eb0bf61543ee8948aee76074a4b585d8f361c7cafe5833b0b6566cb55959b306661744a39855129223f4acd92ff2bae24fabf7cd73113a5fbac2ed8550fba2522c2dc94730aa252447e87dd2b364bfc49f893730b6617422a845305825dccb2f585d89e64dbac2dc94730aa252447e87dd2b364bfc49f95d7126d61662a591ecb0af41cc96f557f918a55fac2ac45126d9614e7c89490b0a3131cc27c39d22d9612e49f820b0a92612ac26d28b08623d3ac25c26923e152967038e0b2949612620b8fef2f7560761cc839f3039611eb8e960eb08b0ccc1cc8396b087509c81a54a588be5292c20c1a5265e07b2a82d4311e3d44ee5e08bc32276568c13c83a92a09566e493894908a2566ab34c77b0d4a4772c0ed81d2cd160fe2ea97aca30701248c1583da9be43728d2c2f32349566eacd84f326dd60ee9f58f9729114d76b678feaacb70db41b79174ab370d4c4a05837ad9e42d479257ef9ae65be44508ed49c4f50242605585927e56148bc4e71a46260d61998f22aa1f17b449f5821a9163c8293cd47921f647a2b68c9370efe5b42c18d83106a62502806c9490e2a249c8065605a18e58147915289840e4a22be2c94911fa5f12afec77f2bf9603648c90ad05e624fa97fc9490e3e4bfac18d8310eda6032842d0c7028e5902c06d8310d8a1b347a3980d12921f744a09085301a249c4a45085a10a549c93c8946a10b115c84257f38496091c85e527992921f7427988fd238e471448c9279285e4c9449f8e6d1cf23ca417197f3040e404ac18d83108862504c1881b72a4d60b60db84c2a0275fb478f8047202560c6c18982d12826084c0689490fba13cc4a388fd0306543cc10980d3062251c0c1894911fa60b449b877f12821f747c184f30c125aacb6a82e31e8260d422b949f239247147b4821322a6432c8f6826704d23f2c7388e31304e431c02081b72c0607b47c882c303f2389cbf789532b560f54c1b4e719ce213ccacd97ed008e07b485686f92cb65784909550f92720bcca8784571ce2527c8e491c51ed2084cc1390cb1d4244f49ae90c701263f2cacd97ed211a042c835550fb01a24dc4a487dd09e64eb430b888110ea543c1b584c0b07307d479158378856489ac13ce85304d60d649b93ad2d5560ce49b93ad2d5560c6c06892712913f8e1798fe2b05f0104851582db04260b4738845505824384b2f582d89e64dbaacdce712b353e7616f8f9cb05705040a38f22b053128424d8952b04f39e42415825a51610c482a507992921c5483c5085a10a4712b54d2d32d513d062ab82f51e81608e72e8230b04360344a4893f12321c7ca49845709e64dbac0fc39b23c95fb60dd97ecb03b09fc13d8f22b037437c26156e388a25b8ac0cd139302f515cb955815826a489ac09cd8525716046888951aab2356446b8580f84324a0ac06c45126da0d4c4a04eff9dfe251ac05d3a31da2477a77fc6a31dee472ab02c0812c0951bea378f209def3bdc77f9254b0133a0c8635807ad1e42dac02d301009246dab30c1a52cc1600e1ec83cd237d600649f8551030644f2a5ec93f0aa252f2ab8cb9f2ae25c0abffd4972199453e26a914ea58f13449635139a5665cac89c96c6afcf02d4bf357fda9be209ab1fc939025e58fabfdc8c709815fe60bc849327c95fa613297e8afef3f7c8aa57f59e8e12daa52c4f3294a5fb425b57f3927e060c8f690130082431a8e0c939037606cc78f91a723815fc64a38ebd1d821a8c77e91caafdf5084aaf8feaafdb06cc78f51d7918a475abf5c42b21f55fa60b190bcafcf06dc1758f2aafcb112c26057e39796594abf0c75529ba5a8abefc75122495e7ea67979eafab3edcbea52578bda495abeed58d1e455f6e64e925cafb35a3c8c59784afaf5e14952918b2d1d5f56959972aa3fb47f449d540f816a503abe9d287044a089cbd457279dc644fcb9354af927613340b294aeae0f4f5cb8393db2e555f462948211237d5ea67f29556ae0f2f3cb8397a8af9f17b44165739928631ec8c69738aee30d74bb857cd88ae4742be5d3cb2be95f2615f93cb2ba55f1e26681650a7a11cabd4cbcf27ae44fcbd457c5a64a576a94bd2971f7e5a3cbe1d5412f83))))) (q (q (q (ReplayFast.packedGroup 6 0x5a344a0590da04a25229eac2cf27a9642e2e385df237545067db9140ad3f0814160946ab19714f4c655483a9065a7c49d5209926e54dcb17508b928e422c4d99208aecf5d9c4a45909928a3adc75e8feb0fba48f2c83cebf1d7a50ec82b8938b20b427c771893eb20724e4305888f20bd4d6e79085b126b53d667ac8b6f25d6534c5a48b47133a2dc2c80c93f04d61d7ab86c945107a0fea7c7c937232a3e3a7f8cff1128949e61a99278ae370874b8d58e9b1d22522ba4d7492d7961261a89848a027404c49e529b9f4e4a6ab9bc2b92e6d536e10594daa6c74d8c49b4fa79f4e5c32ae5ce052b9563fe49f817b2a22398c9f25869afda61a2c45cfa7311560eec1d8944b01b603449e57f1afe224eac0cd8192bfd638648c98e0b0e71dfcc39589bb13624ea9fbc21927ed48269048946b0a30d4cc284f9d9f3a24fac12c60930495b8eb718948a29f0d4c8a75379a6f22522bd7c6172f5d5de675f9778b17b45c4464506f929241bc92f51cf9292473c4fb91c4a4b3496449f5075a0ea2522c55c3bf31554ec605893b0a89f1ffca275289889e4a22abfc78f2afd5f863ab97e0aed30824bb4543186c650c2bb8c4592ee14e669cc8ce0b1436284c5e5139a27257fac7ece111c1a53bac7dce171c2653ba995c03526554e163ff9384a3ef465490d54c3a79a4e9a903d207298647dabbdd63d306224fcbbd915eb1ef12dc4cb84c0b1e763cc203840521b263dcaf084c11286505c19a91d506d62502c7cc4cb09813cfe1618f3eb1ef13a44a150db9f060c6486d89449f333e646758ced231232e498658f58efe62e2c79d0d901a652e44a195e109d212da84bd1c508ae425a848c45721215cceb998944b1e33e0ca395819a58244e4c0c98a1168e2d945ad84f32cc1621e1f798869fe7084c7f988df24bd6196c328948b1df57dc7cc58ed9e6642a2c75c6a31ed545068a0971eb1d31564a7989fb2399639ea138f24a2fb4594c61917cb1cb52e425b58e38c7252a2c70c93f0ab2060c71858df928a021c926922b29ce3a0cb0258dd926e3884c1958dba9da1dfc15850e5928e14f44a3831d21c9636698092c2a29335e46d89148b1af122c4ca8486b1ab134caf55873a9da4a32935c26524d55f1e2218f2321c60c8cbe3539999c6560c9cc50a1957e24dc56989392142520c5b78b7127de61ccba358d3b16e3bf2885c9390b62187c8854e61a7fe477aa61d4c31cc14cb64a2832526596346ac690f0b19f439c78f573386324932c66c94306c263329cad3952e6604fc87158cd89e65822949c44306c24a4ac65c08504696326791932f03f63daac63c2e5279a0aaac62c3192ba1630e8b28e1d1ee1527ea4f8948b1832524a4987f113f64bfac5fc2130e3e1c5487a893ea3d7250c27c804923d658d28fec93b09aa47f29b1d36329463c7ac5ed8192bfd62ee49d877f0d8a529ac5cc93b0d8a42d2c5bc9470d4a23fc789556faade24fac5ac9493167249cc58c7f1293f4bfc4fd949eb15f4c944a458ad91fe4742c38c8fd30e162ae03e9280a3b33c7ca60804703d95a2e4a084cb2d1540b61a98942aabf557c81691d8b1530214b8a58a799b64b94ad392ed25ea3ed495e92b91afa35a4a9895cf1f8633c2c52c205057e43daa0ec8c72839628ea0484b8b1435cac8d195feae77117422f85112e755c7e5ad893d12762d1c8d1971e9caf395c2405883b10608c472f8e55240157ce160852d042257cac4fc2110a5a539ac1ec82d307a20aac4ec83f108e2552c4dc789249d62667f9891924bd4fd6beb93f52d1d513e391944eb12f4c84c465895927e62447099604a587250c274833523a54a9e95393112586624e8c48cb8b12324fc8638f23217a3944a885611862e5842c47c9471e460c8480a5317a6264c5ac46c937006204c490c588bae1a5c0ac44c2cd04f208da7c6cf871f1a4bec0b9588787ee43eac42d24127fd620e7288e5924016206b1e9108ae430994133972107620ed4791587f928658f4c3ecf231f960cccb1d587b8fca3912b4bc94109aa383470796969c8f0b3caf94ee18d4a3b8271fce3f1c8d54168d49504a8db13cc1a9946ca84725143f29422ace759cc79153b1811a4ec2c3cce1b243d429649e81a509e642927f8d15b1fe161d61658238a45b13aca3650e5928e059487251a5927a13cc02491a4a3d726dc8f555cba982572aa95c9452a5648b2723c9451c8e54acc3a5819a58224f45ae8b65303161de5cf94b717764f5a7fdc9370bae22047fd58759c8e38fc91658738df207d449e51f9927613340b2932f034a47e2b86cfb725822d94b958ba1252a5c34b5e58719292249c3f291c4b0df104cbdd586d929214a422291beb0d7139425d5749a5325d22a68cbad29a15d0e49c80932e8547e68fc893ab0d33c7c9939354b07324e456a943b255d4f3e4a3844321c64f3a9fbce011fa201fc91057cf911e5f3aa77cb6f16e253bc49d91a3127a4fdcc1c5867927e3c7c87e818123d9619638f91ccb0c7084c936544192760b3ca205507aa0e2502852c1f1008242928bbc2c1040a521ab68cb97127e2eb484f92a6ac1b24dc04382cf2c195b5655f893712722b54a1d9784ad7b3edc9608b652e564ad48509735172e4a6494d96bd1f813cee26a944aa5271334a2558319c1a383c708915ea2a724e4447911592723fcc2a8893f0bda) (ReplayFast.packedGroup 6 0x45842748942b0030fac18f922ea97b24fc0c198c3297a600471c917cb2b331ecaf78c8725aa518483996c919b24b94ad392ed19de573ca988d691afa4ae48418fbd232e4adc6bc8d651aa2564c675995919a94a6e4a090f709aa5a5ca728f22a1971fc43fa937aac8b591449f563592860cd4b1a597189aa453cc5d893c9ee33dc449e4ee7927217b43cd8ee6b0ab24e43cd85ed30a9639e27498e6a27b0d8484c58e18bda223c78658e786c212da773d37f111e3b9cc7355bd848e5e5277ac93f0f3617b477a591580926452a99d11132a5645649e817f1ee313e47b853c5a3124f12caec9490aa241ba7e2c3352c755e66bcc8948b1eb63d449d594f88a2653abafc1f30e0624eac58cce107de338aca7c949124e25044a1994f128e2524c58893f0fe25d7c49c888f24ee3f14cae82a9054e0a8414a84f3322a2514a99894926e649dc7e284f3322a2514b30893b329e251cc58893f0fe25d7c49c888f08ae0aa415382a122224414ade91c90ec650bcc7091692bc2060c229913d10ea43848ec9013203624dc37c9971320554cea998f332196402c13294e7285e406c11c80871e1a459494d8936aa675d7c49c888f26e625243f892771f8a13ccc8a89452a66657415382953032021c1198e4b32d24382c0cd95d172e4b24baf8ad31f5a4b049758ba3259e653c4a38949316224fc84f8bad17722f3c93b98192d02594c9688fc509e6645465c9661168e463449c8db11b0a351c49b8abd2932520c9548fc12bde4b5caf08cf718ce31bc8c396c9199a629a94dd101320565c631e94a8aebf032c06395ecb05f250c7e584f9305e51d28ffcfcb06663e8a997ce171c2624ec0af932f23fd65b627d914c9c7f2514ac680851c7e499aa90c3992a4165be4a280870a5a5cca7e2cfc532de24e406580c72bd93f1649b80bf017657b2cb4ce772e65629e4a1918d20e631ec6ae97312e7250c466093eb314d65be6c284511b623334cb795e119ed65becb789411286463463d8c6732ba2e5c5ad8f59174653d49608b65314261dc5cf888f32d2249ca4c893d0f3a357496492cf329e351c4a3937308a2578422a845331625aac87095a9175a32e455e8ad31dae4df45da914129123f12cb7d95d172e4b245ad8f5917464b3ca7a92c116ca6284c3b8c6725a6223c49e994f128e4dccac19189197265bc799996d19c2338c7b3958326e6653c4a3995d127a223ccb78f331e4646244a28c67172e2d6c7ac8ba329ea4b045b298a130ee250cbaf94cf2ca65cd4b4c971eb2db5b24cb6997120e565b68c48cb932d2249c6ae994f1a8e251c79993eb314e3304cb68ad319c2338c7b395831e4665a43f8892726e6223c8c48945128254cca778c672932250c63d8f552e4a320c6379969124e2d6ccae8b97329e251c228845508a65a5cc5890e1168e2eb455e929ab2e3250c63d8f5525b15d7e4a18c7b1eaa5d7acb7d189128a338467188430f3a42a4a189101317616bc33598a52a1d65b622a996b88a656a2cb4c4511291659e49c8673111646f2caccc6f32b1659643989f510e1658e35286e0b2bb657438a8451129165862798f90b2bf437ccad595d88a2656e4a489270fe24cea9c0d38112716566b9c8cc0a0170994805589db13a338a8d5c93b02ca46aaca7c941329e0d4c4a15957a03a3daacaac9450a620fd491751659cb239448b25953a85e246493059518fba1f84bb35207aaea481aca7c2a920ba250abfac3532c9624f427997f49eb73d6c24c849f29c565367a384b6a8930d8ca245699928213541a99698b297438483f594982f61222ca3c35312854e7e1a9939eaaf755ec49d4f099e1249baa90c31f23cd5bce56996f3157942ae22b90aab1ab109cc6a532ba65624ea7f9ce151c2e250c1a98fcb066613a4b1d5415835e0d6ca0a506da0da3fcc92a57e589965f92c91cfd30822648a929c93d0dea16b49295717aca6533cb819716a35b566c89051a9a3524db2a66d2eb1eb2534c9608b5b299a2d1a81cd1a9096d572e05f802b2b95459649e916512e240e29bfc9390bda223c3cd862323795b169f796c529dd51461089450ab0f1c7cac35717ae2e3fbc67b52478592491ac60c8b91e7950c68548f2f273145f68be81791e456516ca28949286224fc48c876f0eea524cc608457128e4dfc4a15431a862250ac9bd937129150c630b8623126e0b1449c943109d24dcc0d591ad043608749e691a908a663da81dd03b2a4165164a1845103562504c9fc4d5327d650ea17891920dd650679293910eaa0844bca593f86a65122c9ec087313d64ee4a487eb246564e61b4908cb26f4c9447f91ceb26b0d64c16593389ca13c44a9593192921f949194e819282135401a8e80b25f3d9c917592d86c2590a91ed23d28423d2490d55bd8ee61db48e75245926e0b04922562bac5656f2c95cf610f3e47b2c94d01b0bda47caa3ad4751e45453eacd914f1275649e7508826aa671044a995925816e51c2c91c0cf2b5d64861b99174a3df47bc89e591984266462770cee1128d647e16093cb05694ea605a9287275224ec363893cb23b564cbcdd79b19d9646e9e69120b23314448e65917810e08ccaa9852d23915886aef876f05695e964a497a5221d3fa67f492412c416456b309913ab3624eac88c455096d643e179804903d963a62a898e8a8cb24f42759464ad1b)) (q (ReplayFast.packedGroup 6 0x53ae49d831f09aa53aa8edd195006a476acaed95d1291670649b95371fbe020c90b59bf8bda223c413509b927e24f4cc8940b0d564c0492a901b0bda426acded09f2d1d5e6e65c930f2f3566ee05a941eb37324e42d8879d270166de22b9160b24b649449b56c59ae235cc45f84a316de2dc4c7e96c52df224ec37e9077a7d224f270fce1f1c5241dacdac7fb129166ce493928cb36314b47dfc4510a3d5b2eb658c7b1f7d66be04394e6af77105cbdd59ad886e13dc8a65657acae2512cd5d68f335363f4a349708a65b2514211932cae3b2514b2b971cac5358a4b9959a7837e4262a7bc93d009213e4a7b59a59e4a1a9447f93251e25668e86c8ecb1d8e250499b93a4b3430cd4a5c599f927e1e7c3569010b33b3cb4a5c599b92921fe4a4f59999272223c7a8527b8e4649eac8ac93d05d6645483050a7928a01fc853520187760f0caf389449c47388c70c9200a8a724dc04384230582514accbd0ab30e15d36ba68938b32b021c8775993923240fc8e6502ba056445a8b7c93d127e13ac8b75689818e43a280ac35928fd552e4a383250996110caa590151f965a22cc8c75504d624facc7c45708864922cc6c93d009254ba8cec2e509d210dc2ab919caf2f4f34bcb598b92921f7483c5989878a1f748df598786a6590acaec45132b9661663d894325aa4b64b7394cea1db24fc2a890ecacaf108ccb75055805e03dacc1d3cb2505495e48c9256a1b70c6c86d89469d8b04bc76253c7a78e660c49d905506c2250a82ad47f1281503ea9b80f6a19706ac83f53518f3e4d429e3d3c70fb225143f8894908a2432a9e3c88f22723edc55e86370c963eb456994d310ee4364cc1893b1f724f1c7db8abd0c9618dc447887721b219047d68ad316e2503c82a89492c86250a9e3d72b16ca2d6c0d293c720aa424c4a4540fa1b2223ca0781ab1ec20b94b2b893f0bda19ac3718943202242644a45983a2723edc55e8fad15a6534c3bf80b5283e660649e8b5b23464e5acbfc7890efe2e5c5eb997db0ee5cba8d7d4b727ae2ee48d78baab10b6214883597ba83a3dfacbccec71d96477a887c7d90fea2514296910ea97b13842738952b2171ffcc855141a2824aa27f4c8811fd139fe22b942f0a1a41d2c8ac93d322a56a2c76d8ed2731403e49d859f295145be49e916f201e39fca5e589db13a33828c3c3330922635a96ad2d518f6321aac2c6ad2b09581e7db92b4ad53135425e54f7927a060ca7b5625ac4a5c0aab4c1db2ad14e5e5b2972aa8c310c44a154e99f5a3edc56a8ff58c162afa766c35724714a1604382372f2a4a129abc79926ad5cc64a0835b2a9d48f64a29095110648f27b9c07d24415e9e47f94f2ad9b06ac06796cd2c4624fa833c9372202419a8a9c2d905ce254a814d02931ad59be10193278df224eaab9c20505820ac2814c4e91285455e8ab90c6ae6b25143ec9094a0db1e7c2f6906c9c671efc3db9674ae2f1bd491a597797722f3ab5cc8b511762552a66d74b2e1158de3559636a9eb53d44a494cd054606fc22881bd2c1d53d64a48451128245842748942b2eb252410f995ca99b25242288d851aba53349628db317ae2514cba81ab036e06f40df893b168e2d6c8d194d316ca4624b958ba5259e53d4b8f8ba122f65cbc96896b932ee251c6a4904f2e2e38cc6325717ae2e5cd481495729c674c744a15977b2ee351cb5c99751c6652e47398e751292533496281ab1276468c0db8b5b168e534c5b2972b174a4b3c99394f52e3e2e848bd8bd72e5e4b444a284512bbe33dc8c48ccd038232dc6c28d5d1b66250c63d84e92ff659bc5d68bab0aa2635ca2182451782454c63394cf190e4b54bd386f5263632447b997311ae6564463788bd2e065cd43528ed523be3dac3c587851d9a3b4c49b8ff529d15e9e6a38ba1128a462465b8941231a0e7cbd3566f98f6534c5b2972b128a462465b966f2e0657bc64392d528c241ccb6492df19b2569c67795cf272e564c6758cd529aa3302a74c0b529d1454e4a184e920b64374b1d93011ea324e43cf8f50b2ef250c98e8940ad7365d4151986d32ea06ac49d91a3036e2d6c5a394d316ca5cac99394f52e3e2e8415189491ff22eacbd291112d7224fc228925f299a2e948bd89450fb2577c67b92c5259e462466681c1196e36146ae8db317ae251c6a39977016a454c9f58c672d5165de4a3972f2e0657bc96889450fb224ec6c28937110257c4bbc93ff32ee251c4a287d9126e57c44408abd1a8e33dc8c4893b23462d6c5a38cb70d4644dca2a960715aa5f5c6388c89230e4b5492e96c925be3364ad38cef2b9e4e5cac98ceb19aa516c66059779ed650244a08f7f1285581e447879f0bda4404aeec5af0cd5454e49c879f22a54c9e4a49975035624ec4a28451037a0a8c0df80d30186035c06793272b865e647f789371272250c49f95dd313257449d296070bda44447c1846128123b5c77f8feb0fb25082cbad97509d2250acbac94908a245844a05973924e54f2c2ed5f31289478e8f18946a6934d24c2e56c5a8d25b12c53c941017643847f2831926bd53fea7f90c6a5af108c4a293210fca21d27e0d1112d6e4932b40c3532cc5598627983532cc165a61a99662abd71084af5559f8fca567a8f1d01d2a4627ec8f14e4b924e393ac0ccf8323cd45f63ec90cb1289653e4a0994f0552) (q (ReplayFast.packedGroup 6 0x4acaa33c93d036e519c70e93409e87407435289470a4e3d0acbdd97b12813e367918031005e3e32ad2c33308fe11f4ad25343a6865c844a0515784ce438c8ab56fd8a665bf2ceec94708865a72808d60129a93ede7db972b2d8e589cb0356a7845a08bc90d5997894a40929b0ce8b244a120ace8d7512c025c0c99cd09f2f594096ac9943119d544c649e804905d644c2850d22b1c4252aa95ac93915a65264957573dae56515c7d65041a0d2515c954536988a60cd4a21580589d2635ac89d1fd1cb25462bc1c5e32f05663649e82eb331951b6a369912a1db08848765183a3066012cecd94f056d62ce7e89706acd359a449d4fb9ae5e6612b3ccfeb2cf153de8d794b69e7b3cf442288411e495c1e2a8820b3361561eb039068a78f3a1490857ad975641a2788c93f175a427ccd1cbb52fc53eb67d6972b2d8e589cbd05971a9d22d94b63998116925e82beac93b168e468cbea5077a5665c4c5a491a320ee2d1acbed2c932f9676e95891af259e52dcced4f4ba9d23d2ab64cc9f2d915dbe64f976ea4bb327c92e52d5993a5dbaaf7d5ef25a93f6eaf78c88a99f533c96a5281a99e3222b29cbcd2ca55c0e5e69702b2bf2ee45e84f599eb22e8ab8fcf5917494b167ac92c4a5d74bac5d151afa5d62e92958d2eb2589520ea4192b0a553520c95452b3a9062e827dbcfb725654b067db92c09f5b3eb49595749a81245c42605279a4f22502aa5c3532a9538ce7198f20a6b70d44c915475a8ea250acc9d99312915e5e7009796a21f443c4a4556983ba55a2b05d60b26b53e9e7d39748abc7249caf153d78d8a1e4c3bc8776a2df45bc49f57bb86a25eeac85c61d321561c6c388948a017402c49f4fc191fa3f02a72d4e512814b5e20b92d6b2773accc9d58d585aa6352b10c2132c41572e1aa95caa9b71114a6d50e9819243a2ad8d5b1126d41f683e8948a11b032c1ad81bf211949ee3f6927ab2730334c9c591988ae6462c28d851128150ae2d79380a11f20dc3df908ea273115c9c5597da59e65f2865c2c521955d7663399d2b3b75cbcb28597db2fa5942ceac93f175a427c96654e99f5a4b02996c9451fa64cb2c50cb4729a552be56a9825157d5a0649f8bad213e65dace9c94333a65a04a6992eb295e674cb4094d325d66284ce9968129a64bac96294e933a65a04a6992eb12866754ced893b2eba084489c97e7127a6604a158ba525a645ec9eb91af17422eac0de971f30923edc55f995f00f662ac94089450fea22044a285d706a624ec3bd84510aa213a498e93a51fb6389c4a3997131723fb2cafc93b2fce24f4b16888f0bda55dc362879b04221dec385995f30c245f4b078f2d128a22042eb93c133463c8434d86ad22523c44bd65139aeba676cb4094d325d62b547d6913928562e94969917b17425f9cb8f54e9972e2e8c96792d330ee44e47d68fb729d22b5455f93c72b0e4bac5cb8ba32e0e61daac3c949124e1c7cac394f71292249cac382c11f721b4c8d598b3128d628649f8bad3142427c9698bcf17722e8c5d28b97227267649b497e7330167664a199d912921c544938fad15aa53a449f8943330241040249340b3b3676449d54af95a63eb489c942b174a4b4cc3b917b172e2e84a9794af05822b4c7d6994f06a6597cb21971ea95f534c9758ad31f5a44e4a1592d3174a61dc5cb94b70e1624e4a578949124e24e45698fad2272534c9758ba528564b4ca5b879b30ee2e5c385917b1742188c49e8b5d2e7a4ad43bd90a12b0e3d1c36586cd204a4ce4ce893612a4e49cc4a354af929258b449d8035124e188cca7835303561354a5789472156665c74a89450ffa1ffc861877d2d4d54be49f8bab231665da9b4c93f2cfe24ea8b1c31f24995c1ebf3893d16b666045b2893b2e0e59fc5d58bb8a47f2514788cf11106e48fabd6c70b27225eb43a6942f1fb55d76ce98949124e676c49d877b0e1650ecb4094d325d6250ca7b975d15aa3eb489c942b174a4b4c8bd93d717422eacb8f948305ca060c0db8abf331a458c30b9368a9ef250c4a499d30d8a1da47a3893d29ee0124175952f1ea640444a181b733a62524b4094d325d62b547d6913933a262cca938946b3b7250ccecc35328fd675e190916cb3a75a04a6992eb17ae4b74a1599d322723eb48bb8ad2b1432eb449f92c5213e4b32a15d2c5174a4b3ace8d2c5174a4b3c9699877296e2e5c38f995aa7af2e945dc93d6ad03250c5a384e92d0157fe7ef80f6b3ab0d54cea95ff33aa4b0497592c506aa67447008bd72b9650acb61893d16b64c0449c8b650c4662845d292cf25a66664a5b55ffa5ba4b0497592c51c024b3c5d295ff2b966602ceacfad15a60114aa359d3975624fc96292cd259e462c5cb8ba2b3a34b0497592c51c022d1c89c8ba5259e4b4c8bd95cb2e3e2e828c3c443230d5f6694c97d8a1d30eec8745743927210c4ba1554f9382553c8cf53f79c0e4fda82acf892ba14dde9bb9912a9a3021c29694d0b2db0be421b996ca9a30854a8657d9afb25342aa7c941064a553aba1c93900925d0a723ce47059e057c7918fdf20a9673e043950cabef4c3cafb5317a62e465ace6c079011e0eec10e95acb3970fe4917514d8aae4532ce4ce151c1a0b048638081040a463ab1fc939016a0b94b1f59c7929267167e8937aa2df24f4171821f036e45bace1cf832d7d) (ReplayFast.packedGroup 6 0x6aa649c8ad52876520ad53c335090d6a9666a978b2f7a4ba4d375a85a5ea6a12d51d123157d61ae263986aac2b223cb0a54f9a8e2565ca7c5019816a4062d50c8e711c6226c44c943510dd6a7e7bc8f24a8af515c7db5a9db416099ca6e5a9bb0861e543d08954b5335ae47f55a97b51a2502d4acea72c2710acb095a938d5a5552d3dcd5d199a687c9d995cf1e9a330466a9a7ab5233a1c0a3953eb10f3384c438ce2a8df50d4a375a8fa9be66fad46c1b722cd69f62938fd12f4969eed3d95951a8e5d048279a7cb5175b1c7de520fb512483ad3dcccd1aba335496795cf2d264bc48129a7ab04355dcc105a8987d60fc44a95a87a61a41c2d3ed2ed34f940966ae8d7d1afe35c46b993eb1aca1294812598b9292249ccc5551f927202dca8f5a59b4b2251c2219a59128e06dc4a184f326322502d3ccccd34f169de970978b25d269dad3ad2ed34e96a169778fb4b5074b84d40d78b34e169fe971930d25d25edcd375457a8ae4e5ad3dd19734f53d2e7d694571e954e7696f93b32b4e4e72d3ed1971afa69eed3d8fbcb4db4bc4d365a6ba5ea69aad3dd2b92d8d412e6a8904ab4f34b8c66a95a7259a69de97695cf34eb4bd4b498fb51afa4bbad39d3b334e3569cae79a6fa5da5a4cd36d2f51afa69ae7de92efa5724af2838cceb20e14c4e9898d7a9f533ea49775a699f5235aaa98d53125dd412ea988d6aa59f336c67852e399b24b8a966ccd919e14b2696492cca5634ac496752c5a58a4b3a7d5d2c9259d4bd66d892f4a57f36c495f52bd9b624af28cbcdb325e9564e6d992bead8f36cc95e51bb9e9246ea948d2911eb2534c5b296072d8e2e7c8bd972f2cda5e7466c8cef2b9e54c46b48bb52c0231bc64197251982335467595931aa235946bf914b232e4b1496792d3299e41cc96f95a725e2420c7d5904b1bb938fe4938948b3833814ce05157a2ae251a76dcebd1db55696ad2893eb07f3adcc1f5847b08e2522accd5991c7a38fad30da61128d5b06b608946a70b18449c254d9a9b22512c22c35130895e5e0639796a21f1fc48875295a5664a52785c3631e1547be8f7893ea1db43b449f5483a566520acdbcf47336d642e38c990ab2773abcc9d55cb9c02572ad0fda1f12854ace7db92b2b4bf697c2445935888613acc9a572b80f643c2c36c21130d940468088cc09e973d2cb955a67a0e64b82d32d9f32e49627685486ff3139698e3f8892731d169863dd88bf2395697ea1797fd31ad662e4a489193315697622b84b6b07f3afcc1f5a5ba83a12f2d2cc94112860d4cd2c8941036e459ad2cc9490e2a23fc49387f1036e425a9b2c08f2add65b62a7996cb1a7634c9b25247899214dc2139246b26b132cc9a5a57aa7e04fcbba59d5a58a6752d22d59133ee3de4d2257edafda459ac1ccabf3071695672e9202b44b35c46b993eb094a5d1ad18d0df22c1605e9608b65302e4abcd189a24b4a719c4b5c9100a9bb4fbca3494dcb3cb6794bb75a5195d61a245745a4fad1a54ead26c5292115692e5e1999117813d5670b8e151ea969267068e0f1ea9691ebfd83571281605ec0b8fb6a5f34be417f54dda9ba53bab8ec945042a3f44b8e5a459ae235ccac89489117a50429ced5cf1b664e72d21cfeb0f7648f2d20cad31f7568fec7d9746b37b2afcb039069337968f6a6f91eab4771294a185a399fde536acf4c93b168e4fbccf45a37aea26822d1ad6cb19815cf65b2973cb4671c544a45a0b975a682c49f5a31a566515cb895125a7224492d17c947121a1ee4a8d56f39f5a5bcc7db5a2d85c668aeca782b6b4535c4c7885a2792921144bcc5a25976a6822ba1c939234e5d0c78f5a2399725e72892d1251e496886b92976eb13b62748545a1faf725b22d0ecce107ee338ad0dd3ef226d68666379a10b4175c4cd055a17ae265d42d0ac3f329dd684e8a396cab13b1c04c4e59a3973e668ad08cfdb33cd48b6af6922caf3f4634bcf516788a2459aa06c44b28194ade8cb8d85256d683eca78bd6b41b4c842098878b3bb24fc8638ea0aefb24fc706977ca88324ec78f934d288139063f588fd1c81438e4a390e333b93be63ee88f6a7b324fc5d5871127b15cfe49f8bad213e5cfa812d0251aa15d26ba48ef8ad935e74a2f96c8aae3427cab85a0b976a682684f9600b40f2e5cce855f7abee564ad02c54d0a8e254a8c3c4e9230d4b966388c7b28b6320c660976f19b64b94974918919dd536604394d89fc73f8c49f5a03aa5e2e5cc3b528198de4a02d00c227297167fe6389146b3fb04ec87d579b9ec20ac2b60c4cd2d8157deafb979ab3f7120c4e284869db73adc76d8fecb3f3151c2918fbeaa4354844a04e1d9272223c311879b2c29608e22b84eb22c1398e7319822a007400c4a456ff818e083cb7f584589f201242189844adb324fcb6c956ea20724e43049102a4e35c4c5b88b6f12722b4c9388e1cb3ef35c445e8d72b3eb0d8427484c0b3e725048c689429eab3d544a159f1b3ca4972cf7cfb733022d22cf6c11f23a5556e9ff955ab3d7468ccf4d7a120d162a613398a8b2e32d6ccb859e7ad92679663d8c82aa3f24e4218951eb24f431cab7901b324d392e3118e4ab3c7572c78f59e1ac5a24e2cebc9410732675acefc1ab057e0adab90c9370c1243e2c16c36109e660b2785c1bf1e1563e622184e906a663e270ed713288a)))) (q (q (ReplayFast.packedGroup 6 0xd4ca3f51f1927e08148f8822b0561552672694b91e3e502402295492d1a40cad94d33b2d516c9e6338c6f363d419e49b8d711ae64faca4488bf20cd45fe5d68bb5127e682cb009b2531fa4f6c8bf5b25972e24dc49c949915a62af4b9399d0b64731ecd0f59638dea1684cb15859836e45a4c2c5b2198f63d5ad8fd73912816c764a0902d28fd419e2d09066b63725244939272b633252447f9325200153066609aa4a4e32af47db89372ce249c2d36cf01104d512e2668443289569964d3941927995f1e55e893712722b4ca4c92a8b5eb2d7449e893712725264d7a58cbb40e4fa4d765b1592926c548e65aad999a6a9696f9aa4ada35b4496f93b319aa4ba4bdb907134d33544d349abf25ea3574d565a71999a4b54d38526b82ca49acc6597c6b61b32e46669b0d34c96b3e2e48fdda0363f747eb51a5927a0bcc87491a520256c366b88d7327d61294d8653c59f86573c6668cd53312569c9e29acf34d959061619640a83f24f4279941f018e0bac0db94c106be65aa956d4ed12760ab495698dab2d76b2c155996b096d5b6691896d8b62f2464cc9903f362b27ec8e352ad9e8e3d84b7b8ed7255957461db95d0ae2f4e9cd83840927156a1666a9025b3123f0cad395cf2d264bc48129a84a63719bc98d9716b4d73f0c66a9a6ab627094c1279368b6235be4d395ab795aa24e4c7e9ab6ac4b2eb455e8ad325665892d87d2b317696c16b368c6f36096c36cf994312e4a33049d98cd52b9e3d34d365b0b8f121a947ee5a6bab9e69aad84cd711d0e11d4bad5b07abc24e9ac8ecd47128e330c7e18cd52b9e69acc49d59531266472d82cc8334c95ba64a2915b2dd14f7698692ed27b9496649f85e50ea2496291bc5210a8e3efab74d6e9246d58965da9624b6073f0cae7503d926e172481e5b01a09e351ac8ed30f32393f0e7e192ceb31333349715809ae2a48acc04924cb5ff0afcd7f511ba2364444cc45affb29e597ad7ed94f2cbd4f7ecc893dea6fb24e4447937cb22b42644a154c1927a5304c8a5aeba27e6baad7dcb47172e561c9548f6515a566ae5cb8b4717564aa449f893b33565e12d63d5c9358d6be61df98e4b5ef1a8c8195af5957a2b4c95a9040af2324fc84f8bad172e2af456992a92f226bcecf99724a51f0b8cd645859ab52507ac93d4df324d40ae1098205042240aad0dcfd30822102a853c945064a429ace8cabd33a1495e92b893ea837506c80959d1b5da56045cb8abd168e3edc5cf893b33a2686c75f94dcac835904c2c95c8b4372e5c55e8b471f6e2e7c49d893735da686cce854cd957a581c5cb8fb7173e2ed4a66582f9c1a383cc175927b24e24fad69c2b935a54d9649f93651e453e8e4a18335069e3e8a80bd017251d61b6c368948a3ff250c8ff8f22b5e31fc448c97ceb5df021413f83f524cd3dd6ccf893ea1c7251c26590e2b0fb61f44a151eb928624e402491eb1eea60d2d76cb97168e3edc5cf893b29063ebcd76539f836e4e7ab90c93711025c82d76d601227e2e5cce8960135d76414a6e587584c661d29eed07127b96996d3293c4a99b41a4a665abd972e2b547d68b9f176a24e455e9abd2c025c0c79a95a32e964aa2ba8cb972ea24ce2d5ecfad173e2af449b8bb52c025c0cd259abcb5d34fccd3c5881b2ca3f3c86c9880a99b2b5449c8abd126e5d64a6696bcb5cf24fc5d6909f2b0e5d62d72d2eb25616b8e4a084cb06a60c841cc91e8b5c338f479153f595aa4fd449c4e1f927200fc70f90a2b5bf251c4a1931d12816b76a7698db2d22045408892c2a14f10448535adba3465d44ce8975917ae41a4d6cd5e317596b563628f4720c15e1e6388fdb33e24f14b9c9786a40f178c82f5037a97240da9e2d9e534e34b8cd389ab5278a4ecab3ec36107860f04c7256c1928e112c49d96c12cfa3a1426681650a5208440d582bf240d4fd69fa9ad4b5af2eacac3968eb5ab67ccb705a6fa16e69bad69c2c328f1667e390999ead935e74b648f553492568cb005ad1afb242daac3cb5b2b0e24f2d61cabd126e24e45699ac2aca724fc17282051c263854b2289952db14ad655e92b5126d4fd65cb8abd2c0e41a49fa89369fd33fa449b4f979f2e3c92771cb972d8a41a4bac8ee3227e5dd299cd7e32672594aac3c93b168e468cac35acfab063a1ad66d3251df16b2e0de9910b59306fc06a9060a99b6944a66548d9aa269a4d5f92f51f7a523495e5ac785ba0ac2c65c26731956adeba597d8a7eb4fd475d9ab6b58b0ef41df94b8a29335f48a45ac3a9324a8ad36d59534d65d046a3904f34d96b066a99a68b4d73544d349abf204a69aaa22c2bf040a0b94a6395a905616ae6a3f81ab06b60d5cbe452efae966944c765ab3ab9e3d34aca974135664bc482792f51a8e3ef481292eeaf835a3cbe09ab8b5776814cd85727ae4e6aecd1b944529056afe6ae92f0b4df4c3cbde9a6eb57b44dc9544f5f857e3d7ad5dda092e4d429e4a283bb214d6ae6b479ab72a82638456a5ab7972e5a3ca6697d8b56b33349718cd5259e69c2b93cbab176a24fcb00972733a167be96099eeb567573c7a68fa92e824bd46be92ef1f7949ce4a487fd24e56abe4a48919355d42064a48919210169d66ae953f34e96ac6b8f94b6b55f1f748e35aad9aca3ed46bf92eea29354c48a4514d885e4532d40d2e119826a02d55d2bd1f79) (q (ReplayFast.packedGroup 6 0x226499299b732f6447c2cf85b1270246dc76b99672dee498c44a91011fd66304828599f9272252447e87dd126e24fcccf95db24f62264992911f0b626662815c35112921f749d681b722725784aed902b2c35664e4a09993128e63e44a159939282664cc7c8942b327250c4a4941f0fba6cc449f999312720b9449b88811206175cc9a96d7202a2502b6bc93b0f121a9410296d72a923d1ca118fd52ef21ee49ff900f362d664e49b88810bae25243ee89410c16416480a893b2afe1a94ac493710ce219cc2cf9993264a68bc83e94591e3640c2c9ac941326a24f2a0fc941283e63e44a15969927a060ccc6541f9282507ccb49a79199a32e463d8943231a2e5c55e92c125d62f5c9ec83532d865f54cbe92d920e661dcb978b9f1276468c5a384e91b0a08141728d47128e41ac67b8d5d18ce59b4bce9a8519825354d1b960716b606dccb55a79b4f224ec9ec91a320d633dc65c8c7b1282250c8c68bd7157a4b044a487f1128e6cc4a0f996934f25f54ced92d920e6319ca7b972f2cda5e745a384e906a636141728d5d040a511466094d53416581c5ad81b732d569e64a1894106a651fa938d64530fd65a64a08943231a31ec9ec8d47128e41ac67b8cb917ae357455e92c1126e24e456994991e96319c8d792b125ba4b64839996912762d24b38927122f65cbcb36979d34f225044a1918d197224dc4a4906b1272319c63d8bd7157a4b0456994991e9646bc9ec996912762d24938917b2e5e59b4bce92b125ba4b648398d47128e1fc467b8d5d36625894a6a8cc11b0a3334d425a79b64a53546608d85199a6a12cb4ccb918f625044a1918d17ae24dc835893918ce2af49608ad329323d2c8d792b125ba4b6483993d91a8e251c67b8d5d23463614cb48d8527b232e463d8941128646345eb8937129241ac49c8c67157a4b0456994991e9646bc95892dd25b241cc6a389470fe233dc6ae9b3129ee5cbcb36979d34f22504d958942b4f32d1cb3892b322fe53546608ccd350965a65cb98772e5e59b4bce9969168e6bb4b3894d5198269e48128d711ae64fac98788bf216e4404b9f85ed320551166a38947199a6a12b61c4e92d8606aca2296a91c1257b2d8bc9490fe26c5c47f87890d4a58e4c9b8205359e4e12cb4c4e932d14f66a0f893d0306250ccc6893d128625048c68c7b157a4b045ae9457235e4ac48358cf719722f5c6ae893712722b4c95a949920ee319c8bd92dd2e5e4b64b3690732f3a36149ec941f127a250c6c28941231a32e449b894920d624e46338c7b17ae2af49608b5d28ae46bc56992b5293241dc8bd972f2cda5e7495892dd25b241cc6a389470fe233dc6ae9b31175a605ca6a8cc1199a6a129eccd47128e2f5cc6594d519823334d425b17b62e2522cc9c9492c724164c9b541f9282507cc7c8942a3d756a48f5541f929241ac49f89190fe2251cd8a894317ae32e46a3941f332625047f98d85231a31ec55e92c136622e5c9758cf727b26ae44a053d9afaa680c9ec997d2e5e4b648398b471282250c8c68c7b12921fc449f9b3112323574633966d2f3a6cd466698e1350a5f0c8085b3597563574d5e94d519823334d425993926e252449f89190fe26c5439189390c16666472785b1264a664c78299bea83f2524835893f12321fc44a39b1512862af49609b31172e4bac1098d47175632e45eb893d16ba515cd0193d92e5e507c63d89411286463455e92c125d624f45ae945732fa4b648398cf71aba6bd4b819b2329aa33046c28ccd350941ae83580cf128a25042088359128610c4bd184e9360e0eecd6594b91e3e51f4022930b06de408aaa4c941202a24ec49b878906b2033c20897a3360e0eecaa45b31929224643889b14a0d732e44a28bd71aba250455e92c1126e24e456994991e9646bc958894318f60d446c2901531f213a4d838ccd12762d1c4a38d4735964accae1917b2e5e4b44cc2907320d6468cd989b353662250480a893b20d6468c65c8abd25822b4c49b893929323d2c8d78b47256645ec9588bd72e5e4b44cc290732ce2250cc7c8d47128e33346c2918d18f63574c9a912d16b6319c5d6917f1f765b84d0f94d519864c3c98699891f865edc9749a3b34fd6cd65cb9aed040a427cd0f93a733122d6cbc2929928b633047e18cd525d26ccc5d6929f261a69fcbdb9a3ab66724e43cf94c0b47769a46b88d7327d668ec8385b31928240548358cb9157a4b045698937127252647a591af168e4acc8bd92b117ae5cbc968998520e6250cc7c8d47128e36141a88c7b127e2eac3cf912d35da6becd0f94c1929224646668943127235744a089370fe2223c305937d2c2a66fcc7094132912537caa0930120b65a3c1cf945b31da5302896c949123224ec2748941126e41643528711225a64dc22b99b732f6522a835ccb9157a4b045698937127252647a591af128240545a392b322f64ac45eb972f25a26614839894512866c1c1a884e93596570cb3898f91a8e251c6668d8518f6357449e8b5d326a06dcc65906b20c2687c7b082e305da0b6c49f99ab310e516c660860b26fa5854a449aa4a63716bc98d5b0786325742d4dc9392b224facd4d593586b22524c9a938b2272251c47f91cf04261c44d83893e9e973d2ccf75b2f88a64e2ad96c93b0d4a6534bfd948b29213cee1a98f3aaa9313a4d659548b657) (ReplayFast.packedGroup 6 0x4db4c2c81b7256a474449c8ad30bda223c30599d12bde6c144a0835328fe24ec49c89371102182c87c888f0bda13a4b3b98f92bc25964b0a9967237a19c4b5c98f9313a5f3ab5cd4550d465ae47745b0599ee31ec63397b92fb63334be79b05106a20e4d4d5ad198ce535463d92c11f6e46bcc3b972f1a8e6c14c8e96c535a16276404955ea0b3250482c98f9128d416665c894912322f5c6ae8941157a4b0449b905919ee1fc46c298f906a613a46a3947f12762d1c7db91af25626274c2c893d16b6468cb03971322f65cbc9689299172e681caf79073199a665c63d8ff3343e5f04cc4958717566adc4a482e509d225041a9947f040a65ac7a38ccd12321fc4c2c893d12766b2cc7c8d471b0a357449b99bf35ba537ca53963b073e63b4d885ab795aa6adcbc2958125de3a1cd395147b312451cd865299927625243f88919128224dc35295af2532115ca40585986a64db42299858b13b2af496089411292507c82c835328fe2d1c7db91af256263e46a38d85124a248c67b8cb917ae357449b893915a659c4a4c85ed0c1641dc8bd972f25a26274ccc9903330a16c4d22907325326744d919ab529aa3302c4ecabd258225044a4941f20b20d4ca3f8b471f6e46bc49b893929322b4cb38907722f64ac45eb972f25a224ecc7c8d471b0a249449187f119ee32e448c8d5d127a2d7489c95af33a26c8caf78ccd31394a664a489190e2255dcd8c589d997241cccc499972f0a2dc4b629469313a69caad7c9490e2262b282cc94512820d442089059019e10c4ad783b7077652e4a3e98e72bda0114985836f2045416655e92c120b22e5c975894512820d4465c8bd7126e24e456994991e9665f4c3b972f1b0a4054c7c84e9360e24ecd768d47359657bcae1907325321e7c8d18c7b343e6beca60529992822514d83835109d26b2cae18cb917ae2af49609059172e4bac5698937127252647a598772e5e65f480a9aed2bde41ccc7c8d471b0a24f40db90611ec20b8c5d58c7b35ea687ca605afb968e2e5cd7d929917562d6c94794c2b32f32e48398c7b343e4b8cad3945b2f0e33046b88d7327d63354ccb9a6aa0b325144a0841106a2252448c871111fe416406795af20020edc1dd84572d8541664a488ff0e2225041a88919126e24e482c901509d224ec35287f123a2115ca409324ad8752e4c735481b36e389ca4559938b623d42a0fc943126e507ccc996ab15aa24e44408cf717ae25244a0918d1b0a63e41a984e9128e351ca40893f05ca3fccb6184571132226c260975509aa3f34a9e8fcf12764ae449b8881362e3b1c9b852b9840a51dcadc901b01226204884942f1e66383c74392b8ad8724dca0f99932d5624e44a08ff318f6520449f919d32d20b945d6894931f2251c47e8d4709d20d4c6c2918d15aa220467b87dd23122f5c55e92c1239e3da410996c312762d1cbea91a329ee676cb9792d9357a507c4a098f9128e252447e87dd239e084ca40893f1ed2664c8465abd972e6af4b1e977d24e25ee488498812e965f6c2168e911f5e3334158973f25be0ae41618c7128b6569cd3a99e52af9423649b96ab127225047f9893f05ca13a41a988812c7a5df493898811f96423401f8e911f460ac48f8822b0126619ab61d41f1282520449f893733265aac49c83532d855206a0f8949128263e44a388fd1a8e13a41a98d85231a24dccc996ab15aa24e44408cf70fba2f5c48c9aaf3662576c813872108ae2264be29755098252047638ecb1f9a3f3c26a9409127655fcc1796f7310a69dc5d5873d257169decc9941f126e22044a098f9128e252447e87dd2bb62264d5787212eaa409cbe294811d8e3b2c7e6835309d2115c26084d5281224ecabf96ab12723f3cc1798852346463463d8bd7157a4b04d988b9735ca319c96e92d925d62d1c7db98772e5e59b4bed8d471b0a33dc8c48d5d357a535463799e534ee330c9fa894131f2507c4a389490fba0d4c47e91392bb54fd65ad93f4a57331ec55e92c1172e6b9463392dd25b24bac5a38fb730ee5cbcb3697db231235744a08937199a4b7cad392ed25ea3ed495e92b91afa5a4cae793b325aa5354ce89aed2c0e69445ad9a3d2cf1621649d89371ae235cca4288bf0f0e6212c17c353127224f4cc682eb305e58d40bc817f23d5664e4a1941f1292664cd6f88fd157a4b045cb92eb0fba46245eb8d5d128224dc1a88d85202a63e4274893b168e351cd658fb7173e61dccbe972f205624f45ad91a3333e581cd0380cf086257bc4409ac9019e25041a889370862220449e84e93596405449d894935be23f43ee9aaf2bb6084c3918457336e5f147bf997b1e4e167c26384d134365bdcaf897792a524ffca538f6b29da636c80e88a305ba0bbca1090cf107a3d2411d8233303a3a6c81189532b56040c9135ac9927e5cfc10282e518e26b24d6a98db1fb667c4d0d94a7196e60ecd088c6734263304d56599f97ae664c49b8941202a2d1c55e967115a6674449c9499283e2524d6f88fd20562d6c49d893d23465e1463892c1172e4bac7db98772e5e3f6ccbe95ef33e2667c88f909f175a4514d7999e531f2351c6c28ccd126e24e45d6949915a6468c4a0918d172e462455e8c7b1eae330c63396d0a23f24e449e8937127655fc274894911fa1f744a08919355e3ac4aed85ed0f3e49ec39a873b08ae))) (q (ReplayFast.packedGroup 6 0x5c5ccb482e509d20814cb581bf1e8e1fc4d658937019e10c415898db3436529c4a288fd110257c4a2a977927fe3ccc85a94a9283a65ecb4684532bda024cadc822904ce5e5c20090d2ae2f5c5c67b894131f2351cd32918917ae4a6455e92c106a651fc5a38fb729ee5cbc49b893929322b4cb38907726da45fc49d91a31d422e5cb9f8c711fb6676caf799f1363e679497095a7127e427c6c28bad231a6c9c5eb9299157a4b044a0835328fe2d1c7db94f72e5e24dc49c949915a659c483b936d22fe24ec8d18ea1172e5cfc6388fdb33b657bccf89717363e24fcd32860b110243e467b98f91a8e36148c68d5d30e6419cd385b2796b66c84666991cb64324dca4c8abd36413a865eb9299157a4b044a0835328fe2d1c7db94f72e5e676c49b893929322b4cb38907726da45fcaf7893b23466994b8b860b110243e48c48cf731f2351c6c28bad127e35743c48ea118ce419c5ad8c6f1f766c9c7ed99f133ca6a0c85b8cc2a6db69944a0835328fe24ec49c89372e2e182c44090f923122d1c55e967117ae4a649608fb729ee5cbcced84e9359663e46c2893f1aba24f49a0946726da0b8c0c181b730e661ac023845320265194a3e9067279a530c7168e3109a2523c7eb855708fa11d47349a9d2bde24dc305888121f233dc6a3893f128255bc1158267241e2e5ca6e8cb72e7e319cd91907318e2684cd405a65926e5c5c49c8bd725322af4960894106a651fc5a38fb729ee5cbc65c949915a659c483b9a6522fe6c8cced95ef20e6662449d91a319ee63e46a38d851aba6ad494c893f126e5c5c49c8bd7157a4b044a0835328fe2d1c7db94f72e5e32e4a4c8ad32ce241dcd32917f3646676caf790731276468c67b98f91a8e36145d68d5d18ce31bc7ed8ea116b63eec8a35ab5972e5cfc6389b1f19823f0cd5a8d711ae64fac25294313566333466a4ea192822524a0f835328fe24ec49b87890d4a23fc94c893f040a24e444787f109d263e489c82e3036e66ccb3b822b1dc240cc7eb8ea10b3e406c8e89a6d2c7169964a2835309d26b2c49f893d2682519c9b682e3030606dcc35804708a6404ca32947d279a530c71684d1291e38c47eb8e690aae11f423a90c7241f0c7c907571792820d4ca3f893b12724a6449f9717126e699481b93a712820d4c2749acb080a101caf095c3282e67d419a836b23a94e9e5eb8abd25822d1c7db94f72e5e676ca4c8ad32ce241dc8bf95ef196e41cc8d198f91a8e36145d68205274e2d6c7dd8c7134223334a2d50379292507c4a0835309d26b2cd8395c3199a69945eb9299157a4b04a3f8b471f6e53dcb9799db126e24e4a4c8ad32ce241dc49f971722fe57bc49d91a3124a248c42c98f91b0a2eb41029037274e2d6c7dd8c711fb667c48c48d471aba319cd0999e5354a42dc6615a659292507c4a0835309d26b2c4a29b072b8633345eb9299157a4b04a3f8b471f6e53dcb9799db126e24e4a4c8ad32ce241dc49f971722fe57bc65c90731276468c492892310b263e46a38d85175a46346ae8205213e4e9c5ad8fbb18e26844d328941283e0d4c66689370c162164a3f893b31f2351c6c28d5d0f12319c9b39a1320ce33047e18cd5216e69fad32cb97228a5c946608fc319aa40dcd3f8c67254540de49c8937348a640c80d85e3232240dc8335717927a4db4b8b845334c94a664a0929931f2251a95ad8db294d4a664a0918d17ae2af4960835328fe2d1c7db91af09d24a645cb98772e5e65f449d92b523462e7c82c9967127261645ad9607340e57bc63d97b92fb62b5489b8cf731f2351c6c291891aba333496f95a7199a4b047db91af30ee5cbccbe95ef18f65ee4bed8d4729aa4b54d389ad11ae235ccac0974b2865659e89b8cf712822524a0f835328fe24ec95a91a317ae2af49608b471f6e46bc2749299172e61dcb97997d173e24dc82c98f91a8e36148138925124622043ee9189123246346ae85ed111e182c3cf90f9278231eccc28c672cda5f6ccb3985916b6581cd0394d52bba1e7c49b860b12820d4ca3f893b11026384be799bf101a3c14ac4938f0cb2502c88055dda5aa32dc6609a83348a5774a4459678f3e182c44785ed1d62409c47e87dd1232640c7a8961532ce19c42d88f21264a1ee4782951b353220ca89bc94112920d4ca3f893b256a468c5eb8abd25822d1c7db91af09d24a645cb98772e5e65f45cf893720b263e46a38d8511fa1f7489b941f10da217c434894112920d4ca3f893b256a3ac42749299359663e46a3893720b2409c4928923110223f43ee8919293217b43cf912321f23c849928f2d0f72474471995c32496546c10993ff29be6c9449b88812f9e20d44069a532b116c9665b90cf364a10c48e99301023e19ac8cd98db31c56c9655e894128fe2d1c7db92c1235e2f5c5cb997d30ee5cbccc2907318f624ec8d18b9f1b0a24dc5699671364a6becd0f9b32a26f24e456a8f6516b6581cd0395ef226e10c4067835309d26b2cd839a1b1c0206fc022930b1c9a0dbc8115137996e57c48398c7b1fe6687c666945b2f0a560489b915f9e66457aa2dd18925c24ecc9748cb728b6330466a97bd291a41c485b930ca56b2f5c55e92c112822524a0f835328fe2d1c7db91af09d24a645cb98772e5e65f449b905931f2351c6c28925124623f43ee8919231a357449e8b5d2272) (q (ReplayFast.packedGroup 6 0x39c42a59ad32b4939c649f820509d249c44a055a5a3aa408cad280451ce23c7ac22c9372532611449d93492f2e24fc4a09b0706b26094109994f327210c4a6490e905ca52e415b90172ca624fc2748ff330fe431c2a595b935a604648115939a692592cd6f893725326114c5d99392df263b4bcb8abd25822e5c9759681308267bc5cf8f11175a2ed449f909f2b0e5d64a4c8b4716b624ec8d18ad3253a31c47ed9ae525a257bccf88941129233343f89825042613a4d8383590822223c6339a1333ca6bfcd2f8d5d1282132c6a39aa4b4bf5394863947d053e52e41498fd700fe673485f823720363c8c72e911102f6446473f9a5ea02f52e427483593596405ac9cd3492f2e592c55e92c1172e4bacb40984133de2e7c7888bad176a24fc84f98452b0e5d6449b9499168e2d6c49d91a315a64a746388fdb35ca4b44af799f11282333494c835908226b7c6ae8e0d1c1e0e7c49d879d0c121b143bf98bb18ce5a2cd098d4733ca6bfcc9c98b90de25074a54968d21a564e69be948928626a966c29aa4b08b25041ac947eb5ff42dc6615347a68e3c8ac20c94925326b7c9a49797308224fcd7f893ab08324fc0c184e912826c1c1ac89370efe1b141719841308a610449b893f05c61dfc0c184e912820d64304879d304a06dc1099aff0fe26584c5d98b9111e64e4792937d1fe6649cb045845927210c4024984521d247040f686f926aa24e4a6391a72ad14d56a54968d26aa61a487e95ed2db164e679a956f33ba406c7865841926e24fc36282e30efe060c2748941360e0d647068e1100826104c9c80411c22383c7068937127e1b1417181831e8213a44a08359304a06dc109994f26963c2ccb081ed03f26324b20901d08564d14d0d5939927210c487491c1327207b487e97432bda1be49a29a5b2da55e5ed6f929912921fc4a4f534992820d64208964b253224f49a4832509965e5c49f8183251249ac49e8941073e0e041718e22a4d749ac4a0893d2512566c85382e3283549ae49d926b04120b8ca0d5349927a2504d839299129224dc9a482130e3e24fc8d289390c124d94907900b20364d043b39182a41f351c4a4929926921c7c4a09b072c9624fc8d2920f12762d1c49e959b1b0a458c9b28b97157a4b045ae9457173e4bacc3b8f1135ca4b445d68bb5213e6bd4bac95ef197241cc109835927323334cf39a0f036e50649a5916930d60ae47e99012b3cf4b7c49f909f2d1e31c47ed99e727664ba4633893712725264b25893f213e2eb4d6f8b971aba5e446608cd52f7a5a4cd3492f120e24bd49868fb535864af4b62956ca6cb24f4171893ea2c7252494c93490e3e24fc2749466a02724f449f81831e826c1c208901322c601fc9b2853b1d15458e49e893f03066c1c20890131fa601fc8b19364a41f24f4b3089409d173a2c199920ea6932504d839adf253225249a4964b127a2504d83835908226b7c4a484d5034a42ac8e788fd2f2e24fc852920126994d2649d9349253224f4acd89371282592cd6f81b7333624fc171893f360e24f40c18f71008e43f427498c30822639c8b498232bda3f4c8e7807f2222493418f9365218e459411a53499272469449f87f1293d666e4a4949f33361fdc9a45201a2224804c045797b5be62d494c580980fe0824c0456a1927224fc048959d1c863f5acb5d47920454d667a9847f24a14d3626a934d28f9592e4a49299128224dc93b871532b64e2caab893d2c964d644a3931d12854d6630b89490e2a249c49d93591ec2578c49f9b1b0d4a6c5ca45997b1285507e86c83591c9541d64a487f7113241d29f6c7110e9e4fb294cd2991285658e3c49962a533250494c98f9128d5c5e4a285d71ef65b3c7f65299a5325c5cb298bd7157a4b044a08949283e0d4ca3f8b471f6e53dcb97893b127e65a48d182e509d20814cb581b716b6581cd0596a1172e5cfc6388fdb33b657bccf89797126e665c8c48925124633dc84f98f91a8e36145d6918d1aba333496f95a72f0e24dc4408cf70c166c7c87c977534e15e1e56a978733ee564485891452e4a5dbc63392a332395e1e6668cf71a8e5e1ab29ce0d2ca55a8649b99971102252447e941f124a248cb8b9299127e0b94274894106a60814cb58f4732d21fc4a3f893b0bae1a943c491292d422f5c94c8abd258225044a4941f06a651fc5a38fb729ee5cbc49d893f2e2e65a48d182e509d20814cb581b716b6581cd05893718ce31bc7ed99db2bde67c47a39797332e220447e8925124633dc8ce87f131f2351c6c2918d1aba58e449b893b0f121a94894894106a635c46b999f729125be425097b1007e0e7c4528f6b20661be4828968d23f63ce4cfe953aac735ce4d3856a1abe25154bbc94232d424ffc85a87b9106a403c46196392dd21d647c0599792825c5c6668bd725322af4960835328fe2d1c7db94f72e5e676c49d893f32d2468c17284e9040a65ac0db8b5b2c0e682caf7979719ee63e46a38d851aba665c4a09717128a33345eb9299157a4b041a9947f168e3edca7b972f33b624ec49f996923460b94274820532d606dc5ad9607341657bc65c90732f2e6c8c9718cf71e8e36146ae8c6718de69949d99ab319aa5ce46605997972e5cfcccb5a65926e24ec3c486a522522504c7690a9073e42d4927941d349d5e5e94c894112920d4ca3f893b127e) (ReplayFast.packedGroup 6 0x1f7449b888135a9681e5eb967d0422033cd0388812f46687cbbc836d06e24ecc9ff902329aa5dc49748f6b198263943518cd52ec24bfcbde9ab9216e4f72d6dccf711026b6cbbc93ff1ed61a8ca2a94a70f0e1e3c7e68c6732b1658ecb191249f9b251444088fd1ae65644cfb9485114e3fc486789250c623f32d72c94312820d4c274929908a2251449b9ae511021f6498e99871efe4584ca68947127650240db890d0f125c5c49e5ae5928625041a984e9253211446c289452312333463d9797196e2af49608b9735be4bacd729a7b35be250c4a0835309d24a642288945126e6b1cc96914f1efe653449e940931721f644a258b9acfa084444097ab35a969ee67b931d330e3dfc8b0994d1a8e24ec5a394091f6e2e7cc3b81b7127a2d6c8d196072ea24b44cc2907325be69ec49d91a3157a4b045cb92eb168e3edcc3b8b9f2c0e5d444a287d9126e2204d6f9189199a32dc94c8d5d0efe62e4d6a98bb04224444c1d8feb24c2654c9ce85512f9e687c5d594ccb4f72f5cd0394d534f54bfe5ad893b23462d1cd6f8b97157a24dc97f9a51294e5f64c6d811f15a94bfed6f8b97157a24dcb8492ff35ad40f66b99775113e3b92775c90d126e2514440893b0bae1e2435295652dbe1cbc3a78eeb0b42529c81e938eb58f0844b7180cf08a213a47bf967d098e418cbd1854d081a6b1cad55ad592761dfca5398b928a93e5e7cb8944a2b3114479d5565928a24343f19564b5735dd475b983aaf2f6b7c49f92992f2e087c1728551128a250449b9ab908a224ec8ac916f35aa5e5c94c845122de24fc4a2821f22b22504d5c893b0aa25914b1e9adf126e23f44a195f106a613a4cbd9acb329a2204bbc93ff1ed61a8ca2a8f2f294e3c8ca7683332d223e2418b9238b5ab53d493098db35aa4444a53894311025154cbd90b49e231e244409716af2f250c4a297971276566cbcb893b127a24dc4a288810fb24a6449f855112824c742288947317665ecc7a94550416444447e9260a5ff2514934915928a9592ec5d8945274a1144a04926922b263d4a2a5797a532661c4a05299a532252449397972c966b7c4a09299126e62d449f909f25fe24e4b558cb9157a4b045cb92eb2d026b9463392d329322b4c7a58b9f1e22533c8399671175a6bd45da9759343231bc7ed8c6718de62d449f8cf71aba36144a194d509d23304a3398f91a8e4f12b38c93725325e5c30b92ff12721e7476b964b35be4df4a4496ab19722af49608b9725d662d4b409ae51292319c969949915a63d2c5cf8f11299e41cc49f909f19ee35744a08d85128631ec8c6966d2f3a59c4bcb893725fe24e44a092991292185c72790d928fd59c649d8b472ce263e4d6d8d4735d165a64a488f91222472297fdadf253262d497f893f32d2250a97fd2ff197224dc94c97971282252493b964b35be62d449f909f157a4b045cb92eb2d022eb43f88cf735ca250c63d84e91ed224ec5a397d5173e2ed478892d1330a41ccc1292ff1972592c55e92c1172e4bacd6f92992f2e62d4b409ae51ed25f545cf8f1125a266148398bad176a24ec36289370efe250c2748941231a3fcc63d8945129249dc49f8cf70426319cb36979d288a561c0c182f3329e4674b2981b7321e1be4a54900f2d1a41249858f2d34b6024cadc900b1f3a44247e5842d2a7643ec74b8fe2b4b724ecaf69a5b26796096c74982515aa594c102987f2e964aa4bac9a1f2889696ed2d9956a88b250c65c8d85127e427c6ae975929aa3304c7c94449ed3250c274894124ee13547b4845709813da64a487f125fe3da44a2910525fe592cd6f9299316a24fca63894109aa250c2748ff3128a49dcb4c90c7040a5c527b4d64b35be4a64c5a893f298e250426a894309d23fcc4a2927704265a64863971522223da422b84c09ed325044a19adf253262d44a487f1127e2514b4c821309d249dc7b49270ae2b250c49f9715315201fcc3f987d0aae152c0af90f730ea0b44a3c953b2c7600b419a8f1ea5ff24dc94c97970c2e25044a49adf316a24fc3f8888112863fcc97f988125325e5c4a08ff324ee250c27492ff08ae13542605881b102250449b89492f2e4a644a1964b35be62d449d845728da185ca9e877f0d8a55fcc5d889b11323f34446888111fa236c824900f1d8e3b2437b86f10de647d49208fe911723cf4c80876126064c147c998bd0ece42eac40d8e92ca60814c4052ff928224dc4a487f11286185c4409adf11fa62d449f91c51ed2084cb229880af2f5e5c4a2929925fe24f4c22893b2b36250a97fd64b157a4b045cb92eb12926b7cbcb894511fa4a643ee92ff2d026b9480b8ad3126e24e4a4c8f4b173e3c449688bad176a18243ce8ed7127e427c65b97c7202a2502be3c93b168e468cbe3975918ce57bc6379a1920e63f6c6338c6f253225046c2893729324624b259adf172e357455e89432e72566cc7c972119822d6c6a394892f164a749729a6ea02f5e5c4a49adf128a23f494c87dd25fe405c49b95f112820d6449f894330623fcc2748e712b4a24dc4a4889b1132532c49d86c50efe4124807859f0de23fa2ad2d1c7285e0b94102977a9ce324fc4a4894511fa25048e28f69042649c280bd0151281611680a8940af2f250c94c9797308a24e449f90e9299210c42748941360e0d64ca7820505ca594ca5c82b7202e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x35e4d809312b3535804cd497acadbf24343c486a52dbe4492b25d3b32a7145beae796932edd5e5e9f09796a58b3d64962502dae3e4b1287cd73d2e3d601ec039724aeaf5d5c85157adb42e6824bd69702b4933d54d2495a2b63b33347cc5295a7663f0c8c492949f335c947e18cd51f31664ecc989389fef0f6465c5a15a0e6615cd0c8ce119c6560cd0a9a0ab30f24e43369206a53342dcb925a35b3fe68d2bccd18925c146e633791b8ad530d4cb544fd59faa5e6449f92991282250c2748353334e6b2cc5957979af24adac69c93b128e1304ca697fb31a53f564a08fd5126e251444097971272182c94c84512f3224fc10f99871fee1fa4d8e893b21f22504816855124c244448b7894309d265ecca695f135aa592cc7594f525693f564a398f912854ad67b092b4ac9724ec49c893721f23b5cc755987b30e24ec49b97971272592c3058945110243e44a092990fba40b465b9799127e3f5484f8ad3157a52645d68b47361e3ebc5cb90412eb24b047a591af296e5f8cd918cf725624b44af79adf11fa11446ae916f1dd6468c5ad8943231a13a4cbd9665329a351c8c496ab2be23fecd6a9a67124663ac9ff970f17ae569ca538f6b2f166c8463d87871f9a573c9878c6725da5a4caca92ab2ede4f8498992bb256e3ef2b25c94106b22af496089372f2e24e4a4c8ad31e9646bcbcc94b725622eb4cc38b47361e24fc7ea909f2fc64b447d78b9720825d64af7894535be23f494c820b12761f7465b84510aa235748b791a327162d6c4a1929d231a4c7489e997b1fb6351cbce91892be2699c7fd970f2f164ba46668cd52f7a5a4c978964b2f3224fc7ea909f2f2e2b4c55e9987168e24ec8d18b97175a24dc49c9499253a42dab25d30d20e24f84c0992bb1f7a4adc6bc8d711ae64fac25191013206220480d85e32c966ae48338e0d053a43227fdd799127e3f5484f979715a62af4cc38b471276468c5cb8bad126e24e4a4c929d361e3ebc820975918ce67fa7eac94525325e64228916f2f2e24e449b87dd1206175c4408fd50c16661c49d87891ff644044a0902d128613a4cbd994d1ef5661e94c8941330e250a956cccd19a9419e49c888f126e182c49d8d711ae6419c45f89cf25596be6a3c8396a52b32e4b875799a53225044a184e906a65e644a089372f2e4a544a1835309d26be43f889192532114449c99871efe6534a0498e11e755e66bf28946a52b4a644a0893d036e459a775c941253240b422884eb26dd3cee49c879f0c1658549be98eb92764ffcc758f24b5174e4479286ab0e9954e6ae78f4d25da465ca9c8fbcab275dbcac99a8ab5cb5b1cabbd3e130256be6d7c8943128255dc4a287d9231232dcd729797127224dc30599990b621e7c9be8ed7111e33344a1929908a2250479d893b23462d1c1a984e9231a52646ae8abd291263e49c59acb334e351c5ad8eeb15a64a541088c7b25823d2c8d792b31f5e13a422892b1172e5af499c9a1f25a2661483993b325d24bb48cb8fbd2d8e5dbcb4995cf2f7a33dc66a967d2f325c3c8318bab2e2266c488a5577b1f2251acd8da4b25396b964a089432532114449e835309d24dbaba8cccd24b9658ed0b9338a283251475e8ebf11023e5aa9cd6932ede5b1a83bcb9720ee6bb2d96d8f7365a251a8a2cfa72fb231c48a259c19c26380cce0531b8b424c6a8a6c4f705ce4532a2bd2c128ae67bab9ed97129d25cf2841cd7f2105604e6bf9812a29735fc8a552bf9afa4afaac9cd7d2b255dbe6be9812a5c7354c6b253159aa24c527edcc711fb5465e6c29196a5eb361497a52bb9b0a4aeabedd7db25c5497692e92e2a0e741cc97152dfafb64b7a8bdd25d25bd4b8692e92e0a5674acc8bd5713ae2645eab65d6cb2edd5c9eb658cc2ae4b5c9466151f7a3ee24da94fd29f128541de83b9726b19741dcc654e1f9c3e250ad3eda7d12913b6e76d8944b5c76b8ca9c5615ac2a24e2820d041228141de7a59076af2f4a644a0979732c624fc22889432aa20d4c274968931c9658e4a0894332c65d444a092992f2e6b944a19159127613a41a98451126e5feccd887110f123d0cabb88ff20664c74ca697df0b42167c7bd99a4b363250c4a083532532456449d845109d25fecba89ae52f2e24643f895510a5a08447bf909931ca653426393f7077e01fc80d808d336248dc2a68ff32ffa250449b8f3329ce53b4d6995c92d9e60f420d83ef27d95ff67e591092ffa58eacb1d31d128d5ff694597fca7db3fac9155751aea224f29fbc1bd297256a49fb5751a53225040db9166a2e713a48b95ae5af2e6be694c84511282250c9bd955106a613a4d7c5689877e5a22aa1c6152a855e5e94c8941126e2514bcb894308a213a41a99ae50fba4c74cc38f7f22c265344a3893b281206dc47e893d2be25d4438887890d4a4fb4cb15751957a4b044a1929912826b94cc38b471f6e46bc49d894509d211448b081b7127a468c5ad96072e2645ec9588ff3126e5e5c98e89470fba23f4af897c31efe50246a38353329a36148c48ccd196e35745cb975125a26b6c4a29189199a32dc55e92c112864a644a09ae5330e2d1c7db91af127613a42289161036e24f48d18b5b2c0e5c4c8bd92b12ea24b44cc2907325be1f7449b931d128e23f4af897971efe50246a38353329a361463d8d5d306210c4d03894511fa) (ReplayFast.packedGroup 6 0x16c49928fcca70f4e1c37a946f24c656bc35297190e223abc44c9a2f24e65164d8c8f1b1246249442e88671ef156bea1a8f2132f2230c462997b08ae4cecad7892510ba3de2a37c93d1d625c643f2946f11323f329c3c93f0e22420448c93869ef3244c39f8f790cd5420635287110fca240c792888f0bda24648408feb08ae20cccbd9126a76b240c49f97190d4a614c1a9893d1d621e7cc7c9b2b274a5024a489ad3276a24fc388939124ad6b4e3f28f13224e2374cdf5853927a24fc75898f909d23d1c3639852afa751bc792503d9282251cc7c8942b03325044a19819127245dc81e5819b65624eaba7c94512065dd474385d510766424018839f2e9e6062c4bc945110244a4a2a503da07a6a5c49e91a3128a46244a0894306a646345ad8ad521f224e405a943b29aa1f944818cb717ae5d7467b893f175654bc8c589192e5e625ca6a893f12326a5c49e871124b225144818bd716b62b5487c952f2e5e462c5d5903d234646244a0894306a6463449c80b5287632dcbae8cf72fa66b4c5a395ef1aba63e484c93a51a8e3d1ca048f11157e5f5c7ed979d34ce569c66693b32b9e5a4c978963118ce5dd4d1a976f2f2d625ead79b2b1aba115c5a3991b31f213a4ca697fb2c02351c78895ef157e5f5c7ed979d34ce0b04b188c67346a5e2cc4b9066a07b250c4a398f912816b06d6092e325e2604c95d8fbd224a4ada827cd5d209d625e743989720795f4e0d5973b2fa55356d4b893d29aa68043ce8623296e25244a093ed08a224fc38589432c9e13a4ae493830bda41bcca18ee71fc168064a094b729aa24e44a1964f9292554405a84232c9e11448ac835309d26804bfa8f7f12764264c7297fb20de1344263877b1e860a4c03e91db0a9a151ca7180f6ac9f25242288947064a149c265964f34fa57548b096a7077e4832d3ec1bf037a0a94d3e56a7929211441ad835729723b0c8b0847b20dd62ae4a498ab21be087cc308e0b2c1d69060229546b3d724ec5a399eaa9af535cc4654b7928252dc49d994728fd52de4a287d929aa250cca7894106a652dc352877b352e24f4362890d1292690410f84510aa24564cbd909924c23c447bd8ed523b60a4c7f590b90baa5d3cb5350b9b29e1a943bd9a97127a1b144a2890d217265ecb348ed523b6690aa5bc94712824c744a15a41a9aa690449d877b128a52dc486893f0d4a60fcd4b893d0d8a25244a08451329e4e0c3ec894306a665ec84c96691daa476c1499a43b4864ffaa5bc94712922504265844b1efe250ad20c941129245644a15265927a1bd49325815885a6052d04cbad127e646cd04578d82625e32a6ac94908a25352bc6c031073e5e32a6ad4d5352e24f4a7a9ac4a9ab25044a194d5217224ea97fcbd72d1e4bfc82b9a40a9ab535449f8bad352e24f48d1894112860d4c4a287d9231232dc63399d317ae33dc5ad90b9168e534ccc0971f296e5cbca6797792c96250c98e8940ac97251c6a3890d36166864d3395a71aba13a4cbd994d199a592c9d98d711ae6573c25284a32d264ee497891971f7a5b1cc0993e12b2a3354d1a8f11157e6966d2c8fba9e2325143ec8f10b61725144869a97168e534ccc0893f127a468c5ad9a0b2c025e84b038bc11786692c5698abf0eba02d417285d72be21e24d858f252336529abbccbad2ef224fa97fc93915aa50ec95254d59282319cce98943231a31ec96c9a97127a468c1a98945231232dc4a48bd719ee2d6c85c8b4729a66604a6a89471a8e1a9448692ff1aba53d427493a532f665342688ccd30ae569cb2496e3200e5cbcb36979d2766573ca9c96931ae235cc9f59abf34c21294251919727723ef4b63981327c2565466a970f27e265acc458abf0f12522cab294a72dbd65ae56a8ad30242047c17782dd32d54bfe1088948aec3604c6ae93e0a9ab250c98e8940aef36964c8d5649ae3e54bcb8991772c91464e7f29192b4033b0cd0096eeaf473fcc8845a07af425eb2d62c94905824dec1089ac4b5b7351cd5c53ed92921144cba504f928e35248279ab8adb7252429682112f4945e649f893933323dd4a1a4ee7911e24fc773999322f16b4e5eb9ad2a4a724f437a92530b5a5b6ad45cec11d7a3ae43cf9a8ab07b13a481c56cf92326382d49c79f2c295f7e3c497dea2f324fc8bc9a9331c157261138225054a40e2d69d60104224a1cc8d57fda2ee24e2b25d4cf2c955e5e95d8cd51f7a5654bcb5a41a2ee6902cd2c247048a510acd8c2e504a6093c49c9a8f28856b16d6282acb23765c45ad893d12762d1c8d197a12e016a5ed4b8942b4b345dc5695a979282572c2799a97127e06dcd2c916108a6646a833d5cf3573569c95f5b2199aa3ed2d4bda97128206dcd908941036e251c221952712853ed69668fb4a5574624bc55a3fa55e68fa820c9490fe26cc2cf4cad3168e5e84cf49a3f95a624e48349a3f20813f364a489192b5d6c864a489190fe2608cad759d9857e06accec91509f6b5ef47da5b03aea2569cb879b03257d592ec2b9a192c95564e7d495929ff711447fc84e92cf96b968cb9ae51f79599615f81ab2ba53baea5c907e9f6b4ba495fd6932a624afad55d8f91a8d6926d24968eb137626c88052bfaede4afcd555b0fae824bc497a9b0f1f696b7ebb792bcb6475d0497892f51f7a6c3e95e92b5aede604cd8093e0a24b)) (q (ReplayFast.packedGroup 6 0x2b54c8d96012bde608455f97d71fb6319c05a943b231a24ec8d18b4708462afc81e97d730325f7a81ec0b520795c66a6a8941128663e44a398b72ef21c4447f971908ae24648005719b52e24f449c879f29aa2504c7c894712763ac438886a509d20d4ccbd994d0fe217b47e68919111e6a2cc058899286a40d2a8bcd711ae63a1c2529516b63324e43888919111e6c64c45c62133255de64a0894309d20d4cd4b98b7276a2f5c49f97793596622c22990e12e326904c6393cd09664daca4382c9127e2504d208453279a0b948ce9a9716b62d1ca69893d1276468c9cb9ab12e5e63e46a38d5d06a64634211975d19ee319ca7294cf2d065804940981f20ce31ec9f8571992825d745eb9a9716b662dc5a394d3127a24ec8d1939735625cbc5699a092bde24e44a184e906a663e44a386a51a8e35748c68cf718ce4a04b8c87890c163b84b3b8f472252223ccc3948920ce31ec9f84ee1b16e24ecb8c8789352e24f44a094d5128613a41a99acb3116114c8708457127e63e44a386a5276a108c77090331f06570425982c120fd607e6b8981f08f200c4d845683ad065a94a8b9112ae332f5cd4b8b5b316e2d1ca69893d1276468c9cb9ab12e5e2b4cd048c6725022504bae95ef1272250c5d6893f31f2251c6a38d5d231a33dc55f8ccd2e32688494a90672ea2573c6b88d7327d66894ad39b23094a50c47dd959519aa42dcb92571998f64fc2c45c93f22ee250449f894309d20d4cca698f9128e62dc49d997b17ae6a5c5ad8b4729a624f48d1939735625cbc5d68d471aba4634bae8ad3341257bc63d97b918f624e44478ad3199a24ec3529a97127a468c5a38cf716b6319c9f89a21252a419cba895cf1ae235cc9f59a252b4e6c8c45f84a52862565466a9725216e3eec55f87890c16661c77e57dfb3fe419a81ec2c131196c2e49c9a45240e5222833cccd34424a54ba89066b03324ec74396f901061bd48ef82c123ed466649d88c30dee477a719c93b287a493ca5493251c664662c5bc94112860d4ca3f53b5a76a24ec4a1894106a651fac0fcd711ae64474a9f84a12a6a607a9dac94112860d4c8c694d5128a1f945eb975d19ee6a5c63d92d9276a3574c7c947f1a8e62dc63398191e626c2c4a29819320e3cc4d4b893d29aa4ed44a0894331f2319cc5b835328fe2d1ca6999811a8e3574352918d2eba31ec96c903d23461f944818bd719ee2d6c38897df22ee592455f8ad32e5e622cb3693f12e9e4ebad85d7792e9e6c2ac0cda9729aa60649da8941128663e463398b706a651fc6a38d5d231a5d7463d92d9128a1f945eb8cf72e323b0475d948921025de4d855719b52e53549da8941128663e463398b7128a40f41a9947f09d26b2c6a38d5d231a5d7463d92d90fca2f5c67b9719281265ecb3b985308a606fc8708f1f279a3f34bbc9b0b1ae235ccbba847908ea229404780752eb647cca11828b1c864552b8cda97127a4ffca6a9819276a25044a198f918ce62dc4a2903d06a6652c5ad947f168e534ccc0971f1a8e3574352918d2eba31ec96c91a30fca32dc5eb8cf71ed6477c55f96072e265cbcb36979d2e322eb4bbc9a0b36164fc49f597752f325c3cb5295f925fe42dab8cc6a5127a5c643cf8eb1292216c42ce940b1e4962dea6a8945207a250c4a08353276a63e4ca59a9728fe2d1ca6999811a8e35748c6975d18f64b64c0c87e5120632dc5eb8cf716b624f4228997b18ce62dcd698ebd1d6e3cc4c8394b32182642c5d69ab12ef25cbcb009a1f27e2699cb8795a72f16573cb4992f11e2256549f0981325763ef495b974f1af13c4649e91a3196e4c3c85b8f1134b1642ec8586a51d6252448bb86210b626662c5bc6a512061eecc5b91272396237484e5ad39282250c8c68cb718f640f49da98f918ce2f5cd4b835328fe2d1ca69998116b653544a2981932961144cbd9ad335625cbcb36979d175a4e946a38d5d0d4a5d7496c893d234633dc9ff91dd1ed60b0455f94bb2c0e2b4cd0593f12f325c3cad38f9b276a1a94a6a8945207a250c4a0835331f2652ca3f845132f66a5c49e93ff23be46548ee981935a623a49ba94d5276a226cc0c8899286a238c4a08943231a32dc63d903d31f2319c5eb9a9706a651fc5a394d333022d6cd58972f2cda5e742288d4709d23574bae92d919ee3ccc9f595fb2b025c8c7e5833321ba601496b93c6a6eb3c942ce937526493e6e7cd92ad08a235749f588c12bf660141999722a55b415cafd8fbb255a5dd485b92cf2b06573caca9ac1262233349865ad38d4a240c49e97190f3e3ac4d69949127fe3abc2d8997928165f4aca5c4e935963d1cca684530582652ad85da9716b62d1ca69998135625cbcb3693af36164fc29d7ccb72f3a4ebc4a25a59957e6962afdcc7b18ce2f5cd4b8b4729a666045ad9ab12e5e59b45d6894529da57eca5d92ed15a6569cd0493f12f3157ee6339a97127a468c65b894517ae2d6ca76878929762afc569988b1f7668d485b930f259e573cb49976f25763ef4afd92b6b4b32d1c5eb8b5b34b157e665b8945261e4b3cae792e72bf26c8a9dac941128663e44a34ee5a2da3e0c77253afaf325c3cd5c9189275d614e22b8f7ea07b6064a6a894512826a5c81e8943127a24fc75886a50f3e5c6438887e530a64ed4d9598f9270e24fc38893baa70f4e1c49f97190fca) (q (ReplayFast.packedGroup 6 0x3a541b084e93596252438a986f32b606fcc735ae5b52e24f449d89492c5a24e2c5bce95127e62dc4a4821f1ff6250ac4bc9450fb2243449d86a50f12625aac9d59325e26c04d725237b3e64a52c5bc93f22ee62dac37cfd330dd62de4a0893f316e24fc74a80c312860d8420b84e9359645340df9237043e11442a893a522d63fbc9b5840b0856148c87d52379d2a250c98e8d47231a48dc8c48bd7352e2d6c49f80c321962d1ca69893d1276468c9cb9ab12e5e2b4cd048c672502676caf78ccd25be31ec9f89a2127664ba44a38361329624e43f28d5d175a5d3c74a8943263a351c8c6923723122f5cd4b8b5b127e030c8658b4729a624f449d91a3272e6ac4b978ad33412319c94099db2bde105c66692df18f64fc4d1093b325d206fc4a386a506c2652c49c888f09d26b2c8a687e512062eb4d0d9b071fa610aca5c93cd1ee64dac80d96692ae63cfc128824d305212cca7292a50f764e24cc752a5ae464a9455f87893206440431f924eb05365ec240848929be60a48178809239559a674a9b0729726734061836109d26b2c0df9a1b0856105c666931d1a8e46346ae966909665394b41968f216e3e64a8b92beacd346348a683611efe6854b3484d12166601c66a574f996e5c3c66a97bd1f6a6c8c6b88d73344a5d3c8388e0d261a3bcc7dd90b6b16f3a5406182c120fd3eee7dd98b7157d685626384e1098148de4a08e9512860d842749acb128a24fc91b9a153482648ad0acbd7127e3a5406190cb168e534cd4b8b5b127a24ec8d1939733b66ac4b978ad3341257bcbd08945128624e4447931d128e23fc6a3918d0fe2333465c8c67342a6864b50933b10d221ac42a8c7b27e25c3c94a8cd525d2535485b91d71daa3a54d838ccd127e453406181bf26124f3448a936b20fa115cb344ed5858241fa99dc9451972250c56996a1352e2f5c49f8e950186432cd048b5b168e534c49e893b23464e5cd58972f18ce686466699db2bde5e84d0a8939111e4c744a386a51a8e4634274914d06c2357499d886d1246249463d93f12e1e4a5466a92e929aa42dc984907f1f2251f4a7682bd1daa621cd858fb4a6776a5c5eb893f1d2a030c8658ad3341232e45ad8b4729a624f449d91a3272e6ac4b978c67343225144a18ccd33b657bcbd09a15263a251c47f9b07231a1fc48a6836118f64fc4b878cd526763a544a28943360e0d842749acb042657d474a80c3128a250c49f914d199a6a5c5ad90cb168e534c49e893b23464e5c65c8bd733b66ac4b978ad3341257bcbd08c67342a6864109936b0e321c5c49c931d1a8e251c1b084e93596104c6ae81bf343610ac79f87292a7e3ed46708ce3343a2124a3d91951c654cee99d9097365259a291bd14d06c2030c10f83b9274a4dac91b97eb286d475e3c591d6a6136a5c5ad893f1d2a030c8658b4715a624e498e8d47128e6c1c1b084e9359633348a684131aba24f449d91a317ae2eb40df94b91fa6686c9e6930908564dac80d966920be12ccd2294e51f6a33846719a1d10865c8c79f8fbb28f62afc8ca989aad4324fc74a80c31e8e0b0483f54d599725c3c66a8d5d363a4c34a6a5669a63a351c1b084e935963574c738f7f037e1344c439a1b1f6a10aca9f5b29837e4f349b558b78f12529aa6adb23257e41c46b88d7327d61294a184e959d2a25040d594d5316e1c5449389430fe213a41a99b28ab930b048ba4e95a9aa6a5c49e98b712761dec3628715124e250474a8451128663e41a984e9213257244a397fb053e23fcb3496a126ae4d3c758862b113240eab50c94129aa6a5c49e98b72c5a24e437c978d09d20d4c22880b5127e5a842a898ff30f93a56a6a9a97127a62dc49d962d127202d43bd86c50e2a249c4a08e950fca403483c933b285e250cc7c835309d2251c2609b1b0d4a226ca0484d1266e4d3ca92966923b624fc37c963f05ca4674bc6993127ca522c7638f5b25e651c2c98c93f12061dec38a89270d4a64c47bb85cd040a3f7274ad4d5352e24f4c5b893b2c5a24e405a877b0d8a1c544938941128a108c74a90d9128663e42748947010e6c6c9a7893f2c7e1fc4172919d2f4e4cec260940909a24cdcb348ec70df26c5cbc69a9f24893a564a0894508465354d4b893d316e24ecb1689390ef61b1438a8927128663e41a984e9128e021cd8d86a5269e24fcb1f87f12f4e467499d8e950982226ca0484d1266e5494b3491db32ca1be4324978d2b626a7e7ad93e4a69f1dec38a8927269e4d5aa08d411353d5de6b0e8ffea76b3e2418d93309dfb3bf476a8f311de64f92c5bd4d5316e24ec4a093b52ef23d0c4a1835308466a5c49e98f909d24e9484c955108a2669c4a39acb281213442638f4729723b0c47f8fd121c201f47b79237203666dc3888eb1123262cc92c98352a5e49143c498211132634acdbd3b512825de44a1835309d26b2ccd398b3127d54be09a813301fe538cd0299acb06b1c4448c925912721e7c447980b20894f969f2980502f660d2b8cd66d27e2419abbcc943316e4ed45eb97792e3254bc8bb9718aa5f6a5c5ad8b4729a624f449d91a3272e5c7ca97972f175650eca6a894131f2251c758918b0d4a351c2748d5d2eba33dc3f88fcd08ae2264cdb997b32362504c7c8947127665eca6a8711352e24f448c92590d4a1e7c2f6888f24ae41143968ed4b237) (ReplayFast.packedGroup 6 0x620e49d95e3126e021cd4b82c1327a539c88887f1238d44c6152913108ae13a425b836306be4f2a8fcc45709d24582898cfd512321c7cd4b82c1327a524a7a5d5ed307944ee72a8e51046167eecfd932fb52e3f52cfdc4f333f624e499799fb12725f9c043892733f624e438f891922763d2c88887f1238d4cbe49b8941036e4cbcaf191309e97249c7a5817909e6012438f8e171c26058c8fc844309260bacc41848726ae0cd4160950324fa397c8ec4f4bb16a251ac41c2c1310544ee3f88d5d12321c7c493913b19ee2e5ccfd8ad529d24bac49c943b0c2e2afc7a59877256257a4c7d8e171c26383cd8a91cd238e251c6a493cf08ae4444b7d816323f22d1c8ae97f92b363334b3d9aa918ca5fcc65c933925a62eaca6792a92eb2686483995a725da4bd47de92bd2ede5a4cae7923718f64fc289dc865362a47344a3845702c645744a059fb9faa6a5c043817909f21c7c48c892705821fc4cdf94df33f6124c73189470a5a6c52cfdd9fb090e115c8e651d98536083c8ec4e5f9cb2397a96cc94118ce4634ce992d8aa274f2ca898f1ead675acc1d2913aaf9b190491a5a079f5a24f45ad91a3340d55ae70689431f9600c420b956b20453b1605a8ec4b3473eb4cd15029a8a638849e595a11e456836ab39a0d2435673ed4b820d339d3bf687080f69cbf397c1185441826a107407b5a579e620504d2b5193924e66eaa31c20528c5617e5698939172e5eb4b0092af3497692cc2f4f9f841a3e7ad75cb972fc66bac99c5963972e53a4975997130ee2d6c49e893b168e468cbd09962aa3358bc87153cf928e14f49e759139ec21e6415851fd8582250449d91fd3226546401a815b09aa464a872c94712764394a205125928a104ca6c52e3a5c6604c89292baa2f7021c16a853b046d3e5e75e8ebf1f2d5d46bce970f2ea14ade8639928b38b06fc25981bd33894c5e98b8fbcaea35d447e192b6adcf5c44b7356cb98f6687ab73da212dce5b2aa2fd2df28be45eacf5cb5b33d624f28f0c939127a16bc76793809e2725041a88417219a3c4c8f08f8325423bf27d4da191f513a167248fd09f534fc49d9970f2b9e3354aca8fa89cf339e474290289f533d34ba08fa92f994adead395cf25da5a4cbe6d1972f996b7e97a9adea5774aec95b5a8bae1e573c9748cd52d2654c4aca976f27c24aec6bc92b7a56e3ef2d6fdadf1f795f36bb796c71f79689eb888e95b46a5b9cb8758ad9cae3f2ac2ac9390c4661528fdc20123f5613e4a084d9309d6b9655f929cb293124cca457d1afa22522d4bda97127a6b94c5686ab0e9e3a544a1836109d26b2cd1389432f9a4c744a057cdb5ca246474a89430fe21c444a388ff2f9a250c74a9a97127a6b94c569a8b12720d842749acb1e8e06ac0df893b30de58dc4a08947116a251449d88ff12321c44c2490012082227c44e892510b2248cbf893e72e695f3689e97cd31cd689e4a48451334e3fbcd13906d127261244a05a8b92321c442f69a8ab15b3a544a1836109d26b2cc5699f5315a3a544a1836109d26b2c8228fcd334e61244a04fcd9d2a250c1b098ad09d26b2c3f89ae5128e3f3422b98e7037e61bc4a29189352e63dc49d8b4729a6660465b893d23466534d9888ff1a8e33346ae918b16b62504633918d2eba662cc4b8923124a2f5cb248c7b30622afcb97966d25b2581cbce92df2b226b94cc59176ab232eacb80960127e25c3c66a8fb51ae65644cfb97ef113e1e147f859f59292669cc248940a08b250c98e8940b15b250cc56931d12814efe9df9044b15b250cd728e95128e62b44a39a9735ca24e449e879f1d2a250c1b084e935963d1c0d581bf12761a94cfa8949274a1144a04937b12923fbc49c85ed111e1f64c058feb2f9e50bc831537b9d2a250c1b084e9359606fccfa89491fde11449bd8944b15b44f4c73894908ae1c443f889193159689e4a4821f344d67d64a381ab12761a94d4b893d1e8e6b9449c85ed1d2a250c1b099f5274a5024c1a81ab1276250c16098b733c22502c5bc21f08a26b9448c8e950186250c3f899b1056167d64a399f5316e25148c48cb7199a6a5c5ad8ad321f265c449e81ab1276468c5a397a12e2640b4d72918b17565c04bf192d112861fc449c8fcd08ae6614c2b8c7b0e220b0448c925933e622646a38d5d1282319c85c966d17ae5e74b0093f12e1e33547da94890b5e45e2c5bdae5352e24f474a8943316e2502cfac9431d2a1fc4d7289471f9a115ccfa88ff035624ecd4b893d128262dc4a29b19307e3dead8cdae5352e24f44a38e950186250c3f88fcd08ae0b04d8c9b13066a0ac4125824928856c66a5c8f29363162ded8394b91e526c62c1fc6a50ef660faac9d7412b255926a6993972c9151664a3889928b1678674a81bf037a3fbccf05ae5b5ca3a54c5b992d128562de49f9ae508a2087cc5b8e951276250c2748ffb2cfa2504cf0ce95352e24f4bdd99e0b5cb3a54d72894312920d848b587dd316e06ac4818715124e425ad72c94335ca4c744a05ae5928e250449f9ae512863a54218893b12920d848b587dd120613a4c5b8715352e24f4493995b2c5a698c84b951f2c7e51d415298feb5cb62dc49d9a97127a2524b1689389ef70a4c49d877b352e24f4362940909663dec85c516b9d2a250c1b084e9316e252438a894522d66b94cad98f6a2d7)))) (q (q (ReplayFast.packedGroup 6 0x16b486b87870c8266648ad923533763c649295603927a114c8d45211927e45dc9468205127224f4305888f263644049ff8ed72e9a3d844a0938f056249f407380e521b64842849ce051c12382c0d58f4b12855d169be9744ae075c0cb009a4b25515f2e7008e092f954496aef862305594be6aef8775055948ee4a2808507f248aa9dfc93f0fe217b49df4e399ec21e6caa65585abbe188c9365afd85826bf48905a2d836e68b4a4754aba4563884ac694aab47f2b4cd1f4eb5927e3ad4ac24e659cca08fc71c923b25f249d29e7cfd5352e084416080c3279e44948499603279e3f5410880c335ee24e44a1836120ba251c22884e91282105c8ac893b275a65ec49e98832cfa5eac3ec989912863f544a0967d0fb2105c1b080c3081610bc2159af71272223c82e894704221144bd599f9275a24f496384e921264f3c1609707274a685487d96130c465dc47ea80c335ee603c804901b0296417abb8d8e52ee23e0c1b9961706e648f490c8feb028a3ccc73c8f22b13324fc2f6989926ee3ccc77f96f728163e0c8ca93012542585c8ff5125928a0ee429684132f2a021cc9e962b224a390c850567d928613a4228967ca75b11449d653778bda223c7f5882ca75b4eb44a1505d92860d8482e909326ee3fac225821132a26bdc49c81bd037e223c7f7852904226bdc49c9a392a1e3ff29bbcfd5352e250c9bb893d08960d84b01821105826bdc49c944b1276620c7d8894309d2112c1089af7127259f49e94fb19f6206f40df8fef34725d9c49f8f7527761aac836940b0e4666442d88f21231e3cb496553d38a525d9c9e99407285e24fc38f8ef4a6ef112c1b0937728a1424e7ea90932bae24fca289af71c39424e7ea893d2126620c49d992d1285424ed7b8939127a16bc79796030422424cbda893b0dea499493191711ea611449a3893d2f6a24ec37a960335ee24e42d7946b1fce3d449318fd5279e3ae475d90930cae3b4cb0e980b220e3bb43b28fb11282030c20b9009333a50d27a8d60335ee24e4bda893b24ca45c449e86f5212616bc7978fd5352e084416091b31da63d444a15347a3624ade2f6893f0aa2558495b546b86c2250a7a8c45124c63d4c49e83611fce477c7a8901d127e51ac2a89561268d5ed6c968942a1276bdc4478938ac073f5410882c101866bdc49c8f6123b2580c49e53cf92866bdc49c93cf0cde3f54849893d28a2575c9bf893ea127424c4a39af712724f3c7ea80c323b23b5c31b86091f625ed47a394a6a1270d849e78fd501866bdc49c9093127a47642d7929312763b5c37a85a1310618dc7f39106a127112c1b08fd5352e5144849982d26ee118cc2e53cfa79e0f0c1e094b9227a250a9e7c943279e251c2258211223624fc2a893d2a2370d844a3911b0356503288ddaf71faa424c49e8361127217b488d894708966a5cbe880c30fe208449e9942f2d82620c8ec860b111e640cc21863f2e92557288dc6413205424e4a3844b275a250a9e7d3cf127a424c1b08942a12706dc84953cfa79e0d844a153cfa79e24ec0d5909912854f3ed7b89391faa030c8ec988308a24f3c88d9379128a61b49348ff907820f141e194b92802670ca818f249ff36bdc49c8fd5018647649e7911b26f22514108986d1ff2536c22892690aa21dfcc4191410d4625047be88e912863f1ccbd8f12a28324e4304937d1e49670e3bf86a30de263d437099c30c921914867586db5ee24e47ea80c323b24f3c88d9379128a1144c41986d07820f0ca5c940112864504c75993f128161b649f9af712723f5406191d9279e446c9bc894508a2620c10897ab30da4f3caf1893eb0db61b492f942f0bda250ccbd91411e4a63acce18efea6f33f54d4b821105826bdc49c83b92f2a4de4b839357127e1c7c92b511ba79e084488d83b926f25c1caf1893ea237251444089450f761144760911b12823f543228f492df625143dd9af712726a5c228894332f63b049e7877f0c120844160915920663faccdc901d0d3a08cc7ec977ea23725141088feb2236435ab7dcfd50c8618ec4a28ec11fd61f6486b53cfa79e3f547d881bd037e3fbcd7b893904225bec9bc97070fe25b3c49f56fba79e3b047ea8fb1037a06fc7f7845104222514bd588810fb251529e7cfd52f6a6bdc49c84513106250ccbd98eb0cda178cc8151d99ec21e74803527d8c8a191ca545503a28225129abc26b27be24fa8a0c7d922815ca68889ad4a3bb62ec49d98f523ba3fac34e8fd92e523c82d7bdaf71fa94f567b0876b200d6bde4a09af72f76250ac41cf470d8a3ec292dc93f0d56664492d57b3906e24fc9ef97b31fd56bde1e083c329726bdad75da1735d544c679a90f0b49b69344a35779927e1544b1e57779286040c0979776b5ef44f44a14f9192763e44d7b56af855a566c4a14f9189d23e42864c93f0aa2584486456138422030c803936b2c26454ac32c94912326192728d9eb2eb1668e49f909f175a2e5ca7492eb2d02668ac51d5df0c460ac2a00d401314564462749910abcb250c27481bd12820d4cc8854ad929223f4a5695e4b037252438f89190fca249cd8a4e03837a380c703981aa65724ec26a932a9cab395472890be9cb33964b575413927217b48d894132ef167ee49399fb127a1c7c48c9131310644c49ea82bf1faa6a5cc9e98b4a7ab251c7ea9a9727a9) (q (ReplayFast.packedGroup 6 0x2dc45b7966f234624ec4a28fd532323f8c9968fa5352e0afccca91812c46531c0d594ef010e25048fe8e81314e00d493f90d9230a6832a6cd4d924563a0cac694eeb457021c9f4893d234624ec15f9a2b083a629c07b5a2ba34624ec15f8b7116de59bc8a99a2b22a14cfe7ea81411c6e454c7eb5623b1aa06ac04382bf0186571cb11933f328a24e47b0915326fa223c2f1942920bd40167f1991912326c54391949f1f4a4cb47ea9a9727d224f48d1893b057e25145b782672d3e4a140e19325200a24e4447988a9f4b64647f1932d128a3f549f4893d234624ec49f949f035647344a0932b314e3e92912d3e9127a468cc7e94ef128225140439225127606ac15f803529d64cac76695f4a39b108c4a0532d842608149969b149fc725147ea8087352e4fa449e91a312760afc4a396ad1f3e083c8725919928a1fd43f896da9d3f251429a82371d3e48aa856ce8329b145867f59af0a22f25241098205222e4cb648c893ea71f0b044a2938f265938ae1919a8907d14fa67ea93e91276468c5b78e2b22c2115c856991912723f8c8e68213042246844a451cd9faa38ac9f4893b234645848568b6f323224e48e6893f1fc606dc5b8975f2f7e6154be799bf2b8e561492157bf8fe2443c4e28948a39b0b041029a2cac431fc44a44fe3a85e3f8c49f8205221e60327f1c91908a22522c06c2c12bae0b8cc51886eb23306dcbf382eb12921fc4c8c942f1232603449f81d5008608147f195ecb233252422b99192c424732856c2c1036e27d4447893912865f9c17580b5009225248569919056d45864a081b709d64582babd28b111e24e44a182eb016a012427983532ead588616081b72c425efc4374e2b92826a34715845728ba3f5486c9507128e06dc9f4893b28d22dc45b7975f12921fc4cb49933123262d4aed986532324064aa688fb2bbe24e47b090af206964ce160893f040a68b2715ce2b09e6250a715c941036e4582a83c9451282108c99782c116e22dbc0fb98fb2a0e14f492384cb064a5a2c01594a11c563a3cac683f5041e64ccb33545d9faa2dbc9f4893b28ba40e43fa82c12d5e115c7c8928d127e5d3486880bf0176467c4a356af836e250c2799161128140e60db82112072084416081b708ba117c87096aea07340e4acd8942a07355340ec936f2183563c4a1545d836e4fa449d945d21822504d469038a183252410891bf08ba117cafa959b128568c610881b72a9a49b40ec80bf017668c281cd03911fa251c4a198f91281623e265988ea073250c3f2932f036e40e48608f4b2b8e406449c8c6717ae2e5cb138f5915a65cf4c3b972f27d22dc45b7975f31f65d1c818987b157e6bb4cbe95ef128233dcaed8457231a549c4a38d472d8a357463d9718a18340c481c87e528ba4cbc16093e9127651a45b88b6f2ebe4304b138b971eb24b145a398fb31fa24fc5d696812bae427c171960519ee38547aa94dd320e68fc49c8ad330f6628cb9e99a3157e21d49c692d12552319c9909759299e4a044a1959b35c62f5c4a38d472d1e5b14cff9a2125c242dcb93978b2b9e3574d5c5a3f836e4064acd8942a06340e40db93e91276223c49c90192b36250a91ac919246940e63f281b7040a0834107893f123264644a184f3207142be5b88b6f112642ba7c8d59b12855176888945d042608441028949127e1f947c8545d928644440db8b6f16e24fa449d870928d2589c9978b971eb22d1cbaf945d31f613ccacd8bd72b8e33dc3ec8feb2062577c9365031ab1e406449c8ad32e8e5aac447973d2f422afc43a887d10fe2504633918d294a61dccbe98cb12925cbcaf79281206268fcd788938b47f472449f8bad08ae427cd1f93192d1e251c6a399ff2d8a35748334f4b8e3e3e4648c91c6a94b13cc0db94a5096e1174afa50198582406291ad03f238d4e3e0438f9eae9b252448c9864a35b0814d165865a39a6194c314ed79e5e24e495b93c123621a048aa52119e8e1b1415651b59c16381470491b5128a22043ec92111f2e3f54849893b1e5a3b5c4a288810fb248447ea9093127638147968e0921be6a5c8d6894511021f647cb893b0c6e1dfc323864121ae5d347a3938f27f248d449c574d927620dcc7584e92ff546b68d6894511021f6449d8f470d8a4e3c9fc86110b9624e486b888f1fd65d3431f8f90a35b46b47a4927d0c8a1bc4a2a82111e964074cbd90329e97444416082329daf252447e95f127fe3b5c7a58f4708a646b27a5ce0b1c0a38247a551b5927a06dc7a54ed7927649f42e5938ea35b3e5c4a2893b21ae20dcc7584e92ff548d6447974ca42325144408fd5212624ec75b8ebb2422252491a8fd5242225244a290931276082c8d6820b127616847978ebb1d6e3ae44a288810fb23cb4c5d93ff22ee0b0449c860b111e16bc8808ed7236a5d3478e879727aa4e3c07380e301ba039493e94a921ae1e3c41e915b2ac64664b0196b0a35b46b449e5235927e48d449e98bb27fe0b04d49972d1e8e49f44a287d921ae20f44a480b5200e0b7417782112dc64e94a9689409e33223c2d785ed0cd56a4e49c860b352548d67028e0921be382c8d4560384ca525a908cebb1d6e3ae44a288811faa1f64849893b1e5a249c4918925058248447058f2d1c12580c4a290271276168475d8eb711021f649ff8eb1271e5d54790927d2952) (ReplayFast.packedGroup 6 0x129c191823f098a5a74ad6919ea243250c1b095730c46577c8c9821305820ac417395c7037a06fc9b59a9722ee4484b8f80871fa66654d4a89411e7e6c1c4a98eeb33063994ad983d930a15c7e8c982132ae6188c8909015352e45dc569996312762d1ca69998116b65c7c5eb8b9732fa182c55f9607235a5eb4af78c7b10da3b6431093cf10ca5f14b9f97112f72250cb739799196e689c95593cf196e357485b8ccd261e63bcd438f4d361d44ae4a28837225555ce49c91770ede464a824d0491291464e8c989409dd70b0477557fd8c2e182cbfe5193a3264f3c4a48919127e105c1ac942f10ca21b4aef9573127245dc314862b0c2e5454c789233128a43a4a64832506320c7c4a390c7264a400c88296ed338243f4bc054c9a4662514c7895df082e55cc49c9193279e252448c893f22ee185ca8a862b0c525324bdf8359285e219443690e32ae624e48c993cf12922464b2950e3a1c64c9480191c5220a3f0491783b7312a131c26896ed07e2485cd445895927e577c20b91770c2e5454a648359312a0b54166893f342a51f4d4481bf21fa6242c4ac93f21d2105ca8a94a322aa57ac9b190fd1eb60604c4a8e7d09095e06bc08f1ea42f538c1669154addb545449f8f23312205ec87e81bf2dda485c08180fd23dd48ceab9893923264f3c4a48919127e45dc315862910ca21b491982c1128e5b94c7895df082e55cc49c9193279e252448c893f22ee185ca8a97bf285e5ebc8aa908b2a3204d40998533064252f4ca48f22b1e3577c20b95731272464c9e78949123224fc8bb86172a2a18ac31497bf10ca21b442d8087010225cc4a29233211663c48715573af7e464c9e78949123224fc20b886510da577c311861d0c42182cd4b82c12ae641fc17381bf037a455c31195df23264f3c4a48919127e0b0483f81bd037e55cc173820526d66a5c30597bf082e0d6479f8fff332a686c74694bd21f613028abc9452466251c26596e522ae01ec78f831b2d3a124c9ca5157928e0814a5f9157231d4e56248939529f15efe8c993cf1292246449f886510da577c22b91c52f7e23f4801894508aa114ca018945127e43a4af681bf2dde250aa01c93928a63c7c87e8fd30582500cc515453abbe182ca2957bf8886251a8c9d1931282251c98e8942aa2b04c4a8a519390ca21b49e79b14b1df4c3cc77588f927624f48d18b5b168e3fd45eb86230c2e24e456a8abf28763e9a7fac93b127a468c5a394d333022d6cd0397ad15aa3fd4b035b21999a4624d905acd91fa6b32d43c945196e4624d43508b8c4624e430b95df082e5ebcc46c947311a422cc475015a02a25029f4d8a9253551a6109871f2c794fbe07b867524354da69b490fcb1f7100c1ff9283243603dc80d867520bd50e67068e131c2a5812c78d11131e15dae160846508ce0c6c9e5976b1e3d5cce107820d128a021c0db84231fca5ccc9e590e128725bb2714c94106a64a82712ce251c5203dad51cb5b29a64e5c49e97ad340e581cd518ad4a35b46b44a055c58bda3facae25657928a3f44b2b51ada35a0d4c4a151ada35a51fc49d51ada34624f48d6893f31f608444a48919041e08347f28213036e4fbca348fd527d2464cbdf8927127244e48e891111c724f2c9b791a32eae24f29b7d36f210e39dc4a391612d6e58a271ccfd516de02fcb7681d720c15d5e2798942b1f7468c49e91ad127e06dc9f78fd505824fa4c7d975723265efc97c89390bda38e47ae91a3127a2dbc7ea98fd329e68c27aec9491232610ac7ecfd527d2468c49e81b705823ecc8b38948ad5b3ecc4a451ad9faa0b048d657bfa7d227e44a482112f7e45f28c9cfd527d25f9c8c98948a09b251447e95f0a7d34fa47ea5275a4ea0a1482682fca7d3250c9f4893d234624ecb56915912815ab69f4893d23465ab4c7e8f5d129224ec0d59117127606ac15f91ab1281445e4a388fd239247e44a04f5d8fb25ab2c7ec94127d224f48d1893b03566a5cb5682bf27b663ecc7e84d5006a4cac1a991ab1eba251c8ac84e9129242ac47e87dd1232445c49f93c326be3a048698f8327565814040924907b23bcc78a9421247a511c05d90e12bda39b4c6b53c3ad5a0d4c3ee93e9127a468c49d81ab057e46ac4a388fd09aa42ac01a8f5d27864f6c44184232dea3c949d583991dc95bd64a387bb2dea4922772c7dd1dc9587eb0f8e831f815e26108932da65a2522899d32522655ab64a28fd52d5a108c4a056ada7d224f44a28fd5010e6a5c8d1893b057e5ab49f4893d128a5e24b37944932323f548d1893b31f64cb44a084d5006a3e7c7ea8941006a13540439a97057e543493b92149f3f434c4a156ad928e5ab47cf820f21c954361e58e6f2a1a38f477e54499faa6a5c8d1893b16de5344af98fd1038e070ca248942acdf5e247ea9a97128a4fa449e91a312762dbc4a494d12be63f440e381c3128651262289448af132514b6d89451faa021cd4b93e9127a468c49d82bf2f122dc45b7966f1fc6084429698d535761074a6c4fe39fc664644a28fd5352e4fa449e91a312760afc5b88b6f2cde4cb47d29995230240147f199191232527c7ea932d352e4fa449e91a312760afc4a28fa522a2251422b91cd24494546942824322a146068c098a904ce5a7c29d815b038a070c99f9a2aa3033f544a29181084625028c0d3e9127a))) (q (ReplayFast.packedGroup 6 0x4d747205331816a401c17782c10422574c27492c7352e1144b179331297201ec8aa81311eb603fc94185090a1e539cb39533185de0d4c96380b5058208442288f89266267e47bf9a1506e20dcca719218b59b249c3b786290c566b3270fce1f28e9459e0db916712814c3e4a0930f127a06dc8b3530f92824c3c98e8942b11b58bcc46530f92824f3c9878e4f351a223c3ee887711b2239447188d5124a248c6668451128613a41a99159329a24ec99593cf19ee46244a08943231a319c7258bd72f526a5c5cb93c1157e4b049759a8d33de61dcb978c7b2cda46b45ad9159168e581cbd693f134424eccae78d4733a6533c96f95a709d20d4cd6599a7128e45dcc598ad3196e3574b87969319aa4bc4aca93e13582604c98892bb261a35e485b9a252f094cae49f879f35e2638499593bb277e20e44028f192a363c5ca08530f9282223c9e78943261e6a84c7c8946a61f4f3cbd482c104224494aef93c112826a5c3ee894306a64c3c77c88e524de4c84b9d8529276a5684a5c9ae302c65db2b9dd3cf0fba250c9878ef911ca49bc43e887f2642235c44793e309d25ea41608211224a3d1c4a098a32e76577c8ec95850c424f04228997b208e351c4a39189235a4f3cbd49a97172e4f0455f92c125d6250410882c131465cecac2998130ee392caef9287168e2d6cb039a172672623c63d97b917ae65f4af78ccd1286463496f8c6727e268849d98cf72b9e3d349879125037e06f422887dd22ee427cc598ad3196e3574cd8970f2d262eb4b9f8cd525e242dcaca930d27c24c44989914b2522420cd129316a08f24fc2f69af1207e411c402955f1e5a16bca5c926300f640247a981071dad4c3e8c491ad279e5ea4d4b8b9727822afc96092eb1282084416098a32e765614cc098771c96577c9438b4716b6581cd0b9339311e31ecbdc8bd732fa57bc6668943231a4b7c89281bf037a33dc48c893f2e7e3574c5996e72e2242dc65b93b32e4a4c3cc77930d2b2a3d349889ac09df34f3c310861d2bbe4f044a097a9352e0b0410884510fba3be444787dd27c625041a984e9279e5ea41608211224a3d1cc51973b27826a5c22888d510ae389cc7c89472cea188430e9a97058208443ee85070aa224fc7ba99bf286a5244780901d2f1d59d6b3a869d277a3dd48448f951e4a3d4c7785675928e188430e95df286a52443dc901d2a3659d4a39823b29f6455472190fe9df349bcd668ef92642251cd2691112b426b8a999c2c109826b2cc72836f21c24ccabd4d3c1126d4cae932955d22c15ceeca3821112764a1c0d5973b01764cacbd45947b28e0a7cc8a554d856255340de90e09de316bc4478ef127b608147979929218e1144ab084e912854f6e10293db0b5e3cbc75b909f1faa0b048e28927336645dc5698ecf203617b4c9491ef04ce431c7b097751f66249c5eb8fd5352e2e5c5ad8f592e7a61dcb97997d0bda2eb49c696012bde406c8f78f610582357475c8ebb20ae67cc8c495df0c16464c97c9287157e33dc7a3893b168e5e148a292651fb66884bcc9171199a55849d9844335b53ece7d980bf017657b4b2695609f673f547d98f4723c245c4ab098271cf612d4259916ca38b3cbc1608205111e23f43ee91c5355e64ec8e7889b1da250dc8bb4ed1a86a3b442d7888f221a406c8f7829f128247e44a14ed19da264aca1380bb2f353bc6c958ecf126e182c33799030cd63bc4049879f23dd6b6eae79ada9d9f249c8bb82c1040a223cc9580bb00f60ac47b0904323621a048aa89409da364a4863956109d2250ac95d92b286e45dc7ea592b911e64acaef86230c1624dc10282c128c60ac449e9125250e3bac7b085af1e8e24ec796845327463b448d88ecf2b6e50d48b88eed348e477ac95d92b124e5b52a1bcf2f2c9a081449388fd239e5584863848129be1f74a888919337d64ae102888f284e3d847978fd5058264ac15890c7017e57b4ab084e912855b5679788fd239e3f54102992b218e55842748942b257223ca13992b127a0b04d1651cf88ae11448e7596f9f1265bad6fc55135bd637626895ea9db31b14c5d98eaaae755cc4a098f9128555ceab9893f23263b64109886510da216c43095df202a2d1ca69893b128e250c63d836131ba1dbc8c958dd97ae6a5c16093cf2b8e49b45cb82b1129206fc0de8b5b3302623c975891931ba680ccbe972f2bde5b540438fd330de50dc49c842f0c42182cbe7932522665f147ff8e21250a645c888961f24763a7c73596a31cb649d2b6acccd129224648d68d47128e577c5a38945196e2504be288fd2312687c31086151db63574c2b89392daa58c4d139121aeea6c82c6ec417128155ceab986232bbe464c10982c105620b9cae381bd279e06fc9b58949352e182c3108ed910ca21b480a893b12860d84c6e9121082e2502c6ec9450826021c7e99995286e637471098df352a4c94888853d0a7647248a9942f09c64d8479695d108a6691c7778f20a6c33baccc194052e3609349b08f231cb239749f2848309664e4a777cf831ddd44868c982132ae6188cd4b860b2bbe0b04158936b279e571c0df9121128e6724b72894305ce2524432885b230e3d2403d8eeb233e2504d7184cb21b6058cc28920b2b75461ed4b82c1042638848c3969ab1bb251cb7282e705826a5c20980871fa614f4c6e918f1c56) (q (ReplayFast.packedGroup 6 0x25148b38fd5042214b404382c12b6a0ab480381bf037a3f447df854d32de25028fbd01d0582021c8fb8fff22ea3f7c0e48f351cc1488e3f8893f123202d4aef89392c2a223c2f696cf206a3bdc9ef86f1244565be4a28fd10a5a021ca73842332de54acacc924d1e3e3a0c91090f11cc952aea7394aaa7d3250421182cf27d16b665a38fad172e2d6cbd09a17127a24ecbac96bd33d66b6455f4f89b29e3cacca38940ae0f4c3c4a29707077e250c7c4894106a6114427498e4a2cf6a5c7ea530f92864c3c86c91672c8624ea8b3d30f21b211449c58ccd128245645a394d3231a46248b38d472de213a498790d9279e33dc10891ad127a2d6ccc0902d235e4f8cb0b893915a65e84b899acb1d7252246ae8fd5352e0b045cb996325a2669c7b0879f0f3a553449f8bd72aa2682cb9f8cb72bde3f6c63398572f3a68d4ad393b319aa4bb4ae795952d2642dc97159a7a7c6459c22896f132f63ae47ea82c1261e4364274961735966534cd38939111e24f44a0915911fa1f74c59893d1d821bc435196f731d665e4a2c8f8f260e1f5c79b58b39e4a3facae287bb127e5974c598f952be244ac1cf80312642214c91e92a1243e438473681491d753e567ea82c1352e23f410887dd1e4a571479a87bb127e431c11d949723c63e5489388dd20f53aee7d093809d734c3c86c84e908a25bc4cbd9617329a24e4447893d1282456447e82110fba3ae475d8f2f0dea16bc7a98f2f261e43642289617274a4f3c49c888f127a25041088f610f3e1e7449f8551223256c41089617127224f43cf8f61127e154488c879d1e5e25048b384512de265ec47e930f21b2238c7ea82c12a9a3e24b08905521923c8c8638f831c6a5ffaad8cfd52d560b04c51954d25ae3e24b08905521923c8c1b98e351c6e56c27a9d2631faa3d4c16092b73016509c8d890430d3a577c429961d286a45543dc9472ac2f585c4a0915922ce13a498790d904221144cd39acb274a68542689a05261e43642748451329a585c9f1893d12824564b7893cf0fba2204b439551066a46d482a904d2a3a556c86d5687a61e43642749acb08a26534cd390992c2e5a1c9f1894122b22d1ca699981235e2d6c49e8ccd231a46248b38d472de265ec47e93cf19ee1f74c7295a91e52636c49f8bab12323ac4cdf95e3365a2b545eb8c7b1fe62e5c6339963340e67accbe94cf2cda517c9f895a734424eccae7992118ce2e5c63d8ccd168e46249e78cf7235a3ccc70995e92cf25dd4b4794a734a242dca76972519aa54c4aca904b2ede4aec6bc931526224a9c9868abd327a32dac90d92104223cbca538f2329da5bfc2848f6ab24363ac7609678b40b24dc1609a97016a58bcd0284e9261e436419a963ab40b639403d9155026604d4d0299212eda02d429185092a5e660abb6d4e71f7e5db4ad98fdf1fa23e1c19981731d3a4bf4b8684511efe54b42a682ef335964861b89920b1b7084417298b331b64134c1b567991025154b3c901b27ed3dae79786f51e463dac80e9574ac2f4f8c49e894122b2459c22896f132f613a498790d904221f74b0b8941073a24f4274930f21b24e941b5836f06da41547ea9acb2b521144c7282112ef20b04d4b933300f6578ca7380f705620bbcbc956179f96594c75899a7329a6b2c9d2836b06de0db482a98e52b523ca4b7f96170a123f44d96904d27fe63ac7b594a7203a5d8a9f1c9412de223f4274930f21b21f74798883b27c64e9475b930f21b24e942688451342a13a441d8f310fba15448ce8fd530965274a6f98ad2d0d612e05a82e51e62436410897791f965a1cc2580931f8a6392c25d5b9309651dcbc14eb7927e2464a4e85e52d0e20b47e5884f1faa3adc75e82c1352e64f47f68f971e92596a9f1d9051d7e3cc475b8ebd128245645a394d333022d6c816893d199a46348c491671a8e13a498790d9279e33dc8d684510fba24e4569888f2f06178c82b93e322c25e846ae8fd5352e537ca1788d9127e2eb4a7b9a292e022e5c63d8e5709025aaccf592d1330a3f2c0c08abf2eb23e8494e97b928be4434b7397112b4e2f5c9d9929f2b9e5c94b498cd5357e56549715687a1b2537cb1d52e3a79e33dccd392e331665a1a903c939111e481a87cc9391d6250d4ccc5167b1f22502b78c4e9261e43644a397e512814efe49c888f127e45e448c903f0f3e16bc9df584bb0965bc270fc88f277d4c3e4a08943261e4c744a3530f9faa0b04108930f127202d41a984e90fba387c8c48d5d22b224ec9878ad522ce65c45ad90f91faa6a5c5cb9877205a658c96882c1127a084449c80b524222d1c8c6835309d250ec9e78cf7235a58ccd6695d3124e65cc38f877727ae3d3cc2692f331f2319c55f962f0f02521463d9985207a351cb5e94752f724fc4c9e9a212f3232dc66693b33515574ed669167127a456449d8eb1261e24e47ea80b508a265ec47e82c1042248441a984e9258e6a5c9e787dd2ba6401c99882ef1102409c43b928b31f24c94aa2859f260216b4b7b90a328aa6074bca532586a60b049928f2129223cb43dc924b2972537cb1d807b2ee5387e49f97792ca645dc4938e1f2ffa535a70fc939309a387aa6bc35309d23fccc3e94d722116b368b3893d22b224ec758891908a265ec7ea82c104224c3c49c80b524226b3499888812eaa18d431986372dee) (ReplayFast.packedGroup 6 0x5c3c66a959525ce5d047d492f1360255dc95e589399aa624abedda2125294b7e96f97db2312688a70cd01519ed386e65c8ccd20e555c649f8bad2ae166a69c690689f6f2d1c49d8fb72c0e66a2712c2c11c4a408c70d8e192b7d4ec64a294d11fa24ec478f51499c8e481a834d759235a41a2a51d4ed0efe528c9b1944d21fa44d2966cc67216e5c9c66a92cd2b9e5a4c8a4989327c16b9e49d8b4729a6660449e91a316b6581cd0b9ae6aea324e456a943b2d79391e9db8643243d5ca6b949260a81f00d416789452cae021c21194d1281d6006c008944a76308649d880b100fe14b48568e46a2df4bb48b759a9a71a66a28b7d16f25794776bb792bca01f251480791dcaf3b5e74ba89b02aad755ac49b54aba9564932754cea91d4a6a52721c93f1c864cfaa52c2112949660e05d8e093305595e7028e0b2cad5f2e70397cab27b0b04d4b993ca57b4af48cb92f4b0b754dcc2d5029b52e40a294dd6c7253553e6a7c8936aeef0414bbb585fa8ae617a987d30f2a7165061609940ae376a5cb8d4f198f3e3c62bb5da972ed544cea9591331291544ed4b9512b58b4c3cd625a91b5223f52ceed52b33b9552eaa58fd4a213383c8844ec585823b12756cead1d6968b61029a2cb5fb0814d7e59c5a61e6712b67d6cf129146e68dc8938b197632c95759c7a61e671aae6c5512b9956fe16095beadb74c3cb6d597588a24c3ccba55b3b52e56caadada972b6946fe108930f237d3a5674a8942adcf5b9c4a15a27b44e250ad12da251fa96296d4b98a4abe76a5caf94fb995aa041c5695aeb972e6baacbed87732fa3ee29c5c9432716251cc7c8940a7173f549c58e73319a2504a4f83c12a560edc4a295e7336a3cb481f91d1315e17ac8e3938b1ce639d420b89430862614c274886d236a47548dd836f2b91527e737949f35462504b5f8943076e25141e08e771f7a66d48fb886905825e241585aa3928239dc73783b7128a0f047de96bf354647dc4a15aa3ad8e2e5c5ad8f591cde5afc49d8b4729a66604c3b893d2346319cce9949f1cea0edc4a2938b23120f04a958cb71f7a66d45eb82c135465cbc1589a192bde4cb4d338d5d10be0b0463389452bce32dc4a18c7b231a46d498e93f110b258bc6a3970f1db64482a4fc941293e3b2476584171ec224f41db894507824e2c7398e751cee3cb4cda9015080624ec4a192c328163dfc274810323aa0dbc1d0992512923ac447e8881204e515479086f5294e168476497cca93f105c1e0938b2a5639d4cda949f1cea217c7b0893d076e25141e095e72a5639cc73b99b51f8e24ec363886d080621648958edb27fe49443558f250b3a16b47a2549fa93e6c5410996cd275224ec20198d92a8655cc7a29195324a040c96158d9a6024b0a9c5cfd51cea39dc9c5893d2ae6100cc6c9998a7371e7c9cd93349f7b030c7ea5077968e681a957cb5b127a4abc83b52bda57a3ef2cdac3c5336955ae707956aa3ef407c1ac91f72a5624ecacd893d0d8a1e6420b8e3f238e527c88889470582132c8b8955d1272578cc46555daaba223c93295c4a2e345c4260538fa02a24ec1dd83b72b324e3cacd893d0d8a1fd41dc932907760edc1ac94b932214ca67e981bf26514e3e80a894507720eec3fa83b72b324e3cbfa84572a56407ca4957f5afea06fc994538fb52e4e3cc5a8946a6530304994893d0f3200ac49d90c52a560d64b77921312724c042f6888f2f9e502c76f8f0d27455666a5c95c6a74724f449d93ff127217b479293a3263a52a44a35329808e4ca2d4bda971fa95b1ed4b8fd4a57b4af498796c6b5b36b644a455c5ab8a2522a34d469129167eecfd8948a09b41344a45161a2c2252291ad2351291387e70f8948a77f4efc4a450f9a1f22522a95c91912913ea69878fa8aea34c3cba85593a61e564ac55d30f3155465e9879196a83f507c4a45af1b5e225227bacf751291611e9879846b3bb67744a44e4b9c962522af1d5e312916576987995ca4f749ec4a451e3a3c62522b66d6cd129139fe73f8948a9eb4c3ca7a4e61a61e53d2cb7c7f112914b5e96b8948ab3f567c4a457a5a61e5e92837d30f20dd6426c848948b17f62fc4a4544fa89e2522b71d30f2dc547de3ee8948b0074c3cc0156b7ad6e2522aa9d5531291583e987960eb0ab3ac44a44e4f9c9e2522a70d30f29c15316a628948a7774eec4a453fda7fa252281fd03f129149869879260aaf322644a4525b922a25227dfc8e1129158ce3918948ac8f1c9c4a4570b8fca2522aacc89b1291651e49289489f13248c4a457078e4a2522911c83b128e3faca1f8f33095963464a28881317660eab95d70f2e09616e78f985b2e555c1666691892e095f76a7397dcb13f021c29682c1313e02d4c6855ffaa6e57fa884ce0d1c224422b0cc9392c3224fa915c21121b252944a1530fa61e6a344a050ada15a48aa987cfd5261e459c911893b057e06ac108893d2e0e24fc48c94d10fe23e2410880b52cca677cca389409f1324e43cf91251f12223c2f695f52ab2664cb85530fa61e2512911cfd5127a5c1c49f92230f3e591cb195223a61e25148b38fd52be64074108852d010e0b04a7395b508a21fc449e9707127e246491192111f7e1c7caf1925b2af261544a1997b23ee108c4a04fbf927a459c7ea9707261e2514043852d2b6a57cc80e9223261e))))) (q (q (q (ReplayFast.packedGroup 6 0x459c5cb88811faa114496382c12fce66ac05a921116b665c43bf97dd168e62ecbd09a1712860d4ccd6997b2e522eac83495412e125acc018937f249a47ecade908f201d5d4649b8abf2fce2d6cba88b47128645644a057dd928245644a15729b2ea5ca2cecd11d15aa24e48b38b97127e2eb484f894333b22d1c7d69571271a2f5cbac959b33d54476633911d2fba5eb49e094cf1aba699abeac45112825f548ac8940afab24ec5a397d529a63eb455e998104222b4ccdd959b2de62514b2b960f1c0e5fb29e0cc671282674c7ea57adaf5a25048ac8942af5b24ec65c93cf2f5a2afc55e93c12b0a5c0c9155585996e5eb455e95f3203a4f3c8b38087042214b4ad98941084656147288abf285632e4b55879f0bda223c5cb90df196e5eb455e95f319724f3c55f8087042214b4ad982c112825614728942b2d561e7c3ec968912866904a70942f2f9e5ecc3b894f4a1bf2b4c8db905f21be41dc31f8641006200acb3590652fc25384a17874caf5b394449d91a3168e32dc4a09167172e5f547ea808708460b04c9e97ad17ae3a14b818b5b2c0e685cb5e9689175641a489f8ff321e15af649d8b4723465f54bd68bd70d8a64f44a0842322ce021cd4a8ad321be250cb5e919506a65d1c9dc96f728125392b81ccb92b36250abd6d167172e5eb4b038b5b35fa5f9cb814e51927632e465b9167172e394455e97d535ce250cacd8bd72ae1394649f91672d122b4c72857ddb52a459c5cb8ce119c6210c42497dd126e2af44a198a512765f54cb097dd126e629449d8ce119c6212442193ff1282250c1a99499157a46244a28f672b0a6a54be1942b215263b41cf94ef17ae1dfc36298f529525024d2754efafaa2d1c4a083532b06338c6708f6729de46244a29167172e6bb4bd6960115a6581c9c68b5b175606dcd1684f332da0ae4c4384bab2c36b9cab881b717ae658476c58a5afba250c49b9189128a5614b4c98ed273250acc52893eafbb459c8c489450a5a338c6708f671282595c043842304220b04c4f97dd15a600c486f8e51339e5344bed50df8582561444785ed20be250c86f93eea9a31e748c4894122ce595c4a2958529a262ac8c4894522ce14b46718ce11ece082cd078942b15724fcc55953712865854b4c98ecb157250401a82cf2312251486195bd28564dfcc76511da2ce447449f909f175a3f545cb9afd16b63d64cbb967f315624ea88ecfd5223a62ac887d167172e6bf45ad8f590582443c8d6893b168e658ca698ad3330245dcb44987735d6581c55f89432e532514440893b0d8a082cd4a84510aa265ecb94511d9756250c7ea82c1042246b42f69585111e2504d4a9167172e437cc55893b168e4844a6992eb223a5f9c5ad998130ee4e34b979aeb2fc62f5cb03913f2bd22afc7e5942b32fe5504b84803126fe47ecade927d2952251432487d9247d44768b38b97168e534c975893b058208443cf85ed111e2504569905f2c2a658c7d6926d2b3661dc9c689452fc6021c211970900624fba86fc0b50176437ad33cfd52b0a223c4a09a9522ce5f946a39a671ae235cc9f588bf12860d4c8ac911d20ae6a549f58d711ae622fc880845122fa0b0405a96311ae26a546b984a509463f7c4a08031221256f409098d1200d58c674396f91e32594a82bcad32e8a1e7c728511d8582250c2748d731ae2128488e84a50946250455f905715a602d47ef9631335a69048aa94f91d0e3f2ca9a807b007e3e8ca5c9736a0af250c4a09a9522b22d1c1608d711ae622fc9f590572d8a459c5cb8faf2906394473096bd1dc62d6cb2f8baaafcb25044a1835309d25f929a8d40b26a23c92ac2d167172e577c311860b17ae24dc10895852caa3fd2b44d68930c139465a38fad172e24fc5d6909f35fa4e3472858ab928245644a15557928631ecbcf5a67a79e33dc4a18c7b2f3e699cad392ed2aad3a16ca78bd6a85719bc78c5557a79e33dc95e976f2d26573c66693b2b41f021c16796992fb9437e56980bf21be653cd07894106a6555c4a0835322ce2e5ca5290769cc3653c7305a91b52a35c46b984a5094653e4d2b93d135216c2e49c9b0b348a50aab6dd81d2c7553d610894f52db63a14156517392820d4c8b95ae391066b8acecc20b05ca676294ad9f325296186c308e0531554ad6b709893ae4e624aba0d74125e24ad495e5297a52e57da993cc7b343d5f6e0d595f4af3f2504633979ea0e75b248395665b30265c4a698ad32cca2d1ab3fd167213e2e5cbf1938d330265c4a698ad32cfe2d1ab81cad317564e34b815a49972e5eb49f896e734925f6a8fdc03f2f1a47ec993504ba0966afcbb092bcb52b25044a3931d128566ae8b38b9717ae5d4cbf39076a0470ea401f842d2045692e98090229f6f5a4cbb295cea65f4cbc5cb8fb6b3d32eac5cb99e934953fde7fb8cb6a0ef41dc49d5a4b95a624e4b479a4b3355675e4a084cb33ad523e102948e9d4b53d4d6259ed824267b2cd7c52d335d4936945888f221224e2bb2d1892ec96c0ed0c9a66adfb333496f5833b4425e62c27d57127e13db6ceb8f6d22da613cc19839b2df947ee017813123f54f868c49a66b44742dcd4355778bda55c2cd6c2ef0a9a66b29bfc13102924dfab95ccb72e5556f6043842301ed45d6990888122e9471e4008813238d443e10587d9221e56f44a25b01a7e2) (ReplayFast.packedGroup 6 0x41368ac904cb0374564c0d5161a2b24582899d159226552b68ac94aca46b456491a4e1fa2b2387a9dfd159277d6c868ac9b20a1f3456487c552ba2b254aaa2cd15928b22522827d159209d57e68ac95f8a0cf456483353afa2b24ebab8cd1592e3145e68ac917912916ae68ac9ab89f6b45647da5b0fa2b26c3ad91d15936454afe8ac92bead9f4564b675969a2b265a2a0fd159283d41d68ac9074b62b4564d8a5af1a2b26bc27bad1591ee96abe8ac9aaeb3bb4564cee4e4ba2b2392a93dd15924f5478e8ac91e29cff456473f596fa2b265bac38d15930e14b5e8ac92d6ab3f4564acf58b5a2b262d2c9dd1593275436e8ac90db129164268ac9908b17f4564c5f5097a2b2425aa27d159289d5f168ac97c4ad6f4564b5b5553a2b2554ac2ad15930a9393e8ac8e4eabb74564aed50d1a2b24342b56d1592d5953168ac94c4a77745649dd53fda2b24ff2c57d159315d64368ac990ca07f456481f5049a2b24122abcd1592af158868ac9620a4b7456492d4fbfa2b23efa80fd159203d58ce8ac9632ac8f4564b23570ba2b25c2aaacd1592ab1579e8ac95e6a3a345648e85947a2b2651a7c4d1591f116a368ac89f9129138fe8ac8e3ea39345648e451c3a2b2470ab83d1592e0d68ce8ac9a32b4934fc4b368ccd34925f52b70d6e1312545664a09159351a24f2752c39b22a5456663d89431faa4564752894106a65984acd94a4a2b33f548ac9167196e250cbca92dd32ea666498091beb2eb45648b38cb732ea24fa8dfc45112820d4c29691bf2a8e0ef41df8fd1297264428acc9432f2a2b4c8ac5167a2ce2e5cbca8ad329d24bac9588c6732e261dc9698ea523125d44a679b03335e250a96ecea52312459c5cb979515a653a497592b112725d4463395df0c46182c5eb893704224b74943926d32c6533c930852d196e6c0c63d99af12854986108845124c215449e78ea52f2a24e431182110c1624dc67b8c672ea2577c943916715a649b4cb19125200e573c8c48b9729d24bac9588bd725ba533c65b9b031e9a2d6c55f99e9346a5c146ae9592a24b5e5449c86230c1624dc10882c1224a06fca7a95f29d4b5e5449c894122ce25142968ea52bbe188c3059453126e5c74160808708466b14a70850b29553a9610889432f2a24e47ea894522ce1144752879d2dc6021c4a092c70a5a223ccae893f0bda6664cc9930120de50bc2a3854d1d5a555488a88270d56537c92a905b311251e2837c94508a241bacaed95d12895b8e4a083531285598649d966112815e56bca9a8d128157de85b95f6a7f3533c94096fca00f251465b9a192ec945664a0916722b2658ab95d72b12895f566669294af2b5e547ea59af928246348c493cf19ee5d4463393f12e1e68647e195cf199a66babcac941258e5e54bea8211016a401c16e82ef0242047c9fc894312820d5c27496e3066a6be29fcd3cf2faa459c9fc9795016a401c08d96570fb24624633894133a62f5c5cb8b5b1eb25d4c49d82112cca61dcb9794cf020e0b048bb893f2ea26a5467b93f72972333465b807b30ae68648aa97650c162204a15983b2fca351c6ae930eacaf25044a2965727ed5f56bca89412faa595cb4480b302260434a9b90ed1282595c4a2821121315a26bea89452f2a5a244a289412cae021c88784230a5a0b04c9e94e12b6a117c28590ad30b556d6a70942f010e14b4ada894112860d4c963917d338e66fc0de94df1e560bbc090811f303a4082b44d689127d42664a0894306a6459c29692c729c2426422884e92f4a50bc2a698470fea66fc72494df2db642f2887c94334822502beac94322ce2e5c5ad8f592faa61dc4a0910f2346357496398f7168e084416080b5335a5b8cce2932111026a4455f960735d625048c68c6733a6533cba892812dfa3334cd684e908a24f3c8c48cf718f63fccb078cb71f5167161089795221e63dc5a3894106a613a4d4a84512ff64f3c8b38b9716b63d6431197d530ee1b148d187d90f3a223c43a8f7f21321dc4ce29b0135d659fcb03893f157e17b4c5d9ad52a664e82d80c94118ce5d4494099d3299e46346ae9189279e33dc63d93f1199a5bf4d1093b32b9e6c0465b8211300563de274894106a61144c7b510f928624ec8ac8940acff459c5cb8b5b1eb22d1ca69998130ee59fc8878bacaf2b25044a1979522b22d1abcac94322ce2504d2082c104225e549e791892ea2319c63d93f112864b648b38b9716b63d6456a997130ee5e848d69a1726724a044a0918d34425e641088cf708a23fccb7184e9335a3334bb2960f2b9e32dccd75795928a5e54a708e9708a23fcc27499ad2c1d66be4a0918d2ea2319c9e78cf71aba6c02c01c9410846459c296894309d211441a9906f2f4a1304b7198030a9a0f24714952d059a66bcbca827730f95e66bcc8e1aac1f2504d2080b5058208441a99167010e108cc9e97952c1e627c87882772a5a380aba8d7511276250426a81ab22e6250acd4cb97127e2eb484f99a8b07360e449b5751a3465d447ea8945223a2b5449c8941352a459c5cb82c12fce50eccd580b52d12021cc9e842316b665c449f8bab271a677c5a399eb1f4e5d6455f8bc3320a44fcc5d91313281677e4a08945084602d48b396570422677ca0793b102065052ba8d1a3223a24e48b3975133b21f6410891a3223a2b5449c8941352a)) (q (ReplayFast.packedGroup 6 0x5a0449f909f175a531c49d8b4729a666049c697e325a2319ca6799f3196e25148c48ccd30ae5b246a395572eca4ba44a38d5d2e1624f48d199eb2eb24fcc66a97bd20965a4cd4392f1216e4af4bb798d1344a6b92b02c9411286463463d89452312333465b8c6727e64fc466a97bd20965a4cb9592f119ee4af4c18976f2ca63a1aa7cd4f91fa967ce7ea99f3128258147078e17203e24fcd198265010e6bf449e94c712760b0487382131caa539c88893d11e661e7431196472d92251cb10888f32523f54d19808704266bf449e8e3f05825814a7391112d92251c447962133e6407c49f894104ca42fc72e917b1cb243bc3ce86232c8e155cae698af0b624d4c27084c724060e744a15929b252442c8de98af209258743db93892a3567ce7ea9a33172e407c5d694c712766bf45a394d333024e3449f909f128258147078e1704ca021c16090e704263954a73911127a22b4ccf59759217e3974b6489471c263a1c2118c6716b667547ac96812fc64b44cf98fd53466407c49f89412c0a383c70b8265010e0b0487382131caa539c88893d1217e3974709901b23da09447ea94c735fa24f449d86c52d92251cd198087042638fc16094972036250c75e9195233200ac211879d0c46407c49f96472c42223c8de910b27ca62bcaf69969250a38b492d90f322aa476c4629424a3db407c10996c9128e6bf449e91ed285e223c83a910b209167ce8f9942f199a588483a8e7f209267cc9fc960b232a167c90f560ba0923c9c6ae9a33203e24fc84f9afd16b62e5c7ac9681175a531c49d8b4729a666049c697e325025c1cb2382132d92351c49e960b128631ecc0293f1066a688494a8f1f25d24bb495e976f2d26573c67b98f322694f467ea82c1203e24fc10993d1005655bc80f82e5127d55beab78093023a0464a0f92c31e3d4f467ea893f329e0b94ade81012add58167ea894108460b044a183532c0a548475e8fdf1faa250c4a0835308465814a909afd127a68cca63893b05823af49e8982b276e021c9dc9afd127a1e743118f311d7e3f54ca790f0a77335749dc918d0426407c49f90ef16b667545cb8f592d02427c5d68b4729a666049c697e325a2319ca67879d0c46468cb648d47128e2b4cd6c9a4b1faa25044a19a33203e24fc1a984232c0a548410982c1010e43bca1c853b04ce60ac9e88e3728f60b9c7eb5a4ba702434c7e5977518f643ecd25842f19ee5c6275ecfd5329e56f275fc88f1d7e3af490397450cf6487ab02cd5d1faa250c2748c673466407c49f909f35fa2d6c5cb8f592d022eb4a63893b168e534ccc0938d2fc6250463d966d33aa4b44a67918d042624f43628e3f058200c4b028ad333d65d649f89799344200ac8ca83530846021c3ce862323465b246a389472d0a385479a839906665394743947521ba3e84a048edd23665bdc9ff961d2e8e440ca5490f3157e101494e8cf72b4e4562b42c4e918ce31ec80f99d534662e5c7ac968125a2533c4a0918d06a624ec362893f04265a14791901d0ec652a481986f528125be426095ed339a33dcb8c5159999a4562b02cfd51282108c043893f21de3fcc79190c72c0a4f24048917b1fae0fb41e982e105ee49e2a63d4c7202a430486c8e4aa1833f548608945128200d4a85831f084613541099a33059e407c49f90f7010e32e4a6390151c326bf45ad8b971eb25a0484f8bad2d92351c4a18c7b25b24fa4b4c90d307a6560c9e48ad32e7a4e34bf195571c36569c7ea9afd127a1e7431196c91a8e251c71f8ccd2c42223c9d988751aba573c723969327024bc42d796f923b943067ea901f127e68cc10990c11286515ca8583d927d1515e7ea94c70c46405471f8c7b12864b644a0803534660b3c70c901f35fa2d6c5cb8f592d0224fc84f8bad2d92351c65b888f2d56357496b8abf2d2e515c9c697e32aae4f84ad397652b9e412cb49970525e24fcc95e96012ede3a14a788e86a98f25047ea893934660b3c80f893f0426531cc1c894306a665bcb0690f7317e25147a4807b01d22204a8290db26bd58367ea901f127e24e44a183531fe6531c01a82cf2c1a3f5449c9839203e24fc4a183530c2e405471f959f251658fcbd1560d928a021c211950b063257fac1cdafd16b6407ccea9a33172e3d64b40893f213e2eb456a973d271a5f8c96889391c325b246a398392c1a66a44a28cb72bde4c9c9f095a728d23f544a184e906a63fccb6489472c1a2514af3970b203e24fca638035059e4054b8382131c7e3f7c884928b12de4c7c7ea8e3f2f5e02048ba8fcea63f3f2c98f8fa310ea21e4a9b95251e064872884cfd51fe63f7c4a18353127e4424bd190c72b2e02449048fd7021e4b0aa34cd5d203e24fc7078e1328d23a1c9768fb735bd5fde7ea80b12fed53e69db94f8ad93250cc7c8940aa1354247ea5ae1a9ce6b82d7edafd1281632ec6596c920e64fc4ad3929522dd6bf6d7e893f24ee62d44a35277a4ee110c265894309e613028ffcfd512860d6420b91ff1e4651d4980831f29ca43ac20284d126a643cad7edafd1fa947967ea842309a24792c74d6211c7e63a4a7991112a955bbe7ea81bf2ddd5bae7ea82c1329e0814a1c96eaa59b3f5471f9176af93424cbe45799b4425e62ce5c945010a672a8acd1592599471e8ac91c6b5b34564d6c5469a2b251a2cfdd15933f5) (q (ReplayFast.packedGroup 6 0x5b245eb9a97172e4b14b289984b0e3573c66a98709d5f3abc49c85b122f15b264a089432d92188c49c96ef327668cc7f993731c2667ec49f98e926d14dce7ea894132765b2431189390c2e4dcc2118fdf1ffd5b267ea993b010e2504211894334665b244a38e3f316a5bbcb639621362a50bc7f990fd1faa62d44a08ff312865bbcb6396c9128e68cc71f9621362a50bc9b48353327624fc211826304d2099c86397a31f9600c4811843723ca51ea87ed0fd08a60b04b2950fd927e43f4a8881811e3e024cadc5369927e05ec9b4963cad8f68ccb6489471c7e54acb109b14b16b5b244a398b51faa24fc1029a331c7e5b1cd7e893d058264ec4a0842312860d4c274981b0d8a1b3c368957b1276643422b929b220a62a2c0dc943303625041a9947eb0373f54b648d4718f6250c96c981b19725b1c49f909f172e6bf45ad8f5915a65cf4c3b8bad271a5f8caab8e1b27d63f544a19a3335fa24f449c879d1c7e653c3bb84e918f64b64c0d8cb92d8e24fc84f8b9716b63d64569973d30ee2eb49c697e32aae386c160993b010e250421183532d92351c80a9b07127667acd658ccd2bfa5d649b194a3111e52fc9f991911d0e357466a901b1f6a509cc7653eb99ee569c4a38fd51aba250cb63893f213e2e5c5ad8f5915a65cf4c3b8bad271a5f8caab8941231a31ec96c8c6733d65d649f893f32e323334bea8cd51ae235cc9f595cf094a50c4c38d5952095606e7ea993b2d8e021c4a1894106a668ccb64894735fa24f471f970b3036579cc389b15127e115ca1784e92af60b048799015127643bc4a09a331c7e5b244a3993b128643ccd83970b362a50bcc0d893f2dde3fcc17290fd2ef543be49c879d040a57f43bb90ef2c563cfc8a694bf212e6854721829f111e44648ff50f39faa68cc71f96c9128e61c422b894112860b04c0d970b362a50bcc9d8087084633dc8798ff32ca543ce7ea9a332d8e38fcd7e893d2d92251cc3884571282250c1a984e92af60b04c0d893f213e35745ad8b971eb25a045d6993b010e108c8c68c7b25b2319c6a3893915a61e74102973d0eee653c87784c1271a43cc26a84c709a25f8c721893b33d657f4bac8e211d0e5c62b29cfd5127e0814ca7965331fe43c2c9dc94334665b244a39afd16b624f471f8945196e606cc38993b127e2eb4cea84572ab25494274958f2d8e2e5c84f943b1eb265dc49c8ad30f3a5cf49c697e325a266144a095572af64f843bb84c109aa24eccf587812eb24fccd7e893d12721e74b648947346661c4aac8e3f327654946ae970b362a351cd90925b111e6c2aa1dc94128765b244a38945303624fc84f8943346661c4ac784e908ae2eb465b9afd16b65d94aab96c7172e3d64b4097e3271a46b4260939709aa6282a1dd6c9128e68cc4a2987108ae250c274943b03565aa2a1dcfd52d92351c4a29189196e333463d894325b2615c97496c72876251c6ae981b23465812d73d84f2e55468e5cb9afd127a24ec8d1893f213e68cc71f9ae7295e6b62abdc6c52af568ce7ea9a33203e24fc84f9afd16b62e5c7ac9681175a531c49d8b4729a666049c697e3127a468ccf9893928762b54d6c8c672502675496895ef18f64fc44a08943231a5e64d1096932092084cb648d47128e547c04384232c8e3f544a08943127224fc9f98cb92bce41d4160994f05ca58fca178ff3223243c2b23cfc325d23f54d1994c735fa24f449d91a333e624e4a1d901f127e427c56a9ad918ce31ec9f88b5b172e3d64b408bad168e534ccc0938d2fc64a044a08943231a68847e18e3f2d92251c6a399d525a257bcbcc951f2c8e5a4cc579707321a35746668cd525e2444471495cd24e1547e65b93f31aba3f0c9749604ad27250c7ea8941231a68cc80f893f213e6bf45ad8b971eb25a045d694c712762d1ca699981271a5f8c49e91a333e624e4a1d8ad535b2319c9408c7b27e26884bea8fd52c4268cc80f893f213e6bf45ad8b971eb25a045d694c712762d1ca699981271a5f8c49e91a333e624e4a1d8ad535b2319c94099d525a257bc4a0918d18f64fc4bcc83530c561b14b648d47128e38fc9748d5d2c0a021c21196932a3e4934bc6813110de1be4a7e8f84ad273f54d7e893d16b65b24a6399f3346624ec8d189392876407c49f909f15aa6b644a0918d172e3d64b408bad168e534ccc0938d2fc6319c9408c7b27e26884cea92d12bde5e646668d4725d235744a396052d26579c21180871fe6588479392711cfe152c2ab96eb1faa68cc109901f127e431c8bd89410846021c1a983d9079e0f5cc2894172ed24f24a718f1f1e4651a48738cf7059a10c4a5856939a8e4ba44a0893912761b14d19901f127e251c65c93f319aa4bc471496931faa021c7938ce1273263b41e3958b2ed26314a7698cead275a4c3b1958a9c533f544a084231e5e38a4b4983d319c149c6cf9893909d225041a9901f042649c2978cfd51282108c04389391fe65bac49f56939faa351c4a397bd2d26412c9789595257a33dcbb7951f2df167ceb64894733e62514af38d5d35fa2d6c80f99d534662e5c7ac9681127e427c5d694c712762d1ca699981271a5f8c9688c67299e32dc8c48ccd30ae5c2c4a0893d1a8e38fcaab976525d263445698ff32c0a6b9c55f965331762204b55915f28a96346d7e8b5b203e6754d198b971eb2) (ReplayFast.packedGroup 6 0xac472c82dd05de51e4b1d8ccd066a48c470392031faa0b7429a853b12860bbca3c8353348243eca96842d078e428c08b9982a407130423b920312a661bc67b98b127663fd2918d5ed24623c7acc6cfd5128613a4be48945010e0d4cd209505331a5b2405a82c1127e54ac3cf9a8f20c20ac40d58213041e4f2c49d8e4d1e5a0cd470f9855286a58eca15965aaf933f54b6495d912860d4cd209505331a2f5cd4b95e91e6602d45cb82c1175624fcbe4893b29a65a3cac399eb157e2b542749a8f05624f2c19a963b26364582d47c94309d20d4cb10893f2a566a3ccf654d3928663e47ea950512865b245eb9a972bd22eac5cb9a412f9224ecaec8b4729a666049c6960118f62d6c7ac99772e5e5ee4b73971125924b44cc28e0f1c263a1c6a38d5d1faa4634c199a4120ce6c8467b8e951fbe4d6c65b4e6399aa3ed2918c20d037a48c272fce5f1cc6251acc6c93d331a0bac0db80491ca6414a731c94331f2250272fcfd51cbe462466689432d922f5c5d59a97172e5414af492c91c26383c8d695d91d0e2d6c7ac99772e5e4b44cc28e63010e32dc4a0955730ae6904be49765168e534c9cb938d2c024fcc66a97bd1e9a4afe6ae98f91a8e4afa731cfd51cbe579ca829621352e0b0449f952b29ce398c89d8213041a083c8e884573079397e7ea96c917ae6a5ca8282c1128a32e404394e71cc608341078d711cbe351caec8943212666867ea9a972a0a57a45d58b9716b63d64cbb972f235a2d1ca699397271a580463d97b925924b44af7894118ce69049ad918d27e233dc6ae979cb07b13a4c1e99a1090d39362748e4d08a6130272fcfd52a0a0b04d4b8945010e539c1068443041e397cc1e89429cbf3f54a8282c1352e021ca7384431cc6397c89d8163240a083ca5c912f0962435419a8942aa0b250c4a098f91faa351c4a389412a0a56f405a9621352e2e5c160893f2a562eac4a18c7b06a64b64a4d84171eca10c4bdd893d16b64e2cb649573202a3d649e59599285a2f5c7ef893b322648449c7807b1c5e599465b8ccd271a680c8c4972f30ae5e7cbb292e91fe65ddcc1897a32b4657fcbfb932f1e624654440904d27e64ffca548cd524fa1904bde90d7209620f4d439267216e426cb478feb33d63c6456a549bad925764a4d8fd518ce31ecb648bd7352e2e5cade95051282250c4a397c9168e534c975893b2bb26604d01972f2cda2eac9c6893f19ee4b648c695e71a8e02d4b1082c12a560e7c1cd8fcb0732568cb0093f130666884ad38fc91faa0db41b78ec49f93614c8e8821305623dfcaf697d5011a573c825972b08463f247ea82ef05ba351c63d894325b246346339a97172e2d1ca6992eb12766604d01972f2cda2eac9c6960127e260ccad39a21025e0b047bf95ed011a5f54ae7904b2e566bbcaf59278a9373f5416096212b7a251caf3893f2a5654144a08c6718f6250c96c949b23a2084c05a90d12d5a5b245eb9a97172e5f245a394d325d624eccc09a032e5e59b45ad8cf7231a0d4c6a391ad17563fcc2748ccd2dfa58ecad394df066a66fca5c8ad500f65e84d0399eb34924fc4ae7904b2e565b84211968f227e43c2aeccfd5016a06dc1759060a9373f5463d96c917ae6a5c5cb8943128e5f245a394d325d624eccc09a032e5e59b45ad893f19ee46341a98d47016a588416091ad2a562eac22b8d5d09d25bf4260963b2b4e1344a6f8335293666fc9e58ad505625e84d0399eb05ba0bbcd2493f12b9e419cba097752a7e5cacaec841f302942ae85590d09ecb5b247b257c9ad9206acbe44eb3abce588449f97c51d6648d2a82cfd5128669044a0501f9faa084c80f9598a1273f548499504b0df3f544a2836130dd3fd6ae789431a8e3dfc274963b08ee35746b89ab89fbf3f547038e0b041a5662adecfd512822514ade83590846021c05a96c91fbe3f54ade96c912820d644a28423016a0c7c8758ff5037e06f4a309a1a9feb3f544a2831f1e7e108c04380b50582571c7fa9061041a0b74d449229245e3f4c29a802b2882254a7efcfdf2b7e00accdd8945037a4d6c4a159bbab8e0834a309a1a9feb3f5405a82ef20c156f67ea95bd128a250421182c1010e02d47f990f0a65f24f4b648bd7352e2e5c5d5893f20ee58049978ff515aa5c24a158abeab7b3f544a08c6733a65b245eb8bab352e2e5cade938d33763d64caf972f299e32e4ac1913f2c026864d818fb91faa25044a28423016a04bc67b893f2e62351c29e832529425634ce58e3b052e6bc4ace8942ae63569cac18cb9199a4eccae7904b2b2a4fcc66a4fb99faa250463399d32d922f5c5d59a97172e56f49c699bb1eb2657cb9794cf1972560c89f9601360668644a284231d8a00ac05a8cf71f720b7417797312b0632e4c8f8fd512820d5c4a283191c12108c04392472d16553c26594a132aa3a3c4a98e93097d647e6a395a7199a4eccae7904b2b2a4fcc66a5731a7965634b984fb9ad924182c6ecfd5128a0b04c6e558d9faa25142119a97058214f4192958d29415cc667b8d472b4e560c65c8cf7199a4eccc38d3f330e166ee7ea96c933762d6aadecfd52d9256f4cdd8b5aab7b3f544a08945016a0b048d693972b7a3f544a28941063e108c04382c1235a4e5cb9e94d3168e06ac01a84d51d0203dcb9883571f72647aaded4d31fbe2d1c01a95bca58b)))) (q (q (ReplayFast.packedGroup 6 0x24e4797839f128e519c0188e111c1e38346ae90d90582479cb4b90d3098e63ec4a295e52bce51647c390cd02e605bc22b955925f6450ca1a8f8b066a635c2509223287e4254b2e9148aaa72d1c26384d1128a32dcaf295531f5a4624c3b98572e5e5e7cbb290851e9251ccc8488552eea33dcae79ab8a10b397c7ea8943073e00c47089177127208141609a970476421406190e11c8a61e47d158fb9cbe3f54b64917715a6250cb4b8b471f5a00c486c839f23ce31ec96c8c6731f2351c4a38e111c1e383449c888f231a0b04043831931f6391caef97fd2435391e72f8fd519ee5b24d4b808717ae2e5c8bb8ad329d24bacc3b972f1272223c16088751c8e481c82f97752aee5c62842cfd51cbe081416080f705620b9c84258fb9cbe3f54b6491771272436410282c1018621acacc98fb1c494a867ea80311c1e3834a0490d29f073f5486c8f83254153fe72f8fd508465394a7f4f319cbe081470a8f3127fe24f417199dcaf9755c49f94e5f9faa250472f81b72d92588449f952b2f964e7c4a3982322d23f94d9782132122474488889432e6646a2d97cfd512825b2472f81b72f9645a47f29b2f2be945a672f81b722d225029cfc9411cbe4e7c4a157339faa083c1068e5f2e6639dccf14e5f9286250472f931d128d397e49e8e5f1e523cb449f96631d5e40fab31cf291e5a397cb31893b24f6251449e98551d564efac2ac93f2a5624f4c2a8e5f1d5e52b2794d27b128a579c4a0835309d23ca4109820f29726972794cfd524f657948708e5f2cc624f449f893b30aa5b244a2952b2bea52e47949a031faa58cc1609663127624f4908927b128a579c4a08e5f1272588449f8fbf31f263843dd951b1e2a3c3cb4a923d27f64654a1e903eb4073abca5658e1b1c258cc4a098f91a8e357449e893f2cc624ec72f8ad3352e2e5cb648bd720ee2eaccf5927b231a3e24ca38b5b32e253a49759a032e5e4b1449c879f19ee55042d786f524c61cc439c8bc32d1e3f6c63d9711275e691444791b0aa8324fcb648bd72a825a3c4a298e116b66a5c5cb8e5f15a665c4b648bd729d24bacd01972f258a32dcb6593e119ee31ecd1390b72bf1598e4a0835309d2598a93dcc6724f632e44a08353231a2d6c5d59a97172e397c56999712d922f5ca7492eb34065cbc9628c7b2cda63e4a3f8d4733d641dc9f8979ca4f725041a9927b09d2598a93dcfd531c233dc4a0918d2d922f5cd4b8b971cbe2b4ca7492eb32e2680cb978c6720ee4a045ad92c524f62afccf499ff2f3257ac2658d472b4e688485b97271f86573cb82904aabd73f54b649a971cbe250493d893d127e24ecc2a95e70846021cb19835312725884160952b29ca614caf591d104263934c7c84e91efe114c70080bb201255347108e6735c214d41e783d9330647a4a268fcb28f23954751901b2bce397c49c962110ce50d43dc924b2a36537cb5a501b911e3f54d4b89410582108c1a994e5010e24fc72f8939127a1e7c7268e01017640247109ae1079e0f64cc191e9203651347e594271e66458293dce5f127a24fc49d985512820d4c49c962124f64b6c72f8939127e49ec49e893b30aa579c4a0940909963c8472f8eaf12793c8679098af0f723bec72f89390c1624fc49e879f2c4254ac2f6888f30854b6e96d947d1e8e5b3c49f8e5f127224f43cf860b2c662174a5a96212a564d442d88f211e0a66fa96dd62131c2220472f92db127158ce49e96331faa250c4a08f0906a624fcb10952b362a2eacd4b8b971cbe2b4ccb8938d127224f43cf8b5b2d922f5c8d690772c02617c5e18abf0e66182c8dc970903561354b4c90ab128958ceb198cb71eea32e2b19cfd5127e5884a958f09362a58ccbc4894131c22d6cd4b8b971cbe2b4ccb896c917ae53a49759a032e5e4b1449e8cf70582640c55f8eaf1d6644cc81f894522225adc796842329ce64bc81480bf01764384aab93f32a264c8c70d8fc31a8e67a4ae78f4d2bee412ac97cfd5128a108c72f8939127e0c7cc979af0b20724f47ea8e5f127263843059621127e17b444799030c8621d2784c947128263e44a14f75b1c2397c49c9621127e54ac2f68f75111e3abc7848833238e638472f89392c4224fc7828f0724de204caed51c7a07e50d48e388749e13638472f89392c4224fc40588072bb63c2491a579db1c233dcbcc95a734423574b648bd7127e5c3cbce8fc31ae235ccae784a3117e4a5cba05a5dac4224fca959a5d23a16386c708e011c0a24fc80f939aa123588449f952b2bce42448e8539b9faa397c49c80c3127e0b049cd952b2ae6585470f58e19faa397c49c893f0bda030c160939b2c426a5ca9596c9337e638480a9573111e3f7c49d9615206a586477b93bb0426495493693df127a3abc9df8f2d1e0e3c0478f807b231e6044ad953bb9faa397c49c893f05824e6c35593bb30c624f272fce5f128154166ae9504a82f32dc65c8ff7079e505a92ecccd1aba4974bea9505ab9e3a1cd5c57c9928a32dc9f0970f3641397e4a18e5f31f2251a72fcfd51cbe6a5cbe489450a7614d429e808719722eac5cb95052bd24b24b6495d916b63d64cbb8bd72e5e4b44cc2894306a6690463d80b5058213a4cc68ad532e24e34b009a1f1c3658eca8296c92bb22f5cbe48cb91286397c4a2853d1a8e383c7098e87041a083c84999a0ac77) (q (ReplayFast.packedGroup 6 0x223ca748d47301a4baccb896812ae25cbc94093f91c9e030c7af95c71fbe454ccf581bf073a6144263968f1fa60c64a7f950133fe52e411b9a21280a3fdc1e98e872e1e33846ae8e629c9f3f5472f8c6733a65b245eb9a1b352e2e5c8bb8ad329d24bacb40972f040a588449c8f83111e6034cb8957127f24a045ad8d47199a2eb48d68cf71c9e559cad395df21862d1ccde99ff34425f54ae7904b216e624ad0dcfd51cbe3e0cb6491771272686caef80c31c9d686eb108fd51cbe5b24d4b82050582686c4a382b10486518c49e9177127254ac9429b152ab255e4a1a903f0b626662d0dcfd51cbe6a5c04382050582463c1218e5f1faa5b241608f83040a45dc15889392bbe030c7274f83ac423e0c2748942a2a73f5472f82c1352e0814cca80c32b8e3cfc15881bf22a610ac7ef9a1aaa133f5404395091c1d3d267ea8e5f128a579c4a096c9352e081416084cb1e925fa429c853308ca6144b6e916d1d4a0ac27a4cfd51282132c0408f49128a6b8c7e596bb219d3e0e4a08fd51cbe333463d89432d926a5c5cb820505822f5c8bb893915a6223ca7492eb1f06105c214841f08464b5c67b8945196e577cc51918928c60b64173997132fa61dcc2b972f25ce5e7c9d952e7ab9e4b9ca9f92be9f0735747c191111cbe3f54b649a97010e25148c48cb700f602045cb917715a653a49758ccd18f6250c86c8bd731f2251c6a38e8725b2615c7d68fd51cbe5adc04389451e9224e444795db0bda513cd5795592af25f1439b94351d9246da7d6d6812e5e5e7c7d697cb364144467ea8e5f1f063574b6491771272223c5698943231a4364d4b8b97040a0b045eb98f9128e351c88890c72bda518c15899712cda55c412995db27fa093c22b94df288559b672f8fd5128631ec7c192d9199a463463396c917ae6a5c5cb917715a653a497582c121b23574c7c89471a8e444486395ed28c665c4c3b972f2cda4b7c10282b11ec22d6c49e8939235a4fc4d1097d5282e385c70a839906663a049cc94751d0e54147d08b471f6a33dcbd08cd510d63d8cb9f9298a82f3f5472f894318f63e0c96c8ccd231a319cb648bd7352e2e5c8bb8ad329d24bac16090d91aba63e44a38d472222431caf6946332e261dcb97966d25be4fc4d1097d525d2081411d82371272223ca0b845723925734aed8bad1e463f5472f894318f64b64666918d18ce5b245eb9a97172e45dc56994e925d665c4c3b972f2cda4b7cc7c8d4734425f5497482050582427c70990f51d0e67ac95f968f216e6c72791cf2320ce3f5472f84532d92081416082b11ec2518c86c8cf71c32571c42a959912763d1ca0299cd011e100c89591f31e624d62833d0672b9e695c825853b2e55505e72f8fd51286463463d8c672d922f5cd4b8b9722ee2b4ca7492eb0582518ccb898772e5e59b49f89a212faa4b6466692df040a0ac417382d931f2351c26084d1282e384c0bd8e5d1d0e54149f2848719ee152c19a90fb1dd65f241dd8ea8a82f3f5472f8943231a31ec63396c917ae6a5c5cb917715a653a497582c128c665c4c3b972f2cda4fc4d1092d9199a4b7cc7c8d47128e24e4447820527323c8cd2b90671f6a33dc66a95c71fbe4fcc0df8cb7282e673478f4fad9faa65c47d695cb245a2d1ad2bce5f1faa5b2410282c105620b9c7b09463127a45dcb7c9a572b2e5ff4a5a55ed9faa397cb649a97040a0b0411d8237128631ec96c8c6731f2351c5cb917715a653a49758939111e46346668bd72bbe030c05f80bb10ea33dcaf684c1281213545a38fad30ee5cbcb3692df2462397c6a38ccd18f6250c70b8e1506664e64a8298d7276650ccbcf9523196e204465c5231a4624e6474c8e5f1faa030c67b894318f64b646668c6717ae6a5c5cb917715a653a49758b471f5a61dcb97966d25be569c05f80bb2bda060c0c0907721c24fc4a0b9a212faa61c274cce99066a6b2c8704e999cbe3f54b649a97040a0b0411b80bf017657b4c6b8e99128608ec9188f23273263e46a380c319ee31ec96c8ccd231a319c5eb8b9722ee2b4ca7492eb098213545a38fad30ee5cbcb3692df2b4e13442408557292a6a9c7ea8e5f17ae6a5c5cb917715a653a49758b471f5a61dcb978205058208ec11b894331f2351c63d8e0b282e3e1cbcf92f727661514ae791c320966314aca83c719aa499c9f982552ae16a9ed6590e0a4633f5472f80bf017657b40bd92311cba6a9a863cfd51cbe250c63d92d918ce6a5c5cb917715a653a49758bd704ce431c74383331d022d1c7d698772e5e59b4ab080c3017e02ec67b95ed20ce6694c2755619cbe3f546338bd7352e2e5c8bb8ad329d24bac8638e81168e3eb4c3b972f2cda099c10282c128c60ac483b8241047a4fc42419561304e688492e8e890966571c67b51119faa397c4a18c7b25b2319cd4b820505824444af394392b66251465c98dd1d0e09a486393e9063e43aca9098011c1a397c7ea8b47352e2e5c8bb8ad329d24bac6668c7b1286427c5eb80c319ee036c0728ae9157e520c7d79aed25665f8cbdc98ca9c1b454c1584e0f9faa397c10282c1352e675cb4d4f839cbe3f544a18f830062383c7068d5d2d926a5c5cb917715a653a49758939111e333463d820505822f5cc7c9467128e351c96c969721a663ecaa98e5f1faa250cb6498f91f064a848f1901d22ee) (ReplayFast.packedGroup 5 0x250c4a0918d18f65b245eb9a97172e0b04b10948f16b63d649668ad32e7a61dcb97947f20ee5ee463393f1344232dc9f98fc332fa5e64ae78f4d2e566aac82558d7b1ae397c7ea8e0b1a8e31ecb648bd7352e2e5c1609621291e2d6c7ac92cd15a65cf4c3b972f28fe41dcbdc894312824634cbe8c6727e25e641a9831930a2454c67b95a71e5a68845a397a1127624e449e9a8d235a13a422983352ff6653466697d52b9e412c95a973f2d9e43e4bec8fa107325c8ac6bce5f1c16351ca3f893b128625041a984e908a60cd4bfd994d1aba635c7ea8e5f18f65b245eb9a97172e0b04b10948f16b63d649668ad32e7a61dcb97947f20ee5ee44a18941231a65f463393f12f32688465b93f31f864ba44a28939199a6c848c48cd51ae66894bde88bf2fb2688cd914e0b9faa397c7058e05128658844a08353351a08141609a9709965daca8499d722da3d241cf969aafb33f5472f96c9352e58849668ad30582523c5ad947f168e5e8449e8b97235a2f5cbec547f928625041a9947eafb35cfcbec8f3b157d58867ea8e5f2c422514b858f832d926a5c10282c132e2030cab982b126d60b9cc06887b264225041ac96e51282579c6a398f91285579e7ea8e5f2c422514af3956b2d9265c4aeb9a9722ee2b4c10280c31ebe658c5eb8b9729d24bac7d5965120ee57bc65b8f832ae660346339a1927c22504b85887b10fe0b0415882e71ec224f49b58d5d128610ac9f99b21361654fc92d84d130a64722b72c94709965b949a1918f00f6566418d8f6caad73f5472f9621128a5b24cb895d7352e45dc569820501863d7ccb18bd7172e53a49758fab2ca241dcaf78cb71f0655ccc068c6734324f844a083592e1621ec440932105820ac47b0893d1272102cab58fd51cbe25041ac82050582030c15882e726d66a5c26596e52686463c03d95991cde3db2ab5c9471a8e35749f9956b364235c46b996f9094a128c2d794f927013db67b68942b01b397c7ea96c922ee223c49c5971b2e23f5472f96c922ee24e4b1089452e163e0c102888f301965c672f8fd52d9245dc49c888f1cbe3f54b64917715a665c472f8fd52c422514b64917712723e0c633894133a62f5cd4b8b9715a653a497598772e5e533c65b955727c25c2c4378621298a33dcbb295cf361e62bc8275b0f9faa397cb1089452d9245dc5eb9a97172e2b4ca7492eb30ee5cbc65b95572eca319c4a099d3299e4f8467b95cf1e9a250c8c68c7b2c422514b649a97172e2f5c6ae904f361e4344d735621928625047ea8e5f231a58846669a1b175a5b24d4b80871f06427c5cb820505822f5c63399d322ee0d4c49c8ad32a12))) (q (ReplayFast.packedGroup 3 0x569c2118205332a24e444798d72a9a0b9c16c8f6134422d1cbd0893b127a6a348d690e124223334bea95cf209613a495a973f2a56090cb6799bf22f6537ca3c8fa12816504a7efce5f1faa25047c484232d92250c1a9950905826a5c1029995010e635caa682e705b23f7c8a98f3f2b3267341dd8ea7098e0e74271985128f65c6ca728f8d1cb269527c4cfd51cbe5b24d4b9621259a24e444782c1040a635caa68f61128625048c68c7b17ae2e5ca478b5b1eb22b4cb9e98772e5e51fc83b97b918ce4fc4d10997d2f3224f47c49947128a32dc8c493f31f865cac67b95733616333466a97bd1e9a4afab95cfd51cbe) (q (ReplayFast.packedGroup 1 0x3f54b6489432c4225041a98f892a12351c63d8bd7352e2e5c160948f16b63d649668ad32e7a61dcb97947f20ee5ee48c6997d18ce4fc4bcc8fdf19ee) (ReplayFast.packedGroup 0 0x9431282397cc7c89469cbf250c4a083531cbe06f4c884e5f9cbe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x44008805000000000000000000004000880004000000820000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x44008805000000000000000000004000880004000000820000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x44008805000000000000000000004000880004000000820000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 59, 86, 103, 107, 122, 204, 206, 215, 219, 230, 234] 0x44008805000000000000000000004000880004000000820000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 43 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
