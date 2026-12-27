import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1f23646a859)) (.fork (leaf 0x1d21c434867) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1ee35c5b897)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1f63cc59873)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x145e84506))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xe0dba372)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x1f23a4728c9)) (.fork (leaf 0xfe1dc39857) (leaf 0x13d84a))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x11f88e)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x18620c21803)) (.fork (leaf 0x1b22e44c889) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xfbdf025c)) (leaf 0x1da334658c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ca31452865)) (.fork (leaf 0xde1ac3382f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xb5563234)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1a626c49883) (leaf 0x148860))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0xecdd2254)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1021f43a85d) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xd4da2246)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1622bc1882f)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x106e06262)) (leaf 0x1ba35469895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 13 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 21 5 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 1 4 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(inc h 17 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 10 4 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 24 6 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e639c728e3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11762726c))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1da3ac668cb)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x15e27c4780f) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xe65c5388)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1d638c5586b)) (.fork (leaf 0xfa1ec3985b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xd216424809) (leaf 0xcd593242)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x4207c0e81b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xe619431823) (leaf 0x1308b0)) (leaf 0x1c234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x126645274))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x11d80a)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x5702e)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xf45e1258)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1121ef)) (.fork (leaf 0x14624c41803) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xdbdb035e)) (leaf 0x1722dc53837))) (.fork (.fork (.fork (leaf 0x101133) (leaf 0xda1ac32863)) (.fork (leaf 0x1422744c821) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x10ce12266)) (leaf 0x1ee3646b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 15 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 8 3 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 19 4 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 12 4 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 0 (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 26 4 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1fa3746689d)) (.fork (leaf 0x1d21a432849) (leaf 0x114621440))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1de3ac578ab)) (leaf 0x1ce2bc538a3))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x19a2b44888d) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xe3dc024e)) (leaf 0x17e2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1ee1dc33857) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x120890)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17627c4d893) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xfedf625e)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1de3a473867)) (.fork (leaf 0x1de1bc2782f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xb956b236)) (leaf 0x15a2ac5288d))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1aa2744c895) (leaf 0x159eac292))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xf05d9256)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1e23bc758af)) (.fork (leaf 0x2022043f87d) (leaf 0x13d673282))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xd85a9248)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0xa213c2684b)) (.fork (leaf 0x1c22844f89d) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x109e0c264)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 14 6 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 22 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 2 5 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 18 3 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(inc h 11 4 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 25 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1d639c718c3)) (.fork (leaf 0xe21b43282d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xb155b2b4)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x16228448889) (leaf 0x15069928c))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1298a2)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xf61cc2d83b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xd159b244)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xda19416825)) (.fork (leaf 0x14227c4b81f) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x103e00260)) (leaf 0x1ae35469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1e61cc29833) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x11e88c)) (leaf 0x1de2c4578a7))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x610a212422843084)) (.fork (leaf 0x13225c4a889) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xf85e925a)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1f63dc79873)) (.fork (leaf 0x1922a444809) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xdedb624c)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1ba3344e88d)) (.fork (leaf 0x15629c51883) (leaf 0x2b3))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x134838)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(prev h 0 3 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 9 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 23 7 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 20 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 13 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1d21c434865) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x17e2dc578a7)) (leaf 0x16e2bc548a7))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x19a2744688b) (leaf 0x1448d8))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xe2dbe24e)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1f63bc768eb)) (.fork (leaf 0xee1cc2b837) (leaf 0x13065927a))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xc758730c)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x19222424809)) (.fork (leaf 0x17627c4e89b) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xfcdf23e2)) (leaf 0x1da3346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xfe1bc3384f) (leaf 0x1398c2))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x11b806)) (leaf 0x1d62bc5588b))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f63cc7587b)) (.fork (leaf 0x16a2744a893) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xee5d53a8)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13be70280))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xd65a5348)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x20230440841)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x1328b4)) (leaf 0x3d06e0d81aa3104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 14 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 6 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(prev h 21 7 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 17 6 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(prev h 10 7 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1d6394718a3)) (.fork (leaf 0xda1ac3284d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1de3ac738e3)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1a224447889) (leaf 0x14685c))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xe75c738c)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xfe1ec3583b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xcf597242)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x13e26c0f81b)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x150870))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x102dfe260)) (leaf 0x1a233448851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1e61dc39863) (leaf 0x128649276))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xc05792f0)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x6d05a)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x10c15d) (leaf 0x12d82a)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ee3d479873)) (.fork (leaf 0x15224444809) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xdcdb2362)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x2023e440879)) (.fork (leaf 0x1822844e821) (leaf 0x1578fe))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x10de14266)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 15 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 8 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 23 5 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 4 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 5 (by decide)),(pinD h 20 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 12 6 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 26 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x2023846c8d1)) (.fork (leaf 0x1d61bc35863) (leaf 0x115623444))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ee3cc5b8b3)) (leaf 0x1ce2dc53827))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x13e2444788b) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x128820)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1f63bc758cb)) (.fork (leaf 0x1021e43b859) (leaf 0x133e604be))) (.fork (.fork (leaf 0xb212422809) (leaf 0xcb58f240)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x10f19b) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xffdf825e)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1021c43786d) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xbc5712e0)) (leaf 0x1da2c45682d))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x7)) (.fork (leaf 0x1aa2d44a815) (leaf 0x14a864))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xf25dd256)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1fe3bc758af)) (.fork (leaf 0x2022043c861) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x12581a)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xf61cc2d853)) (.fork (leaf 0x1822844f891) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x10ae0e264)) (leaf 0x1be3646b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 7 6 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 22 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(prev h 3 4 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 18 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(inc h 25 7 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e63ac718c3)) (.fork (leaf 0xe21bc3384f) (leaf 0x138840))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xb355f2bc)) (leaf 0x15e2b45582b))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x16625449883) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x102159) (leaf 0xeadce252)) (leaf 0x17e2dc5783f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x1408d0))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xd2d9e33a)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x620bc1682b)) (.fork (leaf 0x1be27c4b88f) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x105603262)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1f23a4738a9)) (.fork (leaf 0x2e83d03e0780ea1c82a034) (leaf 0x12c651278))) (.fork (.fork (leaf 0x107145) (leaf 0xc3d802fe)) (leaf 0x15e2ac5382f))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1722644a889) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x12e8ac)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ee3cc59873)) (.fork (leaf 0x19623c45883) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xdfdb836e)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1ba3544e895)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x2bb))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x110619430)) (leaf 0x1c23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(prev h 0 7 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(inc h 16 6 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(prev h 9 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 24 3 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 58 [57, 60, 62, 42, 26, 122] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(prev h 5 5 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 13 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 27 4 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1d21a433849) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x17a2d4568a5)) (leaf 0x1ca2d452825))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1e634c59873)) (.fork (leaf 0x19a2444688b) (leaf 0x146685508))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x12789e)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1111e9)) (.fork (leaf 0xee1cc33857) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xc6d8623e)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1322240c809)) (.fork (leaf 0x13e2744d893) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x10aa13) (leaf 0xfc5f13e0)) (leaf 0x19a32c6284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xde1ac2782f) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xb6565234)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x16a2644a893) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0xeddd4254)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1021f42e83d) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xd5da4246)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xf61cc1d833)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x153876))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x10760740c)) (leaf 0x1ba3646a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(bitC h 51 1 2 (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 6 4 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 21 6 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 1 6 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 17 5 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(inc h 10 6 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 24 7 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1e63ac728e3)) (.fork (leaf 0xe21b43582d) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ea3cc6a8d3)) (leaf 0x1722a452889))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x14224447889) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xe6dc638a)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1f63ac6586b)) (.fork (leaf 0xfe1ec3985b) (leaf 0x13666527e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xce595242)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x1025fd260)) (leaf 0x1e234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1e61ec3a873) (leaf 0x13b846))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xbf57723a)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x6704e)) (.fork (leaf 0x1ae27c4b893) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x10215d) (leaf 0xf55e3258)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x2023c4768e9)) (.fork (leaf 0x18628c41803) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xdc5b1360)) (leaf 0x16e2cc53837))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xde1ac33863)) (.fork (leaf 0x1c22844e891) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x10d613266)) (leaf 0x1ee35c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 15 5 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 8 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 23 4 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 4 3 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(bitC h 45 0 0 (by decide)),(inc h 19 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 12 5 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(inc h 26 5 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1d61bc3686b) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1722dc5a8b3)) (leaf 0x1ce2dc578a7))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1f23d4798d5)) (.fork (leaf 0x19a2744680d) (leaf 0x14968b514))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xe45c124e)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xb212423809) (leaf 0xca58d240)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0xde13c1780f)) (.fork (leaf 0x17627c4d81b) (leaf 0x14e86c))) (.fork (.fork (leaf 0xce19431843) (leaf 0xff5f725e)) (leaf 0x3b0680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1d239c638a7)) (.fork (leaf 0x108a0f) (leaf 0x13a844))) (.fork (.fork (leaf 0x10b13f) (leaf 0xba56d236)) (leaf 0x1622b45282d))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xf15db256)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1de3ac738af)) (.fork (leaf 0x2022043f861) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xde13c25847) (leaf 0xd95ab248)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xbe16c2784b)) (.fork (leaf 0x1822844f899) (leaf 0x15587a))) (.fork (.fork (leaf 0xde1a433827) (leaf 0x10a60d264)) (leaf 0x3d06e0d81aa34862094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 14 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 7 4 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 22 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(inc h 2 7 (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 18 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(inc h 11 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 25 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e639c718c3)) (.fork (leaf 0xda1942682d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xb255d2b8)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1a22c448889) (leaf 0x14785e))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xe9dcc252)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xf61ac2d83b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xd1d9c336)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xde19c17827)) (.fork (leaf 0x1be27c4d897) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x131832)) (leaf 0x1e635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1e23a473869)) (.fork (leaf 0xf21d439865) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x103145) (leaf 0xc357f23c)) (leaf 0x17e2c45782f))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x640a813024043084)) (.fork (leaf 0x1722644b889) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xf95eb25a)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ee3cc71873)) (.fork (leaf 0x13623445883) (leaf 0x144681286))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xdf5b736c)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x16a2a4528a3) (leaf 0x2b7))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x10fe18268)) (leaf 0x1c23646a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 0 5 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 16 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 9 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(inc h 5 4 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 20 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 13 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 13] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 27 3 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ba3546685d)) (.fork (leaf 0xf21a432829) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1ee39c5b8a7)) (leaf 0x1ce2dc548a7))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15a2744888d) (leaf 0x148689510))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xe35bf24e)) (leaf 0x17a2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1f63b4758ab)) (.fork (leaf 0xfe1dc33837) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xc8589310)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x13a2340e80d)) (.fork (leaf 0x1762744d893) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1021842e821) (leaf 0x12f8ae)) (leaf 0x1da3746688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1de1bc3384f) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xb8569236)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x110a1f)) (.fork (leaf 0x1aa2d44a893) (leaf 0x149862))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x12b826)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1021fc3783f) (leaf 0x141852))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x124898)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xde19c27847)) (.fork (leaf 0x14227c4e891) (leaf 0x154878))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x10960b264)) (leaf 0x3d06c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 14 5 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(prev h 6 7 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 2 3 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 25 4 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e6394718a3)) (.fork (leaf 0xfa1b43582d) (leaf 0x1378be))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f63cc758e3)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x16224446889) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xe7dc838e)) (leaf 0x17a2d44e83d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xf61cc3585b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x122894)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1422741081d)) (.fork (leaf 0x14227c4d897) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x1035ff260)) (leaf 0x1e635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1d239c728a9)) (.fork (leaf 0x1e61cc31853) (leaf 0x12964b276))) (.fork (.fork (leaf 0xca13422843) (leaf 0xc157b2f4)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x73066)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xf75e725a)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f63dc798e3)) (.fork (leaf 0x15226444809) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xdd5b3364)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x2023fc4087f)) (.fork (leaf 0x14e29451883) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x10e615266)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 15 7 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 23 6 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 4 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(filled h 50 (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 20 3 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 12 7 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 26 7 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1d61bc3584b) (leaf 0x1368bc))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1da394668c5)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x15e27c4888f) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xe5dc4250)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1d638c658ab)) (.fork (leaf 0x1021e43a859) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xb214424809) (leaf 0x121812)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ba2744d895) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xd619431823) (leaf 0x1005f93f0)) (leaf 0x1e2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1021c437831) (leaf 0x125643484))) (.fork (.fork (leaf 0x1021041f821) (leaf 0xbd5732e4)) (leaf 0x1da2f45682d))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x4f01e)) (.fork (leaf 0x16e27c4c897) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x12c8a8)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1de39c5786f)) (.fork (leaf 0x14622c41803) (leaf 0x142854))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xdb5af24a)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x20238440861)) (.fork (leaf 0x1822844e899) (leaf 0x185703604))) (.fork (.fork (leaf 0xee19c31827) (leaf 0x133836)) (leaf 0x1b235c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 15 3 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 22 7 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(prev h 3 6 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(inc h 12 3 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1e63ac71863)) (.fork (leaf 0xfe1bc35867) (leaf 0x11de34270))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xb4561234)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x112a23)) (.fork (leaf 0x13625c49883) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x12a824)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x104a07) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x123896)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x7e0ec1782b)) (.fork (leaf 0x17e27c4b81f) (leaf 0x152874))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x105e04406)) (leaf 0x1b2354698c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1d239c64869)) (.fork (leaf 0xf21dc39857) (leaf 0x12d653278))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xc4d82302)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x12620c09803)) (.fork (leaf 0x1722844c889) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xfb5ef25c)) (leaf 0x1d63346584b)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1f63cc698b3)) (.fork (leaf 0x19626c45883) (leaf 0x145683504))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xe05b9370)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x2bf))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x110e1a432)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 1 2 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(prev h 24 4 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 5 7 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 21 4 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 13 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 27 5 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1b23544c859)) (.fork (leaf 0x1d21e434867) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x14227c4e89b)) (leaf 0x16a2b452825))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1e638c69873)) (.fork (leaf 0x13a2444688b) (leaf 0x146685286))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x12781e)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0xfe1dc39837) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xc658523e)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x12222408809)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xfbdf03de)) (leaf 0x19a32c6288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xfe1bc3584f) (leaf 0x11f637270))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xb5d64234)) (leaf 0x1d62bc558a3))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1488e0))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0xed5d3254)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1021f43685d) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xd55a3246)) (leaf 0x17a2d4598a5))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x107607262)) (leaf 0x1aa34c62895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 6 3 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 21 5 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 1 5 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(inc h 17 4 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(inc h 10 5 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 24 7 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ce394718a3)) (.fork (leaf 0xe21b435865) (leaf 0x11762744c))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1b235c6a8d3)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x12223c46889) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xe6dc6250)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1f63ac658ab)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xcdd94242)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xba16c0e81b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x101dfc260)) (leaf 0x1c234466851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1e61dc3a873) (leaf 0x126e46274))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x11d88a)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x5a034)) (.fork (leaf 0x16e27c4b893) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0xf4de2258)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x2023c4778e9)) (.fork (leaf 0x18624c41803) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xdc5b124a)) (leaf 0x1ee2e45b837))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0xea1cc32863)) (.fork (leaf 0x1822844e891) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x10ce12422)) (leaf 0x1b235c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 15 5 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 8 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 23 3 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(inc h 19 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 12 5 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(prev h 26 4 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1d21a432829) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1f63ac5d8ab)) (leaf 0x1ce2dc538a3))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x19a2b44e88d) (leaf 0x14968b288))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xe3dc037e)) (leaf 0x17e2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1ee1dc33837) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xa212423809) (leaf 0xc9d8c240)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0xbe13c0f80f)) (.fork (leaf 0x17627c4d88b) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xfedf63ea)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1ee3a473867)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x12363f272))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0xb9d6c236)) (leaf 0x1622b45288d))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1aa2d44c895) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xf0dda256)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x2022043f879) (leaf 0x13de74282))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xd8daa248)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xba16c2684b)) (.fork (leaf 0x14227c4e821) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x109e0c416)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(prev h 14 6 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 7 3 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 22 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(inc h 2 6 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 18 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 11 5 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(prev h 25 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1d639c718a3)) (.fork (leaf 0xfa1b43282d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xb1d5c2b6)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1a228448889) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xe95cb252)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1f61ec3985b) (leaf 0x13866927e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xd1d9c244)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x15a29416825)) (.fork (leaf 0x13e26c4b88f) (leaf 0x151872))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x103e003fe)) (leaf 0x1e6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13c848))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xc2d7e23c)) (leaf 0x1622bc5382f))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x2402803004003004)) (.fork (leaf 0x1422644b889) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xf8dea25a)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x11e23445883) (leaf 0x1438d6))) (.fork (.fork (leaf 0xe214427849) (leaf 0xdf5b724c)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1da3345688d)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x2b5))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1348b8)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(prev h 0 4 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 16 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 9 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(prev h 23 7 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(inc h 5 3 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 20 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 13 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 13] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ba3546689d)) (.fork (leaf 0xf21a432849) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1de39c578a7)) (leaf 0x1ce2bc548a7))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x19a2b44688b) (leaf 0x148689288))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xe2dbe37a)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1f63b4758cb)) (.fork (leaf 0xfe1dc33857) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xc7d8830e)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x7a0b40e80d)) (.fork (leaf 0x13e2744d81b) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x12f82e)) (leaf 0x19a3144684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xde19c2782f) (leaf 0x12163b272))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xb7d68236)) (leaf 0x1d62bc5582b))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x1aa2744a893) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xeedd63aa)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1da394668ad)) (.fork (leaf 0x1021fc3785f) (leaf 0x13be704de))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x124818)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xbe15c27847)) (.fork (leaf 0x14227c4e899) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x108e0a264)) (leaf 0x3d06e0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 14 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(prev h 6 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 2 2 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 17 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 25 3 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1e6394718c3)) (.fork (leaf 0xda1ac3282d) (leaf 0x13783e))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ee3cc738e3)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1f23dc798b7)) (.fork (leaf 0x14224446889) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xe7dc8250)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x13766727e))) (.fork (.fork (leaf 0xb613425843) (leaf 0x122814)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xf616c1d81b)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1508f0))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x102dfe3fa)) (leaf 0x1ae354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1d239c728c9)) (.fork (leaf 0x1e61ec39853) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xca12422843) (leaf 0xc0d7a2f2)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x72064)) (.fork (leaf 0x16e27c4b817) (leaf 0x14b866))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x12d8aa)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f63d479873)) (.fork (leaf 0x19224444809) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xdd5b324a)) (leaf 0x1ee2dc53897))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x2023f44087d)) (.fork (leaf 0x1c22844e821) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x10de14426)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 15 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 23 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(prev h 4 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 12 7 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 26 6 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x2023846c8a1)) (.fork (leaf 0x1d61ec3786b) (leaf 0x13683c))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ba354668c5)) (leaf 0x15229c52889))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x15e2444788b) (leaf 0x1458da))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1288a0)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1021e43a869) (leaf 0x13466127c))) (.fork (.fork (leaf 0xd212422809) (leaf 0xcbd9031e)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0xbe15c0f817)) (.fork (leaf 0x1422744d895) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xd619431843) (leaf 0xffdf83ee)) (leaf 0x1c2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1021c437869) (leaf 0x125643274))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xbcd722e2)) (leaf 0x1da2b45282d))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x87)) (.fork (leaf 0x13e2644b893) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x12c828)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1de3ac5786f)) (.fork (leaf 0x12622c41803) (leaf 0x13f677282))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x12589a)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1b235c2c857)) (.fork (leaf 0x1c22844f891) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xde19c31847) (leaf 0x10ae0e41a)) (leaf 0x1ee3646b8c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 7 7 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 22 6 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(prev h 3 5 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(prev h 25 7 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1e63ac718a3)) (.fork (leaf 0xe21bc2782f) (leaf 0x1388c0))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x11a804)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1a625449883) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x109159) (leaf 0xeb5cf252)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1e23b4758ad)) (.fork (leaf 0x102a03) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x123816)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x7a0ec1682b)) (.fork (leaf 0x13e25c4781f) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xd219422825) (leaf 0x105e04262)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1f23a473869)) (.fork (leaf 0x102175) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xc4581300)) (leaf 0x17e2bc5582f))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x11620c05803)) (.fork (leaf 0x1b22644a889) (leaf 0x14c868))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xfadee25c)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1f63cc71873)) (.fork (leaf 0x15626c45883) (leaf 0x145683286))) (.fork (.fork (leaf 0xe214427811) (leaf 0xe05b924c)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1ea3545a895)) (.fork (leaf 0x16a2b4548a5) (leaf 0x2bd))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x110e1a268)) (leaf 0x1f23646a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(inc h 16 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 5 6 (by decide))⟩,(up h 87 [85, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 21 3 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 13 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 27 5 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1c23746a89d)) (.fork (leaf 0x1d21a433829) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1ea3945a8a5)) (leaf 0x15e2a4538a3))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x15a2744688b) (leaf 0x144858))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xe25bd24e)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1de3b4758e3)) (.fork (leaf 0xee1cc33837) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xc758723e)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x15222414809)) (.fork (leaf 0x13e2744d88b) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xfcdf225c)) (leaf 0x1ba3346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1de1bc3584f) (leaf 0x139842))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xb6d66234)) (leaf 0x1d62ec578ab))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1aa2644a893) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xee5d5254)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1da3ac668ad)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xd5da4346)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1722dc1c837)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1538f6))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x132834)) (leaf 0x1b235462895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 14 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 6 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 21 7 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 1 7 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 17 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(prev h 10 6 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1d6394718c3)) (.fork (leaf 0xfa1b435865) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ee3cc6b8d3)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ea3545a875)) (.fork (leaf 0x16224447889) (leaf 0x14d693524))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xe75c7250)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1f63ac5586b)) (.fork (leaf 0xfe1ec3983b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xced96242)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x1025fd3f8)) (leaf 0x1e234466851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1e61d439833) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xbfd782ee)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x6a054)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x10615d) (leaf 0xf5de4258)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x2023c4748d1)) (.fork (leaf 0x13224444809) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xdcdb224a)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x2023c440871)) (.fork (leaf 0x14227448821) (leaf 0x15787e))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x10d613424)) (leaf 0x1ae31c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 15 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 8 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 23 4 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 4 4 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(inc h 19 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 12 6 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 26 5 (by decide))⟩,(up h 107 [99, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1d61b43582b) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1ea3cc5a8b3)) (leaf 0x16e2bc53827))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x19a2b44680d) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xe45c1380)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1de3ac7186b)) (.fork (leaf 0x106a0b) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xa212422809) (leaf 0xcad8e240)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x13a2540e815)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xce19431823) (leaf 0xff5f73ec)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1ee39c53867)) (.fork (leaf 0x10c16f) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x10ca17) (leaf 0xbbd702de)) (leaf 0x17a2c45682d))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x85)) (.fork (leaf 0x16a2744a815) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xf1ddc256)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1de3ac7386f)) (.fork (leaf 0x2022043f841) (leaf 0x13e675282))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xd9dac248)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xbe16c2b853)) (.fork (leaf 0x1c22844f899) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x10a60d418)) (leaf 0x1ee37c6c8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(prev h 14 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 7 5 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 22 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(prev h 3 3 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 18 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(inc h 11 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(prev h 25 6 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1e639c718a3)) (.fork (leaf 0xe21bc3584f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xb2d5e2ba)) (leaf 0x1d62bc568ab))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x12e25449883) (leaf 0x1478de))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xea5cd252)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1f61ec3583b) (leaf 0x140850))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xd259d338)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xee19c1b827)) (.fork (leaf 0x13e26c4b81f) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xea1a432845) (leaf 0x1318b2)) (leaf 0x1e635469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1f23a4738c9)) (.fork (leaf 0xfa1d439865) (leaf 0x12be50278))) (.fork (.fork (leaf 0x105145) (leaf 0xc357f2fc)) (leaf 0x1de2c45782f))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1b22644b889) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x12e82c)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ee3cc69873)) (.fork (leaf 0x13623c45883) (leaf 0x144e82286))) (.fork (.fork (leaf 0xc214427811) (leaf 0xdfdb824c)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0xf60f41d833) (leaf 0x17a2d44e895)) (.fork (leaf 0x16a2b4528a3) (leaf 0x2b9))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x110619268)) (leaf 0x1c23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 0 6 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(inc h 16 5 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 9 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 105 [106, 121, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(prev h 5 4 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 13 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 61] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 27 4 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1d21e434865) (leaf 0x11462126a))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1622bc568ab)) (leaf 0x16e2bc538a3))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x19a2744888d) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xe35bf37c)) (leaf 0x1f62f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1f63b47586b)) (.fork (leaf 0xee19c2b837) (leaf 0x13e84c))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x120810)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0xda1341680d)) (.fork (leaf 0x1762744d88b) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xfe5f525e)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1de3a4738c7)) (.fork (leaf 0xfe1bc2782f) (leaf 0x12263d272))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xb8d6a236)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16a2744c895) (leaf 0x1498e2))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x12b8a6)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1e23bc758e7)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1418d2))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xd7da8248)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0xee19c2b847)) (.fork (leaf 0x1822844f89d) (leaf 0x1548f8))) (.fork (.fork (leaf 0xde1a433863) (leaf 0x10960b414)) (leaf 0x3d06e0d81aa3484a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 14 5 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 22 3 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 2 4 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 11 3 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(prev h 25 4 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1e63ac738e3)) (.fork (leaf 0xda1ac2682d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xb0d5a2b2)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1a224446889) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x129822)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0xf61cc3583b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xd0d9a244)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x14227c1081f)) (.fork (leaf 0x14227c4b88f) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x1035ff3fc)) (leaf 0x1ae35469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1d239c72869)) (.fork (leaf 0x1e61cc31833) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xca13424845) (leaf 0x11e80c)) (leaf 0x17e2c4578ab))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x2102202402803004)) (.fork (leaf 0x110197) (leaf 0x160eba296))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xf7de825a)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1f63dc798d3)) (.fork (leaf 0x19226444809) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x12681c)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x17a2b44e88d)) (.fork (leaf 0x15629451883) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x10e615428)) (leaf 0x1f23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(prev h 0 2 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 9 3 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 23 6 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 87 [88, 85, 95] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 20 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 26 7 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d639c728e3)) (.fork (leaf 0x1d61bc3582b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ea3946a8c5)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x15e27c4788b) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xe65c5250)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1d638c6586b)) (.fork (leaf 0x1021e434859) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x121892)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0xee15c1b817)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14f86e))) (.fork (.fork (leaf 0xe619431843) (leaf 0x130830)) (leaf 0x1a233464851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1021c428831) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1021041e831) (leaf 0xbdd742e6)) (leaf 0x1da2b44682d))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x5602c)) (.fork (leaf 0x1ae27c4c897) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xf3de0258)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x18622c41803) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xdbdb024a)) (leaf 0x1ee2e45b8a7))) (.fork (.fork (.fork (leaf 0x2642c8390360680cc11012) (leaf 0xd219c32863)) (.fork (leaf 0x1c22844e899) (leaf 0x15687c))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x10c611266)) (leaf 0x1ee3646b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 15 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(prev h 3 7 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 19 3 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 12 4 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩,⟨⟨⟨(low h 25 [26, 27, 17, 9, 57, 89] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 26 3 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1d2394628a5)) (.fork (leaf 0xde1ac3384f) (leaf 0x11e635270))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xb4d62234)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x2023e4748d9)) (.fork (leaf 0x1a625c49883) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xf61742d853) (leaf 0x12a8a4)) (leaf 0x202304588a1)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1021f43d85d) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xd45a1246)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1622b41882d)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1528f4))) (.fork (.fork (leaf 0xea1b432845) (leaf 0x106605262)) (leaf 0x1b235469895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x1d239c54869)) (.fork (leaf 0xf21dc33857) (leaf 0x12de54278))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x11f80e)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x14620c11803)) (.fork (leaf 0x1b22844c889) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0xfb5ef3dc)) (leaf 0x1ba334658c5)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1f63cc69873)) (.fork (leaf 0x1962ac45883) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xe0dba24c)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1be35c4f897)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x63e))) (.fork (.fork (leaf 0xe21a433849) (leaf 0x11161b268)) (leaf 0x1f23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 1 3 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 10 3 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(inc h 24 5 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(prev h 21 4 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 13 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(finish h)⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 27 6 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x25740488fc186fa039a7dfc7b712d20dd41a34fbd860a3d4a7ddc60b0d0d3ee64b2843f1f6f0a2416f4fb58d1a17ec3344fb38bb2176c4bc4fb18e6e25827d7c0eb12b93eb66328c671f570a2c4b24fa9988e3d846244fa7967a180c59f4fa58dfe1c0438187051eb21e843d289789f470d841a64fa183462582711c95d01ce388c0764f9f91aa258402889649f3b20e441d8f549da32aac5568f7d8aae258a7bbcb2f1ebe2cc27bccb4d169e3e1e30b8961028218644b64f83967a26cc59f4f7f96d22dac7bdc16b02ea257c31c89609f132d6c7b38b5c9f332c6c58c89ad15dd3b3e58180df16093e6e7cd8b1516062c147c78f9b1f263e1458a8ecf158a2b545738f9b1f0a3e4458a8ecf162e2bec57e8aef15c62b4c7cc8ac29f1f2b644d48ada9d9f2c145818abb133a2af27cdcf9b1d9e3e1456b8f9315923e3c55c8f8b15523e247bd8f7f1f063e1c7bc8f771bfa37ec51c4f779eee291a7bccf7914a93e1e7c38a5e9f073e0c5364f7f9efe29f27bdcf7b15193e267c48a9a9d9f3e147c98f911f163e345758aed15b22b6c56a8ac5158e2aec55e8ab515462a547678f811efa29d453b8a7114ca3b445314ecf950a29fc54080e11d9d3e6e7c28f931f222bfc5808aef1f2e2b9c56a8ac71f332acc555899715593e5e5778ad9134a2b6a7cacf9514c23d6c5314f959efa2992767c5b312b93e165658f6515993e4e7c88f8f156d3e467c88f931f0a3e047be8a8715122a0453a8a7714e229947678a629f273e3454b4f919f162a927c7cf8f1f1a3e2454c4f8f9f162a9a7c6ca8f1ec62a427c5ca9d1eba2a7a7c4cf7b1f0a2a2a7bdcf7f1ef629ea7bfcf831efe29aa7c1cf871f0629727c3cf871f1237ec6fc8a369f133ddc5224f879ef2294a7c2cf7b1f0229e27bdcf7f1ef629a27bfcf831efe296a7c1cf831f0a37e46fb8a349f0b3ddc5214f839ef229427c0cf7b1efa299a7bdcf7f1ef629627bfcf7f1f0237dc6fa8a329f033ddc5204f7f9ef2293a7becf7b14ae3df47bf8df31be228ba7bfcf7714793df67bc8a4a9ef73dec7be8df51be628c27becf77147d3dee5268f7992b229227bbc95514753dd600489ed00153dce00489eb00153dc600489e900153dbe00489e700153db600489dd00153dae00489c900153da60028989000d3d9e0028987000d3d960028985000d3d8e0028983000d3d86000898100053d7e000897f00053d76000897d00053d6e000897b00053d664ad895712e93d5e4ac895512e53d564ab895b12e13d4e4aa895912dd3d464a8800a9e9f24fc0054f4d91ce002a7a5c8e500153d26471800a9e8f206c0054f459032002a7a1c777000d3d063ba80069e7f1dcc0034f3d8ee2001a79dc76f000d3ce63b680069e6f1dac0034f358ed2001a799c767000d3cc63a480029e5f1d1c0014f2d8e8a000a795c74300053ca639f800a9e4f18b40034f258c56001a791c629000d3c8631380069e3f18940034f1d8c46001a78dc621000d3c6630f80069e2f18740034f158c36001a789c5f100053c462f780029e1f17b40014f0d8b02001a785c57f000d3c262be80069e0f15ec0034f058af2001a781c577000d3c062ba80069dff15cc0034efd8ae2001a77dc54100053be629f80029def14f40014ef58a76000a779c53900053bc629b80029ddf14d40034eed8a66001a775c531000d3ba629780069dcf14b40034ee58a56001a771c529000d3b8629380069dbf14940034edd8a46001a76dc4ff00053b6627e80029daf13ec0014ed589f2000a769c4f700053b4627a80029d9f13cc0014ecd800e13c40024ecb800e13bc0024ec9800e13b40024ec7800e13ac0024ec5800e13a40024ec3800e139c0024ec1800613940004ebf8006138c0004ebd800613840004ebb8006137c0004eb9800613740004eb78006136c0004eb5801213640054eb38012135c0054eb1801213540054eaf8012134c0054ead801213440054eab899a0022754c4cb00113a9e26480089d4b13140044ea389860022750c4c100113a7e25f80089d3b127c0044e9b893a002274cc49b00113a5e24c80089d2b117c0044e9388ba0022748c45b00113a3e22c80089d1b0e340044e8b87160022744c38900113a1e1c380089d0b0a840024e83853e0012740c29d000939fe14d80049cfb0a640024e7b852e001273cc295000939de14980049ceb0a440024e7384ce0002738c265000139be13080089cdb097c0044e6b84ba0022734c25b0011399e12c80089ccb05540024e6382a60012730c1510009397e0a780049cbb05340024e5b8296001272cc1490009395e09180009cab04840004e53823e0002728c11d0001393e08d80009c9b04640004e4b822e0002724c1150001391e05280049c8b028c0024e4381420012720c09f000938fe04e80049c7b026c0024e3b80ee000271cc075000138de03980009c6b01c40004e3380de0002718c06b000938be03480049c5b019c0024e2b80ca0012714c0630009389e03080049c4b017c0024e2380ba0012710c05b0009387e01580009c3b00a40004e1b804e000270cc0250001385e0028023000d38560028021000d384e002801f000d3846002801d000d383e002801b000d38360028019000d382e00080170005382600080150005381e00080130005381600080110005380e000800f00053806000800d0005) (ReplayFast.packedGroup 6 0x23ec456513d92ce154c4019124a277161c2838500a2731ed42a58542a26f16142c38f54a26b22fc45751338aa23d743da855b20f944c64b1891d0da144be6bd84011af944b679a8f33224944ae4b18f191e2a1b42894c9610d063c5c893ceef1eb144964b39121144a1f42891c96b108e287c42451218f92259a88fc6cd12c544760e689769e2f258486e8f170d05446e4b087370c1e437288cc0891ead445e6838d091002259a88ac1cb0301444e4838a25121d3ef61808fbca22322ac50888b2a21f25948008f57008e40ca886c933105e241a73cc3191cf20c7a885c28907cd442641388291ea9441e332895ea20b25941be804d05bd440e1888968a1e725742e190f3220317347ac4fc786b63f1c2d350ff87f20fec7ab50fd875e0eb47a950fb884a10b44bb50f98f3e1ea47ac50f7923243c287ac9670f9e287c3e850f392ba170c77f85bea1e31f2c4b350ef908625aa876c5e30bca25e2875c86d10d2219c4358f590bba177c4bc50e99af621bc6be50e7a01a0c6c872c7fd10063d62794cf291e8e25e2871c7fd0ff2200c7ac90e18d3a25e286fc8bf0ef222aa86ec67f12c1436e4b583fb02560f2286cc96b07f604ac1e54ef3848a056c80c505b8cb2061c4dd8180a0930a244b2506992da0a041fc903187e226d41f54e1b80a6259285ec281065e0c6a70cc5e90bd625e270ec54b0b414316862803112be38b470e8e19217a386c8189069218940c64b2903305c6231c31b894912da236c8184e1b805e00c44af8f5b1c3238740198e2d218a42f470d9049208225244af88c712c2259481982e312da1144417905b11621de431d89691eaa12c481d90471de63bd449a8906a09341a486250a19b7a36fc48f89669c5337142488dc69c37386c70c8e29217a4324850895d01d6266485590a51c5a38747ad8965205e40cc171828b11b6412286bc68713ea1a1286ac779107222aa85ed0bd12c9434e438887712f143462a88966a19f20cc4188f54a19b1de43c8508f974a2eea849c5cf0ba2424a862ce1b1c32387401780330062257c8628e29211e43248229041208e432e4b1855512cd4326077895ca18f1f4c4b350c592ca0dcc4b450c38e6e158c3609066a0d74054835506192564182860c40f12ed42fe4b09051136a405a841d08312bd42f61b98968a177184442c50b99b523dbc6d550b79386087281ecf03207942d611f9056a16735ec6be887d10fe3d62858c0f112b9423e70e908f1c5a38648178e1b062a412a857cf59215b1d5c3e950ab8e6e1ce47d750a9872625aa853c95d133203aa824c96d0c2a24d4833904910b14296049856b12b9428e66d8ceea13f35047b68d42a137372484d506f92ba0914075509d92d20c0c1a350a192c2423c018895f1c5a387470c8f5b21422594819909d05c611444b6882f118e252445888b30c761de47aa8969096241bc7798ef5126a241a837ce1b1c3238a4847906f213d428670e908f1c3238b48178e1b1c3a423c18a904aa13f25844ae824501d542764b2844505c541c68388dd2a13741c46e8509990d2219c4bc509786fe259284ac6310c22407a849c92d125225e2848cf3d1e821e3a847c96506e625a2846c1dd12c6422e38086faa11325b4842885910f224b44bc508792be199478e8662a10b25b442d8a2b10bd420e7918f1f0cc1420631e8947116141fe1b98964a0fb16142a1507b8bfa3d6283cc34912d141de7838f58a0eb22bc51688aca0e735ec1fe8d7ca0e337347b88dcea0df00bc019803112be40ec8209046a0db1cdc8335063a0c62572835c8591e6e2182834c4b512d1419e49a86150de1414e3dd9052a0cb25144a950638b7e280c2e05061926225e282fc6c10d7e3d5282ec9d70691416e4a4882f11653bee77d8f54a0b3183c7aa505783ae086a82ac6371169414e3dc8f54a0a306b44b0504f8df628643794f099e123c7c7ac504d8cfe283c340504b868e25a2824c6c12029411e2d08a030b3d41164099043869625a2820c72712c540fe4af8663141e198281ecf431eb140ee4058966a0731d7448c8842a01f403c4b3503787da273c1f750359e5e3d52819c965205e27341715031905e22c2817c2e712c940b61bc8964a057091411250298ea21e42813c95f0a26231c331502585520a8c7a950238ab2259a731c96b078a0f3473183f91ead408649b86f0a03f3d7c35b85f70be5407635b891d1211406e7af85f70c7617ca80cc225138a087a80bc1a712c1405641a88371ea9404e1c98472a01b1fb48065011861a0c3c7a9500f9e761f3c806c7f11eb1402e30888370be540264b0868914161a0a803c0f501ee3d5a802c7ab0f5e3d52801c30b06123d4a79dc9670f963cec3e7500185da0bbc7ab4fff9bde37fa7d4cfa918a53ff67d48c509ff73ea46274ff99f5231327fbcfa918953e267c48b669feb3e245b24ff39f122d8a7f8cf8916c13fbe7c48b5e9ef33de45ac4fed9ef22d5a7f5cf7916a93fa67bc8b529fcf3de45a84f779eee2cea7f2cf7716713f8e7bb8b369fc33ddc59a4fdf9eee2cca7eecf9b16553f6e7c28ad49fb33e145694fd79f0a2b427eacf85159d3f4e7c88ab29f173e2c5514fd19f162a827c6cf8d15293e067c68a929f2b2a147ca8f8114ed3f3e7ca8a729f9b25640a14fcb92b202527e4c95900ad3f1e1ae89689f8b24742aa86d89f87)) (q (ReplayFast.packedGroup 6 0x46666838d09222e466294ec16922f14a6e4b38919235d4a667ae85470a8545464b0868d22a14a5e4b4830706ea462a94acf731286253a724c96d090a3922949c8b1089a25928a9cf6122a54a467af83970252049289ccf5d22714a3e7ae858522714a3606081d3048212d40bb8226a2773d6c89d504991aa25b446d904907e143ae7ae808f00f143b6433886921da43aa945cf6104da0e5413452899ebe05bc09d8124a0cb3dd48324e1d8b1a3872943cf5d20f942360eb908ca50b0a0c4b24fb59f6a257a941d17b04a5402e7af900aa5032c6c2e98b18a4ff10e47b783ff05e6118293ec31f139e0c8293dc32313360c7293cc5a313f216a293bc21d137a088293ac9630dae27ec36a527392d639ec74183c8a4e33d9c1fd8135036204ac0ab50a7a14e432284ac837212949be3418960a4db1a244b0526b87ce25b2934c6d312c5499e3688962a4cb3dac3a052638d0a2582930c68712c1497e335895ea4bb3d843a5525b908a25aa92cc85b12d9495e431896ca4ab21744b64f719ee22502929c85912d94946430896ca49f3dcc263524d86a225a2925c34f12d149261a68968a48f3d942c152458fa2259a921c7cd12cd3f367c38fcc9f9742947e552419ec209a291fd0a512b615b291ec7cf12cd3db67b6881ca4770f144b552399ebe049291bcf6d071d48d67b3862ea4673d7403c52319eb600b2917c1a912c148b61e6896aa4570f0c4b55229879225aa913c3c712d548961f4896ca4470fc44b6522187de25b290fc3ed12d948767b78460a43706944b052198316257a90bc18512bd48567b1806ca42706044af5211830e257a907c18912bd48367af85f2a4173dac131520985c22592903c84712d54816424896aa407199c4af52018cd2257a8ffc66312bd47f6425896aa3f73dcc4a751f985d225928fbc2df12c947d63678962a3e703a44ae51f181ce25728f7c5c512b947b67ae8542a3d717244ae51e98b7e25728f3c5c712b947962e0895ca3c7170c4ae4f8f9eea133a7c5c701209d422e10e821f13861abc304908aa2ef257c31b88c70ccd46ee020851712bd3f8e7f191bb16463e6458c8b1b164a174c4ae8b0516122bcc8bb8ad901862b6a8ddd1bb1f162c145818f8f1f162c0c8dd91e322ee2bd456e8fd522be3b447e88f8122ea3f3c537898d14e13e3e5778af31f1e45da8f1cad9015e2b6a8f0c18312bd477e15982bb1ea5477649a86bd2225476e4b6848f12da04fc7c951d9817e02ec7a951d78e3a15542d251d586c2410a8e9c94b068d47464ae824d0096039a8e7cb9f0d2a2e8281cd03912d547361ce8f52a3973dd425484cea39303b44ae4fbb92c21a347dd51c792c2402478b86911eb147163fb87ff12f1470e4b282df05c609f47178f56a38323548dfc8b1144222a28bad17515053e2e7c58b0ca14342846e151bda14237028ddcf8b161d3b467688aaea2bf457c55f51b992ce1d7440687caa36f258c2a991b2a36b1a044b051b392c61c0c36951ad9b3e36848d6844d12d946c6224843912ed46be4b383610eba1f4a8d6cd9f11ae36828d5ccb705e232e28d4cf650aa6200c2c151a797e21c1c5f951a59a0e1fcc68451a38a2a1e5a711ce231ead468628e8688a33f1a840e58f591ed23d5a8cecc2d22f630aa8cdcbff17e2271c5f951998ff225e28cbd0a5011e1bc28cac969068e268c1a85193888e2592724c28907e1392e7258e491f4146464b1890d0dba1b4a8c7c0c10962089a8c6c1ab12c1462e1a689d3068d46264b282a506f2443a8c3c7ef0fd625e28c2c96b04de0fe41e451838ad240828c0c44502be10828bfc77b0a161e428bec63b0c7e3d528bdc24b0e7625728bcc22d04393e560ed81d91ea53f764b0861521b93b3e17289649f2f19343278f549f0b0fac4b64f938896442a7c8cf5b0a013e6e32486431ea93f664b186d7140e1b4a7edc96312363dde2fc86ce9ce7395c7398f529ef3183438086f49f1325747d7899b01e13e0e65b82ff197145ce8b98f831f123de47f28b4b1eee3f6c7ec8f9b1f223e4c7c28b2b16322cb456c8f971d9e2b6c58d859b15593b3e5598ac71d9e2b6c56c8b1b16322aec55e80dd0b5a2572767cad515862b4c5748afb1d9e2c427eccfd915c63f747cc8af69fb73f747cc8fdb15f62c4c7cd8b2c9f073dfc5ba517397122e1c8b98b771f062de28b9cfe5168e3fb47fa8f8d9efe2dca7f2cfe51f1a3e2c58991731fb62bf27c6cb291f162c345818b05164e2c6c4d78b189f1745cc57c8af71f2e45de7eb8adea2e73f5c7ec8ae49faf3f5c8b991771f163e348ba8f94a2ef3b445585173a2be2b028bac96522ea45cc4ae8a810a4229fa8bac9611502015453f517394fe386c540517198723dac61d516f98e63da463a516d92ca32044b482b9190545ae69a90971a6d45a66ca88c91b2d3f4e6ef8f731bc1459e6f38f751bd13f6e7ec8ae91fb6457c7c98ac49fb33f648b38ed11fa5459e8af8ac2a2cb258c48d86010d9d458e09a81b1035545864b081b5008a405a8afcabb214a2af28aecb191636456e2f385e11eb145664b081a31cb6069a8abcf651ead455648d86ad121d454e14182b304d145463058684a29f1d5c3cc514d901220144bc51479ec20aac8a3514b9e823d628a4c943118a22aa8a3c26d04d145162a786d8a2871b544b151419af610246be513f915e) (q (ReplayFast.packedGroup 6 0x3d847aa536d8a1e1e4c9b68eed13ee169a9d2c54923d94e8e8778f2123f94e8610d89bb04414e7e2888793273b3bbc883539b8a0a3e429ccc9610a3a3b947758eed24de1e4c46888d911863eca9cbc609272b1c0437c53939e4e3c6c37c5391917e4e3e3ae938d8f223ba43cc50af92ce403c8068553215d4e2e28785cd0b4d4e268068f590eae49129c3c96b117e207c9b35385885646029c1c9670eba249487853818a26232c3c8537f886e10829bec80b0a264de29bdc5cd1e114de62aa87270b414dde31b864b22f2257a9bac22b046e0882846c60921194d4638f9350a6e73e1c929537192ba030412091f0a6df249c4b3536d9dda3ba42d1536ba3ea3c148a153698b96153c2d2536792d64cb499f536592ce24948dc5363816202d47a953619eaa4d247c8535f890a1244483535d8c1a1be29adc8391f3a3e5c7c85359a4d60c647c390a5209d4d5e14787e506314d5645c88b2a6a71c6c9a8c6330e314d3e4af9217136248629a6c17702f23ef29a5c5091f214d2632286411ea94d1e0b28f52a4cb3c2c7869264a68b0e5c1ca8f52a68725ac492875d24b54d062a885cb0b494cfe4b591fd240a1d6499ec5ff1eb14cee9028f3d21dd4ce62ff9266a66f1c6c99ac63d0e314cce4b3855324d23c3491e53318aba1c0c997c6fb141a1bda98dc0b726354cb6435886d1eb14cae48d8908a39b0e6c8e65329926a25b2993c035016a05749185325850e4902991c7330e314c8609c9238a63f0eac1d48f52a427484c4dc91e0a63b06c40da8f56a63708fc116815b044d40c6818896ca63324644128908a62f16448f65315901a259a989c82b105a3d52988c6ad12c53cc67988f2d24a54c3e68a930d99f64c2e66e8ce6a61325b41fb847f24454c1e4b6848f027a49aa982cd5d1add3b466a88d2d1da14c0e6858d1ca603338c67e52ff99c633da952ccbd19a54aae8b68ca6a55b324c653516f992632b28b8d17122dd3fe65fb8c0a9fef2fdc6084ff3a5462f82954cbcd17c146765e68be69fbf3f7c5dd4f7f9efe2e5a958cb7d172d4ace7bf8b90a56b2df45c852afa55e4ad468652afa55e4acc67c52afa55e4ac467252af9f5a4abc66a4fad9f5a467465f4fada2da3eb4654516da2da4aa47f98ff718b945b68b68c94a5534aa47fc92ad18454aa695492ab18194aa695392a917f14a9e95192a717c54a8e95192a5179d4a8e7ef92a317793f7e7f38fdf174d3f9e7bf8fe717253dfe7f78f7f16fd4bf67018e011eb60134812802ca33f1a6c0e1919ea0fb1eec2a48f5d0d72159483e4f738e523dcc40488cd1246253a97dc93d11094be64a6856ea5ef095c12a52f584ae0202979c38506754bc622a8278a5df125c13b52ed897a0742850c4bd00b13f4e25d847aa2d312ec1b24fd789760ce27f2cfe51fad457e7f28b0922be45a45904fef9fca3fbc7e98b0aa17342e485052b9a1724ae28b5d16b25714bae6bc8d88a5d335dc6c452e79af2361a972cd771b0d4b8e6ab8d68a5c3355c6b352df9a4a3e0296ecd051a314b6e6818d18a5b3341468b52d79a06345a96accdb19e14b4e6598cc8a5a332d466452cf996a332a966cfe1193d3ea660b8fa8a59730647d452c997de300a963cbed18054b165f78c04a5872f0c5ec52c1978a2f6a8b9d17317654afe8b98bb09faf2c247f74fe59fca3f5c5704fe595ba2bd27ffcdd71ffd3f8e6ea8ffe9fdb375c6ed4ff59baa376a95ed2bd17353e3695e8b98a2e74af48b98b9c9fe33fc45c052bda57a3e347fa8fed1fc63f945a452bd9fe22e1295dcff117053ffe6ec8ffea0e3372c83850a19b76428295ccdb9214146f66db91bca56f36d48de50b99b2642e28b5cd91217145d66c791749f9f36347e74f819a663e027e8cd311fa1427e697909f22d634ea84fd09f1a8d4ad667a92b399c24ac666892af997646766528fada2da32427f0cc631fc13fa66308fe89fd7317c7f5516f98b63fca8b6cff722da45bc62c8fad18d145be8b78c76a2db45b46424fa998523ea27fecc271ff93fee6128ffaa2e330847fc4ff7a55a3fdc8b88c1f233a30ba8b8d17118794ab660492ab97ea4aa65ef92a797964a965dc92a397463f7e5c78fe79efe2dea7f7cb1f22bd3dfe8b48f7f1fde3f9c5a08b1d1fbd3dfe7bf8b6ca2d32c1c7e9cadd15e13f565388fd4a2cf29bc7ea4fff9ffe459c7e98de4a2cf459c6f64fff9ffe45a47e98de2a2d3459c6f550b9a172369c8b48d9ca17342e46d85175a2ea36948b48d9aa2eb42e46d74fcf9f9e368c8b48d989f9f42e46d64f819f0245ac69f4f81a13e352a7e8cfd122d634f27e8d09f1a913b46768916b1a713b4684f8d449fc33f847688fad18e13b468b78c7e9fc345b46464fe99fd23f847d68c6e9fc345bc63e4fe9a2da322a7f5cfeb1fd23eb46364fe9a2de31ea7f5d16d19113fce7f98feb1f5a31aa7f5d16f18f13fce8b68c869f533ea47f9919d186d3fce8b88c449ffb3ff47f9919d18693fce8b88c429ff73fec7f9919d18653fce8b88c409ff33fe47f9919d18613fce8b88c3e9fe33fc47f98fe3168a3faa7f8cf7f16e1457e8af8ff11fd23f845a1515f9efe2dba7eacfd522be3b447e88f811f9e45d2950c60512c54a7e41685f90d6e48328a7c6ff0e061c143808f59229a453a868d0d1208d43863f787eb21c24032871c80121c540b63be902d2095) (ReplayFast.packedGroup 6 0x259c28e851f2826182c9308f251e463c74432913120161d949fc5419816e0884121835b262a4fdc4b0937726ea259c1af835712da5064a00896d283202dc110824112ba090c10e835b262a4fdc4b0937726ea259c1af83570a3a147ca099437278a4ecc4b6896126ee4a740bb841f12be4fec3468f5d24c23e747c38607243e3d541469434a76741d4463895f02ce058c9108f8703d649847918f1d226215642a692331f3a3d4c90693a6a8033c5c86e94131f0e4e4491093c512d55066a0c8487281148864b68f85139a48829fbc96724ee08fca1182330436257c4b18175118e4fdca00939d8a224e749d953f792c6257c11993f70bf63c8c90053e792d202dc0e981d527cd4f366af8d70a83f258c4b38f0d0aa644c2a15c967285624744b1542b92ca25a41ad931512ce0d7c1ab80b728563d8c9c8896b283e4f344b093771eea50249e5821d04420dcc825940712da0a24242896306b64c544b3939112d63dd47b19403056a0d6c98a8967272225ac7ba835f06ae02dc979844d225244fc9d988c31172257c74e9410a117259c3af895504e5395685286f0a7cf0dcca16904aa80f501c4b0541182c650b2714d3d124054f2e119822d27954ff67fa8fe2a5e725b493592231f0e50cca24d18312b94e664b08fdd0c2a3b82a0bcb9f0d422e8274ecf63262a3a7485290210dee3e1c38286ff1f0a50cc4ae941727313a7691980cb00f643fc9118f8505b23e1c8c190c8a82f205c40a89789eeb25847b18937126a25b41b9828909220c641918e4121fe3e148248f871dc243729e6d39112d63b1c93b8233045a08ac9e6896312be153446393b324d24a543d287a10dfe3e948308f75128a5024489882f12da112c9e28e48a83f25a405b837320964eeca048937126a25b4144849106320c8c71b8e41285a43fc7288f84a85725944b4835b262a02dca15941f24ee08744b0941711aa25b4226896312da25841ab8e9d12da4e5c380893706e60a24a244e9da8260dcc144944d12ce0c64191926b24464d647208e4f1cbe3f3474e8e850e064bcaa0bcca3285625a405b835b262a507c93b896126ee2e2c10e8c1b12ca505c66e8967191e2edc6678c0712c64ff44b191a7178e46b45ee94151a9a346c4b48937126a33cc4b68373051238a4248904b06320c8c15a90a51c82362ca0888bf118e25ac6ad895f16f24f9c7f88f8d172a45cc5d792c317824b1c5ea8fa917d24b345ff8c131ffa3fa464d8caf259e428c7c5943d25ae4b7c9708e55198a33646758cff1a2634847e88d551ac6506c8458db2a7fb50249cb93fd28263d643ab8f3b06e6431c2ac904b0ffa3cfc3cc88c712be058ca169233214a419c872896ca89b12442429408a5e7051c7ac92f30ffa0cdaa25cbc917a1439614484850645422e47a88f1115139564b68cb71f060b3c87f9222a83f258ca0f9400a85725944b4896706be0d5c05b942b06e6412c9dd940912c624d44b6828909220c6419190a51c6e3904a168e511caa3e149358e9d1d0a112c224843923622584a06821f211608ec7e580971fae439419b544989224d62a23c9610c121be47919260a88b00d49a75443a802258a9fecf0d27f9510678286faa87f20e4a1a543d9a0e43946844f059e063bf491e4f0d9e1a3c1491e4f198dee3c64378543b918e22aaa1cd0c71e0e43c2a1bc96b104a1d7445f93a29f1718247c554358ea24972a19c23b04924f12a18c96d08fe0fdc7c2542f846608b44af88c71f6950b615b82b11ea550ae49b8969016e4ee4a0493bb12c64654a09837928162572a14c1d303aa3d4aa13c23b043d50962fb8f54a84708b40ad821ea843258ca0fc70127ed50765cf869b1741506e4b68d6d20e64b946b98d83278d5066499849312d9505e69493151a55505662a875f18ad4fee4b1896102d205e44af8f530d1a3d84930860727f55046a0888aca78b0fdc9e25413a62a42baa08c8ed115d503e4b58825117e17fc81c540d846208ac4bb540b926e15a48c18f190ded50264868a2d1215501e30a88d51fba3b867709260a7934b7498792df1a424b847e893c8a80b429418c540386320c8c8528e410de243fc7c38f84a7db1bfc9f653f5a7ea25b2a00c967046608b4999895f1eb2231c9ffc7570f323cfc86353fda7fa1bda856c7fd21594ff64b385531e0648f29aec70126b94fee89593f98a9a3d529fbc963046608b48a185fb12bd4fd61439030a7e73c848a153efa7de25729f8cf550bea48329f7c24523e14fb63828978a7d733fc6894ee39dde3b8c93653e980f648ca9f3cb3f025a2cf2894cec71d863b8c89453e5848a4f8e0b9821aa7c32234444926ea7bf013c99351e59dca3b748f253dd92d202dc1ad9079055e0aac7ca53db8482415a9ecce9112ed4f5e8ff8ee724014f5645d88c512f14f4e8be88aaa2ef45dc9e8ca05220d4f3e46a8fdca79b08cc116895f0a22231c9d9938d1dde1d448be9106a797257c28888c70d22441a9ccc96112ba14749cc91e4a7934b946aa93c71ac635cc6c153c7a2d645d483892b71fea426c7f153c587ea25da9e1cee31dda4792779c22d1de54f063818f58a77f3e1c93553bd848e25da9ddc2b705623e529dcc9692492275483c53b78c6218d47aa53b597a22f929d9c5112763231c9d7c79314361e529d6c7030ded4eae2fd91f4a7531c0c2b086f6a74f)))) (q (q (ReplayFast.packedGroup 6 0x52dca5c8cc719b23304a2a4ff1a2ce2e344b0895f16f24dd47f88b9517514f268d694b729724f22a0dd1ad2835548e8d693c6a5bf52dc96f4ed1a97252dc7684fcfa35a3f3a84fd4b7213d4aee8b392baa2e350548b8516da2ce50547ea916d19593faea0a8fea9fd350547f452cda82a4b327c6d1671f1954868b38ff09eff3f548b38f7ea57b459c95e52ab9faa459ca0a92aa9fe7459c7ea8ff2a54f459c7ea92a69f5b3f548b394151f5a334a959cfd522ce4aca7efd1671faa3f7a7f3d1671faa3f9a7f7d1671faa3fba7f2d1671faa3f92951d1671faa4a8c5f352c3a57e4b0a960d2bf258145ae8d6916aa17346b485c52b9a35a4ae28bad1ad22e94b8ea5c92e2a5c352e49704fd1a96e3f427c0d4b71a4e3e02a8fd4b91aa55476a5c8d54aa3716342c78f54aa3320448fd55178ebe259aa8ac58d0b1e3e72a89c13d2471544620b88c920e9543e7a98fbd2a1b0a1c18c54f78e3a53daa85d1e11c56483aa84c16f02e23d4aa83c22313560892a82c9671eaa53cc3a890f0aa07161c324934aaa0305dc0bc8f52a9ff22dc45e8978a1e72574763851d21e553f638587091eb153ee1b9904aa9f325741be91c91f5e02340268f52a9ef1cd43238718a9eb490c50d923ca9e71ecc3da8f54a8a724d448c9452a9e3257405691c8a9df0ca41988976a9db4a4c45888d512d953ae25c894724ed53a635e8937120d539e35e935ea9cb058c8bc54e3926a185437c518ba31625a2a70cb1b0ba62c62a6fcad90b162b6aa6ec9610e6a49b2a6dc821265a4812a6cc23f0445535e6c18d8521d235b46b851ff8e4e47faa6acfd522ce3f9c8478fdf239e2e32a69cca312ca331466394d1a35632aca67cc8f192d53366608cc32356323c95654cba0e24adc84d94b4a9931bcc50a86f0a98f1ccc35d8f98a98b1abc4b154c3918e4f4aa60c7030aba1bd2a5fc4b90962444a9b1c969249a4ee41589362a97b21bc203896ca2e70d6c82ed05d208552ce45f88b2a97725ac48c875521dd4afe8b392bf29762e2c7d394b322e552ee7c691729f4f4dd45bb54b99a9a20f46a75167967a459c59e8b3f29723e9c4b154b9825a257a8b3c96b25422cfa8d6d1ad12c93f567ea851522cd5056a0a8966a96f34ac4098d28a96b37747ff54b39fe24af29c4d38912cd52c60558245284552be4b6926b1f0a3aac9e254ad8156059ca4554ab82d252a621f8420a94f473c5bc54a592da0a24a51c43f24d5528634d9260a93f059ca44549d92ce154c4019120a937010c86292309f273e4c4b65499994632aaa4bc17302ea22aaa4ace891d0e0c7a779c0ab1de5524e49a882f122552463a6876124b93cde79b9250a91f0a241b98322a7ff4ffc4b353cfa79e25828bbc95f0d2218dc8bb548d9eaa433c309901aa9170134a44c03524613d068f78edf23d14cfe4b58f59267e1d647a08798a90f24dca045485926e124419154838b9a143c9c5948193ee168a9d6c55d275951fe2e785d112f151f64b3875f0aaa43c299cc9f9218d51cea3989f7267151ee1b98964a8f3110421054778ac64a1aa3ac7270a26411a99cc9630e024ce2a39c9630e0217fc8a15055918e4152a38c95f1196180481f546f91921e4aa36c5cf0e4616a2a35c7931e721e42a34c16712bd519e4b0804f12c2112c09f81711f4151964af863728214fc67aa8f9b0c0e4fc2a31c72d0e4e087c0ad895e9e3f47d478f9268a757258c39393aaa8c30a149204ee9807248c29cac96322564e52776ceed1dd2167a831c95d0ad2418a826d04d12c1517e87f9036a7d3020c9f44f379e6e494aa2ec47d08ea11caa2dc5d70baa25e2a2cc969056a515e1b99194a8ab335c9e4cced19fe4f22a29c8211215514649a935ca89f0bd47ab50e5890e11caa08c95f0d1a17ec7da89f324bd3a762118976a7c708fc9f1542b92d202dca1593b912c94bce3468f58a80735d497593c71eeb360c6c290731ad635c2a1ac74f24b94fee2b18f9aa7672e7c0de8ba0a83325b409a83fb206d41de4b187030aa6457a8dcd3c520614a6e6738cfb1a1d457e4b19267140a49a27ccc5630de13f967f28f9922bd4fe664b8caa9e3b2e7c3518ba0a1c7257c0ad942ea1c317eca09c7271f89408e45388a112114dd65cf81b917414f2e68383351a1150be4af8f57263a4fde01d934ea7cf3bac883542b92d202dc4b3942b12ca4f9c1b9904b27ee24744b153f7816e0d6c98a93f712c24ddca1782b506e6259c9e5821d044209044ae9375105e23548e09075128a250c46388b912be058ca1690eb011e01f491e8f3b2046258c4b0896728264382811d02312c2200c8718f1d1eb1408e811831ea6eb0d6c98a80b727ee25849bb942f27960dcc4b69375091e0a241ad931512ce25ac9fc9391253646e419187fd20ed408e244849528113c7628e93e0a1c343849375443891e0a2418c89db06494f2e9e59442a85f259ca17891d12c550be4b380b706b64c549fb8961285e087478e9375286d3c764b080b711aa182c7dd926112be3c8c78e8163285a43ac8118962a85f50bc4b1537592da0a2424780b706b64c549fb896106e64dd41af83570442090c9e29049244207ac18c941912c54fde4b393f7123a258aa00cf5b1ea5408e8119130a7e33e749f853f986b64c544b3896b286e4e44806929aa017258430592511e4a4982a09c93312c2) (ReplayFast.packedGroup 6 0x196c32e91f4acbb2de4958895f17522eac9ba8b8b2569596e05b822d216f42dc10f56599e3e3d62b2bc42526fd595649a86ad26ba4f0437c565392c23e6c86e5651a2f608fc37b5335928e1ccc2c49334ac9f251c7cb87330b121c62b26cd0f1a22469467992fe9c37235497986370d1554a6a948e1b12b9592e4b6861511aa494ab24cf9f1f41591e1838968ac8b1d6c99c564386b225da92ed4f324b959064b087371fb958fe060950312b958f62a885cb0b4d58ee1d283a72bcd58e610e89a7044558de8bf94f2a58b2464b1753d391824f4a964d2c9258a2fc45f98be9138e2f72b1ac96b123643bab19c96312364daab18ce051c163ef41418373063158be4848a19122158b62c885931f393fae4ae8b0329be3f92a8ec969060253ea711ccb70f4e32e273cc95d1f7a0dd473c8e229c5725ac914920f23c238ac87f52dfa5be54727c0cf812a394b867c092e09ff73fec7f54f8d9f1a2eb2971d2bd175d5476a8e92e29fc354746b24fe99fd250547f08ca0ac573fa464e56299fd2326a7e8cd231fa1579e06295e6ac4f259ca1e869f0d3a4662b12d62112da23542288960ac47030c2c5895cac4311344b2561f8e5a258ab0ec0c30b2a2572ae6c9c52b99578676295e0abdb4424af655eb9c1257aa92ecebf24b9536ea6d896aa9ef1624a7b500ba01625b2999d33312c5586e1b98968abf7202cafd55738f5a55ca832c8d920c9515625c9454a1e73b14879548b8152522ab0cc8d512da2594144844d24d5585e4b48373054a492aa39d47312c5518e38e9462a8d31c74396872728d2087aa1fc779287d4f764e293dca6ef191c9bb535789224d5a98bc6b30a9a4c5aac6d36f08f1540e3bd9502a91b3b04a46558b8a3e562a897cd7b1afa44bcac6555988265562a7ad4f512cd527e059949eac2b0754062830521d53a0e1ca8301050e451a73bc96d1cee3a0c1f45613aa2e255413856119efa255403f52b1a5764ac2b07d17b0e66406284cd09921da1c8c2d2560da2f60904a6451f392ba43244d391f2ac17231ca3556098eba22fc3c8560781824922b02c96901824ee2b01c91d121958061d283a71ea557fe35a8908abfb013c8fb55fb8aaa1d7449287d4abf317dc8fa53518e621af49a855f792c615543939164abeb34847e8501d90764072af9c96111aa3c5aaf0d5e112d557c60b895ef809e48c2af6cf551f36183c35495deabd74c7ca3055e98f5a24743569486aba31eb4ae855e7818e3d4aaf2d46b1eb1578e05b80daabc34cb42ff925aabbf17e490655dd905e52faa81c51f2a05576e79b8f58abb3152c94355d7809a43228fdc92323f557567758edf24d9574e8bd93a0aba33e74ab950e583ae4392ab9c91d0d5a55caae7c39f07423d4aad1c9632b4647d2ae6d3bb06f20d4aa46cebd1d721aa4a4653818eba4e028e4c95d2392264486455cba5be4b82ae4c28912d9571e874896cab7356e4ada8976ab8b3f9c7ef908f26ea2e2aa94d5290a422582858c95d2392264c858509f9a1e547ea8f8d1f213d41be4ae805120dd570e2d289ef0b4d4bce34892f2ab831ccc38c55bf9e4a3d62adecb1b16320404a70895ca9af535c8ba55bba0e642cc4b655b5996e56d465c525da2121d5492e55b9997232dc17c8964ab6f0be417e8976ab6b0bf44b25303a6063b42ad9c4b312d156c64af9219131e483aad7c6f714121bd29b7d36f12c556b64b683fb026e4882ad5c6ab0ace4e92ad4c95d04824722ad3c16302ce3d4aad2c8d51f3622a2ad1ca15223d568615c8964ab3f4f14087811321fd56767408f56ab372f748d38be517f547fe4af851323fd458e8b18960a0cb1cf4832559992c61c048af559791a223648c355958ace1b048104e9d884e3a728cdcc0123362f745f2559392c624742a9911e9dc71e4ca358ee31eb156464b68821265a4942ac7c0bd246156362018976ab1718d489d50c19af635f48a090c0ab132fc4a7e8bf2ab0f257c1169216ab0b07140e48976a5434a84301895eab070234919555987fa10444b68f5710fa5562ac0d51d1ac555fe144927aaafb04f4910557b8aa23d62abcc40510de25b2abbd1f1134247caabac6bd2ae724dc4895571863e272c18e556f92da495c5059254aadb011c853556b8bf63d6294cc9671e0a4a62ab4c71d0aaa1682ab3c6b5123a244aab2c6bd126a244aab1cf63065e3d5aab0d0071f11557e09d926aaabb1ff47ac555b923a47d2aaccf631eb1555e3b2925caaab246c489555392c248bc4c8918caaa3011c4ae554fa2f61be2aa6c0f924155516aa28962aa9709347d05549904224cc489554792be4a8490855458d6a459277dcfaf1c7e47c2950c12d254225aa797ced91e5e3beaaa1c95d2392429c042804721fd550632389609e7f1e649c68f3eaa7f1d7445f879927223cfe79f8f58aa7b257407a8087239154ee211937eaa73202c4b35537973e2e840e181cb1ead54d61be953381220c62880c5cb220154c68f08e61242d54be7c386151f0954b607c80fb12ed54ae7428f56a6a71cd49a9552980aa2592a93c58b0b4952d66b692e522d641c4a0d8d731b0645d495b909b129252d2a92c16723c151562589318a97339b47339016a807258409a81b1245d46b67b38f58a487259c48e947ca673259c99c9242a78f4f1c8d69402a78f25ac8d68d7525d6535c9e354b7a35a)) (q (ReplayFast.packedGroup 6 0x5cc495e8ed1282a3f548b392af1a3952d6ba194b4a96f5a04ba194b6a9ab5cc4a6f94d4a7935d0c9e4541bae86506aa91d7432a454a96b4092a4a2db5cc4a6f92bd22d94b56b4092d4a1475a048514f7fa9be3dfabc4d4df2e624aaa7f9d4df2e623fca953d4df2e624a9a7d6d4df2d025cc47d652b3a9be4aca7efd4df2e623f7a7f3d4df1fcd3f96a6f8fe4a11f5cc484752a3ae62537c95152c3ae624b0a95fd731257e2f0c5ed5071ae8641c284dd74321355e1eb408cd6af0b5cc45e05783ae622efabc0d68119b15dfe40585150b414e0e4059382a48b25b428785091eb2433c79b52759fb249d279cceed201a3d6479c9244aefb3cecb9a577b92c21cd4bbcc51f2ca55dde79d8f08aeeb0de4060904aaee708a4b2153c18e024f0297ec03925f95ac60949238a4eb49a493a936f2d615dc695091f49d330dd484e53d9a4524f6491d8e9924515dbeb0f90b6a9975cc4b4094df19463eb295cd7432572532abb6c83d105e51e44b6576b9f0e5292bb4c0b712d15d9e7b58976aecb258428e86a12dc95d8e5fe8bc925515d867b290f8aebf55e491256358bf258d2baec82f23813fde7fb8ffaaeb73e1c86e5759825238aababc82f23b95d5648d95feaea7257c094843523c15d4645f882511555d3e9b783c10eba47f299bc7330d4e4cdaba6ce471c5e5672ba5c37b1f1d5d262888f58ae8f2094a5957458262049c91c5743ae8625b46e2893b1b8d5d0e6e284911b8d4b06b988bc12581466e5f5919aae835cd4b9d573f9f0e124442b9220ae7b251c417890eae7716944f885a8a7e73c9c9f9573992d25684b0e904b06e62592784c6c923ae16847728f08ae6f192c0b08960a84b141ca125735a3ea3c24934532182524c82b99c9670eae5c52b98cbb5298a2eda79accb70f3e32e2799cf331e6a202c3ea572f86ea2572b96c4b909622442b95d5811ae55ca632391c0ae4f25ac43591fca68f05b49a357259ff245c2b91c321133e0c8ab90d4df239e257ca9b95bd2b8955be12080c127413cd679a8f432add5c7e1b98964ae3b25a41bc80ad2495440e881904aae37537c4ae8b0329c23f9a7f7cfef29bf2b6456d94df01862572799cf331e7a55bab8cd629195d5c564b3880b2e295c5e4b3924d101a5c562aa9120ae2702b492457118ef21dec7aa570f9ea65c360478318ae1725ac45f91fc9fdf3fbc7f294e116095c264b3904320962034b2390c6ae0f40343eb87df1e815c1646a881f115d5c0e4b4924d1356492aaafc96d263e0a24aaf57018efe1e0c2d056ff8c9a4832b7ec96906da0d5c821564386aa590ab7ac0872de954964af80352a495bee48e86ad289946b619787fd23595be682f944caa67123ca9955358512123ca9a56f79ff62fec60756f5866a49f2b78ce412de15bce238846b04395bc687f952eadcf5b9c48356ef8c2a2192b2cd1b32cb15bb64b385552dd15bae09e92909ff74af47fd5171a57a45c27fed2bd1ff94b2e95e92ca9f534af47d452aba57a4aaa7d6d2bd1f59592e4b689352c955ba64b3891d21e15b9e50b8910a35b46b47ab56e58c8e1cd493756e38e021c0c7ac56e1a39a10a42104edfa4d247d42cf8edf1e115b7e4a1894528fd4f1e6b5896d1fc235cc9e392eb1abe548c6ad90e91b0557e64b185552bf15b7611f821aadb702fc0259230adb325b41448e491cbe49aab6bc03b0396561ab6ac7370c2a1574a6455a9812256a2b69c60f253d5b4692d96cfa6763c9c7ac56cd827e0fca71dce351c760c62720c3231c820c62b65c4850922243ab64c91d0f5a242ab63ccb129a55b164ae805127dd5b0e2c496c18e3a1c62b5fc8292bbd512e5ff919b234e512ab5ec95d00a23e22aa7c21f216e553a900d3cb287a3d8c87f4f079e0e1f1c3e28f3eaaf355e4a5e8f56a9fb53f44b155bf973e1a945d053d7a7ae56fc90056bb9ad60f5c6b656b7a57a35ac4b6919d17f6303c7fd8c971956330466b8ce719f6343ca8f8fe11ae64bac9548ff922e24ab495292ff260635846b896b6ad731cdc30a86fcad6f36148ba90b920e24ff484d91bd1f9e5ad66bf8d8121d2356c98256b3996e32e47c1944eaa932464aa45193a4da4984a94919323ed497e92f89f324015ac691d92a1a542258ab57cec71d964e22abdd57b12cd5ab635a9352a94725b4a51843f2d57397c911557baaf6403ab54d61f23e95a9e28f9640ac8b259c3f69644a947528c4b656a5810a42c2b51c43f29d95a864b291f913263b3ab4fc8b911a222d2b4ec6b70d723d52b4dccb721f232e291ac5fb0e021a3491a569992ca112cb4bc05123ed5a56309920cad271ab4a495691ac4a1054458568f9f0e183c309896112da112c935568d88962592b45d647120d5a26b1e89ef26815a1e048837506315a162f2850f0b3d4af660e961f18354b8e97192bd2d062e5295ed2bd17595a0e5cf8ba1171a27045c55681999e591c6665625ac4a2592b3fc963123647d2b3ec58f269559ee4b186b5123a1554950871d23e9599e39b9666acf338947109218acef464c21f9250aceb20944b5567386a60d7c1ab8976a4b725ac92d8a1d240959c62c885931ea959be4b2805106f247dab36c1b7036625dab35c54b23d959a64bc8705124249a2b33c0c112b959964b1891d0d5a457ab31c96d1f26112c144966193be4892afcc963123a1c9c35b95f8acbf) (q (ReplayFast.packedGroup 6 0x562a94cd7bf12be55244b1891d0aaa4eacb548637112259fc7ea92992de555263568962af770904060821aa32327d48a8567faf7e257cafc9710aedf2454a0452798a1a173493c54358ec250d29f3c91d0aaa2424811888f27ce5e6ab79cf3b1eb15aa64b0844512c94cd635e9334af7b1afcb3bc60f2419421e4af8513118e421a8e3cfbb12c23d6428e91c6aee348b4914936f2ee14f960608e98a9271d7489057a98d765ea29f3c95f0a1a4f9c2d555f3aa5a3e228a9c6012b453f564af86910a1a441abdfd7bf12d15ed65c597b512c15efe20e841b2f7e3f54a7d89649fab5efc7ea896b22a657cc4b24ee59dca1692af9c41b083e57cca498919104a106420a841d230252a49f2837912c225b449a861512c659dc2aa97bd209620fcb5496f2a927107420d89471d324c628a9d7bf1faa25ac48c882512ba454c4b2841b083e57cc20c8415083a58948c094a912c225b439b8615292624d44b18f37114e15549cc96552ede59628a9c919104a251cab2896d087e2592af9c6ad12c55ef6be096ec9fb7258c2aa8fda9eef15544928f76a0f3204c83c56bf8c86183cb5f57a98ace59aabdad2b32f695f064099042a70715549c157bfaf7e5f04b2397a91faa25ac1819452af7f25b421f8964af835f04bdf896d087e2592be0c0c112b95efe20c96251faa25acbd48963124a5efc06397c12f7a57cca14915312c95ef64b0882520da24d4b3386150aba5ef49cc9590abe73f544b58963124a57cc7638ecb270d57cebd497bf018e5f047ea95f32202258c05b841f2cfe587c2aa841512d620948c892a12f754646b119190acff25ac4128963124a1554b118419083a107cb12967f2e764a842e685cb22024cb4bd8888f117a22dcaa4909324ae4944889971f1f563e1c24492391c7557ce4b0896b12c624942aa841f0836589430594db0bfe3c7c44991310e3a57cc79189f524c15f0621f8964af7f11144b257bd914e192432194f312255eee45f9038a7fb42e48de93fcaf734f2c7ab97b79a0e0cbc68455498f5a5522bdad08f294e5712a66cca312ca326465594ccaac7341c68493cb2ac650f2bd3c54b28ed5e8e3ae90f0af53030405b97a92c46258c7ea896d12ba25ac48c85552f4557ce4b189610bfe182caf9926322f63c8cbd38222af67587c11154db92d63b1476485ff29b55ec64b5875b2e4d55eeb22957aaf5f0cd47ab57ad8eaa43c2bd5cf872ef55ea621f8964af4f587c88f57a58d361a847ac50f3a20243cc28e89ff23d55e8e40597a192d6207c45f875d271643bc9b386c326d15e7e88085a4a2673cec8804fd59faa25a2bcecf651eb155c644f88a51211595e48e8962a7cb106420a841d083e106ca5494fb27ca25b27eacfd512c95e567de904a9fab106c7ea9795083e258c48e8419083a1054a54896d27b653eeb2394fa9fab25947ea96470182257420c8415083a106c8c0915312c2579c7af950329e55e6e79d8f0d1eb13f567ea979b12d93f56bca8963123a4f6e35693e5926a5022733c80b2a095e6e21f8964a323202c942d5c30b4e14548f0579592d25e542389285083a106c825837312c94a16bca847103b2106420e95e7250a4902bcac3032f2a25b44179191082a107c20d96252f3645e49d0821d22f63aac73389632c3e08bc48e855510164f94405841b083251744b18555123a107c10e961f082a107485a93db12c22574a81904728ea5e6428a91f52a8e3a4c4bb836b20954f9635689352b464f944b086151e6e59542878edf0b3e3bac8da579baf2a25b441796252c4602dc060895d12c6202ca41979b126a3f5430a96671e6e59527eac961088a2592bcdd6250836107c20e841923225e544b6882f12c6155448e880b01822574b1180b729065174244979308e611dcbcd844512c95e6e4b0963f2f325e6c79d97412c3e088c8bd8fd52c4a5e544b6880b123a15544b0963f2f32107420c882f2f3653d4244841f083624cc4b2880b01822574b2b844322a625dcaf3832b1ebe55c4bce95049fab3f544899505114e44cc8058f58af3b4294947579b91ee3f54a7957998d6e1ae4a824fd592da3d7c3088fd52bcd5e5e3d68765287d5e5621f8964af2708a411b8222af23341c1958d08af1f21d443d8978af1b4a84907578b8e061c049c452af924a51ca9f2c21d2c3e4f940c9895d28ea411c28a9546a2cf08a411c82229fab494c7d59240a82b1aaca3b4ed184525ade11c821ea84f08a4a1352bd99ba4af29fed07121364ff2b97cee723694c8e8019152ad6b25b46b58d712d694ade95b909a9d5311d423b89769d0f48e4af352aba6de249491d5191882a1064b3d9191083a4aacb0e841b0b1225747df9515128e3a1c4848e999d3225a2743c715255546469b7891924754aaeb3d8419082a107420d89630d6a1c742aa880b2556591c8c881f9045e08a41169079209616847438ea90a124f647ed94f2a3234aacb23871d082a107c20d93c728b22592955c71d0d6a105420c855524ea24748fa880b255608b4bbb52ab8e3a1ad44a384150aaa2474955871912d2107420f841b278e02dc8c8909d26465cba9e3c55526fa5dfc8f052ab8c8e25842228964a9bf123cb9e896c9c77490471d8f52ae635cc4a6f8aef12ba2c0ca7092aaae435cc4b905743ae864f1ab40d7432d025adaae2d73129be571295ed68129be) (ReplayFast.packedGroup 6 0x304c3892a91ff245c464c96c719625e0496792d5310e2e34799984eb11b4e8410e81932c3e5dfcaa395a2b10f03044b191a7178e2c0c577896d1a3635ac6c590b32016356c9fe51a9a6d21574381961f2ca2088a9fec96519465334bc493fca017258c2aa880b2f4540f64b686a92d2a184c2fa8f3729823d62b5cd61f2a1562264b0873712da18544b1880b290662244b689610c2a258c2aa94151016520c4518f9b0ea252449e0891d0d5a24d489887d52d724944790903cb1136014c44891d126a592c9ed900b1f560c0c2e5855d0e0646a4b91588992c225b430a9889310d622e48e93dab11324d479b588792c21cdc4b686151016520cb2a588592c63c1c4b6588389723c1ab34c9630aaa17a42f5966912c5553eaa7961f24d162064b293bb30d143b62aa880b12d61d7449295fb23fa219c876973b0b4e1c8c28791c52f9161fe7b396b2b0fb4f04b4293ecaf43202ca41855512d65f2449297a1266161ee4b597c91e1657ea8abcd7b1afa42cc209841122ad5c1645f9704b0f3257cc0c9877a69e61d4492896ab0eb4d3c90c92a121dd55deabb895ca74f4e9caf35873a742587ca9356e3ab4e0872c27c963171a2e2cc2781952a0e5e34b0f96e30b9a549ac38caef16f2257c4ae8b0329c2571299ed33d2245619e0b1816730ce569a94dd29b2a3d5c4e1ba9712b0df3f846b951af86e60a948d7586d8452089abffd7ff12d14ff6bc38ced2c9a33fca8f92dd261e357cae595f51ae24b949fe586b816e00fca1181932b0d61a60ed81d91f2a573cc335721ac3e568abe5c6a92f9548ae91489e3245560c65778b793062423c7b49720b0cf400cbe8586590e651fa772cee50b413aae0c98eaaa7b304ac9ec555990fe5562c31d61f2a0d61867f58fef1de62bbac2fcb7912be25845c69375303d617605b9178a14f123c4b295ad2fcf25740488375091e259414496312e1e476402682b72fce429ac2dccab3045616624795a112ca0dccc1458579016152c8785855ab42515c4b255f3abe62572b46c9472c4a20948df86472d19604e1ba9812b0a7341c684985186560ccc4bb548b9fd63fbca458aeeb09f2e340d08b8ab09b0444acf54ad856e52b2c25d50320bf20e482f97a71f396126a9790dcb08f3e74c22cf9b237d610e1e983d107f654aac20cc131ff960fe4b484b9307b0dd40608fbd231541fe83f909cb07753bc18d583982ce058cb8751ad866a46b2c1bd3251ea55a36b468960aa1b12147a990032a1960d67208e312b3960ce5d49782b0632bbc5bc895f211e5714a0e915cb05f058cb75570f9f7a5c3a962c825258960b681295eab057021c19a831ab0530a247de94612e1d609e8cf8ba0ae1b0c2cb865825865646c2af5d0032bd63d4ac11ccc12f0d608648e86b9121145ce1529172b03f4ad4847581d9fca5e9c582581b92d20c0ca2bd45712d160668dd803f0f215686ad08968b02f339c67d58159a0e3424bdc833306565612c09c08d0631604635d97a6b01f22bc50988b2a7fb56046bf8d731f9e360c8ba93fcb01b423c5e9580ba96622cc464923ab013257458194e12545601e84792a8b00b0dcc4b25803996e32e471187a312f160066838d09279646b2bffc3750182462abfed1bd21355feeaf3942d2fa15fe61658c8ea35b200c8d657f7891225a42588373018a023c84e82d506315fd69549724afe73304bc38ce6afe358c4af357efa99a5e1abd1c9192f455fb64ae85cb1e0a47aabf5c75d2e155fa628e91b49d274e648054eab9d56589474957e7a05e5d3418d52f7973e2e84a9b8f652f494a0e6798be92896304c7fe962917ca2fec9688caf181e33147fd9781192e4b5465594b6aec72f4cbb14e939d2639a4229928325ee115abf2cf6922b95d8e5ee959b17ca5d8abf1ccf319da4ae2bf0ccfb213d4466191831f04fa4462befc91912255f766078ffaafb7423c5e98be4aa570c8c720952aafb30a0c18c57d795de257458194e11fe54ae667f92dd261e572cafa92e52b0235cc6c1917525715f56afa8f812e855f4e08589769f9354a47e457d1850649029e3c71d278d402e80595daaf9f02ec04691f0af9b143c3c9505da0ba25a2b26cce919f63374b2657cb8c26577a8e4c08723915e3693492672c3e5e32be4c96b124a4e1a991d3231ea53c1e48e9692a35f0c0c1ad80b706a555de0489576a6cb0d6c45f892526ca46bc2a697111e0d5f1e7aa97c58aca4c5abe1c96b0eba22fc49290eeaf135e24a6592a51e4746ac6475567905e251c4999566a8831c0ca20571fa55a4a92aabc7512aad5bce4b185531e1a457a82ac7f129e94a663ad884cabff2474aff4e99a7fe3d62bdfca0924dd5526aa4843f12c955264b1891d2a92588c20e841b12da5efc7df8e9927b55efebdf895f2bf255244ae858712d216144b1891d0aaa588c20e841b2f8254129d5c9630e4e4eacb54d3331eb159fe7ce9112a7cf155448e8f3aad5b251cb56554990165522a3bd05f28ed5f0683c89d72f815526bdf895f2a921c9c4b1554992d25efc4af9549083210544b1855524ea24749d5841d08364f9c4b2967f083e106c20c841d082a52a44b6882f2d5255244b1891d0aaa5efc4af86372c4a4a6482a888f1faa144cbbe85aaa7cf25740608fbf27ce030474c53e7a7ce20bc4b6843f12c959febdf895f2bf25aa43da94f32cfe))))) (q (q (q (ReplayFast.packedGroup 6 0x25ac6ad84a3097246a47538bc7180e469c5ee988b1b66619cbc18bd12b36303c7fd8d1b19ba2de4a9092e32f0a2f545f48bff18263ff4b15907325824b247d48fe91ada33cc4af8d8b12ca328c2258caf12c22e2c96794d33096428cbc08b052fc633ac7f2978719fe4ad4a6692dd22e2572c7fc94b52552560484795f5173e2e8468981c33029619eb2e8ff11fca612c58255cd850249eaa45d101226e169ab7dd82512c6247435694091262622c6d99885107a24244a189692df60c14180895f2b4e33744b186ad107a25a48d48d1b079e35ec5e38c0719e6362c9c1896b1ab60e5ca459344adf7258cc1286ad107a247448489692352250cc428bc7180e5024498988b2df636cc6c589651a3625a41e78d7b07b633cc225837312c22e2c9c1896b1ab60e541cb95e7209650b4c098cdd1fd64f22b47d463208d522e4af8965089650b4a45896117164f22913cfeb1fde52c45775825b10a258c4af8969304a489c1c9938312d5489e4b28289244d60964b4988512be60944b252f986ea039418c5825860612144b196250512112c1b9948f1c820c64c1290a512c64be414484850aaa50544b0950310161cdc48e94f521e23cec7c5950510061d447ac968f0a3a594ac12c95d302660941c9938312d560960608449087212c4181938312d660949dd95cd30d2619c744949b284e43fcafd5825a70625ac2aa848508e624749d0945d08ee53d411d9824abf73aa491652f987264e0c4b555db9636041c58c50199d1250ca9e4cca316f2548497192c12f0a2f549648fa9234e2f745f48bff18263ff47f48d6d2cba4ad4bc18bd12b36303c7fd962b195e4b3ca6990a32f024f24675978719fe533496e91712b963fe4a0d92a92b02423cafa8ba1283a589c689509b904a52ca8ded0b91f9e41c48de8fed21363ffaa48c96b1ab641ccbf15227890a0c0cb43895d09622474872844b087211241b9948f12c25c3418c90a50962075c2aa880b2706540ca7a896b2f320cac9438ea92a0a5e4c7af92269def4a849025227a85a619a916d22d12d55c8690b95472e4148b691689b1244d4bf605e92fca6bb56147ab57f78aa6200ca7a57a1a85a606ac42d885128e5e82927c43308ee0d7c11a924eaf4325b47838962a643056499053d992d603e407d93d9200d3e8e2b19316b0f361544af822d016e25ac45f875d30f251ec7d14eab92be08b40b380351d5562164b6882f12c61ab44af896312da25a4c4297a1045a02dcbfb90b702c6059c7de8965016e4ee4a2b80d32c2a50b2755d34f1d56087abfbc9632c4a257c4b68969310a5e84c45830330aa08b405b97f712be258c4b68969310a5e8405b935d22f61cdca118960a6bb258c4b68969310a58944af97a131164d7477b949112c94d764b1896d12d26214b12895f2f42622c9988965045a02dc4b6949124ee258430a893526b95fde4ae8ef312c25fdc8bd93a120325cdcb82896b2bb62592bfbc96d12be622c4ae8ef312c21854bfb92f92bb62592bfbd88b101625acbfb95fb0e0648fa97cc96d1dee24d437c870326b948fe78186fa9def08b405b985d24ee5cdc9cc5491816e43b2bfbc30330aa25acbe49391235e2592aedd3bb295a61a29aec96d26ba576abd0c4b131155f4e58c81092fa562069b7977c9e674f0436e86db1e6d62164b6882f310a258c799896cb107251caff4f33923a251cab2588592da20bcc42896312d225b44af96251e6662144b1896912da620cc4085850b0e58944af896312da620cb11855510162474bd0896531160dcc18197f7213a50b47af9504af43588c9d0917b0aaa202c4b6988b126a5e84356907f29224db2799cf330962622a799c9631e66588c4b6988b21da2592799c95d2c4615544b693a12ade45ec12289610c2a247449a86ad29c63cccb068ef70e064f0491f939925f23b5c2cc8596b103588c4b1988b21da25929b6d33126ba3d62bd0d3a122f6143c823961f043a49dcb9b9406a92325b479b94910c2644dac42c96d105e25a4c42895d2f42258ca6291a9018225b4c4590ed12c95e864ae80c112c61554405896d12be5e84ab793a122f60914c458961060641fc30a97ff123a3c1c49a8f332caa4db44469406a35312e4258891d12115e86258988ab11317e4426507fab4241fa790c963123a44ac9288f211e4e44c2c42c96312da25a4c419885311662240eb97a12352258c4b6988b018e62028d4c96521db0dcc9dd909c9ea327f47bc57a192d622fc40594830aaa5e84c3d8f512e761cac876588992be58944b498853112056c4b1896d3116620c40594830aaa46a411f822311d6587cb9d86ad2ef946a64af962512d2301cc42988902b6258c2aa941512da620c4059483178e2bbc7f7965d2f062f446798bdd2b36303c7fd891d0d5a24d48d4903d12c6202ca41896d12be056c3568935235242cc5bc952125c65e145e38bd515de3fbcb2e978317a2466c6038c131ffa566c6078ffb2c562f749ba91a729c2346c96092c925963fa42aa8d6b1b16402c48e896d0cf619e47999654a0172e34c2f900b2552356c7fc917119325b1c6589781259e4b54c4393a1048a2c0c9fe503da07a5c4445788c9311a25b449a89630d5a24745bc952125c65e145e38bd515de3fbcb2e978317a2466c6038c131ffa58ac4af815b26ea469ca7092c125924b2c7f485551016) (ReplayFast.packedGroup 6 0x3e12bbdc96112c6257c11695a71f465dea895c96112be3d8c01d90e7269e44aca50577bac5a191c41d894712be5c447ce88ad1eb6147c4648f5326b604a48dd91e0adaf6214b6b844b12c95b5ec4296d705122592b6bc96512c65beca6686b5310a2474a2689691e125a344b596d72c4a2584323894730aa22b4bbd895d06ea3904c0988c9310620f44af896b045a515ca1681632eb14b0666e92c0aef761544b2896312c21ad4c41962d12be20e44648647123a5024417883d289a58941b98e410632429498b8f9d2ef6147cbd58f912dca43fc8dd81cb20b64a8436f855524cd5b5ec4296d705122592b6bc965310a5beca66968d12c6620c41e895f2c4a2584323894712d23c2441d96d70d6a2474a26895d24f60dd472096870e620c648528f8b1d3e22b4464981312d6257c1168217295a38ac094942d306d3a7e4ae8375015a3a9c48e95a12e224c9492589650a9a53d4bfb8e9f08720cbc19987fd2a5a3d647b18f57042e0824109974529f15b5eb7d9885299a258c7848969042e251c4b086b5310620e441d8647123a5a344b5883d289a257cb128fa32e223e74456977b0a3e2324a9796e512ca5b5c1b99842a99b5bec4b186b5310a53342258964a99b25a4a66895d310a0c0cb7a953512c95bd6c4296f52df63c244b48303301658944b08647128e258ca66895d237e23d4258896b0e62511cb78828912c95bc639889470c8e46fc47a891d06ea02b4181848524f60c6485294c90dee5bc43818f631eb21d5c3fe90c7101a4922bc8d7912ece46627fdc95f07660ee4908d20f1316484289fd61f269d5336c4294cd089625927f8cff12f053fe68dd93aea99b258cb7d89691e1253347fc85552c4a44faa0dc373288544fe4b0830330aa258c7d18947227e46fc7ce962d0a3e3e443c687892dd14b0668d8b792a424b8c960978517aa4b248d38bdd17d22ffc9658d5b12d6304c7fe8fe925a6428c96b95cb28365604afa8d1319fe33acbc08cc5195e58a4b158c8f1ff60d6c60797132b363fac5e8965dacba5e0a7fcd6fb0c8e62144b0844b12c953362588968afc70a241b9948f1c825f8ca6696b3191e423c9688c9725525b1c7fc978122e24b54a48916f30455e1e6619786adeb6214b4696faaf57589422597ab2441602eb12883d072625ac45f980f30aa2594ad9844b2a8246fa784d6fb12c6155438e880b1e12258cb7d86b512d20c0cc42848512c65becb46896b304a202c38e855512be5894c05895d06ea2474b3d91f524d25bd4916922908ca2324b7497770ea21634b9c95151f2e22ba784d883123a1ad4a8a91f524d2168478485090eae615c7ce56f587a6610c93d8f632cb21d5c3fe87d4b017202c4b1871d0aaa1624823938b1f465cec2849881128e59ecb27905f0ef2602ac2cc2a528ad622e7d5970ea35f12c48d75839860612c4bff53c99f3a620ac0ed0ff244157ee9e295fab04b20f41c998829cc703ec4b583931d52398a81ed1a717f55beec4296fb12c2112c4b256fb92c66214b7d895f12d240f40ea81d3304a059c9c1896b268a5ebc4b25825adf6258cc128969303a155448e93c92a06258cb7d8969303a257cb2d891d10161554c1c96fb207a074c0ea8963310a25a4063938312d64d14bd78964b07342dcb0f90470a1e5aa29e4c95d018242dcb0f93c8a07b25a481e837312c940f64af98852df6607481e896312d225940b18167091e0a24bd7983927060e544b5503d92d255bcb2d903d12d2258cc4596eb270625aac45c0c7018a258c9c1896b268a5ebc4b2503da16e587c4b1891d0aaa202c4ae9503208e143cb54c9631e765e6478f96a8b03b6214c0e896108962592c0ec963310a5becc0e94c503a625a48d49455107a20bc4b590a7303a5314c12896312d251544b5820d041e5bec0e981d5310a259425c942d207960764b18555310a5bec2479825123a257cb128969135612e480e981d31165cdc0b18167040646fc7de883d30b2544486d96f5107220f40b181671f7a540c89b8f9d2d3a47b47ae90a53052569ab7ac95d01220dd4a7a96f51cf1622e4b19885304a5becb128969097260744b5895f2dd6622ac14d50f050e0d0c92057af891e0a241b997af305148fe4058555123a48fac45c91d311658bc41e984b214d5ebe158970ea07b0dcc144848f207a526c7ad8373051240744058555091e2474a7a95052f326084aec883d105e4294ad697af063540f6c1483952e1d5ebe85e97aea47f5414bcc95d8a017417cb17581da03a2094a5998212e214f264b186ad28121b8c934586792c22e349ba94cab06b60d41915173a2e625a2b7dc965310a258cc12891d0d5a25a4b7d938312d641cc6ad855519ba5464c338bc7180e5024498988b1b6633cc4af8d8b089625845c58d1b2792202c7f58fef1fca60745778b05295a540c8058fbcadf72594c4298252df6619c91f896b20e6356c4b18bc7089625845c5891d0d5a5464a048931311636cc6038d8b207a24743568969281224c4c458db3180e362cc2587371212250c76b8feb1fde0304816942b15dd40f681e8ed6a0173d7ca82503d960a3f92a8cc94311861caca8c4ed79a3633cc66e93c8a47f4e0c4b154b592be08b40ad9069285d53365cf8ba12a6e071c193832d23615f8e4b5843506b600fc15290db20020b32c33d885304a258c356896928aa)) (q (ReplayFast.packedGroup 6 0x1fc43ea53fd9946259464c912b1956323c8d59822b10f4294833544792ba029ca234fe38c2a3cda7facff51fc53b5eaa391f4ae1b1224b864e79aece33fac14c54b21e1615e37d8a01272d5ddeacd97dca9231a5c34c8978aad3202c2849568a2e302dc8168965295a40427f5d38312c53dde4b186b10e3a3ddab89cfe525695d9e6629784adc70c3418795e72dc54c166b08d711b0a45d485c8ff5260a3f8aa6cc15b29b1602e35396c2afeb258c5e391a72fe94d7619a832b26b94c16bfe8fcf1afe36048398d59260961ee647912aa88f023486453d9a7b225aa95cd245257157eeafd896a9e67340468951d1a3b2474291bc357246d5a3e01d9214a9335264c1156f1973e071c5d0512ba2de5e1c65192ac9cc703d407c80f71cc55ea62c697a8a5ab12c44b45827b04e2e7abd2cb9f2f4a2e8284ec96906e642727f4c30d28c1557e7038e032abd41fe83f8968a1db25a44e290eca8ef3afc75b9476a4bb3aec760925ca66b1c7c99a52cba5963fa27d4cfa91fd14b3696592cc9fdb3ea49665071a0e23fb27fad0711fe95e06bc092d4a48b5e046765785af0233aa7c6cf8d2f094b8e97197849ffb30547fe578397565e0a915c491127625b29d5cf3b27553ce679c8966a14f429c4b657a1af4225a2bccca172f315bceb798966af1b457cbc653f1ad3a4fc2c2cd85912d15fdebfb8966af475e8c4b357cfaf9e2572ba7c8c92e9d5abe76696aeabc33b24af04e918722057c2159478aa2753140ef560f8e56583ac1cd83912d1493e250924eaf97208cbe556bf8d525afaa0ac54928294e0e9c18966ad232324b485037a06e25b2a1fc7b3287d5936b268966a5fb059c97e4ef7add63bdca894e8f9d1e3a44915896aa3cb1e743cd93ec9d533e5cb8888aca7b303e407d952d27b23aa4205922ca9e32574a9694f0aadb257407b956ca737146c9cd53c3859e0b4c8ca515b8b3e5abc8ad578faf1e35f2c3ccf7d246542f613d92409f0732dc65c8f83217a360a7d6c7331e8156268ae95891f593aae0ae81591ea53e4625880b71f22089a993c40d08163d5ab07c80f23f560de39886a70e315336a66896d310a559c4b14ef397f63fdab7ac80729fd43ce4ae8ec721e553364b6988512be53340ad96f5045a3bcc11f8933105e60dc4b44ef3b10a3bccaf489629de7257cb7a822d299a056c779895d12d212c405b985d2846583c0ec896303264c9c4b6881f1d5625aa993d3271d56286c4b588bf30ee00d48089878a64f257cc4294cd2dea3bcc4ae896d02b608b44b484b130ba02dca11819f264e15a4b078939298a258c9d481931d5625acbe488bf0eba4f0c8f29877007e1e3a755c1db03b2531405b84b11d56573c7ca901128565684825924105b62592877c96b117e1d748775327a12e25947c893bb264d5bd64b698852dea5334922823f12be056c0eb912b2c46086c2588968a257257cc4294cd248a589489596fb12d144ae0eb823f1016257c0ad896d12ba25a4a8389632c3e1554a41973b225620bc4b1855512da24cc3568f20a2571554405900d22021d5c48e87d4adeb24cc41789630d5a5b22922d885248a25b4c42895f299a056c4b484b12dea44ac12280c12de2086a922d5e912c53de63cb8a210f1d44ae4af883d12c6155441888331016056c4ae9137282a520c8678f5b0a122594823963d2c3e44ac4ae85550ad224e4405917b299218349c4512baa0e07647ca93bb20225f42b7ac9690962257ca66815b310a58944b196f5048a0304b78821aadeb1554258896d1272202c4ae8569282a5bd4b1185872256184c35494c129923de48bd92452d1d5bd62aa895d282a15a44b689391016520cb7a917b1e66511c8958f5b0a12259482385a72c3e61eca8393bb30d15bd6405895d29061554a0a856912da24e4a6496f50c26183440b88152e2244acaab8509208e51b4a45872b30155bc64b280c1096243b2a23c6130d521bd2c05c76321a6495ab7ac95d0ad224e4a6491ef0c1a440480687630fd160deb2d9507298a52fa74fcce919ba4c02b43c6e50dc23f6282dc55f248d5b96308929e9f2312c40ec93bb20224652a50c2d705b247c2895d7112aae3d52bbdc80b11865deabacccb719723e0c85ec7a922ad5eae847919caf2f09040eb93a0aef71cac8fd54cdb10a257ca66977b12da25844b480c106ea5e5c417830309625bec81686152c9642743f3896527764e848bd90672b2a2404ad2577babd2258aa66d62512c253344b156d7ad3a5b22a66c95d2a0625b4bcb882f126624742aa907d1eaa184492987dd29e95bee25896fa9e1303f47c451bdab02357c6b98d711b0635fc8ba91bcadf7075cab75885b10a5bec2258964adf76214b7d828912c95beeb128963310a5bec4b48f09299a620c41e968d12d65b5c18283012ef6257441d97ab06020c144a389630d6a4294043896512be569c11689610c8e25aca568f53025238ac46488ad2e2215342c691ecaf575bec4b0873112d25b5c180895f060a3c24b129885299a258cc41968d12d65dec4ae97ab12d25b5c180895f060a569c784822d2c4a6214b7d94cd12c6620cb46896b13ae5dec4ae80ad12c2191c41d882f107a1ad448e944d128e04a485e854d2e2222b44649758a17b53d4c1590bd225643fca508f56af573ef4a568964aeb338ac914953d07aa080494854a18262) (q (ReplayFast.packedGroup 6 0x258ab3ec43f0f6a58843d98961128e611c3bd93492cf94ff6b598f652d354ae64b092c11d6a1ed43d99349087e251c10c9621308e3ae475488c9308a20f4b46896906e6085c10481fb0ef6540cb3e967b2a523bec715569186ae4f12960d2c10d5a258a82cc35b2c2d39e673c8d12a583258475a96212582552472a54eda2f6599c9d04e558f6a1ecc48188ff3089493e3fe9732acaf2f44acd52c1ac423ad44b092c112d6595c41e89e507b21ed43d98f9b12d21eb48df913511de12e47af860f12ca493caf396671caa58c2b2bd2c112d63ad44b487b30f6a58844b095491f36209445f9657097253b2960ceb52c42552496083db07b20e544b483972bce20f43da89610f663e6c3d69647237e23bc25c896506e653ec18c942d214a02344ae87372a0641643784ea7926a5772960ceb512d24b0425c84a31d4e55246c587b512c21ecc7cd96910f5a591c6d98c072c422de4a908b8b172a46fcc23882f1eb6540c3bd8d6d160a41d47f288c9256a5e0c4b28ca308722f745bc952125c62f5c5f4944b257e4b24c2092cb12be436c4b4895d06ea2c146ad907319e6346c4b18bc7234e2f44acd97dd2c5632bc96794d32f024ae49fe97f530625f8c23f83d1211e54b4914971d02520ac416c94471ea5423e4af908f30625bc41ab91b0a5833ad44b487b32c8e1ed44b092c1018a58fc7aa8f5f2ff62592960d5491b163ad43da89610f663e6cb4889692c8e58844b2837329f6462cad082b705620b641678c8f20ea328c65b88c912be436c8398eb50f5a33cc4b496471b66258496083d728f648a48bd873702525f3c7a952c1980e2f745bc952125c64afc4b191a7258e3fb49698bc717aa2fa45ff98412c5232bc66297811ab6346c4b48b8b172a25846b694b71956325cbee959b17a260ccbc1941d256a558c7f792c115dd5a4675a87b30f6a5884aa4882512c625847cd96bf2269493e4b488bf20ea2594ad094faacaf20944b496470f6a22fc89a90751ebe2594ad097d1280b579ca7d547ba8f6501275aceb52a92533275ad6211d6a5524b2b88c912c2493c32389472d22435441d97a91d51493e927895f2cae4d847f5896b136242a44b48eb512c2512406080c5018e599c4ae896523063fa47c38f952b4e3a1aa24d44912c6257c4b4965726c23fac40592d51d6a58844b085552a2211c49b18964aa2308b405b893722f24ddc9d094e52a2245ecb7195a122e24ea4c2b904b12ba4e2484b9062a893595c9b08feb21524b5475a89692c4251248768964a893258c4af896112ca3fa4a24895f12d610d449b93a122f64ea44b098570aaa2474405821d2c3e49a483f978b1e72143ca37524f8d5a258aa24d3a122f605ec0b1864b2a22569cb7187790ef63d7481694491ea9418e28e9062a6c74d8c92753619d6a57a44b154498c1e5122b2bceb52cae42a4af48962a1533fac854565792c23ad4b2b936112c625a49ec89651fd24694060963f2bce25747af8569247d469668d93611fd6356c75a91a512be258c8d38bdd16f254849718bc717aa2fa45ff8b8b172a25a47478aef1fde4ad4bc18bd12b363ff460397dd2c564afc96392cb12c2552496a8ca3195e4b3ca6997812cae259466e978525b2572c4b5907310161554b5790552f4a423cbfa93fd19ce340468995f52b024b9ca228751139a362cb1097712d7635cc6c1917521723fd4bfe8fcf1afe35c46af951f1a1e4c0484e9731059e4aaabb8c9630d5a258491692292ee2119c23192a12c3e4e84a979131043a45ecaca96532f16192c77053d98c8e251c9ec9574a55732dc9525731a55a5cc4c1c8c8ea7b31c74a8a9836a6c33ad4af48962b0b7259465191ab30b544d6b889134a01b403434f91869fd30ac47f45275916641d43248f9cace7152c48c875d101643c29c9d2511e6e4e4c7ac4eb5aa926212bfacbdd2fe957ee65597f2a80b0f8c83383e12809511640596ec9fff157437d5071a0e23ffa927c96b07263fa421c8449016e257c92781db1f2a569ca4f944505ba57ec75a96729d1f3facaa494cd1d1e02dc96a896526c64272a22c0b712be08b410f989b1cd251129b1c0b712be08b44b58963072656849dd822129ca45ecb7186ad28553a3e96a8e8f2b42606c4b24e8fa5aa3a3cc0d89649d1f2594747942d061e3d7415282d913aa5524a66843908922584c42895f1fd625ac1c98963313e191c927962525aa4d8c406927526c225749ec9446a6c3258439891290a3a446c9378ee70f2e1d44b389360a4eb258c35390af13f65e2c38e92749d1f5524c42895f1fd625aca66962525aa04a474789650892275416c896b0726257c094896112c6627c955923b262a0c0c05b9248a47742bc4b5839312be04a49148f6321fe48ec731895f2eca058c7fd4e6392ba398c05698a5810e4322c51c489200611cabc6c7072f19439e87394f4b143258c38086a90bea499ac48d89112c5627e39886a730ad4fde4af97b9302a4fdac4ed6232c3e5ceac4dcf9530b962667aa85f922855f4ebe98b1a9fef469c7fb50c79f561f7419150558aa64152a1cd4391e7e431a9f2d3e512d143ce76290f2a6bb0cbc9ae5897ac9a3f42c4ac1692cb546d642a91b4b12758ac657587fb0fe5a6ac48c5550e3a3c7ac2bc6090e02615a991d0fd2645623e7b58978b09f45748b64e199636386458c588d8aa2) (ReplayFast.packedGroup 6 0x547c7e891bcb0c32094aba52b9ac8e515ab9ec90d145624227fecbfb1ff94c9e58d8b19020e4c9a8a2c70322894c9eade93272fa541aeb12906b2e7a4ae4c309282a2af1ed4b2754cd8a1e17342d155698b1e55a2847cfef211d4a0e3da87b31f2e4a0a95cd2b9299a112c4b252d1928e5742c30d2b9088a2592b9ed62520d64ae44b1891d2e7a25b42258964ae7b1af449a973ca0d74ae4835844b12c941ae95c906b30c253344b2844525053e0e48188ff11514a0e48188ff237d566e707959aa26b288cb8a559b9c1a3844a17506b92d225b44b186ad1d4e258ca6687b512da618495c906b12c64ae435694cd0f6a28944b689351b666184417890f128a250cacd92b9088a2592acdd59b2f9644d2acdcd8b12da20bc6038963234e2f745bc952125c62f1c5ea8be917fe61044af9375244e4ac4c198bd12b365f74b1592bf258e4b2c35687ad19e62894b238d1b12d224d46b5815b1ab6259494185551f06258c4af8bdd16f254849718bc717aa469c5f48bff257e4b1c603984125964dd491392b130662f44acd97dd2c5646ac66e92d12146328c8ab4f83991e202c64b96c719624b3cbc08ca31f065fd4c2f987103421854060902d1e6e4944aa7946320ea3d2cc3e506b92d62084be59135088a2592941d859191e328c941509b998a5e02c30d2b930c2112c4b255ddac3e5962c30d8612bba533495c8965088a25ac4b1892512da207c8778f110f6a23fcb88909ab0c325a4aee94cd12be4ae49ba98611a36056c8358c8f12ca328c222899522062c0c4ae8d8b180e2de4958983317ba54849718bd717d2512cc208963178e2f44acd97dd2c56325cb6392bf25924b2c65892cf2f02469c6b5896d0962257c48289350f5a1ed447f8e5519e62e34c2f949f2fea2bbc895880b248a33fc96e930f2bea3e04a7094cb2c9a547c7f08d7325d65d646ad909b20fe5c44b118f1329065304ac857599ad625b44ae8b0329c2532cb26951f1abe35c47ba917521723fd4bfe8fcf1afe5ad4bac92bca20725a425880c1048a440a835c95f257257744b494cd0622259421d844f12d20a94258815b06e64274b8180c7018a41acae7916728ba590abebd7d72a5b5c948d389629f0735ac7c1896cabbb4ae44b489630d5a5774753896d08962592aeed5dd257254b4ba1844b12c95d0e603895f26ea2de4a9087b30f6a3e6c5c68b9530662f749718bd717d2512cc208963178e2f44acd97dd2c56489cc2f97f519325b1c95f92c9259632c49679781104a469c3d68cf32c8e28946d98d1b12da35ac49a90e922aa229c4468d8b2e865ffcc278963234e2f1c68d8969180e257c9ba8b79086a5ffcc35895d16062bbca7089651946616cbc492452c9a3a7c67f951f1a2a4b74bea584f96063564bd894db12ca61648d58aef309e52daba1cc0712be4dd45bc9521171a2e54c198bdd25c62f5c5f4944b3082258c5e38bd12b365f74b15922730be5fd464c96c7257e4b249658cb1259e5e0435687ad19e6591c5128d1b12d2323c4b2912b248a33fc96e930f2bea3e04ba1951f2c9a328c95692a5196e32e479a82cf27861ea4a7d8aef018251cc5819588abbb4ae4a9695dd08962592aeecd5b12d6301c4af937516f254843d987b51f362e345ca983317ba4b8c5eb8be9289661044b18bc717a2566cbee962b0d5a4afc96492cb0f5a33ccb238db31a3625a44b68d6b126a20bcaee9113114e362c4b28ca3195e4b3ca69978122ae323c64b928315de3fbcc2f97f51f0744ac956924519fe4b7498795cb2bea5d0cac0951f1ae6593497592a51f06548a941c44f1ab625ac5e38bd112c6469c68d896902b6301c05b93c327723b4465b835706be43049415157980e2f745bc952125c62f5c5f4944b3082258c5e38bd12b365f74b158caf12d20dcc6b5896d1ab625ac6798d1b12be056cbff985923560a948c5895d30e25c0cb1197f510263264655948322ae52daa96d52d12c55336aa494ccaa5b57a4356891d2046621289fc9631fe6469cb9255b1836256c2a4fd85d2776527a8abc95f22ae42cc0da803d227e4d02a11c0b7284561ae4af815b30d5423e9589832afc7587c2aa91f49ed7600c7b595b8a5734ae43568962ad4f5a9c4b05831896a25a29a4c75d0f214ae64b092b912da23749a487310c8e59f2aacc21121d959f64b6882f1da5527ea4f9868a0d707640ed902530d14e664b0896d0c2a4e649c9c6f127261be2c02d0ed27413ad615897d0aeff1554bbf5349a6923ad44b492b912da24d4b2387b512c218544af89632a925894753882f300a41ac9288f37209656844b288af2e0a0adc16c88c912d659f48bd873727423becbe794a11ce650b48528e4d0dea556491453fb8e6e25b430a8f3127f54f764b484b127ba61729fdd3fb0de1440e88193a09da725b449a89610c2a419ca71939927273c049c955598e065562b3ec9610c2a4e64b2a506b92da24d44b086152cce03047ee93992caa257428f906aa6933ad43d987b51f362582884c75d101622fc45787910a124422881c96906f203049dd9102a58338dc18c562192d20d5c1b79248af2334241999790a573259495c89651d6a25a421f87b52c421ecc4b092c1128e611cb1f94fb05b23ae475488c90d7a1cc49a4967d0a3e3b4c38c961f3062591c9dc896906e6033c06b967b1f5e08148f05831aad2)))) (q (q (ReplayFast.packedGroup 6 0xc0cb4558df92ca0df41449698b1bb25ac30088c12675636e4b68487072656b29ebd5a722f158ceb19860127ae4aaac6cc82522a95f7e49b87ad104a5f7ac6bc28906fa0c92c6acf87027e1bc2c69c58926f95c3e247970eb1a355144af523ba4761e62c67c489223163364af812b03624842ae2d4f32bfd47b62a2855b23d95cc64b68289260d3fee7fd9730af6b3fbcbda54d5a9aa57144af58c38512630ac65d6bb08da51644b258c9ac3e1c7410e4f8d9f1a2e7c971952116f22ddc4df8ba0a547259c4068362ace71ed4b39518386b6460a9b2d36512cd613e3c087570f06613a8abc6bd22ad3e467c889689fef3fdc4b153fb94224feab27c6bd2c9d62ae15a98aa9fbf3f7c951523f9c0a48fab4aceb92d295dc67ef9770a73f4e7c4af56e393b25b8ac59c6b53165398e7608e62a5574aac4b55511885654428b8c2b522e15b3622596ccaa9f0a9caa75055a0aa259aa22d44512cd602e399980aaaaf1eacaab55678f5a559ac63d62511bd63164878a2712114a2e151928aa15345ec85453df856e4f7aa8cc9172a313fa61d48fe8af531ebcbd457c58f5e5f12bc9c1d72f2538467088e0d2a6d384e70b8e132a6d630e247831aa6ab233c9aa52858b4a587c94253e3a8524f8ac60c2b1056e50a4158942d2b4e5baac5fc8c70c6e41d2c5ec8252601389e8fc8e2723ed62ee4129754a427484c4af536792d6208448d9366a1ef545c87b8966b17357547ac5191a322471ac0fd62511615ed6bda981eb16f4004817535f92da4d7c7c9502f92ca40bc4ca91f8a0f7230483d58b5ac3e1c7c11058b3928e53da90cce2d2431487e4b69223136e487ac4ac4b5312962c6b5d8399270962be8e693849cc7257c8be88c71cc562b64fb9336b15712d4b1d94a8a17742ec4b658a98d6a246c487547982e612d4b1d9478b14f258c48d94729ff70ad44b251b3a366258ac26c049202d45864b0824522c1567eacf984d021a43fabb2cf87243d398e2fb91fea62b25a425a93149df725741bc80511df55c761c884b5056a5c7298ac2b52ee948ee4f88794a367153c8d94ee1848250a410d57cd9eb243e4be655959372486a898c71d0b461694287854f26593e964b2844b00a23e94b4c563392c61ad44b186010e3658ca955c60112364812945c28525155cc64b283731f7150ee31e943aa6ff05a4bc9897721f64dfabbad77512d14c0645f9110b03f2e2c4b0895f16ee473cc0f56abad5649aa85dc83311aa42eab5dc4ad12d13c4e4b68f131ead5dc695197dc9fa34b947e855558d6a5552aadd55b12c545968b28962af4b3e1ca63555392c24c747ab81352aa54d76199935cb14b257407a98a4a2cb1ad438d9164a07b25b40d881b5263a0a0481e569792ca0df4b4b52eda5da073a9f9d26b2446397ca95536ba6d64fcc7ac4fa593a2482274fce9f0f363e928f2c96324d24794b2c4e8fac3e08b42d0523faa1257babc4c96102b65e228d2cbd117d6512a8a9c9630e4e454a9ecd5291f7151beb11904a9e73155440587d4af17123c19255339f7a54ca71cc95d1ea647640268efa9c6b38d471c904aa0c72324463920ea713259414483732d320234a16585786e64ea61448e40afd75fac4b55171ab425d42b3ad52b21fe59d4b655363a9de49f281ed52b20614a8e7f792bb172a60cc5e992a3207a258aa88c8c9207150464af863328214b5635991ec9d0f25741bc80c12d89502e399940a9e073df4a7a588d90166232c3ac95f036a00ecc3a4efd9dfa3c0ca7a5183901a50e2c47c7f930a22004c475791af22341a7fbd2a71fed47264ae80f523915e3ebc78d7aa42348444af544990163872975c5512a454ece17d921caa6f2e7c5d0953712be473c4b093b325d542a685285bd23e13fae4b6934520614d8625184ab12ed51ee49a855d0df94cde4b1891b24cd5fee1209429274152de4ae90ff278a011411e81031f5d590e21794aaae3b10aca5551899c1a383c7089188aa8b551415a89689d3f4fb43ce8fa4aa8b251caa28e9f12c65c7441e839b073a57fcb218968ae3b3a7c4b189472e3a5644a5b8e9f12c6251cb8e959112d25874c1894faa96f52dc9be571dae3a25b474f89632a8a251c222937d2ff6258cb8e8947266d5fee4ae8051048a0df4a5b9603092246f4bfd80ad12d15fee4ae896d1df63ebc07b90071e2743fc13f9222ae3b3a7c4b189472e3a1624789571daa2a57faa91c80b0a26167aa69c3730092013c7de952aab13144c883544f85fe513ab4ad0152d293a7e4b484ad1d3e56242c4937d12c556264ae830312d20de4060904aa54b0ddc24191caaa8b258c4b5871b0aaa5512a5bd83125713ad61808eb4afab428c96b4e9f92d212b4c0d5789acda4632c35c24f30f94ef611c93bcb09f4bcc88352038d22480a857c91d215d4e064059380a0f725ac99692052f6241eaba1c8cb0c0240e2b21d8312809564635a891d2e795b3624782892d993c4e4ae896930620304a7d575982e612d421052eb83763d5aa4fc37912d1580e35a96029cab3d5c800804905d561e68529878af8f0edc9115005a00a5f1a978d2f12c255b664b684852db1440e09a81aea5df4bbc1b3521582264852c3ec4812e953d2ea94805123d1553e2179180aabf25b4242955eafeb39d473d82eaad4b257407a96a4a37b25b409a83fb24413f46679964d261e) (q (ReplayFast.packedGroup 6 0x4cd47a58825128e64844af90a5231a4d5ca86990ca31b46344b0568da3d225a4060895d2d1a3cb44b391570e3a258ab46d68d23d23eac4b0991712da251c90c896b104a539c81889690182257410a820732424cd44af89651cbf25841b9844b1cbe6134a95568d928e20f4c8b896d23d248644b5961d12d25a3406380c501824c7c4ae86bd32421ccc99497510c9a193c89c8f551e5a5d544b1513992ba158c89c8966a3d347a4b0e8207042a48644b59917323255944b6913112d20304b1d80c7018a4c7c92e51e992ba03044b4525da66a257cc9089470e661af441e968d26525d1cba8864d0c9e458c4b0896505120dcc92e91e91e965da480b920907ba60d292ec5631eaa49744b3532992c256844b2828906e647dc7a590a526520c62898d131018225a2898c95d3166258ab77c8d52ddd4e1e2e59386aacb559490c896b10d621b4b0e8969016e03044ae9539220244c44b1556592d2646441e956530220f7c49a9254b0236464ab2981112c20854103935f2ed20304c89535f907a24d44325565b022251cc8c921912d60854103961d2aca4d7c4b480c1240a246c4b1520592ba25ac45f8f87107a48148fe8f151e1e1d643a9910123c654a47d084191d5246fcc0799150e225c0477891eeacf325ac48c97eaa6bf02dc4b455659f0e258410a82072c925da4c89d61d12ba1ccc8f4856312c6644c4b351e392ba1ccc8f1581192d203044ae98b312c56466c8c896112d203044ae98b312c558ce35e96caa5df584c97792a2b23364644b458dd92d6258c48d895f1182637438d9632b23364644b3570b92d6207c9968f590eb25c2ac8cd21912d62594412991701822574c8c821503f22464a1f90ef254260448ab871d12c5604635e8825128e64841b998112aca244c7cb896d26be48ac8b8844b2cf204d4c2b9908b2430c0c1838967128e4b12c8fce851ca964769158489121d646e09981b120a16466060933512b9484e9509212a31b04ec8c6817d2471618602481b5035d485e01e81b5242d5a664b282852d31645e90c896b322e259cc30892512c5645e3d68966ab8357044b054c78eb248eac30c94730c14e9e4b0805112c204ecae0c44b1f414f1e2849046a0b7154482d59158e1a1c3c8df58d3889e3e3a8c7d71131795da6a9496250cfa3e82903d1fd140e481ab24d6252c9148664b480c724320314ae78947268a25b441e91dd12cd62de4b282a5316d4ca6915990da226259a92bc8cf24ad4866108921912d203044ae990d018a2594a1682b52b42251c417943b12be5ca44b082152652259cc898962a053202c81451ff919618048ff57a5a73e3d6290cd21912c538864b081b51c4148664b3896901822574108896d018a6434b3d9219285a2592710d34f1c4242fabf2c42929513c76ade8f1d2fca54da994d6b126424ca4bd24e5988521114210590db21a259a730ce611cb2414272fce651cbe4142c26c961036a6132994c12925124ca2c86c2150422081c0fc990d2ed225748c78968aed36434bb48219042a0844b0e81f931a625a4063991512c662cc4b093212bce62cc4b093212cf6628c9e383bf1d6a259285ec26b2179416e2e587f120b564564b4990d042258744b1871d322a24d44b689472cf6570447b92190c9e1934c0893a6b22b258c38e99151d7a3b04b275915b1a6258c10a8211322a04a4b588f87298e4864c89896cb22b5da44b489630d4e579c7b095691eaa1ed4bd359138e3a251cb2787b31e0d48669449218b1a75da44af98d312c564461b9924cb21b25a4060895d018e0844b3d880b321a25a4060895d3166258ac86c961321a579c7b089472eae25b47de93253222455c38e8962b223490c4b1590f8a125822c86c94725125d5c4b65219b1662582b3cd679206638c490c55278aaa549ac74c3a331d1642e7d582892c9559de4ae96472629561e7ab931d0076561a7f1cfe312d94ede9db9676aa1f123ca87590992da3d5c834828112d6488c48c88252af25faa893d5cf1ea6400cbe8c26d2fa1404e2429012ad43385470b8965054e400413f843f2d413c0637c8f010de14246792878f2122449aafbc75d31fe51129e9c0b701924df2c83c13b206d63fec7f87b30f6a2094c8393d311fa57dac83c7b32bee1decb4e590581823efac81c37312c963fec7f895d320260c4b23945912c964069be87270aaa280ca9158ffac8e4c544b2547192be144ca3858fd92c214743489008a54b090c22192a4ae93257cba48e28b1f71eb44b352478aa6491aaabc8312aad63e68bd8245280d48fe0598037247d41464b0918d132a4142bcecf1d2f3a54daae0c6bd2b8163de7ca8472b1eb18f431b8f7b2dba2582c3ec637105e23544584eb19d663ac48d8987cb1e7075cb2bc963178e595ac78c1672cb55a2e412968a9ee3249438287fb11023dc2714c95f0c6e4bcc71458ef92c624742aa9268aaef0904abb58eda2f61cc410f4e9183b25ac2c74c42f054e52a2b45c91b3189639e4b498e72d1625b4c748e91056a2592c74c4b512d1639ec73896712d61c5c962896906061624c74895cb1d70ab4bac58e9a62a2592c73c96712d61ecc7bb951ab1cb0e048e556119c8a5842b45d68b095e58744b292f592d20ad484e568b905e5a2ab08d2a32c224bd41b4568b8e2a1c5c49a968b0b12257498a8964b1c706c4095818cb1c3) (ReplayFast.packedGroup 6 0x4c7c409896505120dcc2588ea32a06258481798b708960afc160953122c53a8e2428f5b25461424b8895031d423a94751960908e663dc4b590d930d207f41358e211ead4a4609d9290a9531ff4880553183e654c29a4d4f312d212c4afc8903144a1ed4b23816926920e8c4b28373056a63a4b8e94a92e065c44877967912d623244098509107e1e429a4c9652bf205a498d94f31eb625a425888f7120624143da964706e64bd415a9703018a204c87e9399085e2324215896b0a125c449a45793901614247475399a30210844b0962527f61cdc9cc531ba9e63d6c4b484b12bf2240c3d68a250f66591c24481d7263605a4bc9913712ca0dcc97a92a5056a5c0c062881321fa11cc9e38169291e62ac74d8e8921f54f1e4b693c712d262540b4842f119210acb93934112d614243ae961f2e9e4d24b1e94d92a0e42448bd8edaa78f4604a818960a63757e44b487ad11fe4c6c0eb94f309624f1ca8194f2a78f2584a6c961f12c6155440593c6aab7258c2aa955aa637075c4b484b1016e45e498d94e52e6e25844b283732f425c34bae95c8a387240c47f87b50f66470cad0896929860ad44b251c392ca25a42588905144a1ed43d9964706e6606cb81946f10265092a96c7c10f8645fa953d2a72a5957e6afc895ea84b258c393855526f250948fa55f98f661ed447f890312ca57e4b3b96bb3202258aafcd4c32bf25c42c68d625083a41d2b24c30321c9497e92f895ea4373e7cb128961243626e4b24534788564d1c2105385a70a6342c69c2510706634a82cd05912d15aee4b483032d7651628fbc96523ee470c141915902ba3d4a7c7c48d1f1d5a964ae80ab04825a927d6c95d2ce23eb2aa5c961089604fcaa5824d00a25652a49c9252925442e242910aa06b0c0c8094ef59dea40d29b3c96b123620849b38f59143a5782be3d7c724814ab69ba89609c8f48ac242890aa1632574048837d2162391cc6153b79eaa17dc9db5787af0e328c956535f88923e3ab3ec96d11aa59f2aa5c96100a2112caa55811b2160c6280bc44b1f6d5da6b1a9710a3cf259c3d692429dbb520476e91e6a4bb62847ac5131915656847db57a78d825e9aab2c2ad095a108272cc2a702e63962c8cc96d026e0fec7c25755a8525bac7a951b5909e46d2a40d4810b4d549e2e787232a4d4d0e4b585f9268544e6b1295291f6d3b5615284b121393b6e76d8ed520114ca64ae8375016e4722a73c60f203d455ead0924aa9fb3b34a7e55539a0e1fe468456738f5a580ac6ec08729de03cc18d80ff08fe25da8c6c80b2c153e86aca8fa09e47328c4b292cf25a63c8cb14559d9c4e56748fc4e5fab424c0270fc9671c3e55227dbc96506e63edac54c7b528ed5feec7897fa9c3f545c878576d82be5db4215882512d55d1e0ad902aaedf24acbb7569992ca0de4b4c50f784da43dc4b5568d9cfa62144b355b192ca0a0cad8527b864249ec852922b0de156c615991f69e3725845c591cf270d448e8d29840ad9f5b3c891591b92c2056cc8d50cd917e1d4c8664f259e4a3c6c93151d790264ee2c36c23b30d9645e4b4921912d6259c48c80b701822574c8b896d103e587445f880b286e5ec488091d712c55ed6bda92a8ae5f1474b974e6192be3984ad854cdb236258290bd21712bd5c9e4b587592e4d4d064b5880b0eba4d04a6693a31eb1645e4a399172d1a579c4b4568d9c0e5a3484b97471c3e081c10a98a912c2112c72f9219042225a4c55918d31b95d1e7af921912d6397cba397112ce6259aba3c96b10425d1c428967912cd63764b5882112be18f4c6e58a9b15262cc4b158a992ba03044b44e5f9cbe25a4060895d3166258a72fce5f243225ac4b0882531523e4c09d95e712d162a690c896b24561214c548962b22f25a4060895d322e48644b5968d042a081c15883012aa662cc4b15553aaa648ac24298d912c54bc6a959222aaa70a2484b8e412aa60c8a72ac44b23b65aac7e58e5525e20262b1ad63512d564364b6827f07f2487a967d2cf194632ba997d0a527824cbabecc563219d400e7a990032fb14ad67f792b4aa1b0ed41dd9210a6af03d404380f2aa97258409f954ab1e7301cc7997dc9ceb39d473e8322a3df0ec4a925387972a60ca903d20712d53d060eb94d8b0d71294c35579d856a3be64a39729905e5ca2aaac9330f5a244ac82c4b532095a461af9690ab5325741ba95a8a4b349bc3739262a4ab25b492a8a2924b1582e289960aaabf25b4225955eafcb0a9cbf251e997d22ffa7dcce272a5556264639588a46b182491a4e5f9cbe03044b44e5f92da397c7dc895d3166258a7dcc9610896259272fce5f12d1387e4b283a72c02477c70f8fb89cbf25b4c8b896505122574b469097243225ac10a8207018a4cd4c90895f1cbe2574c5989629cbf397c4b680c7018a4c7c4a3883d243225ac91598a912c5397e1918e411cbe554c9128e532859554e4b2828912c240bc2258e811c4e3d5c8b1933512bd45868b09552ad1b25a4060895d2d1a62cc4b1568dad1a47a490c961d12d203044b1895d128e24d44b588212aaa602c7968ef8aea33e5cb889750ab7f56fcbce4ef992d6246c4ae87111f2e3be47a0938723dd3d2e2aa85aaad1b25a44b0896d2d1a1104c8b91e9243225ac10a8211040e587406380c5018258ec4ae86bd0e6625947fd83733156))) (q (ReplayFast.packedGroup 6 0x48fe154923ead2b1afcb4a529182b24a42c68d5a131a15e9e3da97a6aaaf1de4aab4e639d7a398aa7ecec529f93a8697985fb0cd96016a7991a8a50712e44b458bb928e62eaad5c7bb2b5557e62aa96e8a2474b248915677ac8e416281ad6473106259ac54d50331525412bbfd62d2d59551ec208fa8a247448c7d45717907a20948c24ed39fca4aea907c13f2cc55b965ee91a723d1416e381905aa76f3e749db4e718c6612c49e48f9d29ce53ca75cc969096a05a47cd896d106e1844906904b1ebe579c75c88d52e06204ca378e7112da5b944b14e7192d610ac21095492a2e39c490781951da6258cb9193f1290644f4aae9716a41f4a8490795472c3e5dfc4b15815b02a06fc0e09852a9bf48aca6f4fdb9fb640d4b3b8964a06b40d47ed895d2bf22594941896909620304c02528392ca40d43d689691fb625741ba95f911ee240c48288ff0f6a1eccb238f97250658947508f9f2382486c4b096971ebe393c7298e4b025e53ccb889751309a22ac46492731eae4ca4ab489629d4325941ba896d090a54d41448319214a3a844b087310de23e1c30798b1221549ce4b2827d24e64822b4bc96112ba0dd4be78965285a5a5c1418e3923b247dc7d74ea192da2594aaf9388a06b25947ed895d048a25843d6896909624f94ad0964706ea0304924824122f6240c48288ff0f6a1eccb3b90ed308a62f47cd967d12d61214a478393206a41247509018b1630e4c1d1975112d53f6e4b187b511fe3f6c3d98f9730153f6e7ed8963316238d498d8f5f12d212c4afc88f7120a1eb4512964712ca0dccc0d909d2e0651bcaf388130aaa0a0ca4198a11e825c8cb0f924f2e8162862aa8613314253047ac9733225a1ff47a18323090a49527edc969096262c47ed91c32bf238d44b187ad31624c6c7af8a252c8e15544b289692bce25b406280c7263e4c9424293f51cfe0a1c25893e502b60dcc22598572fe25b64a698e55321240f417583b51c5a5c827edd09d12c962c64b1896926363d7cc5880c5285a2592c58d5f912d212c471a815b2636241451298b10bf25f8c8768964b16357e44b484b11c6a056c4828a25316225a425895f91c6a056c85a8fdb26363d7c8e188f71206241447f87ad144a591c7878f110bea489c237846930ba4e8410e917b045e259437883731daa50b49dc90a5063e48cca4a9610a44f25a491382a512c9489ead088ab119225a4258815b216a53046ad896b16f2548497192272cba2f5c5e391a5257e4b2460398412596595cbee962b259e469c5ee8bd11b16346c6798c8f2d36325cb63978112ca328c15b82b1277650b48eb93b91956626c9d0821d28ba608c8bd8247048a587c11792450aaa465cc38904719fe145428792dd261e3b5ca1e95cb2bea3374b369681090a5252c58d7e321da2592bf1d7e304393f6e4b48fdb056a25927edce35263657e4482964712d23d7c7ed8969096225941b992f52d764604c5884452a9e5c0c06280c72bce10b4991828323f23a2c73d92ee9fb73d7c25883ad2bce3f6a71ad5f91c6a05a44b0931b1ebe25a425888f7120624143d6964712ca0dcc98a92f5056a031406395e72e0643f499182832a22259415a837302d212c42428ffb31d210fcb8e8e752c26389c850551192da2354a8882b506e612c40eb92a52e46628c7448e9b1d424dfaa88ced32a224e627edc96302d20e64237896b31923f6aa88cf112a21428613a90a11f9138d64b0931b12d257e447b890511fe1eb451287b50f66591c7cd8e35090a3e0c71a967512c23e6cbae5675890a25847af8eb912d212c4ad0984720fe589406280c72bce259498f828706e6615cb3a90489f073e0c4b2837330ae0a2418c93fb12ca0a241b99625090a3d7c25883932092183c87f8e2705624eeca1695e72ba6465a9fdd8bd12d559d6b558e272ce938d64b08f9b2eba25b2769c9610e6e3b4a98dc8f71206241498d8e3512da4fec3da9711238657e498d96470f5a1ecc3da8a2511fe241448188f729e64d2471a985f12da56945c6944aa7f725849fd873711aa3b4aa25c9690962489cb2e8bdd16f254849718bd717d2512c95f92c9180e6104965815b27ba60e4c3897632fba58ac96793752fae3264b639781226e35ac4b68d8b1a3633cc40585092c7a258c2aa951929065e4cbe490b330b610d4922921719fe600496e930f2bea3e04972947f101644dc4b194810aaa4d54a3994b31ee2522aa3fcd5b2b0235cc6c1917521723fd4bfe8fcf1afe35c46af951f1a1e33ec66e8ce69ee3234c7b8947eb0bf25a425892272cba2f745bc952125c62f5c5f4944b257e4b24603984125964dd40ad8d6b12da362c68d8cf3191e5c44b1495a5259e2e34c2f97632fba325cb6397811d1e056c4b484b1016e45e487689649d1f44dc40585092c1258f46ad8e8f01822c0cbeb912b248a33fc96e95cb29c22bbc4b18bc7234e520ca6590b31fa13a3e89b89690962258c2aa9793043a43b44b24e358f5a4c6ca798969238657e447b89050f6a1eccb2389651c6a56849dd82b1054a12c489b880b0a12540cb04896112d6056c4b185551d1e087494895e69c6b25a44b28373090a0a2418c90a5291e615c7ad84b127ca606c84e970328de38d4744931f1f96025c7eb91691d46056c105816312c211ccaf5851f0e6e3a6c73a91eb1e3252a419b4ea39eb6) (q (ReplayFast.packedGroup 6 0x5296a52842b12be259c9e98962a94b12d41b982b5294a4d3482554a5a94a3c0c4ae837301224dc402695a90856257c15a84b512ce53ec4b1891d0d5a12d41b982b520864274825951d2e7a3ef4770928d0e2e03349be54a58856257c4f084b506e60ad4821904b2a3a4d344b394a5270a4f8c85b95ef12c60354c8054a5856a0dcc25a896720964d34183909d2086204ca8e842b12be2324781896111aa5294a62942912c63d6c48e96f3238e10ac4af89671e06258484a891d11aa0c1c464854d202a3d5481191912ae250d28c8c95f12c24644ba451c79e76471c85b961f1e3e5d228e3c9610e6a18cc8e354a5896a0dcc15a904b269a3c0c4b088d5060a0c1c82188132a3a10ac4af89e112c65294721842b12c20ad41b984b512ce258c48e842920964d3418390431026427446485530a9a40fc4b182b506e612d44b3904b1e060c1c84e89472b2140fe10d917b207e10ac4af8f0312c242544b3891d11aa142c7aa946b056a0dcc25a842920960c1c821881311921de49ff546b8c6e471a81fd03f0d8a55c4a358e289c87390c4b38963123a258476196f31e1a5aa435a911f1eb6147c31a821b25423d4c8bd975b2471390e25a82b506e6412c9a689612ea23c0c46a8967060e410c409842b12be258c48e8f3b0c6e471aa52d61f0e360872ba8d17b0e6a086a781c96d051210fc78183912ea2529487f896906e6389a781c2b512d1510ea218f02af17011c17554a5811225b42478391294a3e1c9078289087e5cc44b3896906e65e2c72298c3064a3ef425a896906e60ad44b08e432bae0a247228325060a0c043d88f7d27b23d941c8843f268e257c0639043101a5abc97987372325575e4ae80bf2bad5e2e4b6848f241e25844b493d906e6022421f83912e625e2c4ae9371262a01347de53d98c6e5c744af578b92d20dcc15a896712da10fc1c897312f1625a41b9896d056a123c907896127b2259c1c894a51f0e0a24ba8843f128e1cd486e8897096a5924c8b94fb2bfe258abc5d71d096a58544af978b12d254749e98962af1725a425a95e72a0242dc82180d93202258ab24c4b5011225b41c8848f06065924bc583b32f8e391421096152a013a2ec0694a725615a66257839908415b4e32096d29c1325947058e09285a5a62bafc8532ebd39b6ad0943aa0bf251cbab55f1860657c44b68967060e258c48e93daa7df155428a9046abe3259c1818307060a0c04028837d0512112caf88245018254249f7896b104a246482f94c526325154736813f027650b47de82eb20ba3a2cb6d4e6dabe2091418083052a12259c9f7896b060e0c0c412891920be53144b19409289a112c1448051035e39b473281b1244a257c42992aa9cdb112c18083052be254240288245035e259c18193ef12d6246441280c1060e5154a04821b043e258c73682b71ce65fac4298f929cdb39b4c69844b051201441be82eb20ba38c474a8ea527b639dc7ab893731b94aae46092aaa0bf0c041829509018209141838303043612e4b1753efabe2259c181830727de258c48e905f026a476282fd3db2cc54fbe9f78301060a57c4a8480c1048a259c18183072456417c25c96e712c5417e10d94c512c62474a2653efabe2112c41e882f28324764b318051048a0df4060831727de0c04182950912ce0c1cae0950320bd47662258289060a01441be813b23b24316a1682eaabe357c44b38303060e4314181894712ce0c1c41e882f1f2648acb018962a18b620c4b155f1860a014475851d982760c048ec83031f7a50b409f82452be205c486284b91d164172862c13b1f7a0c048ec942d2be243141228f5b06060c1c225828900a20df4b7c8967123a258ab7cd62f107a3e7441c882f0d825be47899487010e0c6cba680f29d170b0474584b920ba086c10f80d51d4a544c951916903c13fbe7f798332f065a0c95a4e358182091410d5215a63a48547ab4fa19f42258280cc963234e5bda909d61f24254a667ac932d25314ca69948962a3ef257458194e1256538e6c198fa71fc962c6047942ca6531ab47538966a4e7601c7d392a8aea325b421f921eab9b4c74ae68e4ba63a0c9c196966c9ca7014486e504daa524132806c7ef29224032727d1c525e551c639394709f8301447e056978e621bc290dc9630aaa24948a9520fa41e25b2733ce6712cd3f967f298332f065a0cb8951c19da62e54bc18f1b16f25c4a89ad13512cd423e4af8b77239e423a956d2b1301a2de48e792ad16ed44d63ae8925226a4e0a891d2c32245551e8ce913125925b94aa357e3afc6258a7bfced31efd5e166639784a48b331c9225781998e5e02967ccc5248958aeb1592ce9f3f58ac6585629ac524b3a7fbd62919615f765fe97dc9f1b3e345ea51279f1a2f5a95fcf8d257d4b8e9718bd4a2634b8c5eb519da5c64afaa6ad4d523394aa6a6a92a8a56353545e94fef9fde4ac295dcfef25753f967f292b09d273a4c4b64ea19d923a829dbd69d276d49eeb91927aa5274a4c898558782b6561ac27d84f12bd3ac64da89651f6e04eca16564989625922baad5a72ea959f6b3e89609cc339844b04e219c42257a756cead1d61409681291269fbf3f7c7fb54df8912537aa49d49312cd442e885896ca9cf18c4a734e5f856a397ac35c44f30d55f4615197d0b1cb0924c724e9187423a42abbd57712b9) (ReplayFast.packedGroup 6 0x3c22922c8d51fc541068209244a923445caa99490a3232c6c2f38b189e6b2f74bf798231e6a44fc7649190a3a32574048837523a1587643f84132ac55246a489626ac0f0dd4b034e15808a42fa7a5c303060e4c62909c303060e5642710ce211ead3a164a38e852426259ac83c96d072e641a742ce8512ca1ad44b3891d266a25a44ae8051048a3d2c4a3896d0c7a4cd44ae80511c2a25acaf883730512112ca8a961d1cda4fbcb65906f05d65214b3181352e993a164a38e852426259a742c9690e3a25944b38e8510725f3cbd3964eaf9f251c38e95152bae257c4b6895d00a20914be74e8592ce24744b2896906e625b4144844b12be1ad44a3911f27de5b2ca428e4102b63a1435a89470e665b0c326864f1c513a164ae8051048a3a14144844b026a04ec1b9895d27ce0144c09974d21893a160d792251d0a4c72aebc647306d39e69fe8e78a47325b41c98e48aeb7604c9a2511f86060c1cb17585b9932616a714c967123a1554a798fa31ccd633ec6794efa9de392a70ac8c1104a4a4aa7ecbf329fa2fc270bce171c2a5acaa35cec31d8a5a6a81fcecb1d9a5a6a721ce0d1c1e5aca80ac6b5202950d6647987b22de4912ac7d58f2a3d4646ade987ea5834b04a16536bac3e5d4a7ffc7031ffd4cee2a687af29e9496e92d933b26d5405e80b8964a04724ccb645343a65a25ac4119342af0f5e1c6734e39972a38e280ac9472d15471e7af942cade70a94c8b909ca0f725ac40f907a9d57469c7fe5181856a46028f8c95d06f250b405d8e3723e142be4b387ad215d3826b5998229e6b608cbf78f351c1146f68de8f12aeaf624ca684f09992e3c2278ed80d1e3a4ac2907c96d091e483aa5bc95d21fe0414a5b5213a4265d5a7d0c13f08963e82704d15d227d570690c904aaf9f25741ba97cf2b8238247555267856a62ba909c9471fb63c1a784cf9f29493d2e289895d10164df47a580ad1e113bcec038ef2ab83259475895c09f4b2594144837d1f494d9e7628ec91d9a4d9a7ecc963124a3f648af921324cd5506b12843f2a814f8e464842b22215fb679d97ed1eb13a2e5c5896123824acc7455385a38240229f7d1131fb6244a804cb8b12c22c0c57794e125664a02a68d76729a25e12ac9c51122ed3c366798cfaa15f42bc4b35541889655044545231adca2f248d253e7b22e41babd2c95f231a5e92868cc971fed63f64af88c71fa93d2e38e8f4a9ca754a4729533392d212b497a55ef92ba0914b5e50cb896238d277fc59f1dfe56ba9b7d8ef12cd3afe2f0854f0b3d50464af871b28213aee75d8ebf1d824dbc8658e66aab7258c35a955aa51b204c87855b1993245ba8a3d17b0e66086abd9d7b323655cf6aa293df12bd4dee95498072b7a609a8fad26923ea4decb9d550190165e8a940c95d16064a047455565885e5592ac7ccf32c994ea624293a8ad675acc4b254e98f7253a2bc0d0412f01474e4b683fb23a547367f78f1b16f1474e09b9224a3832e2c8e054a5af0a41066518caa9d9f3b3c4ea9208aadb25741bc956c9dc33b844b44fc392ba01347e14ef39de64fe2770c963096a0ad4770991712ce5f04a7d8f032082257c4178169294a0dcc35a891d2486474c25a8f03105e3b84c8b8967056a53ec1819882a3a7474c48495492d313b8625a904112be05a415a98951dc25eec4ae91cd216e587c4b1896729f65f042aa904726e3258c4b38555123a143c28496a89d73142473351cda082257cc4a84b502d2031406394a5056a473421089672a9262bc4b08ee12f762574b8e83732a72540c4b1951712ce25844ae891d0aaa5bb48f397990f6a591c3d98eb8b053259c3da98289dc341044af9895096a5c741b982b5298a074c0ea89631dc225749b880c72bce62bc8e68fbd1ec2258475a89672a2e247440596ed2a06479c3da8eb8a6e33b844ae94c52082257cc4a84b502d242dcb0f8963096a0ad44b398ef123a1554a7d97c11e3e411c287979a9d7353cc4b484b52e06204ca3794251d713b864b1904112be62540b484b5056a030485b961f1dc24dc4026958f0a2a54e4823855512cd3b8615a951d1dc14106a5284b5208254044b382b508425524b9e896727a6258ab9ed4fb2f82490c4b15501aa025294820975912c2259c1b982b51e06192c0bb934d2e7a030406495e712ba0a0c75a91472a2e202c2899689083e23547bc91f92b6243e4a949150ae7b4d3425a8373056a412aa80d5012e7a0ad425a80b706e6412c9a680d9216d5cf615a84b5016e4172a80c967056a12d4c8b94fb1e0620bc84e988312c541061cd839d2bce0ad482084b529f60e6441e89633106259a820c39b20825854a8084b5056a3c0c4b3839d2bce5cf48e6928d2bde258446a881329f64ccc8bd98fd21a24f9c4b158fd92c218dc7dd50d1a16e0364b0f8f0312ce43444b0863731f943467ac90d10a2a48c4a948963123a3c34ac986530ca24022999c96712c6155425a839b073a579c82096152a02086ca628967056a53ec4b1891d251a204c85b961f26665cf479d8f1f1eb2587c06c850d208d57be40984b5056a57bcaa290b712c6587c06a93eea51b0e6c1ce95e7096a0ad482e5041856a12d41cd839d2bce4174069973d10263df48208513208d5cf61cd839d2bce12d41b982b526e23ef4825537186e62574048804d26e15d6615a84452eb1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x91c5818e9d1fca362c89896e5308258a485194d12eee2f1c5e854219f2202dc1b98cdd1a365adc6038b772a422f748d3919d1fda606c3569073123a257c10f8bc720ee5084971969b2ac65b94969984121465c6496b97672b964facafa972b247e362c8e58e9d816e5d6415a96fd1d394fa615b8fbc9c0318fc31d94f29e1b362c91f552d918e54b2b45c95f0e4e5622c19d2d93046572cc194f338d5a469c5ee8c8f17a25ddc64b8f0925b2601cb92987b19ce3cccafa8f8125ca45ac83892b722ea360cb95986f1ab6427cb458f0cac6f02dc1ad9637105e259c48e896506e6380415286ad24964f9e4b683071f7a51349f351c992ba0dd48e45833a5ca339c8b58f33306558de4b280b712ce525e48e905922e612e488f5065925e4192704c245274d4b9e6af8ff51d5a3dd49735103918e5c4488856b784565ada80bcc972e9a4c3cbe2573daece5cf285ccd5f1d5a3dd48ba90b8ad7b257480396bcae7b4b5cb9e503982e205bc4b48fbd207256843bd877930aa5a744b29329097225b4144901712ce440c48e944d2d9620eca79503992be231c81c895f118e05d40b990752c4a05bc0b889691f7a02dc4b2837320b2382499484b9041a25b4a0c9497051220ec3568967123a58dc7ae93e91f3a142c9d7944f241201240cb945eac6f25b4144896906e605bc0b88fbd2a1250b475a90172496545c881880d2c6e5132704c9651f2205bc0b889691f7a02dc9dc9457285a38240ea90eb01a249da704d81b12be25a405b816f02e23ef44b290592772475c4b38bc72bee356c48e8cdd191e231c0ba817320ea589468d8b772bd23824417948d11a64f6c8a494f30a1645fc9d787c32c9138267c88c072a424b8c9648fed2dca610479190a319460dcc05b81731b1626f40b7981b12da35b4a0c907329a25ddc5e88fe51606033c9c48e08a07325ac30088252072259ab24ce9f2cc9382602880f2a9a35c6467994d1192e5d3465595cb247e5cacafa93eb1c124c3ac19d0712bea60cab0ed16b2c39464e95b9070ad5f61bc7c0923eb19f06d40d881b70366633a9fbcd071a124fdc40187bd1ece63344648f3ea60b4ba4982581bb03612c44b452998c02230494c5357a6ae2f42c0dc9651f2225a4c0d80b706064eec93b80d927715d2e227974aa6af38e49c38b032a6e09149ab574b848e5d2a9a3d8531ede46627b2cfb31eb13e9e7d38feea73b362c8ba52fb9a1250f43df9598abf7328cafd58c7b18e4bec470543992be231c9ff961f28423d64a1c939d0ea245f2aaac91d105e5a74aaa53d992ba02ac1b880fb20dd440e0cb819924d55cf6ae5973caadb2574056956ca42b3d5c0249214a63b4c748818f569eef45ac7bb561da5ce41c27d3cfa7270d5ad667d946b2fe564867f28fa71efd48fe9749760a3a3357c7f091d11eea45ac91f5833ae5660cab9ed3eb2e7942e695b90b8a6874adc7fa50b99fea42e4c73d2e92b0241cc6b55165a13e45d46af8f74a3bb357c8e858cba5b633ecae592c72e7b4b94afa916b2e563dde83898339b064b9a9add3eb2f8b572cafa940ba5ca5cacbb0d16b1b0648fe7fa92e7a2ea4ada7f0cfe125cd3ab67f08d74ab03560497351d1ab0235d296dccff25b54b1e67f8d14a33b467496352bfa57e4b1a961d2c3258d4b268ce92c89d434afc964516b9b6645aa95bcdb3256d492640984b92491500ea018964aebf48acbaf56f389625bca806c7eb20194dc64f893709d9b3b347505587ab0e257a8e5c43d23954bd625792f49c0b38148e85607ac0e25a278ecfe51e394cee99d89669f433e844b05501aa02259abf2c3912fc93abe7578eaca70b4e144ae5009a0122572a6ad2b129a93a460b18e909c03380491f56959d7a5a52babd75712c94ac67f792b0ab1356244af4f91affa3e44af48966b1d70e4422098ea9f233e44bfe956712cd4e76463939c9f233e44bb0896b241e25927c8c969016e25a4258896906065ff47c8896712ca475c353940b2f8a251c9689573215e164c28c85050ef64d6a8dec96d089646f27c8c96912ba25940568f909eff3dfcc194fcf96f244fabb0d1352ff94e8e9d1933ea807500c9049761289d4c860e9839726413a160ec9290affb5ff47428fcf12d212d44b38f77074e5cf44b24f779d0a5ff47e783911eee25aa7e7c9671d0a3f3cbfe98cb107a25b44a391dc9f9f259c2aa8fcf12d64594742896d12be3f3cc73896b12ce155438e956910165ceca8094931dca53cc78593429f9f259490c97fd1d0a0e644b484b512ce20f415a94fb31055ff674297fd1f9e25944b49917056a0dccc90904aa5eb645c97a4fcf9d0a12d44b44f7792ce4e0cab48f7729e55ff6bfe8966a397122c8e5535786fa01449ab4fc1811a3f02bfed7fd1d0a55144b257fd9d0a25a44b5895f08565d644b2551f8d8e5ef2c75c42931d538269e58e08ac9b35ac4b68cf32c9a4bfca8f8d5f1ae23dd48ba90b91fea5ff47e78d7f2d6a35ec6be961d260551ee9e0947aae7b25a4b9e8fbd28b1431647793aca7cf04ec7c94e29b0263d4a99ec96b124a5ec4996933c9f2325a418183730962465415b82b127722574af78e87048a033404695091f215b0e144970ea61f33cc9875119a0a206d488c57cfa1fe5b3290ac2f7242944667259118a1bf209c86f530fa61e410467f574d99e64b6c67f8e6d99ba) (ReplayFast.packedGroup 6 0xcb419397eb277952d64b3981b123a525cb1793d92bd225944b4837312da0a24b31813b2bfa4f7c7de8e41016e416409a8f8708961ab4116815b237a52d480d959aa58b25ac41292c520ee6364b6596470f6a25a4495893130ae50dcb3c875d117e58d4c3a97112af25d7c09a8f571ed23d24c1894589e93463c4598f49318e220a961c8c722fa4a4a9ecc96d20e6525cc0d89672bd233cc48e8965089635b435691a717ba3e44afe8c0724565b2ca2698d9107a20e441d96471ab625a468d9419016e5c7482c8d8b191e4f649e58bc725863fb47f88c8f234e2f745e392c31fda1ed4b888d8b29e657a4679891d0d5a231c7b9917d0a1654b4acc93af115a328c8af93fd25a63a7cb9e88d92e322e34a2798409fe32de47f8952117a244c48cd9777308258ac64b8f9f2f024b5cae592e522d641c495b91751b065cacafa93eb19ba3c22a27cf8d2dc94f664b2896d12ce0a2422594970d5a2474b65883d12d25064a2696472bfa056c116883b016e4164acd8cdd3036259caf4896512da112ca4b86ad123a5b2c41e94191f2257f423f848b245625a49ec883b289a591c05b9059191e5c746c58d1b31b2356c41c9073051233cc6b68c072f723d5ca2787b52e2253cc463917d0a164ebc17a8ecf2a5244eaa27cb791fe25484aa391312dca6104b1490a325ae572c972916b20e24adc8ba8d832e5657d49f58f092eee2f1c5e8559b8f6a5c44a79959b0092231c2858ecf289e4eba9ecc0b712ba4f64b5b82452962014425195f3258359b4bf5c43124fd525e4b2896d3036259caf48289123a112c3568f912bfa08b40ad9283145a52c44b4895d016e4f7c1b99497284661748bd97eb234e2f747c895fd30364a0ca588b031da646746038a2d12ce57a44b28969016e525c6478fed06e63374a11824702b63b44c2e93df1a3633cc48e896d08961ab4116971d1b164b0423f8e472766591c9e5924930aa4ee41af83572d2259b49de95b9178e10c490e92e32b6e5b94651984125a65c64851976725ae4facafa8f81281657dc3ae91a3269d4ece7c895fd250625a4a118247145a259c4b280b7292e056c768891d12da112c356822d08fe391cb23985527720d7c1ab96912cda4ef4218927f276648747ab95b70256638c8318ff8a58325a41b9896d0512598c09d8fbd25824652bf5c96b2fd657dc3ae88bf30ea61dc4b588bf123a50dc4b48a2d0d5a48ac72393ad2c8e4924c2a9391267d61dec3b94bd2a563ef472b93e6b0ef3e44afe815b250625a4c2e9423016e28b41169031244a395c0c78fbd30ee4924c2a98189df725741228efa9c2b06d41228e149fe32de47f88fe5160a540cbd38f9ca87341f4a818f9ca0ef63fc9625637a9622c0c5bc8fe5178e2f42a05cd6d12da25ac6ad9073281557f64b395fd2c6e20f44af86ad298625a494180b712ca45cca3554c3923a1ab449a93eeabfb58dc41e895f2bfa25ac30097c312cd57f6c0d8967123a58dc4b6839112ca57f441e895f0d5a58bc9f787b50f6648acb318f872986406cb884f8f86ee12ac7c753119eb658549a255fd92be25944b395fd2bee483c4b555fd9f22606c4b480b7250625944b395e922e658dc4b6828906e6257cafb896b2bfa0c14c2a91d7191e301c5bb93112dca6104651971919ba54845ee91a7233a3fb4b1490a30722362c8398d5b118e33cc356891d1a3635b45e39077287223bc9ab8d0925f61ef49c65357a5ae572c91f972b2bea4facbb3935730fe5a6c5c698df239150e6c0d95e9250625a418298551eba02dc356891d2c6e20f47239439063238dca7558df8e6e4e5a9abcf91180e3c24bb397771c2e4d5aafec39708964d14a1695fca62354845e392e2ac6f58dc4b5895f2bee259ab1bd63712d15ade4ae80ab200e57bab1bc95f2c6e259cb5b931128d55adeb5b84b51b16128c25584b93036259c4b291db2bd233cc356896d0896506414490731ada0dccb1b895f2bee356c48e8c8f31be56841a2903904724f14c0d8f9112be58dc463896712ca476c35696b7191e57dc6ad837312da35b4839844b283257a467984b9096a362cc6f95a11c0220ec68d8ca3180e50829e2d44d1f2641a49118e4103363d5c9e282f7241151aec0d9329105e247446393db126a523418394f322266154285952d128a250c9d78e9f2cc9637e68d8ca31f22301c5bb952117ba469c8ce8fed30361ab4225828912be389cc6f97b9160633747f291312dca6104b14971921464b5cae592e522d641c495b91751b065cacafa93eb2ece51ac81f93fd278217eca09503999463e44b5b84b51b16128c25584b93036259c4b291db2bd21ab44b6844b28320a248398d6d06e624744af9637118e02dc81c8e01107660d468d8c07284160d6a2694091f2641a4911983512623e1c09d96bd29a60ff4acf98bf215648d4758920911a23ffcba4830521f23b1c8a79358b06b25b4225828906e63e4c911813b29a63ac490490bf060a60d2a10c95f29e654b46478b772a422f748d3919d1fda57a467986ad2bee356c48e8bc72b324b8c9fe96e525a66104b8c973da9e654b466e959921464ff4ab1973c9c0312e425a91a91c0222aab5bcca31f2240e405b96b72c6e323c6038b772a4225948ed8bdd234e46747f6981b12ce57a4679896d08965064144930920e635b44af95f71ab6346c66e9421048a)) (q (ReplayFast.packedGroup 6 0x46e44b08f8b1eb23d8c87f9239209262fc83551b992da0a240ad91672e9646e297bc16908565524b4c4f35b04640fc5778f353046385c97b55dbabb645747b4931cad2b258c4af990106f20914b4a98b520dd56f657791cd1d16603458d8b192b7a1784c13547b8c2a1cdca3d58898eb2622277fc54f0e063bfaa3ac95f28ea47faa38d47112bd3e5e7cb980aa82f2e84a0b866f2725621e33d98872d8945f67768f58a19b3d642a79046a3ff47fc4af54758a2651d4866854922f9437e38e98372d7e437aa63d5c71ab143e687c94c72f99452e405875d117e4e448a5923aaa03259c7ed9500aca3202c41388291eaa643eb88990e9f67258439b967ca1bf437ca8d538192ce4e043ae880b123260a4b885695861a0c3ca8490cab0cb440443c9864a4e72bbc58191f724e53fde7fb94a4a45f50f49add2d71ab625acadd969b26b56196c329100a3a3356c8e8896aacdf25747e0942d08960a24b3751bba256405ab3fd22b2cfd4bae06395e720224a2a9d8c513276162d64af880b205a62d497597a4a4db25944ae93891d0d52c694194b0b02f5d5cc0b53df92ca112c02782b71f6d3ba60ad82a5009e031c77454778f7651dab0ed38b1eb140a63bc9028a92f25a4af89774a9fb49e47ac57dd99f6390cbf957a592be231c84397a4a5d717849754e59895e39627f2cfe517a22bbc5f296f72fba53f4a4b5141a85a54727e0c95d048a02e47e04e59873239627bac0bd1f855d86b618e072ec15b0e1b98e832d854036806926ea247356c95d92e3239a4694c20912317a22f94b7b962b2146328cbab92db2b9625ac9f595f52e564ba47ba916b1abe41c484f92b719f645d46738d8322825fba7bad2e91eea5872b30d6252cc25862c0bcc9727d632acafa9823302e4f7a89cd13924d94846820930ba616632abf2c3912fca05dc15a8373269a412cbe895e6afd3258435097e8a43b4d1c9f54f6f86f20a24a9953bdac8e1eb4a9a58cd91aa430cafdd711317d4306aab9858ab1318dc392868f2b114fde8bd8e52ac6f41ac8fc4e4b95de392aa35cb8b12c22bbc4af8b79256a529a9bdcaef12ba2c0c9bd53dfa5b2427cae593dea3ef2bbc8fb570b96362c64ade85e130fd4d6ebb3935aa6cf258431b98bf2e225ef4307865524c1533e84d97812356533a8b2cd5b12d635ac4b6916512cd59febd3967eb03b04f4c0e591daeaa381cb87541daa0650fc7aa5327818a031cbb054d79ad625b46798d5b29ae25aa8a0cd7b22825c9499397b4a94f601ca53941ca047385c81f92f69c97257458194e12f693cf679e9120a9af4c3c6738cfb22c957f6679930f25b65f129efcd5f27bd4596ae595f52e564ba4be2916b1af635f47fa841310fe4adcab191649d5b357c75695fd22d63fd4a6b92b6aec33a0cbaa541d95de5074c03537ba9c2532aa0ed41d25524dec765915ca60b3584756930521d23f84bb050ef9ac23ab29efcead1eef3f847bb5305a60a25b2afed58125d243a46b653059ada4c12a4bd15d25513e462e5973aab8f41ccae35423896a25a2886c947221952c668d97c4a3a34b6484f95cb23a1473695d91ccb0bb24dcc2e581b9042530ab64c9372d9162564b48965312a606ca58896b104a246ca118f91292e08fcafe822d02b61ab4a8393df318a243ca14922b011258c2c4ac967303652c44b588251236508c7c89497047e57f4116815b12d2596c35698952a0e46a425184ab318a243cb2387b5245625949ef8373285258c414190ef03ca5c8c2fc8e4b231e4142a58c96928463e44a4b823f2bfa08b40ad981b2cb61ab4c4a9507094612ac0e994b1105e25949ef94291ec20dcc7de828312ce247481191a9323a5c8c3da96311c82392c0f2905130b33e6cbae54b1a92e483c4b2585d8f5a2432a11cf91292e08fcafe9283284625a2a4bd5fd30363e443568965292e24d4c2e896b123663649ed928312d2591ca58985928ae508c05b837324922574ad0917b26ce22fc9988967271e5c2ac2ed497105e6174a618966b0bb606ca4b893512ca1ab48d38bdd1f2257f4116815b180e4a0c4a28943296225a468d895d160602dc1b9942330ba3b4c768917322f6091c8ce8c8f12ce3374a2893311fda2474af4946b2d364f6c6798b792c8e1ed495c8fe524924ee4c2a945922620d7c1ab8d8b2c6e5b949fb90c12eee6104b158c971e12428c96d93eb2bea3e04afd8d6b08965a44c66985708fe0f949de966d1ede10c49a7921d242246ec87c82d125421e4c7bc922f111a1d5c3e187bd29c641b4b4a8f592a0a1c149f6939b1f6616d47b658cd86ae0d7c123917b06e64f7c356822d02b6112c1449691319a429471b965131aa4d1438383f324e211fca1792c127796336144824702b649f418c8e4b08fe4ef421898cd24fe561aafdd5e919e648fcc37909f2bf633eaa4bc96530361ab4afe822d02b625b42258967123a57a41449497258a25b44b2981b12ce57a49ec9663026a04ec144844b1f2257f4116896927be0dcc7de8e41063252d441e9309237a41a4818803b07ea4854719835f277a508c1a08e269c6725a405b93b92496128c255942d2b3e38ccaf154b592ca606c4b395e912da4f64b31813b2bfa25a49ef8fbd1f220a241b983191c820c8cb8e8135292e2474116815b2c5e1ed43d994b5268a38dcc2e95070946063c0cd92c321c6) (q (ReplayFast.packedGroup 6 0x63d6c7a8edf2ca2240447f88eb2b66258cc39842b02d2259c2aa880b2f2e259ca22875710161554ab391012c3a4a14950941eaf2f2574bcb96392c46587c7729792b0e7258cbd1896ab1eb25944b198f530e6257c46385132e6e61cc4b4969512cd5cde4b091772d514e7e4af88c70e4e4e7c866587392c663d476f96512b6625a4ab7895d128a23fc475987302b62584b9b951912ce5aa482a85551016143c28e962329ea411c9d0872322f6565c806587392c663d476f96512b6625a4ab7895d11fe23acc39962320a961ce76f96512b6625a4ab7895d12c661ccc7a88ff2ea22574b54956721e5415682a961cb0e725a4ab7895d30e62582c7ad8f52ca23b7c478890111fe56cc4b196fb12ca25a4ab7895d060612241b98967288a1554405875732021d44a8b98db22025d548f698732e6e059c0b1896111aa5ecc2d3948b28de42ec158988aa3db51144b38751101655bc4ae987312c2559cb0e91ed2c7a2354b0358f592ce257cb28896906063b7cad9896332024f4c4ae95a931ea0904c5a56079f365ece3c1878920e95bee4b597a312c53b7e4b28edf2df625a40609332b1331e4c3c88e9f0ea66262b7dc95d12c65bec4b196512b6623ac48088f11dbe05a447f97b2adf7257cc8089669dbf5944ad9890112d2258c76f895f0e4e5beca8c89450a26030483f88c70606581c40987931d3e4dba776c72712ce1554a91941329ea3bb4785956aadf73b7c4af896312ba64044b34edf9dbe258cb2889012b6625a4b7d80c1274245ec12293712e6e59f447588ff02c626ecb71896912ce15544b294f52eea50b43f98485011a635a76fd6fb2ca256cc4b480c126e224049d0917b048a5cdc4b188f112c24e5c47f88eb06ea259ca2287571dbe63e474489649dbf3d649e08efd0ded4dc6b2889692df603049b895b320fd4dc64b196512b6625a4b7d80c131924e848bd88f1120209144b0939726e15f7e45f97dea6e359444b4890111fe23ac4b1830306ea49244b3944526e21554c7787571dbe5e6c2cf8eed1dd64f849d756fbadf659444b488f1120223fcad9896312ba4e540ad97371376058c4b08fb32dc653b49cb93ad20265874b11907ea0272584b2888ff2b66258c8098967288a587475d880b0eae44dc7ac860f0a1e147486e88891dc54916922896cac3b259ca22855510161d5cb0e539592c65944ad988eb120223c44ae88ff2f675ecc4b394450aaa202c3ab956727165e4c7ac822322f64e52ab3c96710161554b118a0331924dc42cf57b3a75a45ecbd957dfa71a1e4c4208e9f22855bee4b197a312d53e462a78f90a7474e349d14fb1818a43f2866c5130e4e582c866578592ba2f74bc2943519be5f5cc808b78a4b71ad43989450a5a355a4bd492d0b15b25acc56925aad53259c40590aeaf27587c4b3855510163f6c48e97932d5162769b89046b0e708fc4b3855510163f6c48e99011e76257c880987329b13d4635689351ea25142998c5cb0a9e4cc48bd9147313a088abd1c9670aaa5402b28d65112c95eae5e397aa9c2b056c70a565192c6259c40596510e3a55a4bd1965112c6259c7d896fb12d25f7cab386b5123a3f6cab4871d10161554c8b94450ea251dcc59864712ba527caad96a931224dc4772915b0b3e1c4ca8d906f2ba951de4b685552a962574a3b95d0adf7258c4b38fdb270625aabd1c95f0a26387481455d59e1e5752befc3032ffa2584c59864712ba54d44b68ee12eb940a64af85131cc6231c8148f54aca3258cb2889672fbe257ab28c9692ca25e8c4b38963123a3f6c7d8880b0aaa5bec2158169056a387cb4c56fbadf6257483e84b10aaa3c1caab90c12aaa25842c3961a9e0f5bec4ae891d1fb61554a2294f50ea224743f0920f12c2540ca1c969d27dd586ebc994d8aca35e8c4b38fb112d2258c7ed96fb12ba41f4bb4c96b0eba209445f97692ca15e8e4b48fb12df625744b3896332023f6cbd1896b1016586c78398daaeab12c41448fe92e1a5d54c6080c72139636e18184891fb625b478198db07264ea414492432e1a3ad4c4297553182569c78980c729355e8e7ed880b0aaa5e8ab28c80b12d624943ae88bf27225944c4693a29f63259c4b18fb12ad246e4bd492d0a37325a4181855510163f6cb0d91b912d65ff44b087310e3a1ab448e977b2d26191caeb94f7096225b4b9c951512ba0e4cb1982892afe4fbcaa0969f26b253d43fc90209f63259c4b18fb12fbe257a810c93127d95a56258896312be64044ae937d2c465a547bd90caafbf15544058fdb320225749be96230e4e1ab448e896909620c0c81693b11dda4eaa7d8c96312ce3ec4ab997df12d625a4258891d1fb65a4c4b6883d126e1ab440585552c360c0c242828923ce53d475a87f30fc60c94810896d090a12c40ad90cb2abe598cc05895ca0432584a769439204225747c393e5011a3a44a16580babce451cc6a57df8d5a5f7a7d8c9671f623f6c405896312d20ad49c1924325ee25aa7d8c9671fb6586c4b1891d2d263a228dccfdb2f453a264b68289090a24747ed880b0aaa25a418184b130ae523c18c90a51d12588c9e980c5018e030498f895d08e6520c9c18f3b248653d44b593c120d60cac23b935923723ec2744c96909620c0c4b68485123a3f6c405855527424ee483f917b1d124e0c79d92432fee25ac1c9901308ee) (ReplayFast.packedGroup 6 0x426c9569777192e5d346478cab30464c3cafa8f8125ca45ac83892b722ea360cc3789672b1e57dc7e7971e9ef7259ca799382a19b25a4a0d8965219a3dec4ae91ff250e54e4b1180c7018a520cc5789612a0644f28ffd53912d243347bd895d12ca0dcc8ff95032a7e56843bc97932c46520ca49553f92d243347bd895d23fe54fc4b490cd1ef625748ff947512ca0dcc76493a0a27b259c9c187b3292722fc1b9891b12ce4e0c2aa875d2c8e53cc3da94931ebe17e49f895e7109a0a0c7a19723227a3d62796c96d2c963cb49ed553fb17a2514a8188bf2a32259c9c185552a4e1ecc3da949327e23e6ca9f88af11a24712b75c2b705620dcc14496eb2e1d3b26c8581ed03de3b2418c51ff92d243347bd895d28ea2594c7a941b12c247fcb6e94d9241e588c063961f045e520c9b494cd1e7e1dec3bc969d1236629c49a93db1eb2636445188992f963cdc77a96869e7f25a48668f7b12ba51d44b091ff2dba5364b11961f26d2520c79f54cd92c208fca6683732642123c144813f1f7a5d2c72091189e7f22fc48d86ad314e3d643ac8f3f2e6543364b289692836433494395392c46030406380c512ba520cc57896128e253b4b8e9028a19b43344058966a19b43344ae8f4d28e225a4060896506e65e4c15b82b12b425afc48d8e5f02c6569c7de8f5d2b063df48414e5f92ca3d344b48373219a257406097931cbe2514ad088bf2a321ab448d941b3192629c8d997df0a1e14247ac98990eb21524b28589992361ab48d998a712ca25a41b997931cbe2514ad088bf2a326264af6850f0ea63d6479f9732b15f0ad4c579474a107420c4b357df917e5f7caf250cd9e9a5afc7a795bf12cd40a6356896d126a49149b655bfaa06246c2aa8e669e9b3d34c7a8c07283625845c691ff12d238d44ae8b03191e2bbc95d8fa723ee53849569777192e44c4b72984112ca2f748d3919d1fda58a46519719299e5d34adf902923fe25a471a895d06e6246cad0877b0ef2228cbc990cd12d2031406386ad25220a2422593451f7a3d3caf38f5528c25f2caef83bd2ec943364b693db2f9653cc4b35029a052202c4b3502992c22e34c7a8c07283647fc4b48e3512ba2c0c6478aef25763e9c8fb94e1255a5ddc64b91312dca61044b28bdd234e46747f6962919465c64a67974d2b7e2514814948326ea32ac6c586ad2b8e346c8668aef31ea301c4b091ff12d238d44ae94e116064aec5c68fa723ee4ab4bbb941b191e325c89896e5308225945ee91a7233a3fb4b148ca32e32533cba695bf128a22fc7a793df0a121e444208f44a7bf25a44b093df28364a447de8b8d31ea301c8ff8e3512ba2c0c6478aef25763e9c8fb94e1255a5ddc64b91312dca61044b28bdd234e46747f6962919465c64a67974d2b7e25148149483117e5464356891b24763d4449a9331265a47947ac98891ea948ee4b4896127be506c9488fbd12ca112c1448b8d31ea301c8ff8e3512ba2c0c6478aef25763e9c8fb94e1255a5ddc64b91312dca61045ee91a7233a3fb4b148ca32e32533cba695bf128a40a4a4188bf2a321ab41b9891b1e8a17fc2fc88411eaa48ec7b091e52806579c915821b0336598a866c96d1ad63d4499890cd2d362de4c1197d7261e5c7cafa958f2d5d3d364af8e6327013d3ebd389669e8b22fca8c86ad1236259c2aa875d292648ec4268f451e9e3a7c7a689790e461b628f2cf610ea6579c7a9923b3192451c74f91e530f21bda814cc0715de4aec7d391312dca61048ff89691c6a47dc581895d29c24ab4bbb8c8f12ca2f748d3919d1fda58a46519719299e5d341b98d1b31ea588c2c385852f266324ad09029191e301c57792bb1f4e4ab4bbb8c97195644c4b7298412e3222fca8c8d8b0d5a469c5ee8cf312364dd45e398a72366601cb4d972530465c7c987958f312e3e0498292bd16f2144c8a9859d313140a68148966ab7f328c6558c8f15de4aec7d391312dca6104b8c94e11b162f744b2891b2b8e346c4b49155223e48ac49a966312da35b409a98572d66608c98795f51f0248fcc3789672b1e202cafb971f28ea2de49ba913e9c2f323c64b8ca3195633cc5ee8aef2576469c8ce8fed2c523e7cbc092d71606405cbe298231e6a4fac70b903f16f256fcbc2541b92d62094be151ff82ea056c8ff5833aece60ca80ccf7f301a301c80c977116ee5eae9ba97aa9cdb39b49f54ecb9d9651eabc9cec920954a1e4b48373056a412c764d647270556cea8195eca0a7190c8294f7baade5eec7bd91fea8f71ab4a3d4edf901658bcbd3990fb21e53cabe1c96b1236259c9c1855510165f0c3da85f92e22420e75c9608aca3479491d58f5b1ea251cb284e1d92be144c38e880b2ad2387481458f5b1ea594448088eb12c6420cb28896931ea3b7c47d890111fe23acad989632ade2574764928702b62584a81816712ce5114a8b875127e23d74ad395cf1d6a2592943d8f51d8a258cb2895b311d6240447d8edf12d255bc4ae8ec911e223fc4b394452ace155440599010ea253d4943979329b14a1e4b0950327e241f494390a512ca0c0c244837328360c64c6d8fab11aa494a841c95f0e4e144c2fd88c72106450a929c60b24a53b267648ec512d617fc45f96d1315963d64b498f512be258c76f9651120223fc475872712ce155440599012a464f4c9d585e72b51)))) (q (q (ReplayFast.packedGroup 6 0x2c0c8049777192e3e7cbc09017178e5ed2722c95d160a0304816977523ae50b4ac1808d30263df493e922b1c8a4e5c4b38cdd123a45f45bc97b71ada1854a03924f2ca9505e4b68615126a5144b3e88d5248a430c31b941722ba25745828b79227e5dc464b8f9f2f0244ac8b28d8b114e638498a50c392da430c49a86150d5a592cb3e88d52052190c7cd92510a1e1474b888f311e5646d4b738eef111a1e528bec7270a264ec48c68eff22f95ede6478aef2576473489892c91fda5b94c2096292146469c5ee8b8b19e64ad4ade9777192e5d347848f9f2f8a57f49f5987b2f6e50f4b92953723223fcab1cd8f528364e7c4b4971d2a32362c8398c07191e2bbc95d9331239a44c49648fed2dca6104b1494ed0d5a469c5ee8cf3226a356c68d963931ea506c9cf89692e3a362ca769331226a53847368d6d218623547a8936716f261b40608bc71c9561b6c7a939f1cda35b4861941b12d25c74a76933111aa4d9c5bc86ad20da3d44a708d8b226a63245e38e4b0b6e16c4b9d855512cd58e64ae8b05018258e4c3693a1045e09245e38bd12eee325c7cf97812f6a4c3c82090172bea35b4a7186ff12ce530c4a29347261a4742bdacaef30f65c94bda970b2931392e68d8d5b180e2bbc95d91cd22625b94c208bd12eee323c9648fed2c52325c7cf97812e9a572c83991a717ba2e2c5818e4b2e4a44ac98790b32bea384cac094cb22d6563c9734e6da8364e7cc7a89692e3a362c9988b8b226a2bbc9338e6d256a2de4c8089669cdb506c8398c07191e2bbc95d91cd22624b247f696e5308258a48d38bdd19e644d46ad8d1b31ea4e8410e822f178e2f44bbb8c971f3e5e04ba690172f8a61ecb928e4b300e09245cf98151cd9499e4b4971d1b1641cc6038aef2576473489896e530822e2c6ad8d1b0182402493397771c22384cbdc8e16a6634e7c4b4941b02b638d44ae9331047e5b74a6c9623018e0314b0f8f3706e6112c948813f2a1e4d14c3097ce9e6f3cdc9075331980e323c57792bb12d2056c71a895d29c22c0cc90913125923fb41b9939f226a63d45ee96e5234e1ab4a7698412c524cc44b4815b1c6a25749cf941b2e3a53346b68fe716f2539cc664fe7a8364e7c4b494ed31ea1ab4a668d6d29c61c1c938815b1c6a25747a8971d1b16301c6478aef25765384581992122624b247f696e5308258a48d38bdd226a3f9c9589777192e3e7cbc090b330f65c945e394a6a66325b4814861526623b1c28e8e1b16f23f9c9589777192e3e7cbc095391606301cc3d9725178e529aa9cd1651b160ad4a9c948328de591cab34f3791aa1ab430a89351e6e259c2aa891d23e95f3e04497cea2cb5d3464b8f9f19e6346c987916519f6337467350b3a0e633cc68d930f208257d44b3956323a233ec66e8ce6a99b25a40ad8e3512ba53345bc990112cd5336a0d939f31ea25a4b8e8d8b02b638d44ae9073180e323c57792bb29c22c0cc90913125923fb4b7298412c52469c5ee91351ab6346c7f392b12eee325c7cf9781202e61ecb928bc7294d499e6c58c8f15de4aec89892c91fda5b94c20962917ba25748fb980d2eee325c7cf9781202e61ecbeb8b793202259a7c8d4e7220559be4b0937502b62e345779273300e0914ba38051256a42fc0bf8b78a73f63d49cf86ad2d92259a9cfc96512ce506c9cf966f12c2483c94194c2acdf25944b4939f095626ac251896128360dccb37939f12c244d46ad941b31ea4dd498586ad12d257344b3566f92be4ca44b6844b2f5657bc77d94b7320e59babd5d90112cd4c2ea1a895cab9b258402882452be2056c25584a31d4e52fc4b6922b217e615cae65435a9c2301c6478aef257625845c68fa722624b247f696e5308258a458191f7255a5ddc64b8f9f2f02259c3568bdd12d212d46c5928319e6346c6038c8f32023a9c5bc896d1ada5f5c839912b286a4c2a9cfc965226a4e7cbd5895f12c2421c4ae990112cd5eae4b0823f15de4aec5c68fa7226225a4a0d98f526ea55bca6c93a112ba2c0c8fb8bc72c3e08bc06380c529c24ab4bd59019234a3aac7c88d8b24ce25927c8d62312d2031c4b28c8f180e2bbc95d8961171a3e9c89892c91fda58a464b8f9f2f023e444b48bc726ea056c6ad8d1b241e53346b58967191e325c7cf94e115de1554405990127162de485992a723754e7e89a8965270325849c0896112d2506c0ad8e3512ba4e7c6c5842b056a54e48c0839d0736579c4b398c929f61554c4e539f980e25844b4815b1c6a63d46ad8d1b28362f1c85c5381a702421e4af872712d20304af8902d1c6a525c8eb817502de421ca16939f1f814e064af895d3202259a866c96719ba1554405938b245d42e657792bb12c22e347d391312dca61049ba91f7301a5ddc64792c91fda58a464b8f9f2f025d34ae5895d29c22c0c8d38bdd24e65c94895930f2bea42e4c33d4e1234e2f746478aef12ce563cc808b7930cd44d689a90cd250625a425a9381317a1decb5f8f7aa7034334a0d938112ca2584941920f3036259a9c0d38131ea43349419155126a48ac4b4891b223e12d44b6941b12c24a449ba98f52b8e25929c0c95f1cc64e02ae3cd6d12da301c6478aef257625845c68fa722624b247f696e5308258a45ee8d8b2b8e346c4b483730512598cc2b8319026a5acc651926d27125c64a708b0323ee) (ReplayFast.packedGroup 6 0x25b483988251ab628b4a8c8d1b12d215544059523287a3bfcbcd84b51b16328c66e9816af3725a43568cf31a3650f448e880b0aaa20bc6b688251ab6323c66e8f0927d65f146c582b5113e64149d8918d2f363bb2746d90112cd39be35695031f3a50542b188f30de13bfe3568cb71972388cb4d87a30bba418477f5419980e476c9c08b052836505c41e98f5105e5d1c5c58b7915de4ad4ade9777191e325c95d91cd22625b94c208f9f1a3620946ad8d6d12da41cc4b4971d1b1628b45ee91a7233a3fb4b1497812e9a572c972916b20e24adc8ba8d832e5657d49878bc72f695d1e4b4895d018225b414483730896056c9488efb2bde0144ba38fc12be250649848e35285a39bc11784ab24960bac7468e2f2cda25dcbf58f56a703505c8ed95031f3a5e9c4b351db92ca63d48ed95e912cd476e4b09417283625a4417896d0896209441e837323b60a24a0c93812612128c4d584ab29725eaca708c07191e2bbc95d8961171a3e9c89892c91fda63d4a0b941b12d220bc41e91db2dca6104b148825270212d46c584ab1356128c8d3896d08960a249848bdd283241cc6b68d5b145a346c9ba94351c2a5d1cbdc8bc704522f44b3795b92eee5c9464b916f1f3e5e0466e9832af575eac4af54b992ba41bc77d8fc100a257c4a5b9907285a5c0c1758e8d1c5e3d5c85e82f32a1225dca5c902aa82f2594a0b9283273e63d44b38555123a1eb4b7387e129e94e7e4b49417096a4a0c9cf941b1e665a8c7998969282e26aca0d97991e6625a4a0b939f283644d44b3579992ba09047e1979912da259c94194c2ad47257c73187270a264ca431b88c7220625b48df96a30a920a24247966123a604f481d90472fcd5e66c178f6ea26b540c2aa880b226a5e644b6848f05120dcc25a9283300a46a475e8ec12c8e6114a4798570632589404791d33182567289ac4b525065d7432195030aaa202cbcc98049e6725a4c7a9417096a54646c59283273e346ca0d8c07191e2bbc95d8bdd234e1ab48ce8fed1e66301c57792bb31ea33cca0b939f226a356ca0d8e1912d2505c9cf98f50e6e4e148619385273e1cdcc7a86ad12d2505c4d592832e8e587c79a906d126a538c2db85b1121e1b2cb9d4f3592d2505c9c295f1273e642c1b99283283625b494886ad12ce24749c496cb0631430e86184b52a06642c35683732506259c48e91a9300a1eccbd3911f2d963d7cc22981306325894a1680e31f6d38665828e1912ba1ab44b48373135612d49418e871e6a621cbae4f3592d225b494893889c332e2c8e691312dca610470c4f3392be2ddc8478e630e4e473c99486371f2244c4a32896d1ada5a2c8df8eb72dca41cc46c8677300a6104b138b8b19be58a495a90a3178e3cca70ccc07191e2f7457792bb234e46747f696290d5a25a425a95191b164a0c68d896719ba3a9c8d494bf0f66428c4b68d6d0f6a24ac4989073308a3e444688b791c32328c9589777192e3c2465598cb1e6a339a9c2d39f0e6e505c6038aef257663d494191351ab6506c5819385282e4a0c84394c312cd421ec7a941b226a356c9cf941712da41cc6038c8f17ba2bbc95d91a7233a3fb4a70992122625b94c2096290e6e25a425a95030d5a33cc6c592831a36259c66e891d320246a4c0287b32f4e428c651911f2d962de430793f130ae598c9588fff30fe04d4bbb9563302d4e165c591cd270a430c898977723366104b6494c312cd5b2668d8c8f180e2f7457792bb234e46747f69629192e3e7ca67974d2b9641cc5818969096a362c9418d6d25ca45ac83892b722ea360cb9595f5261e323c64b8c0712ce64046518b7919563cd2a0bd41712c9425646a90952bf5505ea0b98f50d5a5b244b35417a73e505c843895f0a261c9c4b4896710162474c8093d312ba56a4bdd8ebf0c965e947319711309e60a2843d41712be259cc80895d180e323c57792bb273e423c89892c91fda5b94c20962919ba428c39385552a4663d448e94e70d5a473c2898b7719e644d46ad8d1b12d254648438637118e51948bb8b8b2d1650f495a869325ae6034ae597771e124facafa917d2816362c15a9315320a447cbb794f5128a3ca28bed37d123a202c2aa86ad126a4f6c797917ca66307b40f78318a82f63d4a0d939f282e5bac99889692ade25744b3891d12da25a4a768615126a5e9c92288d51e5a594c7cd851d28f63a4ab75c9692ade25741b982892a0660bc4b3855510162474bcc96eb2c46031c06295e729063ef49a2950f1ec23ad4b9190a52a2e4a3c892949d27e25572b75d82f051225a41b996eb02ce5c3c158951cadd7259c40585552ade2574b7598c929f66272a0bcc07191e2bbc95d9331239a44c49648fed171625a49cf913531ea2f74b7286ad29da6104b149417273e25a4a7698f50d5a4cc41b991351ab6346ca0d8c0720e65c741448d8b2c72192c0b381631f7a3914b1c939f0c96506cc7a89692e3a362ca7686ad266244d4a708f4f24ce35b483688d51ea259049b385bb16f22f1c7255267b1ea506cb1c81631e9e4e7c4b4950302ce3ef4325828929da1ab49988373226a499c9d0904b285a402497c958324563df44b3891d1cce183c906960d0df21b1c2db85b12e7540264b4941b31ea5c746c59073180e323c57792bb2662473489892c91fda5b94c209629234e2f7489a8d5b1a36)) (q (ReplayFast.packedGroup 6 0x48c4c2098f3191e325c7cf92c91fda58a4bc08bc703b2076c4e2969912c6469c5ee8edf1b16056c9ba89672e9a0dcc18193e5213a2574581927303fa4f4c0fa80c72bce5384b928b792b9e532cc3d90bd19ba563c98795f51f024ba44b0844b2752458c71052e99ad661bc974964d2f46356ac43c9691dbe258ca8c8967123a57a4b4c8c07191e2bbc95d8961171a3e9c89892c91fda48c4c209629234e2f746c593750aaa202ca0b94c51a36621c25c89451c1225b46b593db2c8e452c6ad90b9048a03048169463178e63bc8db8bd10dfe3a7cbbb93b1192e2de47cf9781256a601cb92987b202e5a14add50b9a82e53144b189671dbe621c704896d123a4f6c8a58d5b09725a6468d95e9180e362c5e390b8a29728b448e85550eba22fcc8785f92f962134451886d22961c0c99b4e09b10e12e4a0b896312ce3b7cb4c8d1b2bd2301c6c58e092c0a505c4b389632bd2621c25c8e0912ba28b448e94c50eba22fcbeb8d6d28a624d47a8990f0bf2184cbe5884d2982228c8a557d7b10e251425c896712c6546448e89610aaa202ca0b94c50eba22fcbeb8245018257c4816946327225942bebcc0712c22bbc95d8b8d1f4e44c491898411dbe259c4b195e926ea57dc5bc92b5301a5ddc6478c971f3e4b247f696292f025d34b4c90731a362f746c5895d16065f5cc3d930f1eee2f1cc3356059ab62f1c85c4e0985120dcc4b0815b048a030470480512be2525cb028ed1043e42fca168ea5036e38dcc09927d091653bac43c96712c6621ca0b896312ce3b7cb4c8d1b2bd233cc6038c8f15de4aec4b08b8d1f4e44c49648fed24626104b148d8b02b64dd4a62907308960a24bac81ff1d4e128c255984d22c635b4bdc930b12ce258caf4891d282e531441293191e965b2cc878f5f2b8d4c2e6ad930b00a2573485f883d19ba4c240db90a32fa64b5cae592e522d641c495b91751b065cacafa93eb1e125ddcc0692b525665db45bc5759a82e258c4b3969912c2056cbac95e905120dcc48e94c50eba22fc412931930363d2cb65990f06323d7c2fc8e37109a50b41fe904b018e3faabacd75912ce258caf4828912c215544059417298a09140608e0900a257c4bba946323e250b482398130a1259fabaccd5b1a363b7c4b389632bd25a646038d8b178e42e2c43c96d105e530abb6d90116094c2e9858962a2c32584225815b12ba3bec8b0569992c6477e4b588252f85643e40587b5321d3b7e4b0844502b6505c76f81db03b2477cb4c89631dbe5e8c4b54edf9dbe12dc4b0896712c6505ca62891d2eda10ac44d988712da24d44858969056a5d64a7d8e570736579abb6d76d12d1621eb8e8968aedb3b7c4b18961096e0ad4bb697c29dbf2584222815b12ce258ca0b94c51dbe076c0ec91df2d32505ca62896312ce3b7cbd1896aad3310acb4c4edf92c23b7cc43971d12d1621e4b6882f29853b7e4b4896b0eba247415a84b52eda4c6445f9635320a3b7c4ae528195de3fbcb8d9280a1f322fc412891b314e642c8d990f92412112cc68988712d9582e28988c70c6e582c7678ecd2f995836852960c9cdf1cdc7379028b02307a40f39810a8cf270ca339428a4e72e344b0895d29c249cac7ac48f03ce0c62a0bd41712c61c74c7a9023128e25a49d297fd12c25ca432398b312da25741ba95d721be163ca8a896b237e2594b12828912ce2474ae2911f2c663d7cc2b9813285a389c88290ff268a41229d2d8f5282e258c35a894712ce24742aa95692ce61eb4c6294f51f3a54543ef93a4a0472594a0b8947204625aca0b896312d24cd41bc982928220ad44b384b52b825c74909896ca8231cc44b482b50e3a257ca088513284618cc90c904b208a259cb23891d0aaa55a4aa2944929ea3ceca918e671e16183cc5c5829b1ea505c4b1982912cd4cd6c7a941712c625a44ae93353166258299ac589096a0ad4bfe93352b56257c4a3976d29d23e5ac14c9612ffa1eb449b89472c05408ea0b90233052258a91fcce7247d60a64b3891910161d74c1497fd0aaa55a44b096d31ccd408ea0b98f5202a258aa0bd41712c548fe67d95f5213e48fa7bbd5f5247f3e04c37923f25063ddabcac96906e65e52b85cc8f15de5d9cb8592b1a5763fbc89892b123366104784976720465dc2b42d6852f1d505e4b298f5282e57a44b35417a82e20bc4b691db12d2506c1b982891d1a123cc7e882f12da20f44b496eb305e26acb3590a6b1fb257c393863728ca63f44b38555123a64044ae8091277a439a746d41b31ea505c8ed8c07191e2bbc95d8bdd234e46747f68e8d12ce323c6038aef2576506ca0b883d31ea20bc9c09747239a44c4b72984112d2476ca0c8ca32e321c9c31b8513118e3b345ee91a7233a3fb4b148b0512da5c746c58cf320e635b44128d5b107628b4a8c8d1b0aaa202c48e937d2a463bfc84d8cdd2ece632c67398231956325cbbb8e8b22ba46347978f3a9d1b257c5bb908f0e4e473c31b913128ca63f4b7298412c523a344af872723b618dc81392a1118e144c8839417105e25b441e89690cea19cc9448e6f24d93a365c592b5301a5ddc64b8f9f2f023a344ae979b12cd59ae4b3891d101615541b9882f12da20e441d883d2a0644dc7ce969d29e6520cb358f5d29ea490c85298c11d6a5ebcc6195a7293646b2bcdcc8f2e9a144c3938cf3105e) (q (ReplayFast.packedGroup 6 0x74c4b69469282e3a9c0ea81d312c6259c4b4942d1386155440597c32906505c753896312ce621c4b4837312da540c144891d0aaa202c0f398f52f4e630cb2395052fee493c92e546992ba3f0e7b780c11f85520e2879483208e588ca349794af87505c4b18967310e3a9c0e989692f8644d4107966aaf8725ac41297c29d4f3a9c4b189672bd2505c4b493bb138a4f947538963321e259caf4941712d24eec4e2855510164e2cb11909ca7cb4f944ae590f92d23a9c4b18967282e57a44e293bb321e258ca0b8ea712ce57a4c4385690e6e4234b54590fa7ca2572854c379018242a2753d4171d4e07640ed9887321e25b430a896312ce155440594c511aa25a4876830306e6588c06080c72c7e599caf3895d05064e2c9c9922b11d2400c191924f265d4e4e9c997d929913a9ec87896d12ce505ca6289691d4e259c4b1891d282e5314c87896d126a20bc48587b30f6a591ca618d1b12d2301c6478bdd15de4aec8d3919d1fda621c2aa951911aa49144a28f9b19ba4c544b689350c2a23549288963298625149229519123a15544059417298a540c39b8e6f30ca5414a71850f2a3e167a98ac95d160a4c540609775205a362c84a907522122de445c8fef1f822f1c790913124622e2cb3e8e8b28d63f948ae984125621cbcb928c972c524664c3d978125b2535ac87c969321e505c242828912ce202c4b1891d1fb611bc1b9830327760764876947d018e38eaaf8d5a72935643e4b4837312ce258c48e8cf3180e323c5ee8aef2576469c8ce8fed310e505ca6291df2a3241ccb8e8d8b321e57c446a8615105e4f6c7538d1b2986591c3da87b3128a42547cd8b791fde44c491898412c525c2c3d987b51f36591c49a882f11aa258c2aa880b282e5314a81906d0e6e53cc85294e32f7a49f436390470a1e5ecc9b687fd22495c2e4ae8b05018240b4bba88af19ba22e48518fc117163a2c5e3970b17a251acbbb9725192e61ec9878ce72bea33eca4891d0abe3258c6038c8f17ba2bbc95d91a7233a3fb4af891cd226248c4c2096291d16646c57791cd178e2f42c8dd777192e533c4b1991b160a259c8ef98872be2643c603971d1d163fdc68d92831ada356c6c59073234e2f749088bc72f695246a4891990e5e49827e0c95d0182259c4b1891d0aaa202ca0b94c51f820914af7942d28c63d7cb348eb90b3d484667992109d172bbc95d91cd226248c4c208c8f19465c627fbcc07191e2f7457792bb12c6469c8ce8fed2be247348989231308258a44b391df310e643cc8d971d160a33748518d1b171635b46c58cf31fee325cbbb8e8b2b7a2c6c58c9191256a17849178efb16f13fde6038c8f17ba2bbc95d8963234e46747f695f1239a44c491898412c52259c8ef9887321e646cb8e8b0519ba428c68d8d6d1ab6362c8398ff72bfa2f1cbda4efb8a261c9c46386371d99643eb5f990f270557c6c8d895d0182505ca62896312ce477c1b9891d0512056c2258fc1048a0144af88efb2bde4b8c25184ab296e641c8f882eb1c5e4c74bfa8e81290a5024a5f87b5107a3e74a309400a5c7646c4ae80c11df657c402882450896056c9ba8b051ada505ca62896312ce477cb8e8d8b20e60dcc48e8289180e323c5ee8aef2576469c8ce8fed310e15544059463205a2f1c78f91b725c6576cb0596e51efe2de4c208bd1255258a4bbb9725192e61ec7cf97811a36525c80b90f91ab5646e6b69417298a258c4b391df2e3a0dcc48e8289310e301c57792bb2a06640439b97a71f3a2de47f7913124626104adf8d5b3236259cbd398872a063e746b69417298a258c8ef971d123a056cb8d81f725066014b6586432f7a598c9508191033a418c949571ba82e53144b18967310e56fc6ad8c07191e2f7457792bb234e46747f6990116f23fbc8989231308258a468d91df2e3a362c48e8cf30aaa202cb8d82450182518c5e38f1f208e46dc5e8850f2eee50f464b8f9f2f0233749ad571b980e323c5ee8aef2576258c8d3919d1fda259cc808b791fde44c491898412c52621c68d8d8b23be41cc58192812e365ddc64b8f9f2f02405c8959725178e529ac8dcb8b256a646c94191a9300a5b2c88f87b31ebe183c18c9857308a3ffc71b98272c4a50b4c068fb72eee038cb64591ba82e53144b18967310e56fc6038c8f17ba2bbc95d91a7233a3fb4c808b791fde44c491898412c525e9ca818f9d1a361cdc8ef971d1b16247467985551016646c66e95052146328c76086430c1e5ef4b8c93f11ffe433491785b70a1e413c3639046b237258c4b391df310e56fc6ad8c07191e2f7457792bb234e46747f6990116f23fbc8989231308258a468d971d1b1641cc58192812eee325c7cf9781202e2f1cbda55bfaf4e5afcadf588792ce258ca0b94c512c2621c0eb891d32361eb4a04922b126625b4a33954b089604fc142895d24d641f41ca9768b237621ca0b896712c6646c4b6940583aa074ca6281d712d250b448e81e703d24f6c75396312809646e4e1991b03a62584a338fa1091e0a244b494d32d9a20f41ca97c2b10f25a4c4398f320aa505c4b18967310e63cc9dd81d9138a202c8f38fe92bce427282ac96d282e4eec4e2896308e25dd44ae8f51282e27149dd84712eea25744b38fdb12c624741b9946f20a963ce68d9417310e4eec603896115de4aec5c68fa72262) (ReplayFast.packedGroup 6 0x64044b3528196f24a048cd984125963c8c8518bc729aa5bdcbab92db29624fac9638d071a124f2c67d8803304e339cc2d9725254e4aa45c5920f17b960464ae89672f4e47dc4b294e73022540c7ce581192ca0dcca0b82a512da0a24adf89630d5a47dc4b58e8312ce247488f96cb121e0c64b81963730224cc4371808f31de569cc315637a82e531c1619636a9cf0dcca0b82a512ce5e9c4b186ad23ee24742aa863729ce20f441c883b1f3a44dc7ad85070a3e562c9bc946d112a204c403880f2e06591c9f3890d24b21a4c83054e7af4e2474b17911f29ce1eccb818f55226e204ca2ac50726f156feadf89689c9f1a3c3498e4eab7f258c4b38fc523ee1ab4b5f95bf250651543da918eab7f505c4b295bf054a03041ba9792b0431ed4c105921b2424732adfd5bf12c5482eac2920aab7f259c8fb95bf12b94416ad3816702c60314bca57e99ffe5fa47ac5139a2724982b87c28906e65c3a7e2c96912ca258c7e2896d087e505c1568289220a5a8425a896701825f047df83750aaa2474356923d289a60ac88794a3074e60f27e2c96312d23f144b58965096a25b4bf294169f8b25944ae896723ee25b4bd386ad282e0a9c48e88252d7e25a425a97e51f8a12d41d3963b2f8253ecbfe97949f8b590c4af87270c0223047e291452975590e1539642affb5bb47ad87552bd947de8fb89612ffa258a8fbc96312c225b4a0b8fa512c2301c57792bb171a3e9c89892c912ba2c0c8fb94e1255a466cc208fa920322574c808966a033257c5bc956926ea2f1c80c962b19323e7cbc0896512c225b4a0b921b12d63ddc941896931d6362c68d90731ab6301c5c68d6d15de46ac9078bdd19ba469ca52916d304657f280cc961171a406290dccdd12ce15547bb8d1b12d2246c9418c0715de4aec4b08b8d1f4e44c49648cf31ada25b4a0b91a70d5a486c4af8b7926ea056c95a980d233661047d498f51c6a2574581956930125384b7b962b1932428c7cf94a525b6459c6ac907331d63a0c21a92911b16579cb6e98c917ba2f1cc53978d236e45b4ab1969b30464fac91f516799ba301c57792bb12c22e347d391311eee259c90d8b79256a257c9ba980d233661049648fa9234e4a0c0ad896931ea38d4c0496f72c56428cab4895d22ce25946798cdd19323e7ca5292db12c225a4941896d282e0a941b994ab1b164d7c9269647270549369419417249a48748c5535f848e122c9af521d92d225144a18cf31ada25b4a0b835506b2204c8979527243a52c2c7ac96112da505c7d2896519ba25844b68f7712ce486c4af91a712d21ab448d9283282e112c15283731dd22f1cc7a8e5702764f9c7c9924d2316122c23f835506b207f4bc458f5a82e25b44b0895f2956362c4b48ee906e60a9422582892356301c57792bb171a3e9c8988b79256a4dd4c06919b30824b247d498092dee58ac8518cf32ad232647cf94a525b62574a708b0302b6346c6b697951f7a07f40fa98f5309a39845ee97b922da4facc11929b1f0152ae4b48ee906e60a9421794ab28f20c14b0054bba9765b3c89b9278af1b06c4bc69270b1ff2094c7f932aa8f312d4217947920953dde7bb8964a98f259c4059417058e0af492196472e053dde35694172356301c57792bb12c22e347d39131259235b44b68ca31f4a257458191f729c24ab48cd98411f523c8c7bb8d8b298e25ac6ad9073241e5ddcc49909b12ce6404ab497ef1932346c90854c792c225b42258289282e2094995964712d20a941b994c723f13dde4b6941712c23ddca0b82a712c225b4412932b2c8e25a4c18837329f6493416494789eef25acc758968a98f0b0cb814ead928e575a81ac9470e3a1c64a3795152069505ea0b89649f0357d47c08ead298e3ddaab4c95f12c24dd45c6895d29c22c0c5bc8c0715de2f1c95351df9a3657d2a0bd41723be27144b389632ad238748ef928312ce258c48e9417298a61744b491df282e07fc4b389632ad2257cc80895d265225b49d381d31f854e9e8ef956912be144c4b389633202505c0ff820d096a231c994896d274e328c393946522ee50f4afb896b20e6356c68d8d6d1b1633cc57792bb16ee3fbc89892c9191e301c7f692831ee61554a91880b24626104b148eff2e32426c96b95cb25ca45ac83892b722ea360cb9595f527d64b3cc118cab192e5ddc5e38bd0a74f25744b093a727123a1a8efd1df2ad2505c4b1896712be4df4b1190eca3bf55a44b1896712be64048ef937d282e07540e989c32c463dd4a14914112d1477e6478aef257655a45bb8fef22624b2491892cd12ce258c48e895f26fa588cc808b0512ba1c9c2aa95230a26505ca628e1d2a3257a44b491df1cc657dc4638d1b180e33cc6ad98412c5256244ae8379298a41bca4b85e72b424634b9a558992c22e2cac486371d9a45dc95a968b287a45f478e869312da35b4bbb9073192e3e7cbc0974d19ba3c249f597c51b160ad4c82940929ea3d1c830556992ce55a44b192d11d4d55a64b389631d4e55a4a0b821121da25a410982012ffa2584a6298b3238e074c0ea8f75285a5e528e3d7fd12c262cc4ae89470c8e247438e87312bae59f42c695152d960a249e495c5223e604c8e38fbe9eeb3dd44ae4ea7a82e3a9c4b3896303ae2474a6294690f5a24dca045469a82e258c4b38ea7280a505c75389691386))))) (q (q (q (ReplayFast.packedGroup 6 0x49447958f272d3a504a921c969223a20bc181924312ce43dcc8f941726f220344b29911854a64429bcc967123a3f6c393911d11aa15549bc95c31e76197c880987d252a182c4a288f130ca494287bd0f72487505cb1189690606462c1b98964a1ef25a487b911d105e1224c8f88d512ca490c4b385552a01490e92189670aaa17349b5524386e6505c152895f086a0c0c4b3891d1fb6155488e909d2e060314063881329ea4094ae792431e76382c748812902c63e1c914931f220221fc8429251218e23e4bbe536b86e6505c152830312be4274b8180c5018e204c7e390251dca14540b1936aaefb0dcca0b82a512be10d41818967213a5c0c98f95e7102653d4bbe81292d7246b298fc373282e0a9421a8303213a5c0caf3881302524a1287bc96712d61554a80591fb23e43dc98f941712ce25a44b282a5123a3f6c83287270c6e1554181909d06e65c0c40994f51faa549c3f587ef27a943dec8f895f263f41944b2896712d20dcca0b82a5060624747ed911d105e075c2aa909d2e0603140639327102653d498f90f712d6549c3f587ef02c63924a7f88671ded647ea0b991f2c4625a4181918b06e62592c8fc9670aaa505c7ed991f120225a418197a30e4e49e44b28289054a0dccb86909d2e06031c409931f2b86620487257a392d2505c4af8965054a427499397a312d5647e4b3911d105e530ab0ccf872c31392648d897929fe1cac94a52798e4e49e288ec969223a259c4ae89631c92647c82d89370ad2259439b91f70962155448e86ad1fb65b6487992a70fda53d2c8fd41712ca0a948fb911d12ba647c4b184b112ce155448e86ad12da25ac1c98fdb090a0c0cb6c83731d06615ca47909d2e06031caf3881329ea3e549218f3b065e200ca7e895f086a4414ba281292bb939268fb911d12ba647c4b184b112ce155448e896d12d60e4c7ed941712c225941528e4920b65ea44af90e10e4e635482389670fda53d2823d4fd1eb2588c286904720f20c3c238830d2a12451ac6ad11d12ba25844b2991f12c6505c8fb896d12d60e4c72489370ad2112c35698d522155ea6a0b91f712da647c4b583931c9224dc88e895d0ad2258c25882a512ce155448e86ad2f4e5ea4774815b1d0a4bac80890b520f24a2c7ca914731925f8c37890471e1e3ae2953d3c11eb2182437e591f92ce47dc7ed938312c553f639390e129f95b668fb94172c4625a4152909c9c930c0c4b6844b06e60a242428e492db2112c152948f30ae647a7efcfdf254e32648b6566191aa59844b64ec39d863b2a7c7c44904863e3a7d3d2bb1f4e4732769d1c11da638e29cecd8527394b6e6c1939c9f3f32647cf516b9b1645aa84dd09b25b5428e85192dab01b60348cd5105a20a25a2c1ed83d12d13abe2538eaea49f493c4b352afa55e258ab79d6f312d160be0e9982ea0cb205c8324e039c063812757c2491d5d5ea648e91f71fb625b4a0b89472f52403c38e9575322e25a44b588392bae10d4b3d964f2e2e4582bd6c967124a5eb287bcf5321ee60b2807cfdb104a24644a39574abaf1c74a8a95d6a5fb25a497e90112ee955960b49564a23b47dcc1c9416ade32e7c5d096f122394386356870121c13f564b385551f6a3f548075601ac02590a8fbd1f712c5617648e86ad30b947de8fb95e912cd47de4b491f712c660dcc59895d12ce505cc90837512be259415286b50c8e251c9a887310b1a163c7389034b06f25a48fb992112c6257c31b8967123a1554a0b8965054a60dc9418943128a56fc06092972f8253d479d8e4f2d1556fe4af896312ce64044ae5837a82e25b4c1b918901822594603992112be259cadf8963123a25aca73908f091e09049de8f75216258bcb6190ff107a55f2847d5bf12c6469c57792bb23ee423c898895f239e2ddc4b694171f4a2e2c95a980d23364b24c2092cb1e462594651896b20e6356c7e28d8b1ada2f74bbb9893299e2f1cc03972519325fbc68d9210b06f64844af896312ce64044ae592192da505cadf896b1d06259c4b1891d23ee1ab4c9089470c8e1c74c59983712ba16342c79515279253cc88f96cb1ebe38a44b25921ab7e258c356941712d610d44b3891d0aaa25b4c9083750182259414482a525fa44e4941983f252e5f04a7a839702525134921982b230a436c8875139a82e64844b292fd2b7e258c356896d12d63a0c4b3891d227258dca2694c702523ef471454c7a82e25944b689672b7e648489c963712c62474b17883d12d610d4b8b94c6ac6f25b4a0b8965054a0a24060837512c6259cb2393bd2c6e585a89cd41712ca0a944b699211f4a258c35691f712ce24742aa86370e4e44e44b294e7160a56fc4b1896d282e64847d291f71f8a0304603896719e635b4b2387b50f664a5c9de96171a364edc25184ab17ba204c66e850726f23b6431b8963234e1ab448e85551b162bbc5e396652cbe448cb0788ad2aa6234446c93eca2732434b3295a30dba1b7c32a9138a98f259cadf8963123a25b47e286ad289a64841ba9417054a505c4b5843512c624742aa94c729ea436cc42978aabbb3d5c7158f632bb95e2e144982b20025e2c7ab4e2985124bf471457bfaf7e498ac90cc072b7e258c8d391f71f8a259c4b6896b20e6356c6c58cf31ada505c57792bb12ba2c0ca70992122624b24c08896519463374940895d12c6) (ReplayFast.packedGroup 6 0x242cb2387b329f65c0ca3780c7018a204cb70942512d6257c957842f114e251444797cb2f6253cca4585150a065bd47ec590192ba258cc8089610e6e447430a896330723b0c356893512ca25a41b9941725760a9c25a88d5105e259c48e85551216591ca7d970328de031c06288132c023f8c79091011eb25cbca40590192ce64044af4ea1a24e3a82769ced3224d60e64b492bb095a505cc1c895d21fa553c4b28e5932224ccc4b388132c465a2483d8962aa9f43f495d8969095a505c4af89652a9e4ccc7748fb0a1fb505cc1c895d12d24aec256911d12c2258c46a90fd0e4e18dc8a8896512ce155448e979ea1fb4aec87e896b0732505c214896906060ab4256895f02d255944b2991126665f444b3953b0886031caf392f71f2a04a4162945d2ee6478287ec969257625949999623282e12b4c888813307243f44b3911d12ba5a244b088d50c6e45444b18919223a208493c9298a1fb505c4b492bb095a257c4b299112666259c40980c5018e43f4ab2954912c624947ed947ca5774aec4b14ef3a7d64b1c6838d09279633ec40198271de65fcac88c9690606644295dd2bb2de6447482f8966ade74aeca0b96f312c93dd61208f74a5cb572c97256d7923a53cc9ed507ba23a49e483d50d7a1ae2582aabc933105e555cb6b55b1ab625e1abe8c39f06125f4283dc96b124a41eab7ac7010e0a1bfc38196f4a577259495d933d21c2258295dc967257657a44b492bb12ce1eb448e911d105e24ccb96896512be4cf44b09417219625744b392bb267a25844af8965223a20bcab98945128625a44b387ad123a447441789332e5a505c77482a50aaa60e41818373213a6444a3780c5102653d4a9387eb0fde1f748c388cf204a25aca7f94db2c89432e4b482a502b6432c0ec92fca04b4094773929126e63a4295dd33d12c24aec4b290e1a82e25a4152911d291a1c9c4b38555105e247487094c32506525c4ae979f27b61eccb2394f3226e5154c88579f92d20dcca0b82a512ce0c0c7ed991128de204cbcf52bba34e33cc68d896915de4aec99e8b8d1f4e44c44b089670aaa3374603911d282e257c5bc937502b64ad4c069841280a2f74bed96f7251a20bc48e94c3128a250c9ed92832c8e5ffc4ae8b032ad253847a88f9f12ca46ac1528373322253ecbb3946f1026549cae797b927d6383cafa97f32fc2346c4b0895f26ea2bbc5c68fa7257644c45bc92b5301a4b24603984125965f6cb7b962b12d255a47cf941723565d9c85192df018a0d64774837302b644748ee8d5b21d23f848b58ff5256e4b6cc3790ef1ad63a0c225935f1ea64c0c4b0815b2ac64d1c11c9162a6074a4498181f5178e4bfcba997f926f5573e66e933d12c2257c9ba8aef171a3e9c95d913116f24ad4c0692c9180e610496597db2dee58ac7cf97672146259c88e882f0aaa25ac6ac95cb2b9e301c577895f26ea2de45e38fdeab9f5fcc67d92c72bea573c84f8d09222e554c3de94ff2131383e6038aef171a25844af937516f22f1c7ef57b9a82e10d4bdc8e0f2ac5426684c9206ab9f25ac6ac90e92b9d4a364b489650962505c152940530720c0cc88881306e651bc4ae89670aaa447448e8fdb1ea24a3479d91010f163f1aa02d33d12c2257c0ad896912ce155488e9417047e20bc4b282a506e63ba4a0295072c3e08bc82b891d298624d435693db250625144a191b324d23c7cb238e030dfe1c14c88946f10263b942d296592dea1744b6f912d21a65d8492b505786e6258411f815b09620c0c244905730d60314c67905103e204e48015581ae5656048c94e0392d225747018e3503a660f271ac96912ba380c71a816f30794cf64b3933d123a447441790f712ba505c4b480c127b6530c9419296a8ab204ca2a533da1ee2574c1c94169dcf07640ed9024a1ef259cc80896721ee247488e882f11aa1554a0b895f0c2a4f6c39b94c32f4e24d43568ec30f66591c4b484b91f3625941528373322253eca3788131dce4cf4b7796551eb24c9c79056ef926a20bc89696ef1e863cf299ecf9b223a25ac99e95ed1116147c9a557b9b0025ee42e6812b2509464e8b592db232547768ee98e722d63fd49ce92b6a5cb4fac97295f522d65cac9a1579f9e765e7aae7d58123ba45ac9a1d2db268543de87b95cf12ce3f6c88e896909625b54181918b1ea250544b4830309624474a468967282e49e47ac99031eaa25943a7991110265bb28c5c969282e588c8c5837312c9640ea0b9455101a64444b255cfab9e3f6c4b356f592ce155488e896b103e4cf4b7a896712d6249440f8f59267a1d6ca7f87f52241573e87b95cf1ea24472ae7d5cf096225a2ae7d41712d20c0cae796233206462aae7c9690606505cc1c895f12ce15544b282a506e664448258813018a031cae794150e6e447430a88d512ce155449296bf2f5a3e6c7aa8ee70a3e5fb2ae7c96b2b9e4094be88163263e440448e8f3aadab24d4b6a539da5b64e748398d6b27996446c888968a1ef43dc25889689dcf173428e94811dce1a2a8a8d15113ea3eeab22c9670aaa591487a957b22021f643f18edca1ef25a487b9243323e505c18195c32c46462c1b98964ab874474417830312ce505c7ed95c3101a64444b255c392ce24743938637223a23542aa95c328aa5ba479d85d10b9e44042fd860b1f6a231445d90932112)) (q (ReplayFast.packedGroup 6 0xd44b087372d7e356c1ab881306be56444a18967123a4f6c4b693832e3a0a243569409126248ac66e8d1b27fa18dc508888d269e4ffc73491a12fd14ff64b69073245625849fe9625317e41d486e988511925cfc1dd9524a7fb25b41448d6d24d65aac7c393fd2c4d3c1683f989512c21cdc4b480b712ca596c9f496bf1ab6204c1af959112860dcc4b3891d27b625b49c190732bee5c745c591a717ba4afc8b98c8f180e3fb41448d6d0d5a5024498922b19ba346ca2b942b1e0a0c64a1689df2d3638dc04693771606470476996e5308258a4b138f872cc2489483a8449087222e4bc88ca32f4d3e168cf9062ad6325740b1896d05125ac47c2926b04020fec1fc82d92ac13c0e4b087370d5a3ffcb4d9626a3433e1ca57562799e6258465197192ece4b94a1e962723415afe4b4989512c25afc9b253e9a7724fa482e559192d202dcb2d896512ce24749ed896d270657dcb8e989505121ab4a04922b12c258bc41e959129ca3944b30926b317e6214a8b9444ab232594b2d8969016e259c48e93db12da0a243569409245657dcbce896912ce2474b17883d312a1ab44b0873728563ef47ad900aaf3b2574a5697959f7a5e54c09942ca7074e0c4b558bb92da10e41fa9036acb757a44b3507f92ca57dc4b480b7312a258483f965b0c8e251cc5d94fb056e0ac4bce917112da25acc17970eb177596c35a907f12ce2474a6f894712d225941b995f7045a02dcc4a896131765644aff896b12da3c0c41e8f8f305e56b4a218301060a3ef4ad398c11eb652b401a9043279225741af93170a9a50ec85294f5269e4d74c61565b92d257dcb2d816331e23ef405b89652f2a4ee4158942d2852034c875507f92ce2594afb896931f641fc35a8947202a4434aff9603203a25ac4b6922b305e3d94b8394ad1f795c1e4b3891d312a25844ae87352c5a5c1c8024f6592ca20f4ad695f712da60bc4b38969016e62544b08f651ec64e6c4ae96a504825dd4789942d0116528283fc9692bee596cc7881631f7a2594afb8969016e41fcbba82b12ff541fe4b4896512ce2474c4a896131f641fc4b595f712ba5aeca819556ad77510c4b650058aaa53d29cdc8390c8e58b49cd9004a88702dc1b9945731820754047944321d541feafb89692cb6058c4b398f1016e24744b298fb117e1d748c18fbd27715b06b8c976725c954564a386b52a2a5b02972d7d525c957dec4a895f12c23bec4af8969016e62544b089652bee523483f88d52d7662faa46d48d12d202dcc4a896112ce5b5c48e8eb727b6425415a94faabef25944b480b7312a25844b695f7060641fc8d7848512ce257c46395930c6e24747ed8f65260d57dec4a896112be231cac991a712d225945c58b772a423c6c7509127016e346c8b98c8f12ce3374af4943d2bee33cc6ad957717ba5b9496698d1160a64047fe96292faa572c75698d112ba55dc4af896512d202dc8b9837312ce57dc4b5891d0d5a62544b088c72b2625b41448637056a10fca2c8391320a5bf48ea9309269a5134ab8953b31ca49ac9ff93d1281a3e1c9e08efd31da1bea756d72b194657d4b5a96f7180e1c6c75689470b1a575c7c858d1aaee257c4b28969016e45cc1b989672bee25acc4a8961118e564ca1e8c8f1a361ab45bb95211e362e2c39b98d112ce24744b68969016e0ad41c8976b23aa4ae4ab893feb1a3328cbd38c070e363ab44a3977f0b223e42bd3c7371d42449cb7292cd1ab6259caf48cf3123a337435698412c525c64bea95cb2e5657d49f597672d36154c7ff860f2f4e540c733557792be25944b480b706e6259cafb896b123a57a435688c712da62544b086372aee25b4247828906e66342abbd4092aee62544b0873712be25944b480b722e6259cafb896b1e06328c6ad95e919e6231cac9943d123a33746478d1b0d5a2e2c5bb95211e363a84bb7940926a624c437786e3180e3fb4c258943234a6104b1497192faa572cb9595f527d65d9c81f8e232d36600ca2d868f0e424994923584b92c22474c25962eaaef1ba4376895d2aee54d47ba8f6f1ca60c149a29730a34b449c5e391a4a60f523cbfb91d727a1634618394fb06320adc15898d1011e4d14983970ea3a756b48e9883d303d50eebbf894728755cae6b6896d12d6356c839972b1e194d4e35a894726a658b4c4153d1a7a23a62782c967123a1ab438197f71e0a5214ad7512192ce154c3f891209ecb475c8575313a62658d47aa545ba8b63d92b98d6252e61435eae595f52b014bce7c39660ab0325b46b690732b015dae356976b1eb1623e46888d920920fd4c47541792c218dc6838d09282e200c3fe90492a5e4bcc86b52c799e633744b393eb258e5f74c00500792ba09041be90072a856296c52895cb02b5c6466e96b52dee5f6c5cf8e13302a39e2b5accdd1e124fe466e896727d64b1cb5a943ca7a3257c288869127a2480ab06d4332a79480e901895eaed73ffcbb593aca3e747ccb068f88a40714449014f998e6e3e629fbc04721556296c5293f72a79564eac9895ea82f0ff491a9200b20347045c5896112be2ddc8e797132fb55dae915976aa23b258c4b3911d126a24743569901282e4aec4b282a7307244744b49905105e242ac80c96312ba505c95d8965054e60e488e896906e6640422284b502e6259c417891d0aaa24d435697a72986) (q (ReplayFast.packedGroup 6 0x3d7c1cb81291ca262ecb30926b244257eca865709923a3b147de97091eb653eaa86cf6712c26214b4683b52a1a422ca85869b1cd24bb413a5709860a0dcc7de942d293646b4b8458f192d225941b9907f2bee62544b08967281e63c432389471dc25d744b68289305e63eca99896912ca259c48e98f10d6a537c83f940f1dc262544b08647128e5d744b682892bee60bcc7d935306e6591c95c98b106314d4e9a98969016e2594afb896720fe503cc788ee1312a258432389472eba25b4c1793e90e6a247435a94df045a6094a218301060a0cf47de95a7006a52249a795290d363c5cb0c94dcaa672574a569532b1f757dc4b4896512ce41fca0798f11dc262544b08647128e5d744b6982f0d6a2474c7d9673318a1f8441c933b27e23d6c7de9442b1e325a44b295f7045a02dcc7890b702c63ef4a2b93e9285a034cb0a54fb8ea24fc283fc9652bee25a405b989512c241fcad0896729f61decc2a96fd20ba5474182835f220a5b5c4b4896520fe56844b380b729f61decb2d8fa32791596eb2d8cf312d2259483f95a112ce247405b94fb0ef21decb4e9409245655c4afb951d220a41741af95f9191e615418296fd1a363374651822d312a2e2c60393d7216e087c5ee91a72d7e5dbc9ed8931257e25ac6ad896d1ada3fb483982892706250c9a2907f312a25a405b89652b42259ca7d95f72a3a4414116891d2706228c44c87790ef65a74a04821f22f65224a9490dd22361bacaec9710a68b3ef49a28e51178e4884a5794311f1a48047598f6b2dca4b4cc2096c0adaf2574a568fbd1ebe4d94b6b896b12da4d14a1389472bae620aa13c96d051208b49eb821f284e39441249608a707259c48e877b2015596eaf48966abf31e144b387872bf141fe4b295f712d202dcc4a896120fe1ab4b2d83732706591c8948647128e1cc4b3e94592772515c4b398bd06be0d5c15b82b1123a1ed43d9896b1cae5ac4b2d896912ca41fc9c19129312a395c4ae8967123a591c4b086470d5a1cc4b3e8289128e604caeb9632ad6350b49a295a72d62575cb1956b192ba3be414489472c8e08b418c96b1214a3e1c7289697044e23cca1990493089395e894989531662582894d3832c8e25a44b2965b06e633ccc4a8b8b20fe469c5ee92bf0d5a57dc11680b712c2301c68d917328b24ee48eb896719ba323c1af83570f6a1ecc7f68f9b22523d7c0b194e51cae53cc10f98ed1c9a3944b3e8bc705123e34b7298412c5244bca818960a25f257458294270492470489793b52dee3c249c788d50c2a24d483a98a524c23c047c2538f9ada58244b58d59117e4e3ca1e92e4a2534e0c4b480b712ca259c3d9989512c21ed47cd8b8b20fe469c5ee92bf180e596c8b98c8f1fda591ca2b82b127720d5c1af8cdd28b2346c1b98cf32bee50b489496e5308258a4b95938312d202dc4b289670f6662544b087b51f36591c8eb965b28b20dcc83f86ad0e6e3eccad988d529c6616430a893520ce3f74a0390750dfe1c144a18945232e59542dc85af117225e474f927d0ffa3db2ad9d89512c225a405b907f27062594b2d91732c8e51648eb95b31ab6259c6038b8b22525b94c208cdd1a3635b4781989512c241fc9c186ad12ce1ecc3da8f9b1f66247486296cb2a063e72862cd6d312a25844b480b72bee08b483f938312ca596c8b9964728b2475cad98d5b12ce431435687b30f6a3e6c7d982890e6e2e2c8d38bdd257e301c6478fed27720d5c1af8cdd28ae346c1b9831930ae604c71b8b0304423b4cb7298412c524cfc8899197107a3e1ca9794af24d643fc7358e6927860b64b47572b92ba2c1404691c1178e4ed4b7b8f0921465cac46a9705105e616430a948d20ea25ac6ad990b128625145bc88b92b96604c190971329223a5c9f595f523ba427c67d95b12e4a601cb7880cf049253e2b04d431317625dab95c969016e25949c18cdd2cb633cc8b98c8f1e12428c4b387b30f6a591c8eb94591a365cacc4a896112ce582428495ecae57356cae5972b2bea328cb5a549d92ce25ac45f875d293a4e8a894cbc71f193c0e3568961128a250c3d987b51f363ecc86290731716469c5ee92bf191e3fb4b148f030c1e540ca79538d9a1250f43de938d0a0a221c8948f78a67f1ab43d989610f6a3e6c7d9907311e624c48889845118659847c38f02ab67259c3d987b52b65431639b891d0d5a25ac45f8825317a4e3c862933ea70762544b089672706191c4a387312a2a57fa9c1c9652cb625a405b8967123a4f6c4b682890d5a502491595f7312a25849c1971d2f3a539472b8e512cc249acc5f98852a2e5112bcec9652cb625a405b8967123a4f6c4b682890d5a502491595f72f3a41fc4b480b712ca596c9f496bf1ab6204cac895f712ce24749ed896d27065c7414486ad281248ac8b9822d312a258439b8f0506020c147de833d2b4e00d4a44952927fa277c8f78637142222349a7918327fe5fa4a8b8f87310a48928f7d07f12d202dcb2d896512ce24749ed896d2706277c8b98c8f312a2e2c8d38bdd257e301c7f695f7295a2c0c76996e5308258a4ac8894320e65c741448d6d0d5a5024498922b19ba346c11689611e063e1cb309225317e41d4c4288c923dd4ff6b2d8969016e25948b98c8f312a2e2c83f91a717ba4afc6038fed2bee52b45818ed32dca6104b14822d043e) (ReplayFast.packedGroup 6 0x447c9f9c96d0d5a5b2c9f952f192da123cc8c92f09f2362544b098f1250625a4258907d12cd57a64b3896931e212c4af4531392d622fcc5e88250eba1dec3bc9821262562cea909387224e5b94c2098b3180d429e4b498f1096212d4941989512c218dc8538967123a1ab47c8883b1ee65894c5f877b2e2253cc2a6926112193dce4b498f1096262544b09283096a259c7c8883b0d5a3dcc48e88c712ca25b486a922b289a59dca7987b50ef6142ca969275275e236474f9664a1ab4354c4a896131e24a0c4b484b1096a259c7c8883d30ba5d0c4b2837312da0a2425584a3016e5aac91183f530763c4c71395a1068a62fcc4a896131e24a0c4b484b1096a259c8e98f91112a25b4ba18965051220f491183fd246a128c255959f24d63e1cb558373118e2474356985d21aa25747b980b720b2523c720952b311e47cc023973311e6202c855920928825f32c1dc95d2a7a021c11d983aa1ab63c4941896712d212c4c4a8961096a3e4441d8637118e435477d51d392ce429cba1896931e212d4941989512c218dc25888c721aa25944b68289091e60bc8e9910310764cecbf38efb923a202c2aa95030a263bec393913729e644cc2d5533b92d263c4258989512c24a0c25a896512da0a24ba18967091e440c41d883d118e18dc8e9891d21aa02dc3d6933b317e5894824990d2872401a99dc77b2e225a7499d87e1121956d6ada895ca3e725744b4896506e625b414498f10956128c05b96ab24d6488c7898f872b3e011c8f950a796ee429c5ee989512c2398c582990131e24a0c4b484b1096a259c7c896f72a423c6c5c591272dca3aac75092cb1e46257435698ff1ab6507467988c72b265d0c651896d19ba346cbab90a32b965604afa93eb258e60049fc9189191d3e46c108f909f733ee491155b5996e56d4adc82d12be5398e4b3989512c22474731880b0aaa62a2853c967283a5d0c4b498f1096212d4c4a896112ca25b41449283091e440c41e90a712d262544b0896512da0a244b3848f123a5074463959306e63834c2b80892c8e0c6c8d6855529e9429e853989512c225a4c7884b5096218dc94188c721aa5dfc603896512da0a24ba18967091e440c4128d5b107a33748e9891d283a33cc5c58b772a423c6c75091271946473c1b996b30d5a505c39b8d1b301a5c4c58193bd20156036c06984125963c8cbea95cb2b0257d49f597672e32323c15290012cee47e481986ed2c4a4132853d0a72ada6072881c637220646fc979901eae8725ac412974312cd50764b498f1096257a44b3507d8f5a407448e907d2a0650e4a0e8f552dce3cac3ed8f38a2076084881577f92be231cbbf96ad0e3659c42fb901f24be19c4840500baa06402a8efd1df2b0138fe19a831b1c7e38f406d5261acca1b7436f92610cae1954ad156f7a34e63c4941989512c25bdcaeb8c06acef25a4c7884b1123a02dcb3b9408a1db4b84ac058f192d263c4181989512c243b4c78896527724bd477c53b992d2259405b93b906ae0d7c8eb896726ee62544b090ed0c8e63c4afb896d281e0e4ca2183732ab2515c144848528ba4ea415b82b106326474191891d1fb64294bfb8f8b215a3d647b1984921fe257491c8eaf236142b68568966a88725944b480b72772510cc4a896121da627c4b698f1281e0e4c4b3835706be475c4a39573215e20e441d8f63212e412cad093bb27362574a2e8eaf236248e4b0690fea363257421c82d92361425e84b837912ba15a47d6544392ce25b4a07896512d257dc48e87ad2885503e4b398f11fb6259c4b48965016e4ee44b4896b0eba22fc412940f2c6a4d929bbd0ed312a1cc44b050edb1e225944b480b721da4dda8d8d1b12be708ecaf9584992c23d8c28e90ff209261229bbc96931e20c0c4b283732bee08b405b989512c24ddca72822122f658549dc97a11eba4f3c4b498f10606259c05b95f7045a08848bd91af30aa0e4c3568fdb28554f3e4b688d5126a4f3c30a95292992429491980cb288e5b54b5390cf1d2558564b480b72bee5394c78830312ca4ee4bd080d32c2946be4b498f112ca02dc876896531e225a48d7896b060661541b995f7016e62544b09377253a5c144b68289090a246c4129301249252744b498f1060625941b980b712d646bcc4a896130aa20949809249123622fc4b3875d22415276a4e8322a24344849d158f1b1e262547a8894712c2259483f925b12da0a24c4f86ad0e624e5c91589691f1642944b383730632591caeb98829ea362544b0907f31e2182438086ad12ca57dc1168969016e3d444ae92511ea2257483f8967281e63c435689652bee08b44b480b7312a2584b8e964725724ee4b1082b106be5e547038163072e509cc769450af2b25a44b280b72e3a591c9dc8967312a258495c82b1051263c47a8895d2bee52b4af4907f0d5a5e54915939722f6033ca7c525192da2354a28882f126a63b437a92510c9642a4a948f24ae3b25944b495f720fe259ca07971d051202dc1b991731ea22574a5698f12bd22474356822d312a25849ed944d2f2a382c0b194e5072e04a4728821f31da62ec93592211f160ff485292352a1a0c6a7a8d07f12ce503cc7895e90d5a25a44b283732bee08b405b989512c23d4439b896d272e3e2c144971d245642942b1963106320c6cb2383052b4e4f5c10f91732e12)))) (q (q (ReplayFast.packedGroup 6 0x429491081e503d60894c41962d25aa4f22af4d89512c263c49418969096212d44b3931312da123c4b282893232429c4af982f1f2258941b995e91c825c8c7ab968d1cea1ed43d997af1eb6611ab73d821308a5b9c3f2943eadcf46fcb73864920a53e464b4896506e625b41448f9126124444ad08e26a61325a4c78896512da0a24853895f045a62544b09283096212d44b393131f2200ec984895f06e60d1418083052b4e4d3c7128e3105d54c26984921f2192259cc78928312d212c490f985d1f223d8cc4a8961096a4c4c4b2837312da0a2425584a3016e488ca47959f1c1a49ac39b9551215549ae18c90a524d63e1c356891d26b21bc49e088f30eae1ff499c4e0d92d225941b9896d0512259cc7892830962487cc2e8319214a128c255989512c212d498992232b3e49ac7c3948f0d5a3e447068f6319ba2474853895f16f202dc5c598212c5e4fbc3d989311a364164c228f9b191e23446518e2722e254649278d5b1ffe4f044ae93f726b14326853895f007662544b098f1250625a425884b512ce4c4c116896506e612ac25180b7219262545c590a716f254847089387224e5b94750896931e212c4356896712ca48acb3b8c8f259a4a0c4b08d1b31b2356cc2e8cf31c863d8c25a931319ba62cc39b9629272e50f4bea95cb2b0257d49f5976719465c62864c95d008e03dc8648faf0626080c9a78e31246e561290fd89512c263c49418969096212d44b3931312ca25b414493091f22429c4af84ab094602dc247982f243e49ac905896931e262544b092830962259c4b2907d2ad9482eaf8959f091e08b41b98289016e0c6404781e303d66304925835724165a42af8c34506020c14af88fbc9f2362544b098f1250625a425884b512ce4c4c66e891d214e2de44af896506e625b414480b717163e4441e89df30424444ad0877b14421de4b888ca323f2346cc228f9b2d3a407446888d9318a5b2cb239157291e0c64720922520b2204c74090a51f0e323c7ab929f241a04dc6ad975b0e6e3ffc37d86c723f53e46c4a896131e24a0c4b484b1096a259c989891d12ca0dcc4b682890956128c05b8f912b421dec3bc969d1e2625a47c895a112da3edca9498f10ef21decb4e8967123a2594144989512c24fccb2391a9289a227444a926b1f0e64329f9c9691f2256844b68fb72a5263c425887790ef65a74c4a89612506259c48e896506e60a24c2e873727e620ec44e889529e64374a2693be9e276174789891d12da4fcc41d94f3289a5aac7dc511192d263c42588967250620f4c10896d312a258425a9313072e247488896471f7a40747ad85551ccd444641e896931e212d4941989512c2444446188b9096262f46ad90a712be259c98993e312da277c66e891d16f225941b98289016e2e2cc13896d312a2584c78928312d212c425a896726260e5c4ef8395107a429c4af822d12ca0dcc144848f244a3e1c7be970f06323d6c0b3952503ca07ac95095070d6a5bfcae258278d5a6174b6593ef0632390491289311a3641648528f87191e328c7ff975b92ba52b4bad4fffb0ba33cc8d38bdd257e1ab498995210e6e3ffc37d982730fe1bfc9c398b32332449cb8c96e52ece4b349f592d321d93df641e891d0f5a6314b7387e10fca53d4a1f8f7d26225a72c86c73721b93e46c4a896131e24a0c4b484b1096a259c989891d12ca0dcc4b682890956128c05b8f910d5a6174789896931e212c44b39283016e2594c4a8961096a4c4c7c8990d30ba33cc35691a717162c1476996e517ba429c5bc9713238262f46ad8cdd2a42257c1b9896d0956128c88f93cb30ae54f4915917b041259dc9cb8c07191e346caa398412c52328cbea981521ad447e4b498f10962259c94180b712ca62544b084b526263e44c86985d223e33cc35691a717162c1476996e517ba470475090a716f25c4cc5e8d5b12da0a249848cdd12be0dcc25584a321fe488c81b922b2cee323c68d92cd2de225a4c7884b10d5a4a0c4b3922b1a362594b3b896d312a258425a931321fe61745c58b051da65b945ee90a712be25746ad83730956128c05b95b51ca262545c58b0523823a8464792cd12d263c425889672506617467991a7214e2de4b89895f12c212d49898cdd1c265f6c7fe96f72c524344784909b178e572cac095f519463bca728cf571ca2381c0468fcd24fa051473e8fd32b1a48b2728c2b11f0e25744af822d06e60a24a1695a70252394493d895d12be08b425584a306260c9c73e8e2b086253c411d9360a4f749ec8bd87312a0d5bc692583572de25f6c7fe96f72c523c2485195cb2b0257d49f598011d8a328cb5a4f13ac8e5134b5592231e260fd4c1d590d92da0a24247990d243e64648034f91b12a2584c78928312d212c44b3891d1f22591c8054f9192d263c42588f91223e20ecc4a8961250612d44b3931312ca25b4144891d06e64bc43568f9930ae5134a8194f29f3362545c591a717ba4afc4b0873712d263c425886ad1f22447c41d883919e64a0c25a98bd1ab6259c9898cdd123a429c5bc952112be25944b6828921fe488c81b922b289a3e1cb3b8f99272e4eb437c94f3191e346c7cd969b304e1c1437f851f270e62cc86e8ca3224e234446c971923d24534bb392cd271a4facb1490edabea5f54876511fb1e24a0c4b48967123a25941b9896d0512) (q (ReplayFast.packedGroup 4 0x22b47ad896931e21ab44b39843312a25847c89625235220ec4b6891d289a540ca794f5b92ba3d6c4b498f109621ab44b38965245659dc64798951716469c5ee92bf160a3b4cb7292cd214e2de4b8991c12506346c4b08f912c4a46a44128d5b30ba33cc25a931319ba3d9c70997db1ffa5bdcb148f092146572cac095f519465ad27adcf5b2a7a021c11d93629eb73d6c4b08f571ed239f41358321214a0234ad78f532b4e1c0c9e0812920c6146c8cf97beb087259cc78928312d212c4c8c985d312a258425a93131f2225941b9896d3086589435691a9104a356c67990a720d6545c5c591a717ba4afc21c8cdd16f254844af822d051212ac25180b71cea390418c92212a5e3d5ca9b90a51cba396c0989387224e5b94a5688390d5a24744b087370de223cc75b8f9d1eba1534a16924b21e152b64ae8b05295a604cb898f532fb63a0c7fe96f7191e4b2c784962b21465534c2993eb25c2477aaa6c23b2a99492e409924a9d6f258475b9778a35312c425a9283304261143d991a8b2333e44b12989512c263c49418969096212d44b39313123a429c4af822d12ca0dcc4b682890956128c05b848f305e6464af4833f2c8e0c041828fbd2b4e3d6ca56803512ba15549a794f526ba38fc48e92832dce1f8441c969d281138fe71f98c321fe) (ReplayFast.packedGroup 3 0x6144b8a582fb23262544b098f1250625a425884b512ce4c4c853895f12ca25b405b982f2be225a44b299192ada429c4af896d312a2584c789283096212d44b39313091e3e44b128373051202dcc60896912ca6464ab6989512c263c494184b120fa259ac60c319011e6304c10883b310a540ca795885a14e3e444b498f112ce12d4c42951728896086c109845237e3d84325949b323964667c88967214e646483595173086591ca22584392d263c4258989512c2259c7c8962532321ab48d4883b10724a0cc2e90a720d625944b68439096a4c4c48e895f045a0dcc14484ab094602dcc21922b289a1ed4a798f9b2e22))) (q (ReplayFast.packedGroup 2 0x3e44b1284b1305e1ab48d490a720d6545c941985d12be646401d896512da10e425a9313123a08b41b982890956128c05b948f063242947d7883b1072545c3568f63123a257c4b087371f164ce43da88f329e63e6cb8886f10a3e49d4a97926f11920eec88a5339a6725fdcaae4faf92ba011c07b8faf0476) (q (ReplayFast.packedGroup 1 0x62544b089671f225894853883d0d5a46a2853cf9112ce429cc17906b2a2e6174c17991912da11fc864585db0ba591ca22585db12a25844b498f112ce) (ReplayFast.packedGroup 0 0x4b1911d31e24a0cc4a882f2986259ac4ac96931e2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8080004006000008000002000000000000000009000000810000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8080004006000008000002000000000000000009000000810000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8080004006000008000002000000000000000009000000810000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 59, 84, 87, 157, 183, 205, 206, 218, 235, 243] 0x8080004006000008000002000000000000000009000000810000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j10.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
