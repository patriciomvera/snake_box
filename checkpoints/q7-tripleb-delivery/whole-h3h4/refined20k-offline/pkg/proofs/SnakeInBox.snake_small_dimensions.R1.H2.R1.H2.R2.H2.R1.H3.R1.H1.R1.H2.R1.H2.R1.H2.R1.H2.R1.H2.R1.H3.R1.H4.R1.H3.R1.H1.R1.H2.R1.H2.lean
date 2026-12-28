import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xbe1642b853) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ee3a473867)) (.fork (leaf 0x15226444809) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1a233464851)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xca13424845) (leaf 0x2023e460881)) (.fork (leaf 0x1ca2b452825) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1ba1742d84d) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f63746d85b)) (.fork (leaf 0xee1cc31833) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xa213c2684b)) (.fork (leaf 0x1622bc568a9) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xf21642b849) (leaf 0xc758723e))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1f23a472869)) (.fork (leaf 0x16224447889) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xda1ac3282d) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1762bc558a3) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1b234464889)) (.fork (leaf 0x1c61ac32863) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1be27c4d88f) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xf21dc39857) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x17a2ec568ab)) (leaf 0x1762dc59833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 43 [44, 41, 47] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1722d44c839)) (.fork (leaf 0xee17c2b817) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1b635c698c3)) (.fork (leaf 0xde1ac3184b) (leaf 0x12e82c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x7506a)) (.fork (leaf 0x1622a453889) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ca33462845)) (.fork (leaf 0x1be17c2d84f) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1b22644a889) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1c23746d8d5)) (.fork (leaf 0xfa1d439855) (leaf 0x110619430))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x2023e440879)) (.fork (leaf 0x3603c0600b11582a048030) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1b616c2981b) (leaf 0xced96242))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1181ed)) (.fork (leaf 0x1a62cc49883) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1c23646a8c9)) (.fork (leaf 0xde1ac3382f) (leaf 0x1318b2))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xda1ac1682b)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1da3446688d)) (.fork (leaf 0xda19431845) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x340380600a113826048020) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x1e639c718a3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x1f63cc6d8d3)) (leaf 0x1722d452895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 43 [47, 59, 11] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 88 [86, 84, 96, 72, 120, 24] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1722dc5a839)) (.fork (leaf 0xb215c23817) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1ce38c53867)) (.fork (leaf 0x15623c45883) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1d21a433865) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x102145) (leaf 0x5602c)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1aa334628c3)) (.fork (leaf 0x1ba1742a81d) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x10d197) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1b634c6585b)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xbe16c2b853)) (.fork (leaf 0x1822c457891) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1b617c2e85b) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1da394668ad)) (.fork (leaf 0x340580a012223846010) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ee3646b857)) (.fork (leaf 0xfa1b42682d) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1da2f4588ad) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x10d1cb)) (.fork (leaf 0xe61ac31843) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x10ca17) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1822844f899) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1e639c728e3)) (.fork (leaf 0xfe1dc2b837) (leaf 0x11862926c))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1ba354668c5)) (leaf 0x16a2cc52895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(filled h 21 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(bitC h 36 1 0 (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1f62ec598ab)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1e23a4738c9)) (.fork (leaf 0x13e23c4580f) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x11620c05803)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1181c7)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xf21d432835) (leaf 0x1358ba))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1ee35c5b897)) (leaf 0x1762d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xd259d338))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x10f195) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x1021c436851) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1de2bc5388f) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xda1a432825) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x14622c41803) (leaf 0x139842))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xb2d5e2ba)) (leaf 0x16a2944a835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 93 [89, 85, 125] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(bitC h 34 1 5 (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(prev h 0 6 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1822e45b8b5)) (.fork (leaf 0xee17c2c857) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1de39c71867)) (.fork (leaf 0x13623445883) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1e234466851)) (.fork (leaf 0x1ce1bc33863) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x85)) (.fork (leaf 0x1131a5) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xc21742a81d) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1e634c59873)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x1e61cc31833) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xde1ac2784b)) (.fork (leaf 0x1622bc56831) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1b21642b819) (leaf 0x120810))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1a224446889) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1be3646b857)) (.fork (leaf 0xda1ac2682d) (leaf 0x130830))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x7a0d40e815)) (.fork (leaf 0x15a2ac5282d) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1b6334658c3)) (.fork (leaf 0xd619c31843) (leaf 0x1288a0))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x2023846c8d1)) (.fork (leaf 0xfe1dc39837) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1ea3cc5a8b3)) (leaf 0x1e62ec59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(forced h 1 1 (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1f62f45d83b)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x11e80c))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1f23a4738e5)) (.fork (leaf 0x11518d) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1e635c69893)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x2402803004003004)) (.fork (leaf 0x1d22a452889) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1021842f821) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ea3cc72875)) (.fork (leaf 0x17627c4d893) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1ea1d439865) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x16e2d459893) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x17e2ec5789f)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x114a27)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1b235464859)) (.fork (leaf 0x1de1bc3584f) (leaf 0x106605262))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1622bc1882f)) (.fork (leaf 0x17e2c4578ab) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1da3746688d)) (.fork (leaf 0x1ca19431845) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xc611421803) (leaf 0x2023f47a8bd)) (.fork (leaf 0x15629c51883) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1021fc3b83f) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xb0d5a2b2)) (leaf 0x17a2d452895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 93 [94, 125, 29] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 0 2 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1722dc54839)) (.fork (leaf 0x1ae17c2b853) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ee39c53867)) (.fork (leaf 0x19a2444688b) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1b635469893)) (.fork (leaf 0xde1b435863) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xae12423843) (leaf 0x6604c)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ca334648c5)) (.fork (leaf 0xc217c2b84f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1722644b889) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1f636c6585b)) (.fork (leaf 0xf21d439865) (leaf 0x134838))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xda1ac32863)) (.fork (leaf 0x1e22c457831) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x3783f0600bd1682b04e03c)) (.fork (leaf 0x1b617c2d853) (leaf 0x121892))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1da3345686d)) (.fork (leaf 0x1a625449883) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x10616d) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x15a29416825)) (.fork (leaf 0x1da2f45688d) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1da344668cb)) (.fork (leaf 0x101163) (leaf 0x129822))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1c22844f891) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1e6394718c3)) (.fork (leaf 0x1021e43b859) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1ba36c668cb)) (leaf 0x17a2e45a8a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(bitC h 48 0 0 (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1f62ec5583b)) (.fork (leaf 0xb215c2a819) (leaf 0x11f80e))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1d239c64869)) (.fork (leaf 0x11018f) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ea3646a895)) (.fork (leaf 0xe21b43584d) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x12222408809)) (.fork (leaf 0x15e2b45582b) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1d232463889)) (.fork (leaf 0xce19431823) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1c237c6d89f)) (.fork (leaf 0xfa1d42a835) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1ea3945a8a5)) (leaf 0x1e62d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x118a2f)) (.fork (leaf 0xfa1742d855) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x13e2644b893) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1e61dc3a873) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xde14427847) (leaf 0xba15426845)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xda19422825) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xca13422843) (leaf 0x2023fc60881)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1de3a4738a7)) (.fork (leaf 0x18628c41803) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xb4d62234)) (leaf 0x16e2cc53897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 1 3 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xb215c29817) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d239c53867)) (.fork (leaf 0x1922a444809) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1c234466851)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12c828))) (.fork (.fork (leaf 0xca15426845) (leaf 0x20238460881)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x19631c61883)) (.fork (leaf 0x1ba1742d81d) (leaf 0x124818))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1f63cc59873)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1be36c698cb)) (.fork (leaf 0xe618c29833) (leaf 0x1338b6))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xda1ac2684b)) (.fork (leaf 0x1622bc56891) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xf21642b819) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1d239454869)) (.fork (leaf 0x14224446889) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfa1b43584d) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xb613425843) (leaf 0xda1341680d)) (.fork (leaf 0x1762bc5582b) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1d236464889)) (.fork (leaf 0xe619431823) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x116a2b)) (.fork (leaf 0xf21dc2b837) (leaf 0x13683c))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1722dc5a8b3)) (leaf 0x1e62dc59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 43 [44, 41, 11] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x17a2ec5989b)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x10f18d) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1b635c69893)) (.fork (leaf 0xde1ac2582b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x2102202402803004)) (.fork (leaf 0x1d22a453889) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ae324638c3)) (.fork (leaf 0x1be17c2b84f) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1b22844c889) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xea1cc32855) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x122814))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1fe3bc738af)) (.fork (leaf 0x16a2644a893) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1c23646a859)) (.fork (leaf 0xfe1bc3582f) (leaf 0x105e04262))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xde1ac1782b)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ba3346284d)) (.fork (leaf 0x1ca1d432863) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x9611421803) (leaf 0x10ea1b)) (.fork (leaf 0x15629451883) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x10b131) (leaf 0x1d2394628a5)) (.fork (leaf 0x104a07) (leaf 0x1388c0))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1ea3cc728e3)) (leaf 0x1722d44a835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 93 [94, 89, 77] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 5 (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1822e45b899)) (.fork (leaf 0xee1642b817) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1962ac45883) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1b6354698c3)) (.fork (leaf 0x1d21a432849) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x105145) (leaf 0x5b036)) (.fork (leaf 0x16e2bc538a3) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ca354628c3)) (.fork (leaf 0xc217c2d857) (leaf 0x12589a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x13225c4a889) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1b634c4d85b)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10e615266))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1b235c2c857)) (.fork (leaf 0x1e22c457891) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1b61742d81b) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1da3945686d)) (.fork (leaf 0x13625449883) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x7a0d416825)) (.fork (leaf 0x17a2b45288d) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1a2334658c5)) (.fork (leaf 0x1c61cc35863) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x14227c4c821) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ce394718a3)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13783e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1ea3946a8c5)) (leaf 0x16a2cc52835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(filled h 26 (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1f62ec5983b)) (.fork (leaf 0xb215c2a849) (leaf 0xc4581300))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1f23a4738c9)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12f82e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x14620c11803)) (.fork (leaf 0x1762bc568ab) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1a232463889)) (.fork (leaf 0xe619c32863) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1b627c4d81b) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3b83f0700dd1b43304e05c)) (.fork (leaf 0xfa1d432855) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1f636c5d89b)) (leaf 0x1762d459833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xc21742d81d) (leaf 0x123816))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1f63d479873)) (.fork (leaf 0x115195) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1be3746d85b)) (.fork (leaf 0x1021c428831) (leaf 0x10960b414))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1722dc1c837)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xea1b432845) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xca12422843) (leaf 0x2023fc78881)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1d239c718a7)) (.fork (leaf 0x14624c41803) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x11a804)) (leaf 0x3d05e0b816a2c852094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 110 [109, 112, 102, 126, 78, 46] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1722dc5a899)) (.fork (leaf 0x1ae17c2c857) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1ee39c71867)) (.fork (leaf 0x19623445883) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xd219c32849) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x87)) (.fork (leaf 0x1171a5) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1aa324628c3)) (.fork (leaf 0x1ba1742a84d) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f637c6d85b)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xba16c2a853)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1822f45d8ad)) (.fork (leaf 0xc21642a819) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1a228448889) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b235c63857)) (.fork (leaf 0xfa1b43282d) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xea1541a815)) (.fork (leaf 0x1622b45282d) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x3943a8670cc1963084504a)) (.fork (leaf 0xe619c31843) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0x2023e47b8f5)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x202384688a1)) (.fork (leaf 0xee1cc33837) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1ee3cc5b8b3)) (leaf 0x3642e85b0b416628849032))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(forced h 2 1 (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(low h 101 [102, 103, 97, 117, 69, 37] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(low h 89 [90, 91, 93, 81, 73, 25] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x17e2ec5983b)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1d239c728a9)) (.fork (leaf 0x15e27c4888f) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e636c69893)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xa212423809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1d22c454889) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0x1021842c821) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x17627c4d88b) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1ea1d439835) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x17e2dc4f897)) (leaf 0x16e2d459833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x2023c4688b1)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1f23646a859)) (.fork (leaf 0x1021c43786d) (leaf 0x107607262))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1622bc4782f) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1da3344684d)) (.fork (leaf 0xea1b434865) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1c62cc51883) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xb1d5c2b6)) (leaf 0x1ea2f45a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(prev h 0 4 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1722dc4c839)) (.fork (leaf 0x1ae15c29847) (leaf 0x11d88a))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x19a2b44888d) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1e6354698c3)) (.fork (leaf 0xda1ac3184b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x6a054)) (.fork (leaf 0x1ce2bc53827) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ca354668c5)) (.fork (leaf 0xfe17c2d857) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1422644a889) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1f636c4d85b)) (.fork (leaf 0xf21d439835) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xc214427849) (leaf 0xde1ac33863)) (.fork (leaf 0x1822c456831) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xb614c2581b) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x3d83f0780ed1d43906606c)) (.fork (leaf 0x1a625c49883) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1b235c6a899)) (.fork (leaf 0xe21bc3582f) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x7e0dc17827)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ba3346584d)) (.fork (leaf 0xd219431845) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1822844f821) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1e639471863)) (.fork (leaf 0x1021e43a859) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1ea3cc6a8d3)) (leaf 0x1ea2f45c8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(low h 118 [117, 120, 114, 126, 102, 54] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xc21642b819) (leaf 0xc658523e))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1e23a472869)) (.fork (leaf 0x12223c46889) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfa1b435865) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x15222414809)) (.fork (leaf 0x1762b45588b) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1b232462889)) (.fork (leaf 0xd619431843) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x14227c4d88f) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1ea1d432855) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1ee39c5b8a7)) (leaf 0x1762dc59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x2023045e8a1)) (.fork (leaf 0xfa1742d84d) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1f63dc798d3)) (.fork (leaf 0x16e27c4c897) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1f63746d8cb)) (.fork (leaf 0x1e61d439863) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xea1942a845)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1c2344668c9)) (.fork (leaf 0x1ca1b432825) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x2023f470881)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x15224444809) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xb5d64234)) (leaf 0x3d85f0b816e2984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 1 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xb215c29847) (leaf 0x11b806))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1d239c638a7)) (.fork (leaf 0x19226444809) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1c234466891)) (.fork (leaf 0x390360680ca18822024) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xca15424845) (leaf 0x2023c460881)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x19631461883)) (.fork (leaf 0xfa1742d81d) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1f63cc71873)) (.fork (leaf 0x16e27c4b893) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1e61dc39863) (leaf 0x133836))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xba16c2684b)) (.fork (leaf 0x1822c4578ad) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1b21642b849) (leaf 0xc758730c))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1d239464869)) (.fork (leaf 0x1a224447889) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1da1b435865) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xba1340e80d)) (.fork (leaf 0x1762bc5588b) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1d234464889)) (.fork (leaf 0xe619431843) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1be27c4b88f) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xf21dc39837) (leaf 0x115623444))) (.fork (.fork (leaf 0xe615429843) (leaf 0x17e2ec578ab)) (leaf 0x1e62dc598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 43 [44, 41, 35] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x17e2f45d8b3)) (.fork (leaf 0xee15c23817) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xde1ac3182b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x79072)) (.fork (leaf 0x1722a453889) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ca35462845)) (.fork (leaf 0xfe17c2b84f) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1722844c889) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1c23746d8cd)) (.fork (leaf 0xfa1d439835) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xc214427811) (leaf 0x2023f44087d)) (.fork (leaf 0x1101b1) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1822fc5789f)) (.fork (leaf 0x1b616c2581b) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1e23bc738af)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1c23646a899)) (.fork (leaf 0xfe1bc3584f) (leaf 0x105603262))) (.fork (.fork (leaf 0xda14426845) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1a23344684d)) (.fork (leaf 0xea19431845) (leaf 0xeadce252))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1101a1) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x10a131) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x102a03) (leaf 0x138840))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x1d239c728e3)) (leaf 0x1722d452835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 93 [94, 95, 89] (by decide))⟩,⟨(up h 43 [35, 59, 11] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(bitC h 23 1 1 (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 4 (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1822e45b8a9)) (.fork (leaf 0x1ae1642b847) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x19623c45883) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ae35469893)) (.fork (leaf 0xe21a432849) (leaf 0x12d82a))) (.fork (.fork (leaf 0x103145) (leaf 0x5702e)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ca334628c3)) (.fork (leaf 0xfa1742681d) (leaf 0x12581a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x110197) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1f636c6985b)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10de14426))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xee1cc2b853)) (.fork (leaf 0x1822c457831) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1b61742d853) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1da3946686d)) (.fork (leaf 0x12e25449883) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1b235c4b857)) (.fork (leaf 0x1da1b42682d) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xba16c0e81b)) (.fork (leaf 0x17a2c45682d) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1131cb)) (.fork (leaf 0xe61ac31823) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1c22844f899) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ce394718c3)) (.fork (leaf 0xee19c2b837) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x1da394668c5)) (leaf 0x1ea2d4598a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(filled h 22 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(bitC h 36 1 3 (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1762cc5583b)) (.fork (leaf 0xc21642b855) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1e23a473869)) (.fork (leaf 0x15e27c4780f) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ba3646a895)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xb212422809) (leaf 0x12620c09803)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x19231c62889)) (.fork (leaf 0xd619c32863) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x17627c4d81b) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ba3546685d)) (.fork (leaf 0xf21d42a835) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xae15429843) (leaf 0x17e2ec4f89b)) (leaf 0x1e62ec5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xc21742d84d) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1f63d4798d3)) (.fork (leaf 0x114195) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1181d9)) (.fork (leaf 0x1021c434851) (leaf 0x10960b264))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xee1cc1b833)) (.fork (leaf 0x15e29c4782f) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xd219422825) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x2023fc7e881)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x18622c41803) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xb355f2bc)) (leaf 0x1ea2d452835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(bitC h 43 1 5 (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 0 7 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xbe1642b817) (leaf 0xb956b236))) (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x1ee39c718a7)) (.fork (leaf 0x15623445883) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1a233448851)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x7)) (.fork (leaf 0x1161a5) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x19a324628c3)) (.fork (leaf 0xba1542681d) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x16e27c4b817) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1be36c6585b)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xb215c2a853)) (.fork (leaf 0x1822c4578a9) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1822f45d8b5)) (.fork (leaf 0xc21642a849) (leaf 0x120890))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e23b4668ad)) (.fork (leaf 0x16228448889) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1b235c63897)) (.fork (leaf 0x1da1b43584d) (leaf 0x1308b0))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xba1540e815)) (.fork (leaf 0x17a2c4568a5) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1b63346588b)) (.fork (leaf 0xd619c31823) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x2023846c8a1)) (.fork (leaf 0xee1cc33857) (leaf 0x11762726c))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x17e2ec5b8b3)) (leaf 0x3643c85b0b416628849032))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 30] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(forced h 2 0 (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x17e2ec598ab)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x11e88c))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1d239c728c9)) (.fork (leaf 0x15e2444788b) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e636c698c3)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x640a813024043084)) (.fork (leaf 0x1722c454889) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1021842c851) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1b627c4d893) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xea1cc2a835) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1ea3545a895)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x2023c4748d1)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1f23646a899)) (.fork (leaf 0xde19c2782f) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x720dc1a833)) (.fork (leaf 0x1de2fc588af) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1da3746684d)) (.fork (leaf 0x1ca19431825) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x2023f4768bd)) (.fork (leaf 0x16629c51883) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1021fc3783f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xb155b2b4)) (leaf 0x17a2d452835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 93 [95, 89, 85] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(prev h 0 3 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1f22e45b899)) (.fork (leaf 0xae14c23817) (leaf 0x11d80a))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x19a2b44688b) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1b635469853)) (.fork (leaf 0xde1b43582b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xce12423843) (leaf 0x6704e)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ca354648c5)) (.fork (leaf 0xbe16c2b84f) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1b22644b889) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1b632c4d85b)) (.fork (leaf 0xf21d439855) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xea1cc32863)) (.fork (leaf 0x1622b454831) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1161bd)) (.fork (leaf 0x1b617c2d81b) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x3d83f0780ed1d43305606c)) (.fork (leaf 0x16625c49883) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f23646b8d5)) (.fork (leaf 0xe21bc3584f) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xea1941a825)) (.fork (leaf 0x1da2f45682d) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x19a32c6284d)) (.fork (leaf 0x10c163) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x14227c48821) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1e6394718a3)) (.fork (leaf 0x1021e43b839) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xea15429845) (leaf 0x1ba36c6a8d3)) (leaf 0x17a2e45a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(bitC h 29 1 4 (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(low h 118 [117, 120, 126, 102, 86, 54] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(bitC h 48 0 5 (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x1b21642b855) (leaf 0x11f88e))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1d239c54869)) (.fork (leaf 0x11718f) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xe21b43582d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1322240c809)) (.fork (leaf 0x1762b4558a3) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1a232462889)) (.fork (leaf 0xe61ac32863) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1f23dc738b7)) (.fork (leaf 0x14227c4d897) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1c237c6b89f)) (.fork (leaf 0xea1942a835) (leaf 0x114621440))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1de39c578a7)) (leaf 0x1762dc598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x2023045e8b9)) (.fork (leaf 0xba16c2a81d) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x16e2644b893) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1ba36c6985b)) (.fork (leaf 0xea1cc31833) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xda19426845)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1ca1b432845) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xca15422843) (leaf 0x2023f47c881)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1de3a473867)) (.fork (leaf 0x13224444809) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xb5563234)) (leaf 0x3d85f0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 128 [126, 124, 64] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 1 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xbe1642b847) (leaf 0xb8569236))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x11e23445883) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e234466891)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x5)) (.fork (leaf 0x10f1a5) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1c632c61883)) (.fork (leaf 0xc21742a84d) (leaf 0x124898))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1e638c59873)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1be36c6985b)) (.fork (leaf 0x1e61cc31853) (leaf 0x10c611266))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xbe16c2784b)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1b21e42c857) (leaf 0xc8589310))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1e23b4728cd)) (.fork (leaf 0x16224446889) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfa1b43582d) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xd613425843) (leaf 0xde13c1780f)) (.fork (leaf 0x15e2ac4582b) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xe61ac33863) (leaf 0x128820))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x2023846f8a1)) (.fork (leaf 0xfe1dc39857) (leaf 0x1368bc))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x17a2ec5a8b3)) (leaf 0x1e62ec598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 43 [44, 47, 35] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(forced h 1 0 (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 85 [87, 69, 21] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x17a2ec5983b)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1e23a4738e5)) (.fork (leaf 0x11318d) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1e635c698c3)) (.fork (leaf 0xd618c2582b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x610a212422843084)) (.fork (leaf 0x1622a452889) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ce324638c3)) (.fork (leaf 0x10aa13) (leaf 0x12689c))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1b22e44c889) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xea1cc32835) (leaf 0x11161b268))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1da3345688d)) (.fork (leaf 0x16e2d4598a3) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x122894))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1de39c5786f)) (.fork (leaf 0x1aa2644a893) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1f23646a8c9)) (.fork (leaf 0xde1ac2782f) (leaf 0x105e04406))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1622b41882d)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x19a3144684d)) (.fork (leaf 0xca18c22825) (leaf 0x12a824))) (.fork (.fork (leaf 0xa611421803) (leaf 0x110a1f)) (.fork (leaf 0x16629451883) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1ee3cc738e3)) (leaf 0x1ea2e45a835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(conC h 4 (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x1ae1dc2c857) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ee39c638a7)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1d21a432829) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x109145) (leaf 0x5d03a)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1aa334648c5)) (.fork (leaf 0xc217c2d84f) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1422644b889) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1f636c6589b)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10e615428))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x20238440861)) (.fork (leaf 0x1622bc48831) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x17a2ec5683d)) (.fork (leaf 0xbe16c2981b) (leaf 0x121812))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x16625449883) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x10216d) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xda19416825)) (.fork (leaf 0x17a2b45282d) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ba344668cb)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1822844f891) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ce39471863)) (.fork (leaf 0x106a0b) (leaf 0x1378be))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1ee39c6b8c7)) (leaf 0x16a2cc4a835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(filled h 28 (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1762ac4d83b)) (.fork (leaf 0xf21642b855) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1f23a473869)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1b235462895)) (.fork (leaf 0xe21b435865) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xb214424809) (leaf 0x18620c21803)) (.fork (leaf 0x15e2b45588b) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1b232463889)) (.fork (leaf 0xce19431843) (leaf 0x12781e))) (.fork (.fork (leaf 0x17a1f41e835) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x10e1dd)) (.fork (leaf 0xfa1d432835) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1da394568a5)) (leaf 0x1e62d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x17e2bc4f83f)) (.fork (leaf 0xba16c2a84d) (leaf 0x123896))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x117195) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1f63746d8d3)) (.fork (leaf 0xee1d439863) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x20230440841)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x102121) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1ca1d436865) (leaf 0x12b826))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x2023fc70881)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x18624c41803) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xb4561234)) (leaf 0x1722dc53897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 62, 94] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 0 (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 1 2 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xee1642b847) (leaf 0xba56d236))) (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1ce38c638a7)) (.fork (leaf 0x13623c45883) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ae354698c3)) (.fork (leaf 0xd219c32829) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x4f01e)) (.fork (leaf 0x16e2bc548a7) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1ca324628c3)) (.fork (leaf 0xfa1742a81d) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1f636c698cb)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xea1cc2a853)) (.fork (leaf 0x1622bc54831) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xf21642a849) (leaf 0xca58d240))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1a22c448889) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ee3646b897)) (.fork (leaf 0xda1942682d) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xee15c1b817)) (.fork (leaf 0x17a2c45688d) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x3943a86d0ce19832c6104a)) (.fork (leaf 0xe619c31823) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x10413f) (leaf 0x2023e47b8e9)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xee1cc2b837) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1f63cc5d8b3)) (leaf 0x1161b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 43 [44, 35, 59] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 101 [102, 103, 97, 109, 117, 37] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(bitC h 24 1 4 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1f62fc5d83b)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1d239c72869)) (.fork (leaf 0x15e27c4788b) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1aa34c62855)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xb212423809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1d22e454889) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1101c7)) (.fork (leaf 0x10218428821) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1b627c4d88b) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1c23746a8cd)) (.fork (leaf 0xf21d432855) (leaf 0x13583a))) (.fork (.fork (leaf 0x102151) (leaf 0x1be35c4f897)) (leaf 0x1762d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x10e195) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1b23544c859)) (.fork (leaf 0x1021c437831) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xea1cc1a833)) (.fork (leaf 0x15e2ac4782f) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xda1a432845) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023fc7b8df)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x12622c41803) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xb255d2b8)) (leaf 0x1ea2f45a835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 0 5 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1722d454839)) (.fork (leaf 0x1ae1dc2b853) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x19a2b44680d) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1e635469893)) (.fork (leaf 0xda1ac3182b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x72064)) (.fork (leaf 0x1ce2dc53827) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1aa33462845)) (.fork (leaf 0xfe17c2d84f) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1722644a889) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfa1d439865) (leaf 0x110619268))) (.fork (.fork (leaf 0xe214427849) (leaf 0x2023c440871)) (.fork (leaf 0x1622b448831) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1b616c2984b) (leaf 0xce595242))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1131ed)) (.fork (leaf 0x16626c49883) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1b235c6a859)) (.fork (leaf 0xde1ac3384f) (leaf 0x131832))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x620bc1682b)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1da3346584d)) (.fork (leaf 0xd219431825) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1c22844f821) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1e639c718c3)) (.fork (leaf 0x1021e434839) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1ee3cc6b8d3)) (leaf 0x17a2e45a835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 43 [41, 59, 107] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1b21842c857) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1f23a4728c9)) (.fork (leaf 0x14224447889) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xda1ac3284d) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x19222424809)) (.fork (leaf 0x1762b45582b) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1d232462889)) (.fork (leaf 0xd619431823) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1ea1d432835) (leaf 0x114e22442))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1622bc568ab)) (leaf 0x1e62ec5b8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x202304588a1)) (.fork (leaf 0xba16c2681d) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1e61d439853) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xbe15c27847)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1e2344668c9)) (.fork (leaf 0x1ca1d432825) (leaf 0xf15db256))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2023f460881)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x19224444809) (leaf 0x13a844))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xb6565234)) (leaf 0x3d85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 1 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x136e16887b70de61bba26ccb17053e07d414744d7887210d415b41ad835a2c4a26ac089053e0372267c9df13c20a92266c95909950f561ea83d70525132e4ae82c0868f0d1c14944c996261dfc5dd8778898b173c2c544c3945627aa25cc90f12260a9225bc58b096b0f441e7829284c72c7449e826312810f16245807f01b10f0e1e283c3052512ce2b48532895f0e4c1cc82b6895b3e6c7d54335866a37f2255c3351bf512a619a8df889470cd46fb44a1866a37d218ac3151a21126618a8d0e892f0c546864489862a342a23ec3151a110c961928d0288e70c94680445f864a33fa22ec32519f911661928cfa86570cac67244578656338a227c32b19c111361958cde888b0cac66e444186ce323a21ec3671919107e1b38c8a883b0d9c6444419866231b219bc33718b9104e19b8c5a86730ce4627437b86723132196cc3f06f60cb4618440d86f630b2205cb0d1159101e5848704880b2c343464403961219b2200cb0d0c6d0f7e584862287b72c2431043098612228c58f43c1868214ca1dfc3cb05250eee388877c87732c6c2af832707090ebe3c086f90ec90eb636b86d9165d0dfe44c8a2b118d0de616786691232198a1b0ce0f1c220ca61948b1a866b37c41698df286672024405880d101e0b044818907165d0cbe58c836d00720dd204ac68b012a2c52195ccd905a2336a192ccf719f204de38e8b13026e1c7c58a431b99ce2d64674416f9a2634540b0c16102de2c4439c8b12862b341416f8d0686230c4465b8cc486230dfc192836719220d94641836118e60cdc631833506360cac1978333062a0c447d48fa717e50c461888c00862b0c54607433386663062197c32f184d0cae1958c3686370c6c6234335866a3152192c36706ca0cc419b83391946329464a8c8f18fe320463b8c6f18ba313c1bc832d064a30bc6188c2b183e04d460e4379987e0de461d437f994e32d21bdc37b18360b3460e437b864a307a1bcc6bf161d0d9e64282dd190d0d96198836118e10cc61b2836706620cb41928c41188630ec6178c311856307c0988c1c86cf0ce46284365866e317a1b0c36106720cd46294361866e318219ccc4905b6312a19bcc57059e316219ac31b0662311218dc32b063630d2195c32f06563092197c333065e305a199c333066a3e9c7d28bf0866b0c445ff4333862a3032198c31b065a30ca18dc32b0636308a195c32f06563052197c32f06623e947d18bee86630c445fe432f862a302a196c31b064a308218dc32b0636304a195c32b065a3e8c7d08bec865b0c445fd432b862a3022192c31b18220c941958f9f1f3a2fa2195c31117ed0c9618a8c0486370c6c1928fa11f3e2faa192c31117f10c6e60383159616300a188cb0717e90c3e0048ba500150bf60048ba300150bb60048ba100150bae0048b9f00150b9e0048b9700150b960048b7700150b8e0028b3f000d0b7e0028b3d000d0b760028b3b000d0b6e0028b39000d0b4e0008b3700050b460008b3500050b3e0008b3300050b360008b3100050b065868b0916550ade5858b0716510a965848b0d164d0a4e5838b0b16490a460058aff00110a1e0058afd00110a160058afb00110a0e575800a85032b4c005427f94da002a13dca6b001509e64e6800a84ef272c00542719392002a136c8c5000d09a6461800684cf23040034265917e001a131c8bd000d098645d800684bf22e4003425d916e001a124c8b5000d090e45980068483221c0014237910a000a11ac883000508c643f800a844721f4005422190f6002a10ec72f000d086e396800684331cac00342178e52001a10ac727000d08463928006841b1c8c003420b8e42001a0fec6ed00050796375800283a31b9c00141cf8d4e001a0e5c6a5000d07263518006838f1a8400341c38d3e001a0e0c69d000d06a634d8006834b1a6400341978d2e001a0cac695000d064e330800283231974001418d8cb6000a0bfc659000505f632b800282f7194c00141598c9e001a0abc64d000d053e3258006829b1924003414b8c8e001a0a4c645000d051632180068287190400341418c7e001a09fc63d000d04f630980028277183400141398c16000a09ac609000504c630380028253001c3028004824b001c3018004822f001c2ff8004820b001c2fe80048207001c2fd80048203000c2fc800081ff000c2fb800081fb000c2f9800081f3000c2f8800081db000c2f7800081cb15c400440d3895a0022067c4ab0011033619c800481970cdc00240c7866a0012062c3330009030e198800481830cbc00240bd86560012054c2e70001029e1718000814b0b7c00440a385b60022050c2d30011027e0a58004813b0524002409b828a001204cc1430009025e0a08004811b04f4002407b81f2000203ac0a9000901ce053800480e30294002406f81460012036c0a1000901ae04f800480d30274002406781360012032c0990009018e04b800480c301c4000405f80da001202ec06b0009016e03480048073019c002402f80ca0012016c063000900ae0308004805300bc0004027805a0002012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1fee47a8b188fe70e3c58d47ef870a2c6a3e6c30f15e11e764228b168ef7279c58f4771851e2c5a365c6cb161d1db616786628d9f1b3c58747698d8a2c3a366c6cd161d1d8e4238b168d931b24587476190822c5a360c83d162d187e5ec88f4889f2c7c52885ad0499011602280431632187c5884339889e1b046688ca7196e32ec65583390eb7324c05b8c948eaf2c5c41f8bc310851d360c18b108e930d441ac82928e7f12144d284688e7335243c48d4a89cb139458f45ed861e17b21ddcb130f020eea397cb130992082c3c282c08e5b017415b46bd8d7a30f234ec69d1edd1cae34e8f6c82df05bc63446918d2231e2394cb1d113a26cc49e47278eee2c4a392c8f316311c8e1158b5b045d1c8658e847f090a2c6438fc89d12891c7608c809f04591c26731839b1cc91c166cc88111b351c0e75a895f1d6d030e58c836d01860dba380cb1310d218b43bf46f38f2e076c16082e3056d1bb66eb82c71ba91bae6d38da91b32366c6c68b751b091b9e4b28b2e8db31fec58a46d788ca2d4c237437186e22c62361c86910791afe16983b30d151aee358883c8c2f213c41f45698ad22c6a21ecb1906ea2d0c1b8443795462a74597443392b6255c597441f8ace055429a44198c3623c2163c2c710de2c3a163cb17058e2c544398b0e87572c5c15185f487172c4c38d860e86cf04743094365963205240ab88ee86630e2c58d432b963e14fc280411f859a185a08ec11d023e2c42192cb150e26202c3ff431b923224541524315886e10cc59643119cc60eac73240bf86361afc18a8325066e33d4195843d08320c44198836506ce335466b8ca7083e324c66380bf18c9107e6368c81083e32546648c770d762c3a20fcc8f18fa32346508cb1196e330220cc419193a107a21ecca7087a32c4661831119ad1afe0b28d1e863734cc69886bf1a420c6c69146bf866e33c4239849908af059468e433788ae1b0c35f8cc3066e10f465946c399a61b0635f8cb7197d1afe19b841f994e32ba19cc32d19310cde1968419193d0cb620f86bf0d820cdc19c86bd06591b060b78c6a8d7f1a4463d46bd96361af45878c3b0c6630e235ecb131876015461c46a79bc60b946f246a59c3a0b8c70f46a3963638ac1ab8e2c8d433b942528ee68d3f1a8434f8b1f1e82294c79f46a196321a8434f8b1f1e7e29547a046a196223cfc2a98f408d3f3cfc2a18f408d3b3dac2d68f688d373e2c17e8f8c88833e4c1878f94887b106465084410d220d9463f4419887a1a6c0b784188d371a4463e416f98ca022c63341659a260594689816f162e1cfc68a4165962234540b28b208d33095c34bc08304551a5658a871b10ca200a348cc75012a31da347cb150e36137e43284de8d1b0b7415b468b86420d4417746778e221dea337c159058119b658f89ed17aa27ba330c93b163907760ee8b2c84172c4c307820b0ef1091e58a82470cbf024415b43c79d6a3adc2ef896d16390efe1e383be84a3094458a465d9642157c1e0465b961e1ac432cc8690d89030621280c10855195e3b08b1082c3058439f8b1683d72c5c4208ae115b62cba066c1e903d60a4a04dcb1906ea0cbc58f85070a02033404d82b68563215c1588b108cab2c842a4815b0a55194e5a6822c8c9f095408a822e8c9b07ac03b410b84aa07a4085822e8c972c7c2a085008c9302b405882928c8f240448582c08c8b2c7444e89a5122e2a9431e435b96420d6c58d4643963a25045ea89428c832c3c36481970d8918fe257836e8c7b24f458e46398b4a165a126c9e9163d091e123824d011a18de12b82b68c6b022406c4631853e0ad441f46239e4a28bc793462192d225bc160461592d225944b782c10f222cba309c229169208b22a1c5431641183e3ba8b128a632c842988b890a5514262e7850889bb24b426e460d8f7a1eec305c8c9054918267b885d51ee5181e58b88670f7e210a1c4c389163515d64e085748c0b353c6b246039b32096c6cd45ff962e1cd442345fd9642157c29445fb928a2c722fcc17d03a20a922b0cb210ac214a22fbcb1510e21a0c3e284fa8beb0a2c58b45f38e7617c637a86ee8aeb21d42ba45298a522c822f7c19503821b2a175cf5305d63d522f0cb710515177e75a843b1d6d174e7928f27147228ec16045bf88d22e342324095812a2c3a2dece871d3916d677882e71de516167ba85848b67227458f45b1879211922d7cb8f0b2516a64028b148b372c6c2b383888a07140c7bf45858a063df228dc51b163915ee5148a27165d12962528b1a89b71ccc38b84da8aeb2b745784573957a2ae459745718b2a2dbc2c545578aae1b2a2b6cb1904ca09a4477456b9632090c12488ee8aaf2ea4366430b8616228458f44fb89f62c522a8c6fb058114e62d5852783da164228fc7af0ddd14762d5859089e72b24279451b87f22df41fd45139626159c0d645118f061e1c597450d9e4a1444793450983da165a281cf7905da3dea27fc8c91256222c44444fd8f921f1c15244fb958213ce38d87fa89e321045e7884689df1f143e182a489db2e4423344eb96221d7c5df875c89d3140c5be850489c707b427144e784da0b02272c89d154a27a2146c28d162d138e2d3859289c321a442044df962a1efc56087fa89bb24ac152438d871a2c6a08fc11f0e022c7a1a6c343067a0a4a1a3c34d068d) (ReplayFast.packedGroup 6 0x219c58a49278b9e162c48ec20504060a4a485c2fb05dd241e430884b10850aee15182bb1085240e04483f491f72c64182854f06d915d6049807d0ae914ae4e8852b0a7e2c7a47ac03702e200c2479c6a90ed923c624889b316390d761ae835f052523be0448b1c91d727644ed82a4891b23ac4d4848d163923ae4d68b18913f26a44d28b190a9201041b74237846e090450d43098612227c58c48d3963a269431e48b7962e1cd4427879c916b2c5c3a186b90d8122ce29f865c8a5f14fc1a0852e915f3a4475548ad9d223a92452ce691cfd228e71f8e528d4f38fc72c46a38d4e1a8a450cd9f1b69222623e8d88910f35cc6c446ed9ae6363a22cc4591ac91a966938d408943349c69d445d882622dc75d441386c222d4753436186c222cc749436186c222b4740436186c21bb4735436186c21a9472a436186c2104c22e84a11c0d0d861b08e40882721e420988a51b9921e635e88a31b6d1af630b88a11b41185e23e88891b1511f623e88871ae911f622c86bd1acd1166222847d1aa111160b284591a79059622281651a5107fe0b68b1702aa05cc30b8b10815b0b3c056807f03fe01da379c78f03a61bca3d1cb170e8621a4356883c8a3f1d044ea82d10e2e1bdc28f45f385a2276c3e385f28e1b21e4386463b90f218ea33ac9c50ce91b8e53488d28c4f29a4313469f94d2297a34ecae7115d1a6e57387a28d272b9c371437b95ce1a4a196c32d19760dec34f8cce888b0cb4222869b19790bae175869c91730bac45c48e79e463cc2472cf211e5d237e7838f1691bb3c1c78a48db9d663b1a46cceb11d8d235e7598ec491ab3ac476248d19d0e3a7a467ce5f1ce9231e7308e76918b125c72543359b820cd2461cdc3066923066cb8daa917f36546d548bd9b2e36b224ccd6d1afd02fe05f8d5c88e702fc6ad432d88e60cb464d4473992e32b2220cf810881115e7c08f86866f0cdc6a2440d866e350a05fc337017e351a19cc40d1a550cde45e8457093211cc19c833719e522f62068d2e9177103469644419f0a1102281cf770a051a767b3869c91733d9434e472b9ec61caa350cf610e550bae79d82ea8d233cdc34844ab9e6a12aa254cee30951128e77084a28b6b3b7c2da86a11dd516d62da8ef6916f3a8c45ace8f116739f4456ce670ddb3944352c3611c79125e70684968913382c244445f9c12117a351ce0508b90d8625086a30d4a380c1b08e128d4b1a9471046a38d4638ba19acdd3066911366e8844c883b373c20e46a79b96104a250c8a509421a9c6e486ed1bb11a9e3538de6914b36cc451cd9d1143361c444cd71110f358c35ecd4d08fb34e422cc1651a491116666837a82cb1a7c0b2847d08b233ac665844482cb059468b469f99721a6e64b8ca882df30ac0b744ad985205ba220c4ad08821a6c7c8444188823e62256c4ad0d3e1a6c7c7469f88823e5a175c2eb1ea21a7c7a342eb85d63d6a348c6911e9e1a7c7a2469185d63d62255c4ab1e9a1a7c7a144ab85d63d5a254c4a90d423bba254c5b51df5128e25186a11dd9128e2da8ef8892f125c25183611c35128e3528e28892f1a8c71b44898912125c1b08e18892f1a9471344898d4638d222fc45f09120d8470b44898d4a389222fc6a31c65117622e845f06c2385222fc6a51c4511763518e30866b0cd422e86ed1bc111763538dee889b12ac22686ed1bbd11363538dec883b12a420e86ed1bb910763538dea8827128c20986ed1bb5104e3538de8881b103424b833919de117a206c1651a350dee1bd848908ba1134676437b82ca34620b7c41d0d2205bc209837b081a1af2442cf490ad23d2a441cedb09023b6230ac96d0c2912de2e584b6825f173c25b410785a205a409781068dcf3ad475b83c70dcd220658b815f07551c8623d87208ccf11ec58e8aa50e41198e16786670cc519de58987810ced21fe167807d00ed21f658b88690d7521ee252897508d51a2e169868a90eb2c5c57186ba8ca7095408a86530c9d21ce2d285948be30b442f8464d859e024c03b4575859e1932187c30f0ae913fe16984fe875f0ebc58843d387a613121bfc2e306fd187e1328b1904d2187c2b6486f8f1e074c6648cc70daa03a437943798d6e1ec41bc428f962e17d45b1828e830b2c440c28b55030d17be2f78b0e89d313a458f44db93c2136a278c4f1162d02ae16e80aa8ef31de4589477f8efe2c4a401c80316291ffe3ff8b149003200458a47fd8ffa2c523bec77d16251d9e3b38b1087eb0fd458e486385a6222242fc9eb163d0bb61768ad48bcf0b8c46342fd85fa179a421c843162d20fe41f8b1690af250c58e4847927e2c72177c2d305dd101604a8404908b250458e465185b61942420c8f9163120ee47b8b188a03140458f44b185a2041a1f9c3f316390fe61fc8b1c87fb0ff458e42e785ce12c21fdc3fb16391cc616f8730906b0b3c03b436d86da2c62018c2cd00610dae1b58b1886770b8c19d45078a0e2c7a282c505163d062e0c58b1090670614588418183022c42417c189162120b62958b208a5f14bc590482b8a5a2c82377c2d10ddd092e1258b1485c30b94170424f849e2c521c3c38716350dd61ba8b1886e70dcc58c436f86de2c62299c5331641209e4f68b1e904b27bc58f47658eca2c42410c8ef16311d7e3af8b10903f27c458f481191e22c62402c2fd15d9))) (q (q (ReplayFast.packedGroup 6 0xdb658c83050a7e0db204bc74d012e20ca5d2cb0f0d922eb43664099844e02641154ba390d227aa5d0c5a50b19015602a8b1a971716ac2c9859503f20f0a5b8ccb706592d8e58e808916e216ec535cb8b07e9239e2d583f489c31ac4270488585be0b02286c8e7110a1432473cb1f110a3c7c4738b6314d50ce65498d3716262c4469181bf067234fc6a94883910a29aa175c88505d512ae44284aa8b6b220c2da48bb952622ea351ca770d45117e53b845e891329dc24448c594ee2312206ca9308192e7e5498338866f2a4c19b436182de29dc54983611d492226549816f1111185e549816f0c2d104e0b78a771526104a5cec16f15261af46da4459952605bc22c4445952605bc222432d952605bc196447d952605bc23e8d8e893302fc24c48b9910a22e2348c8850d21237e77e88de97373bf446e44a39106128a254c8831dae12a25cbcefd1e050c2e77e8f0486130c241858b1c826704cc258402f8e9a00bc4174b95963a0c1423b83b107e91b0e3618b1697230584588815f16412e3e0ba817705252e363018da6970f0c9c2124b858f761ef458988650e3608dc15289cd027a0e2a5c1cb110546057c3a64845908e2f444224b7d818a0ada32bcb110ece2edc32b4b7b9642159c0b8852896ef11fc01b80d886e736641398d9a86972c641cc803d06e50d161a2834b05252dc658e80890b760fca293c5cf0a4d2dbe58a8ac10e36200a41ecb170f7e2c5c3038867178220f25b6c9d112662092239c8eb08e60a925b1c6231e552d7e44d82c096b305bc54984450c0a116439c8d3696a30e541cb8b2c863f12bc18f87f296930224045863c968f036c5a480de968b020c12b822e967f0104245863495e316ec5784b3d962e1d843ce86ad09f92cee7278b1b1ce239cc59cc7091cae38e47214b379cda39bc3848e3911452cd63fe8bc50db12cce43387bd09592a6605a828f853e0a3a276c34908fe13b42344473963e2a9444a824c817f2a4c2398a991a6a2a5459980be9533103405f4a95837e3482549cce7023a33a2442c885164129de5498b1d14ee2a6458c488391062a5458c4b3386720cda4d6c6ab0d061db2357c6af0c5e26b2026c04d006600c224ac49508e12cc604a868908512cae25289bf085d047e357862f023d222e44588a710c52c165828a2296532c7c58c8899108209a43bd4b2788f611c2592c89304992c8e01a8030826b04d40988768961b1b2c0a0876896132c7c58c82c112e62264134884094a7294c2a1c543163d0986392826110210c8e19182ee841b024c056408f841a1c9a03cc08f00f12c1612f8a1a8da717042cc85968da31b4c3688b2e96032c840af8aff8a8220b257ec35315f7126c36b4af796261e04387877e813b027415b4af5962a2b0438943a187420ada1d7cb110f021be41d78ba70ecd2bce3c082c08a1b3c7c4738a6b1e563cb42868f191e352236446886295e3022455c41cd9a9207346a54aef9b3220646cd4aed8e7234dc2504aeb9d523af2256c6830db10cb6653832c82df12b4022816e95d3390c72b479b9a921e6c6a5402d81ba00b406c4ae7963a021421c851a837f35240df8d4a95cb3ad42248eb695bf2c4c3888a2304361df256acf0d1e352a46589838b0e362a42569cd6f1aed2b465898b150e1e1df410c85a8959f2c4c58a870f100608643be4acd834a0b0255cc11b044d2ab62d385969553366440e8d9a8c433ad43108eb69547046c2824a9f9002083436c4a9d8bf6071c31e4a9b9a921e3c6a54a999bfe0c2c7004a959db223c476d4a939bfe0c247004a9182861df2407c809101d2a3e37e8a2d0ef51c4e58a880b0e252a366648cc701d203bc15b4a8b82c22c42407c80f165d29f67568ec080f301e441a4a7996420d4c5064a779bfe0c1c7004a718abe14ca537c75f02961d92536cf1d1e5529ae45c86910a061a8422b8585088129a640682c088d711ac5c384668e671ccc39b82a494bf35dc6c6493192622c8252cc66b128d293e1268217103d292e30c811e94930874108880294771b3c5d786c8946f22740a6c811029a2102519cb2102be286659085410a61285e2d5858c942b150420f4a11963a227455b863c941b28345904a0f8ab614d2506c16d1413159c2944a05962a1c6c3448ac90db1280658e866b130524f649e8b1493f7213c2ff49f98b1627de2e78b1493eb02bc0598292860f0c241838b1c93e32c642a4804106d927be15289cd023d1c4e389880293d7213c39a884893d305d40bb83be81e7173c2b840f181e603c459649e78e8a057c36049e5954a16b429349e18d822f0442149cf83f607e41ae49cd8e861d0415249cb92622c4c4e4c745105926ee0ad8292936f0b0c14a49b58eb21d5433645618ac22c4a4d7c73d0e760a924d6c61b023d15d601a863487970f2c057857493430dbc5bd837284972c5412b80910495267658e8669156e260a4c2c73b0be1260e58e889d11a525ce58f881f104a226437e82c092e32094132824c92d7268c4d5857a92bf274c4ea82a49293224c431494382da0554588884f02c21d8a49fc53f126124f633e880d127716a45de8800926b0a7c05a81e70529041e14980cd020d24ce5158a2d058119e633c8662849f2c541278b4f04a123d61a480b311e924c64168b650a6518d61568634925f16ac0fd8590878b214c05783c49253) (ReplayFast.packedGroup 6 0x2c7415b84d705fe0fea442c885056d0ece1d98cb586320bba2d0c5a105f932ce58b874110f91836465860c80d310bc0348424996313741688c1a995f0d4c5044b3b9cba2cea656cb1100822e0a287cb1f0232143c2824ad39b4e1bac3828ad29957169c2e583c903ea165a654c5bb044d32962a5853f0cd9328e590854902be20b25d8c93917c63272568cb1515a22ec4567479f9a921e7c6a54ca18c06368a646cb210e6a32344e54c9f8b460bf249cc939126e1dea64ec939126e09322a5c54b14a62c6250dca1b17c628724fdc7a5162e21945e28bb513f50e861308af28623398c73283110741326e5528bcc94e32c845388b610bf91dfe3bf877d00aa15a43f74c998ece2e9c3b24ba395c61ecc5d14c978a9614fc2a48b5f1621325657184fd1799324e58b87bf18e531763178c5c99232c842a48c8f82be14c2646c5491621305e12b80830456305c587425995c62fea129c25904a62cb23dbc7b70f720a92398ce630c8e399237cc6f910161e04398463384ae020c3194c8b849e095412348df9b8e0ad46e2433791be0cdc5b48d3e866f0cdc6ab4b699a92352c69b8b691a69322673d83cd1cf1321e58f86ff113a32163bd8be30499320e5c889c9162d320636a86db0581305e39a8c1698ff287c29441e9816a16fa099c1e9026531f604482ad044e31ee5b5822498f32c4402282ad031531de2b4855f144531d6238848308ea2cb2639cb1710ca1d143604c719196292a637c3c3142d02ae58f885f17a62092035c6a90d5a0a92031c2b70c6e021c0358c3700c602aa636c16d05290cbe58c8477060a0cba62fc3b10936317a635cd230d4a2c446a98d55037e34d42504c69962e02d415185e1962e17841464c5f867e317a633cac70f993196448831b10c5318e75e8ebf0e063a84456405580aa2c3a630cb17053e02d42fa4c5f88ee11ba62ecb1310e20e2a62dc0b509d92d7e58f8aa512662db460086fb16bd31666cc826f1b352d3658e83fb169a0ff262bc5b905f92dd62d38c2c918312344d28b1d0c920a7c03e8b630b760edc01680790a36031404c82b685db2ac417648bd918222f46cc8d9b1b2236145ba8d8298ab2c7c553824c98a7269448b899e98a30a7c627c1f505290a061268281104d31360088017077e0c84625c49b08493126252842506422c6a5cdce631cca1c244848b18861712a4185445f89522e6a20ec41d08bd10362068d5691bf0cdc6ac430b8616237a623c30b1e25125e2da8eb91d9d12262448a77092e3932622c4891c912e5e2448e468b6b16d45cb44a39da6128a05dc0b901751e462ef8b1d0c421e543c886e6943f15a459046b58d6a2c3a359c6b3161d0e1658d8a23143e299c194838498371d241498c1a96db2db458f447388e62c7a4dbc29f016a05b44db4bfd922e2ff2481cb1d0b76240a357c7370d5d11b624d833f08d9158639a81610ac127e64fd8b169397272c59047b58f661ed43d289f8920f241c58b48f38f6219a4479452f8a5e2c82621cb21069224fa26ac47b09a921161d982fb0d151db64228b1c8ccb1ea4332867b0ed92cce5998b1493c3278458b49a193422c62459c8b31641100e04584028d4b22ec3524b35966a2c52620c55b0ac60a5a5fecae317f9251e44e8ab7128d30fe44e8b18854314fc416429785420a5c59640bb81760a4a61ecb05058130ee0a781410efd18ce0fa8459853e08aa222c44508b218140df8d3480ab01543198b1280c7018c033822a987330d43604c3780de01d4115406b80d601c41154af38f0a2bca61ac7bd0f760a92619c867161d0ac658b82b118631d845e5883e985f246c1da8b1c8c17232c3054c2d8b1a2e4c2c949f78cfa27da05bc0b7192a2dc21abc357163530ae06582b680db089c036822c98532c546c187051b1a368a31bc2550c6d309e02082ad01ad30961de85ab0b2d15d623d80b30ae9308e58f86fb0499308658987810e1e1df2279c4f31629307e49089250549307658f8aa716d92dfe58b8ae3054a13f435b86c08dd736a43758d831b1918e61da85cf0c710e264998a2286632c6c1988b7f0711155e2ab8b0e98370c841d9890a98332bbc55482c0982f0ad414f84e189c22c5a1b8cb11054620ca1b7cb1906e22de41b74bc9899e2f220eccb190a7e2fd201cc03900ba035a0eac1d503b22cb260ac30b1e21304e4288a4d100930464d288ef17fd303e46584fc981b02243224c0b8d721adc1524c098112022c4694bff891a26941fc4429962e1ae45ff430988562dfc2144307860e0c2458c4c0794c6288a5ffc0fd01da2ffc58b4c0590ce1b625dbcbb7163d300e5128bbb143d144e58d8b13009e159c1c4805f0a25300658f8aa513a22eda5e7cbcf162d2ffe42789af107d2ff63d98aab152d2ede42f8bb7103d2fee3df8ac1152d2fe64b7893317ef0b6c22182b697eb2c641a0863e97e709543094bf19156218a5f7caa7152d2fb60878beb855a089a5f4cb19091627c25f3c8c912912f7e245836c97bb2c5c3d9884f0ead2f6615a8226819f033c0728b2c97ab1cd42704b25963e0a944758b2497a312344d283f4978b2f1458b4bcf90ca22d25e6c9d117932afc54b4bc590ca22da429c84f10a620ca133c841029a099c1604bc381b201ac06d4a0f8a6e283a5e0c20109892ea61d880b503b7126c59341d39a92352c0e981db056d)) (q (ReplayFast.packedGroup 6 0xb23eac29f01122c440af8af10c9e2c7c53084d71456047440f854b005d1cde58c88411076152c0228ba70e6e2e0a1f0cb170f6613f459088cb07c2186c4bd883a87c3022458882ad0ca62bc426b8b1f14c200ec515811d103e089c2a583e100b7060402d80d68e8f2c7c5158bb68e6f2c44248c11d023629820f5c917163a022458c8917163a0f3413480b904ca11640f5826501722c6422c8b21122e0f3413481ef05c61cdc58c8b1d0a361244420883b0a9601145d38b8302362c4239bcb1f14c228ac08e829f103e2edc2a58b11170600ec3ea8a8883d72c5c3d987370a3616ec24881eb108220ec5d38b108e6f248c1e68269146a2c7c1bf832903272d3c58d411196422e541668917163a24ac1e6819303de0b8c39b87330e8e2c442a08b1b18362a14088803b16e212c239bcb190e6e2c442a08917163a24ac1e68283008a2a1458d4b958faa29825b8c127056d0a0e4658282969f126c551c42d169e10ba544c637045d116648b8b1d12560f340f782e306b6232c5908b1b09ba1edc27e82d103a22c5c53085bb041a211422c8b8f196219240268636950b2c440f782a3041a2e0c57881110f6e0b3460d4269849209a46014a6189862c7a52dc11b13d128d612e826d180527a61568b4492f3126c58d4977824a045c08e811910be24cc58f48c18a9620aa3d6cb1b0ace0d4c3f747a186b6283458d42518c6e0942386c75b16e10996121826518051c1e5cb8e5a896716945d08b730b29097e2a584b283d7046c63e41e98172049408b81e9180624cc58f85cf03de0a1a0f4cb1901720b8c12e825f163607a40f787070e1a2a24590863903d51c3605c846a8c7316ac31c8bb710be207c588811d0a96057c14e822d005e18da383c0b903d222a458d88a704be0ca458c8125022e04a4590829108d51a6e2e783b50a7111ae0f784058b9e0f242c54291962e07bc2e787bf09fa2a143e387c90e860a441bdc5cf050d0a4658f8bb710be207c588811d080e152c523870706f61a6c202835309360f240348b0f10d201ac317841f0ec2132436782230de61e82143c3c9155907a658d825f04ba2c6405c81e915121ecc58b81f7050e230459042878c7207ae3b383c908d507a60f48b1707921ed20f4c3c9178105e63d787b1054902e60928129162a1c6c5828a63143e02e4601825d114e090c0bc8287162a1c6c5828b1b143e2c841a08ccd162a1c6c5828b1b16420d045318a1f0172300c12188a704ba04940948bb710be207c588811d03a2152c0f48b1717961ef43d28c35139a101c385870d0cea29841488c5f181607ac52d88cb11da0a0a143c7ad0d5e2c6c6168b191642169c2d58bb710be207c588811d03a2101c2a5870b0cea0a1c15285f903261db23d6cb190f5a1f545ba80aa91832edc40f87c59622152c64746af83ea1f0458b428796420b343578353050d1abe076828485230b34590854b16220a14143cb211056056c25a8afc850b100c30f4283823e2c3a0f5c291050a0a1c14181ea8c3f2c743308bdb108d07a66658b2082f309741218b2116362c5409281170f7e1f143d5817903d22c5c277cb1b164211a61a98ba883d32c7448b87670bf6211c58c89a708060d0464b86730d3e333c5db8a5b103d05e63df8b1716420d4c24d81e90f7e2c5c12e8243016a2c745908125022e119423489e91632325c41540b9962a1c6c5828b1b143e2c845328a63022e049451a893304da099451c8b1f01722c7c58d8a1f164205e458f8b2116361efc3e18b1709de245c26e8b1d0b76211466a8b110c3e0d0458c835b0d5e2c3a30fc61f01022c3c66b8b951631187e5908b8f0a6614bc66944ef963e2c6c132826d0c3e1efc58b8b2103ee1eac134825f04ca21141a98ccf0a6613bc5908529199e05d45c788c11631187e5908b1d0bf60d4c4d28ccf163105e60bc8b1109d3150427440b986a6187c666849b16421efc58b83530a5205d40bb8b1912ee126c1a985bf0f7e2c5c05c8c1a92ef02d4234cb1d08d211944d983cd0bf511ae58e85fb136602d4235461f96420d4c29985290c3e1f045ba461f962e05dc0ba83d519b213d4345849b01761192274c5a7154505e65908b1f04d2097c132826d143e187c5908b1f143e334427481790e6f2c6466b8b0e89d32c8458f8cd1143e13a41e0461f985e152c29f8b190c3e07dc39b87670b4a30b230fcb19162e2f2c39a8c350c1a218c42089a3135625e44bb861f165d30be58f85a70a0a044c59085330e9207ec6164767963a26942fd4737985e169c66c461f909a1d820bccb1f0a5e05e42d3850489d32c7c6688737059a09a41328b191196186c30f883b14ae26944d18b1d165e13a43c1811d0ece213458b81f7022631ba66cc1f70b19335e46586ae99a3152c29f8cd11631335658f85bb0a822a8a669cb190a96334630d861e89df2c642a584ff108215b409d84ee999f2c84666c53f0a65332e0af8cc58a9220aa661c0f10d9133060458089108d2f5e5108bd7144532fe08e811b049932f60b4817107a932ee0b1815b07a9281658a8871140932e658e830516c52216221896911092d1e58b87b30ead29de20e8da31b71194632882c08b6b2d1c070848d169101be1fa806f07f9117646f85b5152629dc0b7845d1d9d107646f841c8d47237c351444d91be1132461c8df11850cd646f833487f7) (ReplayFast.packedGroup 6 0x3ca488ceb508863ada46fc1f9096123464888c9a914b2b3c34a8b05159a1b62444ce4f1636391472b8b369107270c3e641279d6a3adc5728bf70c41042609381089017227431e47d7963e226c02d478f8f1e1e5c1604133821e04ca3eacd9904de366a258c10f09611ee61e485708ef305040a787788f6f0ef450b473785ba0b02047c219011d1cce54882c08e1712d434546a18d421612375c56316a116662cc85c30b2514361e48afc888b0a143ad844488bb3224142875b08b90a5e14b850c8d5f0a143ad8b588d3f0a5c441469999122292329cc8911a116f664485bc86c332243ad828511be0d8231cc75b050a222230bc75b050a185a209cc89050a1d6c46f84128c671d6c1428b9c865b1d6c1964605850a181223ec2850eb611f224cc285093102fe14280bf1ada3602281c2970a05161614b85848c4f32247414609850a35aa2e2c2851ad1154e6448e848a5f16642e085948a0f16545b9858c89ff1c445168bd689ef202c53444eb8236169c2804491963211fc4f844878c06360a22ccb1d163e22740e882a5063605f44c141d183a207f412644078ae207e425a43fb9b4a35bc44343e1954a23ba1e0c6f718a90e5e5798700872b16b427b889d103d0dfe29d8b1080bb01cc02e8c2a86ef12bc4d04375913a1d9a084c10909610dae58c854f06d50d6e08d8ca8852f0a5c7b88acb1ee50a5e3048b1484e7364c375426f84e609bc15b429183ea2dd2142cd5f03de3582141cb210a9224c2134cb151b0a36445c641f78b4a0ef42c641ef83ee2c5c3e081ef162909963578b74807b2c8401e80b986a62c6a01ec03d12f202e41e686d6817300f41328a35017217ec242897908de0f220f5c869161d00fe01f8bf4817300f459083b100c72bf458d403d946a02e4132803d00c605f434d861e83d3263c4be85fa83cb305478e406380c62c8413281e903a207945308b050a7e15a458d83c080c728d413280630c3e049409481eb14c21d1c08e87d1080e1c2c33a828483d702e401e810d8b9e138a031c03d0d3602e201ecb2104ca00f40f4405b963e28ac40f403d946a099402d803d0ece043413480b900c61d1c18285bb0a7e07ac08e8283052228e4283429198062c6c13280b9146a016c086803d0ece22a419488a703de04941718117025218e41484283945629444f941eb84ca02e451a826900b6043401e876703de0b8c58d8283145618e40f54283807a28d4132805b0ece02e4134810d00c61d1c18285bb0655018e0f782e3162212442a480630b560a0c0f58b1a85072c7c182832a83d7049408b812914560dfc19488a9114e0a42088c1631375018e0888b10807b043451a80b904ca0494094803d14c21d1c08e81d1080e1c2c33a8063162207662d58c7c8223057c14e802f0ca607aa031c61f02fa100a01ecb19007a14fc590403d9636043413280b903de28d40888ae3162e00f412a806312ee16ec114808106b5018e30f808b053e1c8a01ec11116422b8c58b810d00b628d405c81ef04ca0b8c03185bb16b617ec246829f168a00f2031c11116422b8c58b810d00b628d405c81ef04ca0b8c1418b1916420d045718b1703de0b8c1bb81d900c60a5c2438b2115c62c5c2e28c410a650a5e58c830506820dd41ca83970ba2171414b437796322c841a081ef05c6076415b837707b72c842b4853286ef2c1409b871b04950a0e2fd848d053e0a0a1adc11116322c841a08ae3162e21141f0432f91421a8a141c6990079076658c8341065d044658c810d00b628d405c81ef04ca0b8c2d381111806229c58d81d90222043451a80b903de0994171817d0f92187c58b863916410766590834106b618e458b8b0f139a138415a81d90032006c141435b8b4e07bc17185fb091a0d6c01e8a5b0c662c4460b8b1683b30b8c31b806312ee08b201ecb19056e00f40ec435b92ee2fca141c32f056d044658c8125022e24cc51c81111642016c05c8125146a099430f817d021a100c2e786730c4e1a7c58e85fb134e12340458a39022e24cc2d38b1903de13a428281130a120f441a38125022e24cc2d38a390a0a044c08e8a31155a20b425a8025059a0f6c58c803714ba20b42758027041b0ad406c410d80b628d405c81ef04ca049408b87b3162e08343db82d3114e13fc4318c0316320d6c590893314722c7c29f882d02ee05d4088861f01160432088cb1f060a0442106c7b30f7202e458d83fb06ee2c8407e8b17108a08345198b16841b2c443998283068214fc10642839632186c14143fb84ca2e521bbca3504ca1f5c30f420d87c202b604983b7015904462d28506821b0a4c32484b50c99016e05c8265079a245c4958b1d02222c8402d87b3162e2c6c0868b110a9232b4020811d150a2982086c92b00b61edc05c81ef079a245c0888b210f662c5c1668b1b04ca1d1c58e88450a7e0c141a082e3091608345738293171e14bc50f8b05026e12c408682b7095e00f41bb43e1971e20b20f5c637056e021c117405b8222245c58e83cd017207bc132848b011232e458f8a610e8e28ac08e8b11103e0ab44f486530082154c1fd805a8223245c58e892b04d202e40f78265163207ac1f08917163a07ac21c83cd125609a405c8265041a116408887b688b32c6448b8b1d03de0b8c044829f08b22c8439b848d0faa1d1c654872316c6044c31b82fb0c92)))) (q (q (ReplayFast.packedGroup 6 0x21a435889bf1712158c2ad856901c616b42d0837481c707b451882ad0a0e254465d845308c200d4298803101c6151c68e49ad9d7e128a46fc10f11be08ec309495183da2fb41ea85068b4325444a98711161a133215cc2b90b411a762988a190a96152454782668c4b257452c45259a2e2c545888b211a36342c58988650e3633fc4d2889d0ad218940b18b6102b6149465d8c830ae22a443be8acb14360ca417789f5052607ec43f8c6f19e6025454e82431a3d189668b8b1516222c8468d8d0b16261c6c2b48625077a1edc2b889cf03f607e45658a1b06520bbc2ba82928c4b2c842b48b151a2e2c4468d8cff161e34646828d0b1626219438d89a5113a2c6c298854b0a9226b44208811029a0f7c312869d19ea274c1e48571159631dc4998a9d0cfa334c6814cf5962633d41e48cf70492102a68fc7fd04320b0268ec055198533d658a8b1310ca1c6c3438ac9139a0e2c0988cf49a0b2c5468d8d0b16261c6c46588c9079215c45658b0f1666257c4e68d049a372c5c0af86529a332c4c43287430c5e0e2a633cae11382319a68bcb210abe2c6a542ce39150a125a68ac95f17ce0a92689cbf905b6197a10bc54b0a92150440f824d042e099a688c9331a1f257c5114d0d8a962042685caa519c53426589871b15221df43c582c09a03274c4f9413382b604ca4a7c4cd1296253c6804d078b560ed42844d0596262c543068cf910ca15c454885d51149340e2d68aa5185934063888a1a99ff2c442488b2099fb025c15b4cfb912a2fc2248cb19069212423fac7a509ee1fd256fcb1310d22c54347871b15222b0433e8ade99f32a9412c4cf78ae203cc2ea8b150e36286a67ac95f186a2292679c5ad154a163222bc71b1609110622b844099e32c5c3d288650ec52dfe4ed8b7e880f172c20384b699df086c3bd4ced98522d6a3c6ccc91902331a3c5c78b0f1a2cba675c32d094133a6738860899cb0f24672451d877a1472673c5ab011208aa078ccc901e2331a672c5cb0b15167e224843f0b3d338e4e8825899c335bc6bb86ed07f532267578ec098cb35240eb8d4a975735bc319c617065e121c3194963934a1d9c5d5885692c332246a44651893616c2138c96104e2258c13b865098c323240808c648ca72c5c0fa8c608913230c2444335866a1222281c3351189115e28184568aa7154c3294caf8aa63a6a304c5531d3110362068608866f0cdc304444d9b7e11322e2cd550b89175656585d516292ab60f68aac992b248c64a4c8b99162c52405c80b16391aee35d8b1694b7296c58b4acd959a2c721caca5307290dee0f6837a97632ec458f4ba38d622e8a624ccaf164126de4df8c48919b079c4db47cb86ae23323d4c1ef0f9513a648c87a8876713a458f42f385e60eca4fdc9fb162d26163dd89d50e322612200c0550801102e194840a8d0f2c543de868710ca13ca66fc62d0d91292e38c8c048c5718ac5254ccb9992331c6658a8c99bb16b42d38729163d301658a8689180918ce31986a299b72c3449947cd958a1f322f3c4cd1266179c1604cd989fa234266ac11d044d334e0f786d899a3169c2c64ab98b4e2ae2666cf19163e3c243118a6c8d3f239434f4c6b8c0a1bb2620c62f0c1d25464a689511435179e454889b0bcd2cd658a8ac90d1221c438d8b3495d72bac2514339867217125d6cc6b0b89189e737862691e70cfc57d45178c0a145c6a5486f9992331c6208a8c8c2b1e5430a459f83aa0ada2a6c54d0b3e120c15c82fc8e271a0c479468d927a1c4c1604325975a0c9228bcd2310de2c4228acf251e4e174c28b85150d19332e1718c809973047412646bb90ce1aea623cc471e3932c624d833f151132b671d8b191636393c38486989953348c5888b131a6e06fc6174ca1962e02d41d54c9f9cae31f2619cc330d6602d436043fb87f632823dcc5cb0f7121be302844510de352264dcdbd089922162248884992f354c2e24c8f8b3a165a644c6f31a951ea633487a898fb39b43134c7180820dc2620c2df190119ee33d8662987b0eb44994c2f8942181203ac1f903f60a4a033c06700ea0c2260dc3c915f526b6022804110211ea63d489ac96ab08a45aa822a983318146bc4c178c0a221a5fbce631cca2e6c4828b2e8e573ad475b8ae5110916163958584955b173c5564bf59c8a395a442c96f11092fce73686271d292226444862690172a944054ba18ae62a5a5ceca9115bd2e5658d831d07260e324d3c9a70d452e363ea82e31831269e6b789a687f735e41fd48a5914a2c4a5c1c41d1af236e41fdcd83185236341fd465f885e10ac18e865e96e32a9454b4b5b9b7210725acc6051af236325a7c32108492cde19082ee95cf0abc64f4501963e169c08d854f0a012b7e56f8c3c94db239460a869f94da1a7a566c89d154a2a72385c70b05252a261e4847f016a11c2249c2b30926327a542c699115929a63158c7094c30a9452ec68511e5296e43486c3178e1d822d9c5b3089d28e63848e3889d713ac58f4a3589060bf2518c5c30b3a164a34cc8a30d3127ce4488bf08487097412185fa89670ef4259486b915227ca3e6c86b0f992236453888c8f871f0c38a86ee942f12944df86d68e5f0eec58982c10c5a1cba4f9ca391439270e3a5866c93772c7c1608933042a19b24d3c887114125f60be82a492f70af414a49778792) (q (ReplayFast.packedGroup 6 0x1062698c0a70721019e03382b6987b27d423f847094c3182c1334a4b82c2312225cc4b914c10e460b883909253046454a8c968d233ccc348490992122cba067c0cf161d1ffe3fe87ff17962c521b4c1fb10fd0bd658f86fb145a209a108c211163d08760f781f50ec5033e067850c84231bec3bd8211043a1ff2067c6b106d20c1c1e480f3162a033c4c98c3d163e26146988d32819f0da41e480f3162a219c2b885c70b82175424d83530d62159c69e826516ea0a4461e81fb131a349c29485331886029c17a81610a9614f429b876312520ad4525871910061b6404a87ef0342033a69ec369079203cc58a83530ace2c7c4c28d3d1a670f241a9849b08fe11c405785671a6534f658c8a5114f224a63588d3d131626342a289289a7b2c644d283c901e62c5443385710baa1ac41838d39133224a4408884116f607bc0fc81fb0c360a4c16982a50d0619ec6628a9f0c8e0cc269cc9e10c1a267a699c5331a4e0d8c05387f29a632c64528818e97b7171c59646e181de1b82227cb1f163229440c786f5130a113c170c5271629063e58c8bdb12320c6c3058418819f1fbc3f9842d00aa013c0c780cf198609bc1704c3d96ea0a442a2458f83da173c2c74a29944e28a461e4d2f8dea113a662c0550ed12bb60aa8cc492532c644d28307125230b45ba85ad163e1d9c4c182ed0df62ec2494c3ef07ba16320bcc84f02f220fa2a2c1ef03da24a44f0441f8a92107a249c545092504663528c9715da171204fcb1f0232184c04f85049a5b29542994d2984aa34a2695c1610a51349e2b38b7b072214a2645c7510e9609321c8c16905250da62868ae306d22c6469383530ace2834294853302d20d8c58786b1107a2c540f685cf09360f2c14980a705e20e44027819f0342322a694c1190c25349e02888f486d30da458a87bf0a1a2b8c1a98567141a14a40b08d258d762c3a68fc49b08e10da61a9856706d232f4294436986f62c7c52881ed0a1a26941a98afb060e159c294853316f605a41b48d0b1a3e173c24d83cb1a0e0a4c56680a716be1eb455182db033e06840628c8a9a3f294455289a515c62f343e487c70c162044680861b19b134763d9884f1a392bee48b83cd15f5347641f8bb30f39292e58a8ac91495344e020847f01b524ee49d8b1495cf3aa47228ae69a1b275438c8a229a0b39c42a94639975618e4382832e993f227427548a5914a31c6590827898bb31c45884b4598ba2c4a452cb21168a0f640318b151626299c64f88a5168a33d63dd831b19a734645874ca38a96152461fcc3f102132865198b1a993f2c445908b1702be2294648c1ef194122964528b4519072c841ec8062914b2c8458d88a5162a2c4c5828865168a246448a89cd17fa2c4464848a596362d145828d1718822c6458a8b1314ce219448c8915139a0e2c38d8a91122e2f6c48d8b1102be28cc58f889d114a257c298813d02623432452c8a5159615c2620cb13162a219448c8915139a2ff64ca89930d812ea65898b150e362a44524c6d91492200a1a7c34f166d2c165908b111a3513ee58a8ac116261c6c27d8b6f152229260d28a4888db11fc236434796420d1c6514a5994b22c823cacb1b1c9e1c2464f4433899a1e542194a4994462c1452482c0968b2c844714b29869220b2573ce5717e529661a48ca2946b0d2464645b78b6e28d2518c67d0b51145e5878cb70a2d282e38a8c0a929f173c25a859691c72c4407188e1963e1504275449588ea12523f0c1ef0f66162a3d1c6830ed11afe0f68c248d1711342444525822220b2071c0e308972c841f4c3c900c50bb654e82670bf509fe221859e81c72c8407182798ace2c6a105cebd094504d65238a27103d038e58d80e31626345c5888b210a4a1a7428f8cff0ad22e2422583bd161e0fa45898b0f10d21ac428f8ab7134a227431289bf14ba182c680899f139a0a945718ae115b629a408f862f11be12cc499813504161b24264894f0bce0b0413c823104fe251c47088e300b62ca45978a0b0fc20bb21f4c5cf09362ea459380b3015e1c2c35f87b502b6080c49385310b2e27445718bfd07d20e543d1830913fa0254518444b9642038c5888525156e33fc4d2889d12c626745088a010792022c225868b02c6056c4fa8293040a1932518c3791a29237e589886918811a7658b815f18d1112e55b89a5113a1a7422586f70c15112e2988a190a962ec2071cb1b1622149467f80e307920f2c590849b12ee341c4e882ad03da22742e789e51812193c4d28acd06ea112c51882ad113a237a518c53102c6056c3854951988a396a46fc54b072a32fc4998b451a25112e15681ed0c9e274455285cf113a2fb41138b55023a046c65f82570156294c5178bf912660b6c31b831d06760df432f84b502c614c2071c52519fe2c8458880e308f60ef404485ab07fe2c6c15685ab03da0224113811d16aa0d6c23d855b0ac61684069c9d109ca294c573825301a6112c31b803b01ad16860f687b681c72c6c5888b211a3633fc4d28b0f137e1ac40718593954a2b8c5e6899f0f921f1c30540e396262c445908d1b19fe149468b8b0f10d21ac44df8b8903da269444e856901c6022c60488570b5a33cc2c98cbb08c214c42a585490b4207b446f45a187aa00d401880550cb61b241b2894e81c714945888b2119fe345c5898d1b161e) (ReplayFast.packedGroup 6 0x1e540798e951b063abc03d8daf13f6269a03dc8db195a22bc7618c6308be128c66685fd064601ea0d0cc31162a07bc262407b80f627d2080cb21092234847998b130e7234d40d080f981f204043e541a1996e2c3c78481ef0f6e3a2c58e8d6f16323d7c3d4823f0f2a360c74a88871d5e283c46d8cad115e3b0c631845f09461ee4666419f96261cd43888677046e04f427e4169933202d401c8b13141205f458b87c706ae2c6c0d0860b163222cc58f86b517ba1efc58a86ad163a2a1c53d81ef0e6a022c4c5845b0e8e067c6008895064e05a20d0c999016a00e45898a09162e1efc58a8251133202d458b8039162628243df8b1506f6262c4cc80b5162e00e45898a0914fe29ec543803d02fa1f1c3058b190f7e2c5435a8bdd03de1cd4045845b06ae0e5c0cf8c0118062254194816989fa04ec0d0816903d50e5e3df8b150727341c58e425186f62c7a0d0cb1b1642287c12f8c7f0a661fcc3368b6107320e4c08e8637045e0ad4278876b0cad067e5898b170e6a1ad40f5816917762c3c2f78397126505a658b8b130e6a32945874039807202d458b89990d6a15145874039964227fc58e87b7016a266435a803900c320f45874039964201844cc83570d6a2c6c01c856703fe14a201ccb15164227fc58e86b5016a2664030808b08c2116c22a83571636159c695883f056a02bc69385ab07ea315c053803880c32c8405a817d162e022c22d845506ae27fc58e87b70f8e1efc305893116362c642b38b7b0a5235c40b48b1b05ee0bfc1b182930b360184027819f03420942504c6b51411335658682c0996b2c7458d83f504520bfc1b18d5b0c6d32962f7872e87c70c1c1f18cd50499282605a8b1703d627824ffcd7f163525f658d815506ae2822239c0b5162e13f458f8aa50a9611cc47585f3194a27fc54b42f185e232d20fec1fd12f935fe1ab856714f214a458b81551aef24245884d7586c61fca6b9c5ab03da315e58e808907ea0fe404c80c509f1192e58f85bb163e0bec3254b6d8a8e315a356c5cd0d7d07166538cb7161e18143578d491a961e6c0e28cca8cb31bec5b6409d961e18bc3568658805f00bc04e48b185ee0fd231dc63b116109be137811504490dbe2a4836e9ae32c742d583bd07e935b65288b11164204446b44d6b83de1efc3d9864f16293176588854918b92dde4fa8b77052500e658d804f00720e1a4b8c929175910a658f86ff154e25c2128c251162905e658b8ae30f6610a40bc493f964224fa177c2ef0525139e61184e7103d150e52a85429ad32c842a5882c9acf325c39c8bac9acb057c3a28b16985f34d45898b111a421ce46174d6383ea16ac04c4d6191262fc226dccd709b60a92133cb1d1632269458f8aa514a20dd456682669abf0dcc0e64bef8f662fba6aec0391ab7013c2cd4c55805a135a5e6c909163500fe58c85490032006c01f4b2b8dfe3152257c4af113d09fe223827e8137031405e8b2a80df01bc04d49e782aa279c5894ad3954e248c5e6485d962e212c42e884291ff2c5c4e6887c8c972c7c08d864a91fb2b8c283433391fe23f4199492991762c4c69b8d3f12511e266bb82691b262b4a0e2c789038a2c4a1dcc0550771356624d832700d10ebe5888735075d1db60ca81a90ed9312629d882a97d701f431846a98d5227821c3cb1b070e2e241c649b1963a24644ce41cd9a92352c0e98b110e722c4c0e689b086db2c6423b836c97bf2f7c58c4807958219f44034bab83de07d44f04a4b8d6602d42784a0f865e2eac5778c5919951a5e34b8b1e91ff203c47f833292130d4c06746d39632294461f45b7920a242229ec53d056616da318c11b17d5033e0678c48842332b445640cf82d205c425a80cf0422169c0f7858d0f7e3562108cb0f0792084460d86b11a9a033c52586311ab605b405a8c6d141e0afc164849b0da5356e06782111836292c35d8d5986f62c52369c6d318e9127e24f85c90bd910f66948b190a7e10f41cc839309f11d1e58f889b0e8d350e1c98d429aaf245c685427b8b7a2352067c27b019e126c1e4847f08e22cdc6aac0af1a4d354e24d83c91879354658f86f513aa09326a7c013002e349a6a3c8671a8d35360fa854484f72c3c06783c9166e306c6a6844f0d62033c1e48b370ace34ac58f8b1914a2269444e84190422219c53c8d271a721d84167898b138226e442a884d12be09ea6a6cb150796349a227cb1f163229444d2889d0832245c48c895f089d201642a88049a8f1ef44f04d45963e1bec516866c889f0f6458f8b19113a113a6a1c31d0fe5063e0c782ec997b2434557895b06e92a864e98cfa946f0ad45504267963222745528c3f04ce186c4758c22869f28dc58c42118a1a0d4c2b38529197a2dec57180cf04222c7c1a789b580ea3342108cb0f0a1a0d4c2b38529197a05a45bd89b5132626044cc8ae3019e126c1a7870b124e27d461e8b15164e2c64433889d0ae201d41b485d516ea340c04a821105d926d62a585328d2f2adc34b4281962a30d4602427b96322c7c44e8811108226d43aa827b05022cba643cb1f126620943eb85508d2f2c7c5288c8689f318dc34b82b689eb13e427a86129a7b02546264d33963e294437a89db09c914d60b685349363071415b48059362201256cc6b1137e182c6294aa198f62f62402cad91542201220ccb191196))) (q (q (ReplayFast.packedGroup 6 0x6940e4855697b7022c6064bcb857a0b145964bc793a22f023b8cc85163d079e0f3829f0ee12f0e58b88690bfd2eee48e840497632c7448685fa975336446d346f98e1e1be25d0cc3514dd2e764af8b9c8e6f1e7c39b45ef893617ba0e2c4a103892dee5908567068215125b6c67916bd287658789331452337a08fc8cb023d1cce50f8567143a2c4c45489cd0e6503be07780d696cf2c4c38888de9677257c0554b3789fe2c4a4d3c2a50c16269a080cb1d011216ac0804a3b94762c3a435c86b058103a6074808501ad23ee58c848b008223ea595c49b08dd00be036802e85430a845904a8b943e04f220fc341191a2c4c2b3841f15152ca609e8a8b951614a20bcc92b125a2c5c4d7817895ef1c346544af1962e323443e483d9a6e0f944b88d7d04e609a46bc883d1951123e2478b6c84df10d413784d695db0a4c25a8a9985f22cda547c865187129be40181a50db119be5908349199d15b62d4819f0ff9086e10d88210ada19ba52ec3070921295e30d86d2941f2c4c31687850991127e1628563093d1e6e59087490a511cde3cd8737039926860fa8a988e5b2f0c39689a094130b1c432828c93ff152c29849a7983e17f24bfcb1515922ea249fc0891ac524a65288804922722c43598651163522c63588b0e8ca30d4c328487b98aa0fe2436cb19134a30fa430cb2106a629c226ac0b509a90c7e18f82b68cb31964160480596562c7a3fcc5df1d791f3e1d88b268ebf2c444d7875e8f9b21942ff44e38baa2b242718b148f972c841ac8b7a8f530c1c64f476b964215146bb427d856a09f4278474b869215121b6cb1906920db237ac2ad15e11b8e2e08bda8d7f080c10287488d5f1abc2228b108d6b180c5548b148d530a9431789ee881b182c03143e5881a352419b8b9f1a4634845b38d4a831f063c58e43e387ca0f8a33bc33f1aa519ce5948b20819f033c5d64663962e218435445fd93a635822f7cd43163516ce6a78b208b5f347458b454595da2c8220fc341083d0ae624782b88a0b21b46334135826a2c7a273ca8f163d131653287cc88e716ac66e445586ea2c7221ec5af0b1510de52b8804872f32f458e434b92262972191c0fd18c109b6242887a84bf359c4b8411982322eb2120c01d0032073211fc023003e073211bc04501b108d658e8435169a02f421641fd92c62c72017c505005e20ba0d0c437174100ae3f9802b0fdd05a60798d070c8904f6590852916c214ca083c1ef0b5a29ec2c64039816a00e2080c8b11639033e45d8b21023224a46b38d211a7e34d42b38aec80730d5c58b80390e6a2c4c5908d2b04f100e609e8101162a00e416d8b1716422664230845506ae1ad40fe813d02022c5401c82db162e2c844c5846108aa0d5c35a80cf056a208c03d81690341033e09e8101162a00e458b8b211332118422d845506ae02cc0578b0f09c22c4c498897d0a9629bc08e810705a608d40f68b1b019e2c740798089150e14fc2a58b1d14f635c42d58307197232d211ac0f3181e2c620feca09107e2c4c15a807b0343033c58d4169961e2c4c31686c9029e132209ec039162e2c844cc83570d6a213c41f87af0f62182c5878b1914b62c4c49f893112fa2c7c2a586ff14dd00e60808b1506f625fc01c816902022c542308991163e173c35f85710c8a190c58c81cb163a2a940d4813d046a2a7209ecb171332262c4c883570d6a1b3409e84fd163e2c8435a8a090cc62c4c49882a50dea11ca0cfc1ef0baa29fc2c5416996362c8458b816912122c740808d07162905a60b48101162a2c5c5908039133211844bf899106ae2c4c50481a114fe2a1c3e487c714f6182c31e8b190d5a00f4160819f143e097c299853f05e906860f785070b5a1edc31e4169860e040458a8b210072118422a83570d6a02cc0578b0f02d2353c3854169962608d41838b1713320d5c36184e114b607bc15a8169019e0684434823503fa0c1c4bf899106ae04f4465834b01e629ec11b8263113635ca11bcaf3099107f627e80f283432c7c66885a7181e10f20b4cb1d011235c2080cb17164200e44cc898b08c225fc4c883570d6a040458b8b2113320d5c39a8b1302d20b4c58d8d5482d32c5c35a89af1a8e2c3a080cc3303de1efc5e5858d163616b42d385ab04c62c7c58e863d019e22545898c35027a02745d2864115ee1fe461d82c081f3318c25140b7955e2acc597407b9ae62c7201cc169133200e45898a0903de11842c6807b119623242fc81fd0f6e169c2d98b1c80f711844cc80b500722c4c5048169162e1cd435a81a1164211844cc80b500722c4c50481ef02d216342d6817d162e262c4bf899106ae1ad45e388230f6e169c58e8b0f0bde100c33986750dc61f3c03d83070bf603e43d48b1b016e208c5908b130e6a0d5c1208c35027a2d14264825f0e962ec205bcbb7016e09b43fc870f19a902de589873519161df4380825f09cd01ee05a8b17133200e45898a09178e208c0be898b0d6a17bc20186730dc603e40458999016a00e45898a0903de2c5c5e382b50d6a36bc0be816908c2162c2c68823194e169c4c585ef080619cc37186750f9e02dc5908491185e38ec39c8d35117634fc64b8ce116b6390c6b7840d1af61e2464d8b97017e22f42818e5d118e2cec2a987b71d161824080822f1b323c2458e8f3316323d7c1ab87a91636) (ReplayFast.packedGroup 6 0x34844fd8739173e3034399476b96362dec690876b0b8b32dc196c32d192e17145b48cea8ed72c6c590834102f22dec6908b9f0ace1dac58e80cf1b5e1a6c3fa482996360cfc60d465d9a8634fc2e28b831a4633aa24cc4990cb91fd62888517117a349c6a347338a22145c396c8bd04d2351a389c55f0e651ace48f8b6c8c1339cc30446a99ce632ba352cc45118d1a2e6228e5c8ce72e5c4634665972e39722fecda516b50f961f28d7a8b330f946be40bf87ca02fa19bc3371af5145e19b8d7c8a230cdc05f44ed8d5e35e2258c70d11750cb619686a48927152c1ed448f8e5a036a18fc31f163511f65718ad888df30cc590446d951e2c5a214c34d15d901ae03586a887f7337c58b43af94ba2c8219ec15b096109f619e8a9884bf2ad460941c58566123a0cec6b304f904664878aa0819f29640ce8119107220a40e28ae115b6033c71d8b13075e2c6c65b8d21173e0cdc5888b8319fa2c4c39c8d35164205e40678e3b065a30bc6958d7909121a2c6018c2907f6124c6538b0f08fa33743c6825f16420d0466785990ab6158c078425f963e1bfc52888991932144451f8ab10ef5067658d8b210682283208cc11904be05fe5bd8b1a82332c3c0bf825f02321e9458a819c86730b0c49a4119962205fc08c886913d61ac40e2cc5b164104663868d211a6e22ec19b811919fa2c440bf825f038a34ac6bc868b185206764668b2082ff1c3445d83371b5e2c3c19c870d02fe25c45d68869109e1cd427087610d6613b4590417f9b5e097c38688bb066e033c71d817f0f4a219c0ce89e10d662cfc58e8c430d2d067612f8d5b16420ab40ce43399622348408c817f0f4a219c45b833884bf329c38688bb066e2c4c69a8d3f04be33f46928daf02fe0cd43d28c9b178a34ac69184a10a2d079e46489210bf905fe67e8d5482f3292c0f38d2502f22b8c3868b0f0d6220f20bcc1e7164205fc0bc86b309d90ce669b83e5196e0cb40e289711a9d05fe6928daf149634dc1f2833919fa2bda0bccb0f03ce05e46928daf1642292c69b83e51626033c71d817f0852213c3d98867128613c4236853f0ce511b639d873d163e2a9c37f8a51164a1c4c58e83bc8853347419a8c9b1a8a35820bfc1e7109e05e46928daf16420d2423f8a4b1a6e0f9458980cf1c7611bc65b84a518860cb458f8971154e1bfc5288cfd066a326c6a2886709e21cf439d8b250cca1a0c5868c1c82f334946d781e716420d2423f8a4b1a6e0f9458980cf1c760f340bc846d150229cc233846f0d662c3c65b84a518860cb458f897119fa0cd464d8d451a56219c654884f0dfe294449484f10852224c4d7819102fe2c343fa446d83ce292c69281791ac61acc1e6846d1635358e5878cb7065a20f20bcc99502f1079e5258b17016a079c6b0c9710e1905e60bc8d5a907b34dc1f2897119fa36bc41e8d46838b1c340e24d5b9a6e0f9419c8cfd1b5e2bde19a8c9b15ee34aa0f3cdb1162e34dc1f28b1319fa35f419a8c9b1a4e0b0c0f34a4b9642349458b8d5b0e6a35845878d25162e2b8c6ad8735109e21a452584ec9ac316bc5874d5b9ab61c345d64d5b9642348c5cf83371a4a36bc67e8335193634ac6538b11055a1c3469185170942067469a465d917a19726aac3351a8a326a2f0c2a30bc1353e6958cfd1a8f326c19a465d8cba0cd26a2cd7d04d1350e19688ba9a5735f46bc8272819f2c6c6928daf0a0634ac67e8b2106821c340674d2b866e0f945cf8d3516f63482693cb151b061c145d44d25963632c268ecd85162a02fc30188be99fb02fc6be88bc99bf1d043614c8f8b82323a5e8cb1b122e2f4266eccc90dbe331a64ccc99162130ce2a48c32999b1cd43a28a19162117ce38b85f2942b28546bb4cbd811216ac65ac1f917d92fae00a800d00ea2faa652cb0f0d62112a5e8cb210a191c9658c87fb0e4a0c1c5e84c63915e318a1e9c91707a524c649885331396287c5484491860e22742484c9f96220bfc2a48cfc8f3b1e745da8762991b180c19747f99d1a2c7445787f899172c3c31788691475321658a87a510ce24f24beca4f05d9228e1e485948f3f005c0078bba8c4f189c72788a2848309043cf8b8c82032c74080807480c30d5c60d806103da2c52030cc851632232c4648999133607d40f68b17191607d45908999133625f4588806099172c4c54789cd0bee2c3a642cb21133207bc0fa8b17083e3492630c2a505a62e3a280cb1f05f2140262acb1f154a04d23afcb1f14a2351230dc61b0ebd206640c825b162930e675a89651d6d29c6590834114e12b167278b1b118e233c51c8b968b1f169c2c7488390d22b84562888294bb156c624488394ca220a080c48b020126864d08b168e972c744058aa514b906765888155008215243a5819d1065297652e863c86a32c6c19083508bc3057c2f04c33822220aa1a8c3510fdd2e0e5898d350e72303232ec7891935150e2a1865c9183230459044b7802e004425b43c187822c7a463c8c71c9e396a3e5cb21196e0cb45d68b831952348c3e58d350942329c28b47cb9622055458d81f90f961e6c00a8074969f0a4c25a8b4e8f372c842b3879a98631c342504c1f8baa15c2607c31b01c5303669f8c968f472c3c03587a30549300e64d81f51b5d2e0e0fa81ed1b5e2e0a5eacbd5162d300650f8b2897bb036c061872c8aaf)) (q (ReplayFast.packedGroup 6 0x28d651a8b2094b32c446908739039d12c62588a5895432aac3d58ac1013d25ae4b5814c90f7022443d4a858c662c5c58d8a788c1319f4304434588fe0d142384a57865629f222ecea911b62fca209c4131d7e117224bcebd092d236675688d8940b3ab476148bd8a2222f205fc0bf117922e67af88b88d433d7c350411396a6044a43dc87b16391cee39d8b168867255c21947cd8f9a2c5a406c80d1629239e4738b1c93571e7458b433d83f20cf2195c32b1635201e5278b088e0316f446b4633963629e431946a79ad20d3a319cb1b13562c7458786330d4e2c842b383b106a62bf43808b2889ef13dc403473b939a1b0a1ddcb1b07762c82319c633135628c2319cb2107d22c6c58a86a70f4a2c3c43386b113c2213c3ce873d0e762c7c590863313562c744c28a048e771cec0864a318d362c7239dcb1b162a1a9c59087a5161e219c286884f0f3a1cf439d86b1108626ac58e8633140b14341da8aa10f47263428a82d30f4526ae3538b2117991cde39b832e84bf2b6c12f42b98a8e0ae2353cb1b16421a9a439c3b510e51e4609488db17ee2aec346478b878e30e43c5879092e3024421c83088ff3363427687f9183124a66cd88191b3123ee011802114b9236e081810514e504a6092812914e5006e00c801b14b920a64148b1882032c740fc83c30201097e4d5825e9167051409f882091470ed426b8308901b2034518488987de303a3fcc23f19951e566188c1719190dae58c804109160c1447d8b8106d51c0657185ae8c672c8458d863312121a9e58883ba8d3f26945d84633963a0ef458d83530ace11ec02a849b1a3e0d442d989f48adb19f42b646098da21b2a2e4c5d514dd161618d869e8a2b11ec4fa83531a3d143e53782c08957189c74a44a39a7e25c2247c7b315c62b4a1ddc35315690dbe63e86a88657254425942e79c860b9a180cc1918d50b9e3458a5685632c8457f42138b0a3ccc255420f86de2c620fbc9d11251027e5e88a9680532c4c3c28700804b009458a8250804b05dc0128027962e22c2012c177162e058c588817302e22c4c432800d001e00440148025004e07dc173820f13f62c7c2d38b190a7e0ac45d5809f08fe2f72107cb111a422e7c5c18b13162e219458f85a7163214fc69a8ae3176a14cc7998931143e30841078c2d162234845cf8517140a02fc45e8daf1936122471d867316322c7c1828e8b0b7a0c043108f5f13f635bc58b88650b4e3c2c39c81ed043a360c15a8c31041a305c721868b042611fc58c4213891e006c62c850f0a2a0cbc78c86a70c121e5446b8e951d5e32b43fc420f963e2c6458b8ae30b4e0cac5ba820f04262dda173cb1f03ee00940148bdf163907de0bb8163162205c458981f7163e2c5c58788690d622eac2d38b1706f630b458a8ca519250a5e2e48b1683ef05dc0b8816302e60a5c58f8177162e2b8c5da81711626009c012817303ed0a5e58f8b1715c62c4c14b81eb0b4e2dd408681ef162a1c6c53785d511450a5e5898b1703d63a2c6d78b11162634845cf8b830a2e281464d8d35017e22f42448ac50b7a393c58d8b1f163a2c5c5718f5f176a2b8456d8297163e2c5c571810d163e169c5898b1711662c3a14bcea105ce35bc5ba810d043a2134618820d12a212cc75688db052e283c58742979b062c4c39c8d35194e30c460b81ef1e16174c14b8b130dce188453183ba852f3b0422f84a3162a2c6c589829717ee2aec40b8694852f2c4c1dd8aef14c60cbc3738296894729cc16082e3052e0cbc62c8a8d196e18ca14bc8891d2a0a5a173cb1113f627e458a846a852f393c58d8f331e162c7c7548ebd0946305414b82e7150a3c32502c2690f1227ec6b748b395c628140f78c2c896733a459c8608841b1ce460c88b283ef2c5c25981f708f62c540f788650ec6022410648b38e7236bc45989fb19da36146c68a6d8c0629da459cd6f13d51fe645787f91d86128c22f8a6c85cf3ccc45982e694b72c5c3588a5a91cf02244734ad99642056c50c4ab59642159c09e4aa196420d4c2d946659c861992213c427172610b254ccb1f13a6217a481c90316392a3e72286a695032fe440f47f998c61fe20b9c16102e62c446b28b1294e71cc458c8709163529761888b1a94b317145c18d228cbb34d432e47378e6e305a52bc6091c9e395a525c15f053a0a5234fc60b111a0a9229ac3530ace14d2173cf190d3d039e23a80e705cd28fe2e783c90855150e5288543163118d623d8634941b2c7418d864282fb05f40bd87328b9332945a345c38b8617245a841cd865e073460b49eb98d617f653b85fd0ed7180c3b5490388f6240a4d1c3f9005a2df24b8cc97152a0cb249ac9b91346267a089cb1d120616ec17d8a37022627d22f7cb1b067e17ba494caa517a22fea48fc9e11621243e52b8b18918f172c5c3443392b61e2c21948b796261d0c46f483d99362b1241cc13110d9187e58b874314b5073e6188c168387070c0e7861e905322744d288408ed7360c60b45258a4a2c82399cb1510ca1b62292c5490a491cb658b8ca50f7e1b020bcc07516e9033e3b58d35019e32dc32e40cf8e5a348c5cf8179163620a45908341019e1dac5898d350e6636bc3fa81ed16421524416865502c604ba396c76b1a6a02fc5898829019e36bc4fd872d0ed612c45c1472d8b321cb2399cdaf1622) (ReplayFast.packedGroup 6 0x65a052cc470d222b541758f290426110201fcb19007e01be4798b1a807f2c8458c8b1b007e01bc56c83cf0ced01be01f8103162e18cc5898b11109e0a5c2c7403f82062c5c1998ae115b601bc0528b1b01c62c3c58c82f90b9e0ae43198b1310d22c7c55b834108fe264c24d84910f3e30f44c0803f064217ec20f8aa305422212199cb1b02062c5c58c863316262c3c52d841e8573040c58b863316262c4415c42f982062c5c3198b130f662b8c19f42a19626041431686150991065e34886a10881038e58c8103162e18cc0378b1b068224340718b0f1626065c17c82a116210be658b86b11626213c17c4197962e0d2c358890d0f662b8c555861f1791038e58c833300de040c58b8b1f091e18cc589851f156e2c6c0528b0f0696173c58789bf0d622c4c4348b110a9224341a0813d151620b420f858b01c6058c183891d05a60a94645809d16ce065c3bc89530bce17ec1cd889e8667040c58b86331626213c58786b105f32f0c3da42a1827a0a84471816305f2249a15ccb17109e1ac43f08bc2814b2c8458c8b1b00de0d041bb8be907de0ccc05281ef0b9e1642052cb1916360ddc1a08be900de0dac245803f0082083c0528103162e0fbc47e40a582062c5c58786b10c662c4c43489f905722c7c28f8ab707e20c1c2a480410916187c42182bb13ce214442980d7012e1d3464f8065014a047416e85c31146220c4df84b9143a2a62199cb0f16360ddc1b58b1f02062c5c2e7848f12e20cca1bbc103162e18cc5898b11109e1a6c14bcb1715c60a5a19fc34915e101be5908b1b163a2c6462f8b1d0d362c6c58e806f0b9e25c41998b0e860b1524020834102062c5c61e837d08de20ac1e28173135501be0818b1716322c742458b1b06821a6c58e8b19091e2c7c182853f0b4a01ba199c103162e1ac43198b1310d22c641a0848b0f662b8c5d18875168e2c443a282b5008200fc64f8be8864b2fd45478a3917e50a6e58c847f00820cfc1bb4139853625ea081cb21163611a458e810302be04e45198b1f156e1244401413996422c6c192850d196211a40818a3306a60f2454d815f150a2c4c38d8b0f02721e942828b1f1632097c6b48bc1066504e60818b1b164211a458e8a33163e124405a83530792347c2428cb10a1a2a6c54285e1137a2c7458f8ab71642057c5458d690ee2276c37b8991063630fc09c8b44864b2c84081815f163611a458e835315f614346588a33163e0f044ff410396222a6c5428b13161e040c3738b1f064a0a42081cb11161e2c6c5908469163a040c6588b1905221a5a192ca8516262a6c3738b1f06f60c92081cb1b164211a458e835315362a145898afb0206143465884da95372c8458a82011536057c58d835314662c7c6928469163a2adc248850d10062c7458f8d6907a60f042024a9b962a2c442778b1d1a4a2c641bd86968a6f11a458d44978a6e2c821b0c49706c224444374237811608da530c685134d104e7508e8b163a29f450284130e55019e060806688bb3a2c1738ae91d162c7453e8a0508ba188237cc6f915362d622b6c56d1629276e58c8b1d113a2adc4468ca1100f1bdc3b848039642286427389fe87832c6458e89a5159a227455b888d13b60f02199cb15162621c44068b19163a22744d28ab71362147c305888d1052201c18d8333116e281c40149df9632269444e8806935b26e450e488d96322c744d88455134a227453044ad962a21c425644db95562c6458984db13be2ce4446854b13592ce658c89a511922244176488d9626136c43888c9111a283c160456d90e215b24decb15150a24f6589815f0546220450481ef127a2c3a4d6c1730a61136e27484da84cf2c6458e89171a66182c13347f9962a21c45b746f9996e0cb43fc8b0e8dcf28b437c41cd9d16073458e42119d162c747278e3b15d22fcc754820b042226b21e3cb131d6a3adc1e38c390dce25bc4b48a631a111cde47d8129137a1cda187cabd061d090653b82410bf92b4e61a8ad305492b9e0f28690839b29f450281cd15cd02fe1f280be8b33128c2cc45fd860217f24dec8fb00361f52262c9bd098908460e682108be30f242f84a8f951e12aa1e7c3cf04f92cae4ab8d088be30cfc59544f7986a17c2081c10309ed2bb658b8ae315d9128e32e8d4309451a4679586908d17391434548b99e6622e2175cf3305d5235668288d88b7b16f446c46a99a0a2352139cc1904e5189e31386a8966f31f474b483f856a0a7c41f46098c122c3a2e5c55f0b95138e55f84e2964b0fbc47145f18be20a920eecd491a9631940ee4aff9d42177c53e4929962a2b245378a1f0ace2a4456889330e2517c638a85f08e3f2c74552871e864f0c9c01547ab92521a6227bc1250f5613da52cca5916412bd65198ccd19e1201e0a68806864b2c543d58ac1064a2bd2575cea10bbe2baa27bc71b10e213da29bc55b0a6e14ca57bcb17186a1cea2b9c5df1911085610a8cee84e309c42b9450594ca1412577ca690581172e50f8567166d142e19385cb0a152bb63df86ba88273aa400d8bf286c3104c1b08e8b0bbe125a27dcb150f7e2c4c58a886509f52b7e56f8b45099d00be58f8b1111c20ecc06385410236169c0fa815f053a00ba52cc111143124a61978d3514b22c4a0e6cd6f15ca24440e6812792523164093450f959e143a569c31b0cf5))))) (q (q (q (ReplayFast.packedGroup 6 0x126c57e8d1f075e125439f8483179620ec58a86830c150f161e483c487df02e45878b130c5a0dac1e781031722194c41b86c9016a0f2413684a5061e00bc2d88b2715122c6c4c58b1d069e27fa1e7cb0f06d60ddc5878b130c5a0dac2648b1b1a360f3c1eecb0f162618b41b5814f0d921ac428643cf87920e6c0af8b0f162618b41b581030992283c0a5879702b200bc1e3cc5d078b2c6c05a826d15fa11a44c58b1d092220ea1e0c14b10410e6e587836b06ed0e4e1b581f5016a2c3c6288a4b02e60dde5078b1086d707d414f80b5161e0b1c1b58c6d16250dae163886909b10cfe1a489330582172c37d866f1a5a19b2199ca5700dd063e58c8b1f14a21dc46a886fb031d0c3e5c887350ca50c2e24b86e2860b29445078b5e85f729443e242f9816a0afc1648c7485ef0cdc3c48ba91abe3032175c48508f608fc58e42b9963a0bec481427d96322c840af8b011ad22c744d2823f963e2c6444e897c8437086c40f40ef807603ba0c0c04516220ab40c08c78841f24fc43d42038b4e2faa0bccb1d08f6239a063c3b3018e2382086c7cd1629039e5458b1080c3169c283403f9642329c0308b150e0a040c6d7803f14ee2c5c3198b1313f6348c6c18d35096230c437c403f821a3a840818daf00c22c5c3198d35196e16646938c9b02f23a2c587803f041e2c7c58d8b1516263334727832b13f62c443588af5109621942828b1d10a20f1c53e8d23173e19743fa86a504f61e9410182b90a8214c40b18ad9096a14bc653827d1e321c6c4068f0b1b06126c1a9854d17fa04f4498855b0ac622942e980f1060e01bc0fe8ea9064a2fcc31c8ae91a9208fc632896103ba38e413f86eb01cd09f658d8061162a040c58b8633162627ec4308b10841f083c0818061162e18cc5898b1502f200fc4fd8b11161e2c6c5898b1510ca1e9438d880d0d6215042988ad9199a2bd40b189e7096a2b8413e8b130a3e2c7444e89b104be269458a88650f4a257c152831b0b0a0c8c50881fd06521f6c34a893b0baa2aec5098b3112ca342213ecb151a320d4c545420f80c22c540818b170c662c4c38d8179163a2adc01f81a1913a26c44d288650f4a2c3c406851f0c160684152831b1a2a28443f887e5153227f434a41a1962e1ac45898b1510ca1e943a1862b1a3226ac49987eb0fbe02ac503869482f3040c58b86331626018458a89fb16221e940d08ae3176a0bac0818b1703422b8c0308b150c662c4c4fd8b111636083c50c884502c605e2107c103162e18cc01f806103422ed456d8ae116262c545878c850e3621943d2820f0baa1a542568809040a09f2175cb1f10e6175434a8b1b0fbe2bd213ecb170fce1f7c3f18cf10156274c4e6420f82062c5c0d08ae3076a15c20d0c103162e18cc5898b1b161e296c1078103162e18cc5898b1b161e296c6668103162e18cc5898061162a219458786b1190a14143d2885d0eae2144102803f179e1c6c0d085d50d2a12b43ec87dd167506860818b1700c22c543d2863316262f3c5878cb303422c6c1da849b06a62c9c0598b8a841f2c7c6664205961e26b42bd42038f222c520d0c9d1158213745f7410d82062c5c3198b1300c22cd458740619642040c0308b170f6611aa030c103162e18cc5898b0f1636018415c810c80c300fc0818b170c662c4c58d839300c2068410183c906a62c5c58f8b0f0a3e26c430585cf156e227412f89a50d6221a42c58205041e2b844c6899303fa234c54e8a1d04fa2c7c3f482a11272257c6b68d3d013909f64d587450e86107c4ff895f13bd083e4d88ab7113a2c5c43486b113f22c4430f89e711fe2bc418d89ff10062ce2101c103162e2c7c3198b13161e2c6c1c980610a3e21a435889f9076a173c588843d0b2a080c10286bf07de04f438582cd11110686030803f07262c7c44e8103162e097c3198b13161e21a435889f916222c6c1a5890d06a6220c0f3820f139a18bc4d584c9109610cc0fe827d027901861c98b1f156e00fc44e8103162e097c3198b13161e21a435889f916222c6c5718bd10b9e21d44f3890706a60cfc4ff8803027a30041e08b25061e274462a83b50342165c030893485732c5c4348ccd10e90a863f687e9015509f659288e307ba141a107c51f134d065e5fa819680df117c037419786de28e4313418196c20602067cb211632149405489f0807f0f2401f406f91ca082c0cb403f963201bc58c8b1b16420d040818b170c662c4c01f8b1513f62c4432a82f716322c6c0818b170c662c4c01f8b1513f62c4459083410caa2c3c10784e9019e27341698676819f0bac7458e3b02062c5c58c80cf1b5e00fc3198d35196e16646938c9b0ce62c4c5878b351d422c6c3848b15041e393c3838ce90b7a188c4fd8b11057229c478c8b210682195456d88650542348c675865d0a0a1e943828d831356329c42586f9078e29dc53e8ae917e63aa4105830b11ca22e422086a10d220794784827c85ef2c7c13ec27d0ced0bae58c8b1b02062c5c3198b13007e2c544fd8b1116420d0432a8be905ee19da15cc03f162a040c58b863316362c3c58c8b170f4a2c4c590834115e1083e0818b17163200fc3198b13162a27ec58d8b2106822c4402088650f4a2c741078be905ee0c1432a42a18f4a2b8c6528aa113ce14aa14bcae10989084e58b8ae30e59065e0f280e39172) (q (ReplayFast.packedGroup 6 0x13f409e89cd0b962bba0e2c9d916e1060623d80af06d224bc210847082eb2c7423d807a82771edc6798982821b273c047807481d72bfc20940e7818a239a06bcb1d0b560ed41fc40c79ade039a054c1ef03ea07b4086408f802205d40178b17002e023c05480d6817f346468840a9827a287c14185010a92272c58d855f01522c4c1698b150d0e219438d8929027502a65898011002e12d40798cf70ae22c542ea88650e362a440548125161e34645998d1081532c54589886515220b4c13e813a811f2c6c0478175005e2c5c09e8a1f156a157c58980a9002205d40178b17027a2ad404780bf15c22b6c00b80c701af07b409740a9963e0ecc47085a7199a138c0548cd111fa07bc58a88650e362a445678a6f10d5031e58e8b19113a0e5c2af8b13121a269450f82d3162a1a1c56488650e3627344948a1b170a30d4454890f114a02a4083869f153a2caa05fc01102ea00bc58b813d002e0b4c5c58c6f0c9617540f78b7316362ad405f8b130d0e273205fca1f162a2c4c4328ad10abe25fc27986870e362f8c3408712811f38e458c8175007e35bc008802f162e04f450f8daf002e3a8420384b501e63c642b88d830baa171c06b8175005e2c5c047864b027a287c1378011002a005c25a80f3162a101c2b885d518de07bc589871b19ee1ccc194809505de2c6c1f3849b084d023e0ba803f0022005c25a85710baa03cc6c18b15080e3c647508e39163235bc0178b17027a287c5da8ae115b636bc1698e8b011e05cc5b28b61162634d43d4871b10ca02fc3be8a910a061e2c0638b13143e03cc58a88650e36183c58c89a50ae2175467b80eb030228ac22b824904ba34344f1845503d20c6c098883a8303287c58a8b1310ca1c6c548850f027730d466940eb962a2c4c4328a910e36183c12183470a1d031e58f8f0b018e2dd4132821d14de2b3c3a985d314e6348c3e58e4f173e2ba446782f717e609ec64d8ea908ba01ba047cb19134a05d40088015002e12d42b885d501e62c54203802f162e04f450f82d3056235a44168b1f113a03ac0838b1b0f362c4c38d886519ee1a5410a8a4913aa023c124856b04ba04ea075c0170022005420384b5143e0b4c0c0879b1635035e58e8e8d038a31bc2d5864b0bbe0bcc0f7862301d604a444c826f162634d467b8695017e0ca4124850312162c6c72788cf1e12156c13d899901ae294469187cb173e2ba417b8bf319363aa419940eb81d609be55a8b1a81d7004400b803f002a31bc0f7864b0b5612d42b885d501e62c54203813d143e0b4c589871b19ee1a5419482ef060e023c58988650e36022458c82ad027a287c16d893104de152c608821481af022458c82ad10821c942468c11008a035c18a80eb04dd0d1e5c28839186909f658a8b130e36023c34a4243962a1c6c58c89a5145609242b5825d1a1a04ee414813b141a05f60be860a811f102c31d8b151626219453782c1159e023c4e687431666100210ac8b30e4e05641e0418196322c7c44e89a50ae217540798b1516261c6c4328cf7042a2c5458988650e362c6458f889d0ee204744d2898f1232328c414818f139a0604124838b0efa04c45d0878e842b2a7431e824302fa2734548877d042a0b020bacae3162e057c6348b15161e2b8c58b8b01163e05d458e8aa502be2f8456e8ad7002e00541a38d691632269444e8acd13a209f440f87a11312265c4998a29162618b45d2417595c62c5c29b402d87f200b461b8b7c805f00bc590410397a21c7a073cbf30e6e0c92017c10303ea0a7c05a802f00e32c741de85ab08f6339c044893f09aa05e403889a2805f07d407380b5005e2c440af81391636127c1a983af0792126c6478c74805f2c6c28683c901ce05d458f8bc716360f3c58d8cb102ea039c58d8353005e0dfe05a849b163e2c9c1bf8aa506150f3e6588b1886ff2c9c18585ad0a4d0c2e58f8a51134a2274643818f13222a7217dcb1f113a0ca421183230b2234bc15242f98f061e1c58c8b0f19ae261418d8a510a0a1ac427b858516720b045598aaf016e26e430440e7962a05d458f8b1b06a600bc0fa829f016a2c3c1e48c8f09362bf46588d1f08d2340c58c889d05f60c2c6ab85710baa0be458a8b1f161e1c6c5998a79052224cc40f895f19ae039c68c42f9962631b4484853506fe0be2185cb1f163222743b8848507922c5468d89a116222c4c66b818f1aa21c6c4c888c91336103439485f90d66307c2564291838615b20bacb1b06a6040c0fa829f016a2c3c2d3853d079e2c4c1e4837b19560a441438afd1962125458a85f716320fbc0af817316220c2c66b84cf07e2040c655829106f62c3c58985f719622c641e48afd06a60fbc0af8b1119ae133c05a849503ea0a1c29e830b02e605dc0ba8b150d1e1efc27d80950ff20f6c1b4826b09ea1c2a1f8c4d901421c8c1b3807d0f8631821f7cb130bee2c543298c7f199a2b7a1e7c353142a2682017cb1b07e22c441f78103005e12441e7843d9342244c1e4816d06d602d41a98afd1962347c2b3848511820d3c459836513161b221f8c3ef079e26845e643ef8792040c107c29f016a2c742d5847b041d0f3e58983cf061e2c44081802f161e041408b83ef1902135458e8491053e02d46898b1902ae05245c886530e8220dc0fa83930c5a0dac1e48c8f078b0f143b48b1b06a6) (ReplayFast.packedGroup 6 0xa9419488ab1895005e04685ad007e017465e8b1d0922043c0ad816903de0ab4587812f00c202e400b8689020e023402e833d002601840b4818d161e04bc05c83bb16261a2433f8baf162a08ec2b8845308c2047c0674107962a08bc08489e91812041c5a4401780ba00fc65e8017001e05a40f78b0f00c202e41dd8b130792126c5dd8ce5162a2a2c0e28a35021a2c62046c05d007e32f419e810f02d207bc1568cb500da184c0468c2d0217022c58e812f01722f6c3a58107895e2c6202ec169021602bc0598b5308c2116c4fa8061031a0eec58982d3139a041c0f7802f161e02e43858307027a0a0c2d58b1d06422c3c05c8061031a0ab409780950af21f1c626843112a611f42fd8cc11632309c44f8d6b00b90a0e25b8a8b038904f64a7858d15da2c52085cb0f00c2025405c83c909361f3c68f8369068a2c74141810b0d1204f4170410b850605a40f78b190792126c05c87cf163a323c2488d1f09061234030809506d212540c682ad005e0eec5898b0f10d21ac4097810b059a058c01a8b23046e257c02a83af050e02e41dd8b130792018404a849b118e0ebc2418b1d02d207bc58788690d62262c4dc89c1056208165528ab30a4e164458a85d513ee1b8c38d82e5016e081460342b181722c641e48061012a126c1d78b1d0922120c246816903de00fc156812f00cf1db43908b49031e085c1158099030a019c05186e2850f1904364828712be07bc58988690d622a9455985270b222c542ea8c350e361414306827d111628a44188c77099230ec46089ba850f090c390428382d207bc58c83c9093602e43e78b1d191e124468f848300c202541b4818d055a0eec5898b0f10d21ac409785ad0e420a0c4a982cd0022058c01a8b23046e01544af83af048607a46b6428380c202541b482350172254c68f849b0215090e58786c90b6a1b6c66188850b8e10aa11bc1630099047e1568b0f10d21ac42d685ab08aa260c58e8937046e0a5c0f389cd023e11644af85f9149a287442f416987762c4c587802f10c221a4097806101722a2c1218b0f005e05cc3a08743146a35a458c849b079205a45878743079221a43588ae3131a2b6c57080f30ae22c542ea89f70d061c6c50e8d0e82d30a0c0bd868302d22c52141c6b10eae2c6453080950e76257c3058d1511260ca421285d513ee173c34a8b150fee08842828d1112d6288a121c875038b07145898869079203cc2b88b150baa27dc38d8d19173907163418242811f334466681ef0d82023c52c410b88fe00fc58e812f00c2025405c8b1b021a2c5407985090b9e2ab451f85ad08e631345a78b1f08aa022c49b8d6d021627442248a80821b02e41dd8b1300c2025458e8b1b118e2a2c01789a5161e21a435881c50d0619f438d8d190ae209bc2ea8287005e2c3c35883bb162633444da8ccd021a0a0a143cb1f092234440a6854b12610a0e169846c846b02e45938978838b00bc571812f00c20eec58988650f7e2b045e781c507762c4c432802f15c602e42a089c90e59071658f8aa50c8a071404f817b139a2dfa097c12f07762c4c587886900c206444c98995079a00bc01f821d916a0fec47f831b05a62c7465e82158a2a2c6a097c3bb162601840c8809503de03a409787bb162a168458e83d2825f0eec5898061012a0644074803f03de02e408183bb1626018404a819101d22c3c43483cd01721d0c31780f3162a0e2c5454103854a0c6c1698b1d08f632f428e808901ae27d420487ce81d32c3c4348991132a261c1e689171256248c3e38b1d09fa01ac23d80890c5e01141568d6b0d9218d407480ef08b608d415b40bf9636157c1934061825e02e405f808f02220b3c4c683bb162602740308b1f163621844af81030e362194458876900aa2c3465d821501e6126c60f819f870a1ffc2ab8932817f22c40978cbb07762c4c081802f18e6067c0978215197603cc0308b1f07762c4c05c82150f72040c58d849b0e360a0c58e8491025e00bc4588b0f18e632ec5b08b130e361ef44328107151624c414880be842b04bc0b98103005e084e5768b0e80c304bc0b983bb1626040c432802f042602e4097803f0406044404782d319760eec589810310ca3344030857103de17544f38a0b0e6504be08183bb16262c6c38d812f09be087409783bb1626040c58d871b093602e41418b1d042a1ee409783bb1626040c38d8b0f0d620f2401780b9134a15c454585d5116e1ccc599826f186a07bc132810711221edc58f829112be1a9c1c4428387921f3c2d580b3171616342ea81ef0e6509f657b8915133d09be4cc88c915ed07a64c3898b05d504be081837b163e07b42e781e90792355c2b84103825e2c6c10e8b1503da173c1dd8b13025e2c6c0f48b0f10d21ac405c810304872c544bb421d963208562a4853083d32c7461241038b9e07b41438b1f0792279424889a515f6341c2cb8103153a20b44e88217072a262c66d412f961e0eec589803f162a07b40ad8163079604bc08882d3005e05cc05c808f10fa13f431787c90f8e21a459e86b10b9e0a1c58f8d07163a124468183d307920ab404e86cf163625d44c589b71372088c385863d16922a744f780910806026c32781490ce20adc34986e0827b11fc58c847b091a243458f8acd154a1c844ac8b1b01720eec5898ae3194a23444e881e70f92))) (q (q (ReplayFast.packedGroup 6 0xbc58b886506922c3c080806f002e07bc0fc805d03f601d42ea82d30db212b40e283c900de005c0fd81f908522c6a0e2c9cd163e071458d8a1f09361c2c1908d750a65071601e81c482030d2423f83c9005e2c5c58d850d1a3e01ac05980ed8202005a037c00f002219dc58d403f805e2c5c17188fb01da0f244888b1b06a6143418e849b00c203cc588808f00d62c4c39a809f162a360c432871b0efe2bcc3c28169007e11fc68f80b3002e0bc403a403f9b5e00fc6b78d21173e0cdc5888b830f12326c24c8a5f0d6a29dc3528ea11c7201bc0cec6650d5101be6d7803f1ade2c446908b9f1706297c35a8a77066e1e2464d8e390cca2c644d28b171626219439a8b1f1e12261444e8a511c9e1064574810d06360dbc07580ff119201bc0cbc7ab166d05a658a80c90b920172076cb1b0a1a027c0308b11005e2c5c047806b16261cd458d849b063a0d4c0b482e3162a1a1c564871b10ca1dfc57985ef01da29ba0b4c08f00c22c44171802f162e287c0358b130e6a2c6c1a9849b013e2c543438ac90e3621943078a9100aa143c5ca80ed83de04f40768b1e827b2c644d2889d14a2261420c89a680733c6458f8f090c4600e2099ce8d163a177c380408f963a02242d583bd08f6023a01cc8e5007104be0578368825b2c7423d808901ad00e65738038823f0ef42d581f9017d041e1eb803d030100e601c810682270ec428a410d98162b4a04fc3c9013d042e3c48499107900e601c844081f334dc5898a851ade0f9201cc03d0d41005e01e8b1b196e350c00b8d21065a145c45e8b1119a200bc58b8b0f069211fc6d780f912122c4c69a873919d609cc64d8335021600e457e410b805e2c5c4848b130b1617543db8e8b19a22c7c679841f1e121c246d78ea10be21ee4202871b007e083478c8d83166600a435286231c9e0cac2de81cd08be239445c84410d421a440f2821119ae2274528895f0522321a084c03d19a101be01e806e820f00f445c40f3807a1ee2076c03d16e9039e01e89b4819300f413240bf807a1632052c03d1715027e01e80f280bb00f42b84039805e2c5c588890916262c3c50b8689013a2c7c0178b1716222424589858b0baa1c6c2028d1f050200e408c4017805e2c5c58d801715f900f65908b0f007a2c5402e88670f7e0fa4571807b805e01ea047c0e707f101ee0368061123d00f658d850d019200f401f837b1d4235bc0308d21173e0cdc3018b11005e2c5c57180bf04a232946d78f1917a207dc6c2826919362c3c65b832d14be29dc0358b131a6a1cd439c88690f2a2c6c7278a0f0d162fd40cb807b01d616ac6d78b1715c607dc6c280611a420cb452f8a77173e0cdc1348c9b0d16393c58d819716222c4c65388690e721cd469a88bd09121a9455289d10e8e3c243118e8b013e041c1928cad0e1238ec46a8ea9011e22b422f88e506c2029204fcaa5162e2b8c4e88b1904ce0c2c4d28455113a294421b875f026a1f2433186791166187410d8271013d032658e85ab00f501ae0308b11179900f60308b11005e2c5c5718251124600f423f848d08f6199c58c880b163a24dc0f38a5111a2106427e403d9636248c05f8abf00c22c440178b1715c609444e88ca501da01ac55288d112122c4c39a803d00f6169c2d58267161e26fc4348a0f067e190433f895d0c5e042203dc3c90a1101ae0768b1b06a60184588802f162e2c741de806b0e6a26bc58982d30b661452035cb1b163a0ef41a98d1f163a0ef40bc8307161e02242d583f901da248c0308b11005e2c5c571825113a2329401c8bf100d62c6c58e8b0f011216ac1de83f906a60184588825113a200bc58b8ca50ace34b4086886900c22c4458d8353015e09442b38d2d08b600fc58e80890b560ef41fc8179018a0c1c0f6802f162e2b8c65282c700f62c6c2b3802b1a62144a03dc07b0c6e20fc064836714f6042c1b6877080d72c4c2f98bd510d201ac3ac810d807e2c741de8179011207b458b8ae30d8213c40ce8a7b02260f8a076cb1b06a600fc0f68061162200bc58b8ae304a2329407680ff0f92336464a89e1163a16b41f083bd1ae22c3c4348b13021a159c1a98b28821b20fc086817508b63572086cb1d011220fc04c802c82172c443e484fd1046186a05fcb1b0a1a2c3c58d849b07922c6c1a980bf142e0184588837b005e2c5c2b086ad163a2424589806d021621a458f85430772190458f8aa50e8e283c32c40bf96360d4c0308b1106f600bc58b8ae30ac21ab458e8909162621f43e4826700da042c2708869017e2c7c2a1855f0b9a356424d83b9021a142c2648a2f138502fe58d8353093602fa086cb1b06a6157c096831e82172a0c54386c2821325544558cd8820f2c7c48b89a5159a0c1207ccb1d02021eda037cb13112a3c644af862317e21c6c4318ea106523aa43bf806f019f1e143c08620811f22bc07c408d8efe2bcc3a8874f04c101b6017802680c3005c02ecb17005d005e58d803f055a00bc1dd8b13161e21a4358812f0172005c58f83b30a82169c101811b199a13ac18383c9011e21d43df8a7b09e207bc58a8a3700da1c74604829a802f00fc15680170b4e05a40f78ab9185a046c15681ef00da1bd43df810b1a522c5200bcb0f00c2025405c83bb02d2063402e82d1067a04dc04680170af21efc53f857f162a04cc54588b71436) (ReplayFast.packedGroup 6 0x1a2458643fb837a06e459643f789022c621f9cb110f021bec3b243f18112089a159c9fd162a15ec4998a0305650fbe58f857b165e2ac442f41ab895206aa1f0c10507c10eee45383ba86db03fc1b642ef8a7e0bba079c0f3163d010e0218b1880170034005412d825a2c4a0aec0b102b90f9e2d68a750b210c361838b0706190f861f08b1e87c7014401843db8e2a1e9c1ed43e192661bf442f43db8dee1bba1e9ca3d1e4d007e010801f15190f0618388268777257c447886287530ea458d40539626014c434872687730a4c324803082d705ac78843b796f20fe21d9c11d0ef50e8658e83fd16960982193c8ab064d0e5e588854900821d321c7c75716250e2e464886287132954528882b06822c621c2c4d3038a0f0c497437b963a29ac1f9436d91d625220b7ca9302de1af46dd416582de2a4c0b2427382de2a4c139434d952605bc43c41ab869a23720b5c34d1e09059e0b3816b0525037e06f8b4101b904b60d58b6502590cf6792833d1e4d02a6054803086cf12943f743618526043c11741af865206ba1a6cb2104ca3bfa1a3c7391a4505760ae8b22867f2c74335896f0cc10cf65228a4305810c7e58786ab0d061b3a025c033009600c2084c10916250a3658b82a302be0a320e0c31f108106560e08195048102160428288866b207416043339a921e5c6a54327865210ba0f9cb13162a1c3c2d482190e4d07c60f881f305250c7e5d3883a862f19a4152431580760ada182c6ef05490bce028815282770b2459640f9963a03e4266866b02750bc658f893312e50bbe58f854916221bfc52a882485d32c7455b872885b32c7c41289330292053c12842d7812a1da216ac56910550b4e588883316ae062a15cc5cf0a7100961e580cd052600941134255962a0954095824e856719f440a87fc834b06940e486ca85632c7c55b889d10bd06b61598b2c82d32c4c0b481ac843712f410d429b963a0a2c14480850a35054e01a80b302a600c2148c5ab0a7216443e08b14851706dc0dd84d6851306dc0dd82b682a30b0c151815105290a0e022848d134a0364477427781c22d2c06d42759b3e36ea0b2c1651a8109ce0b28d3a80170b3c00983c3001509c64e2862884d3129c18b41238bae048a0f0c5e503c103de2f180f68093178c02442658982275c58f4077859e01fc1db807684c30fdc58e41ab83562c4a0c3c187162109463ae8b1084831b1c587423b95c6119210dc4bf0525010e47c88f714a2010c5884211812a024c36c41b183622c4a106c0e116860372103cb1705460a2c0fcc209040e0a4a0fbc6890d89014e0298b1a83072c4408e82ad030507964d289a916320d3431f41cb9b3209d46cd41a9961e06a40e586c6839b2c440aa8189962204540db8188838b134c2688292836714ec2a38b2c835f2c6c252838e834708c413b8b2e82fb205c4098b2e82d32d740d7414796422e64296413b8582225c4a24133876a1642090c1211641041e438886910ee2c5458b8201020d04b60d98b1282432944085cb1f097504263ba8bbf0eed03e607c8b1c820f0a2458b41018e320a9207dcb130e2e1dd207cc2631282132a079c89b098503b626089dd163d03261a480c881cf2c1c09040579616015a023cb07008d032623b8466817f2c7c44c8a2b13d902a602980510d8a21c4589400b80fe01da004c00b16060022052c00b15f2002204fc9c70015000e3748002811b1b9400140078c22000a002c0070c02001203dc5eb001101be2f4800880db1774004406b8bb60022030c5d9001101762b7800880030ba4000403f85b2002201ec2d7001100e616a8008805f051c002402581f6000200bcb21013e005c5898b1b06a6159c294802f1b5e005c69b803f1b062c4c5428d6f004a2c7458d8cb71a860bdc64d80f90946042c52f85ab077a11ec04483f91c9e3a3458a817102aa02945888d2119d609041958133007a38e457480c70ae6017403a82b91e12117c0798417007101760128b1d0b560ef405f403995d600e201ec025163a0ef40768b14804b005c58983e9005e2c5c0354017963600bc58b850d007a003c0088113163a01ac1e483530166347c242806116221cd4036801716322c5438d886500ba175403d81ef01522eac0378a6f0d2a2154426899915c213243be8055143e124c63f8331004a20a432388170b6d01ee1e4805d0baa0d4c01e80b31a3e12140078011022614340308b11002e04240808b1e80df00bc58b8b1510ca07bc0548bab14de1d3c3a88999074100f624d850d06a600bc58b803d0ace01ac58e812d014a103c3d681a30a5100f60178b170a1a0184588873509360d4c00b8b150e360f24432808d005e2c5c286806116221cd424d8353002e2c6458a871b07922194528803d0192039c4d5807b02760ae201ecb0f0a1a01845888b15005e2c5c4c2801716321c6c1e48cd700de2c6428680611622335c38d802f162e1cd4014849b06a60f2443282cf03f6041c097895f163a047c20d803d05f5047e3af82f90efd01be037805d023e07e42ea8b1d1a062ccc44e89a5081a063a046cb1f019205a407389ab00f60c844cc8981011904ee19089990efe1d3c4364101963a2c540178b17130a2c64528889d08320c6c38d83c91a0604040be818e820300f409d406f962a0a4c02e82d30baa30d425682a4802f2c54079871b0792)) (q (ReplayFast.packedGroup 6 0x2c545898a6704ba075c11e8cf484bb2c445908b1702be32440ebc1d7047a320a0ebcb2103ad095e58882ad072d075e58d823d160a31045c4855b0ac62c545898a6710ca246448a89cd0e361df448b891b1622057c14e81f5062e09944bc851909a2134c05d8b0f11be0b7c08e882f03ae31d212acaa906e6258211ecb210479077e58982db0f2e077a11ec0330215076e194894d085d06660a08932806700cc22540d3962200d40cc8b2280672c8413c8b1b16422e2401983bd09362c9c060c0b3012302bc0e2403396422e242b1855b01222c4c58880330d3a147c55b8cff134a22742b48963133a280430580c1134a2c4c34e851f133a182c55b85691a02114c4e682a514d203e438888df161d03062e783c90936099426884d30976148c28c83e113ea11c42418b0f0d6221a406982cd006a2c8c12a82a51a2a015419380c10556111a069c4d304ca173c0e284b50126109c184832909262f9c68a82c1139a29a2060cb130e9a20cc08e878f0562280c393409196362c44156803303da33fc44e80d30b9e0f244f28c090c9e2c845c4849b012203042d58b2709a202cc01240c1913a173c4f28c09134a2b341ba81db0af9024624d8b890ac6173c1e489e5079607b434d83170a4e0dd42d184d109a6148c28c81c5018227d4048804d056e110c32f41f3894a314a0edc2ad03da193c4e88aa50b9e089c5aa811d0236095c0558a2f17f224cc16d8637063a0cec1be865f0b0d030658883090182112415b859f01f700ec0c240d39a2e00cc5898cff16422c4407d847b077a02242d583ff16360ab42d581ed0112089c08e8b5506b611ec2ad856301a62e240f685ab01122fb468d856904ca13442918b0f09fe26fc358886903b503ee58d8b111642346c67f89a5161e26fc358859316262c445908d1b19fe00cc68b8b0f10d21ac44df8b89113a15a413284d109a6148c27f81f31626099427f8b0f10d21ac44df89a5113a022c03e8857038a257426682cd161a1a144a5838b01f507ce0ed85ad06ea13343168b0d0d921a144a58779071627320edc9f5161e07b4156864f16aa095c0ed8035009a00c415b805505c6190436482c10db603820edc9f503da0a4c1ea887f01fb08f42c840fb962621a415289cd0e2e03ec5eb862d1265014e1888730806733fc5908d1709a2134c29089f5163600cc1de81da8067146429184bb0a42099458a8b111a36342c58988650e36269444e85691636156c2b181f3119203f44f988630792126c5878033162a2c4468d8b1310ca2c3c63386b109a613444fa871b055a16b45578ab3156e014c1e48b1503f601f443f83170b222d5404a8c75159609ac3fe4053838a00d4018883300aa014c3c987990f1e2cbc4dc864080672a741728033060a0ff20f9c4d309a227d425d8265162a2c4c5888d1b10ca1c6c4d2889d161e319c68c81f3186a2c3c35882651626219458882ad0b5a2abc5598ab704ba071401a8031030620cc02a805305be1e4c3cc831f0d06027c59741f386ea2a7417281f3006a0e3616781c4813f027c3b443058c5a12020f9cc3503e50b9658882ad1626060c41980ab01e61e3c232893283e72c4c432871b139a0a9416f8a9103e50b7e4e6830484bb0b3c25389cd054a047437741f392661c5c12e4033865212ec1328b1516261c6c44e89330582288c2ea8abb158e0c9c01983170b2216b42d18375103e259421f8a47149a2cb402fc2e5165d00ce212809500d20b7c0f781fb03e6071402a838d0452017c01982b684bb1bc412e82c0895f025421644ad854a257c37b824c83f307e4151829488a71ae435b8c0b12be33ea21dc2a5059a07121ddc5cf084d0ba6020847f01b109de4a3809508760c220eac2ab012e075441940db81c2036c13b808b05d1072e6cc8d9b0396114a042cb1d0916021207ec0fd01fe0eea16ec8c31189079658e82dd03ca2a72249c49316390f8600283e086db03f41b644a9856a2162073c11d01cd129e0fd807d044d128e3d28848883b368c13a416f82de107224bc5cf048d001e00382a4830f20bc5a0818680bf017c2174493912e25a43b34141829e0504393431185be0c42247c48f0d450b4e169818b19710a6614c8294891f305c450448182b21c9a1d5cb170c920eaa019c033030911f675a8eb7088f10fc2238b2c88832c44020844080bf01a402f8c2a884f0f442134477926619b2237cb1f113a26945088ab70fe232743b341d59d6a3adc22d8447087e0752235c3b109ae197a232c62d0e4d0d364998a2083a735246a581d305ba1e3a02bc05500ad0c5e2e0859d0b21098e1a686a284ab222c18b8262848f095412344618aa219b2222cd35162609cc222445f83920b020ccc1990309116e57282b71221111630283470889116644a863c88af26fc4cf425d84ba2882142c797106505be3ad828502dd05963ad816484e71d6c139434d8eb60a141a6445384d62cb213ac275083911062a7874c886f23c458c416b82d63c72218ccc9198e1b7c36e8b2e88532c6c2b383410fdd04ce2e78132871724841c5442781261092210cb2109750ff6022804110750bfe3798726810b0ff41fc82ff0109107e3818ea084cb0994590440b962a219461a82a50e2a16a2203cb21098d10164268855165d08a658d831d085e032c1c6403f844e00fc114428396321fec14188408803) (ReplayFast.packedGroup 6 0x99401780d3119226644cd8b1b0062017401780d31636266c4cc898b11922c3c0cd84d309a227d425d8b1f154a16242c1858704ca220412c8c9509fa2c5424d8d1f164e1c84394808b020e057c0aa8b13161e1d1436141078c9a0a4c01a82f3164601345898055020e0df436482bb0612038436d888480632c4434b8a51049a302408e822717b20a7c58b803109fa0e3a0cdc05d16360d4c01788cb01a72c6c2c38afc80bb161c48b8062806720d43268b150e32219c108402f805e134c26889f509762c7c2be85890b0e09940198b11110207cc478847b1016022c41a805d0b0e162426984d113ea00bc25d82650afa00cc588888106cd01765528bfb01262c52019cb1f113a2a9434b8a5118460934176807d023a089c14f81f3162d00be26984d113ea16242c3802f15f62c6a017c26909a6134414982cd08fe23c44fa84bb163e2274069847b11e212ec58f889d154a2a74390847f09a613444fa858904ca078c588802f03362c4c02288f1113a2a745c783b9006604840d74033962223c444e82a3052a069c10b8045113a1d341b88097023a00e412680ab01e623a4476882b145a00cc02e83eb153a0c34160831303c2077a017cb1709a6134414982cd13ea161c58881111646066c589802f163622c457e402f88f623c425d8b1f113a2a9454e82650e422c4410b8b17008a202c045847f09a613444fa857d0b12161c017851f0cd21ecc1528383154a0db44fe8b1b12f22a5c1a9823a8707217c4bc839104762d1a069c6d310222c445298a4d022200d4591882b01a6162426984d113ea2c4444084bb163e23c423d880b011622745528a9d0e4211fc2418265026a15f42c18587005e147c33487b3054a2c6c1b683830ab6158c11d8327152e2af402f40d381a62c4a134c1f3162e2e3c14f85f483e7119c0f988b083c72c7c528861d16bd066e14980a385e62c6a017cb11163e2d540c18185014600bc055819b105624cc019805d03be0c3413481e283e7119c2388ae303e50f7e02283de85db11fc17643e3895a2c7a0b3c01102cd0e2e48b8cf8810f021c58e43558a820e2a040c1fb01010c461888b0e860b0c1458d4249894a0922120c241161d0bce1aa82f287b302e459043d389ae2a8a1e1c445185d001e05981c48007000c003435b823616ec63d835a81bf05545884073963a11ec03f83c301be0fe40398b7c87872c7423d807f07e9021e043843907f10eee0208b18876f2c8426943a995c6317a1d2cb15101e1e9449d42a982aa20aa127c4d109a616241d541b1855209ac115412b825606c4017824e873b0afc58d437b860e0dea129c39d04a503ee07d82b687470ab41f84085851602121b9c54b06e50e661a782c0854f047437f882e845b0a9c116406580e60194215416782ce0f8a130cb1d076e09821cbc9b307ed0e4608e82b5008a1d543a6438b8a92152c2728b1886fb025432d436796420d9c05c437590de098a1b9cb11037600ec16942ed936611ec176436795c6306c58d405f92ca111c4b6805e863f2c840aa855d18910bd61ab883a830f061c5884275826e06c2040c00d0786020441a416f8e1a22ec69f8c97094218146708d6f0c2e05bc24382748593187432b42bf86a600c20d6c6b103590ace03e80e0806300c425d41b3921a115a0d6c867094501de16b807682470ab41744031806213442698d5281cb206c16040d594c61012028c0f3058100fe31b83a304a500c624d83c909a2134c4fa8b271836113c58f8b19113a035458786b11a9a06cc6858c1b161e1ac424d83c909a2134c4fa8b2704ca2c7c58c889d14a20bd422789a510ce26141598b1f130a219c06a8c1b0d6235341e4849b09a2134c4fa8471090611d458c8a51089e0994593846f134a16b455985910b8e00fc4c5860b1a720394167816d0ab207140918030807f2c7c4c2886701aa1ac46a68265163229444d2889d0832159c1a78841133e06b44e08051007d0ace5db82ed153a260c499898b0c1605ec58641b389a2134c4fa849b0ace2c541e582b3072207141638051009a0c7c18e87ee82770afc09d40d5879212ec58f84d309a20d4c06a8a511632126c61e40d589a613444fa84bb163e09942868993130226344cc8bb515c60d4c2b3849b187a2c9c58c834f113a035417a82ed0b5a149c58a8b1f130a2c6444e82f508322c3c43381b3198a09245f382c9066230d433c864685932c644d28a5108323452120c6cd176609020e0c90d0c49039e35887a510ce250a06ac1c1163103461e98f24808f0114023403180a2054c01880d101aa039a124c3290fdd06ce58f8a510d0619f468a893304921182072cb1f163229444d286b10ace34e44cf816d03ea0a7c14a860b10560c5c15f82c90d0606cc2aa8cc501ca0cc2159c3c909762c7c58c8a51134a099446685cf079627940e28c2305da0b344cc88c913c209342fc863c835f308c17640e78132039c11341ad963e261452886b106ce0cc4194890117ce345461a867b12660b0437d8826807f26e44df84a509762c7c52884d304ca159c0e284b5059e01f418b8d15065206bc1d283a907760acc5db88270b5a2adc08e84a7007e06b219dcab709590c7e24b8b148623219c0fb4305809e0e6419842e59b46113216fca25177a2882155c095127509763448800847b16b42c841d798e22c8411e83d900c6)))) (q (q (ReplayFast.packedGroup 6 0x2c4459084d109a6192425d8b1f161e244c0b6809104ca10ac0b3820916320f4443387a5028e2c7c12f80ab00fa289c41a809505ae270404f414787a21f8c1558368828b2c7c49982f1015609a45e982a7034e05a2095cae3109e06b439e812a826f02d432840d38596034a092c137024a051c0a28b1d07522c6a0a3cb1b024a051458e848b03e604dc58785af02c22c840a38b1f13a2022414e88050afa0dea0a3c1f3026e2c8458781250682159c2d78161028d05160a281f3963604fc092cb1b024a2c7459083b102ff11ec1a981439a3e0302092c14516322c4458d8b21026e00bc58e83b508f60bcc2208b2081a303441fe83ad024904de09b817f146104de59083e916362c5409b87a5161e219c35889e1109e1e7439e8421163e2c84048817f163a26140a1417f826e0516590839c828714341da83b70f4504de58d8137163a2c8458883b505e611ec2204137963604dc09fcb7b162104de59083e9163604dc2e78b19134a108458f889d156e2c8458881550ace04fc1ab88c91196230419d83130cd224641bc83b504ed04fe09b8b19134a108458883c909362c842b38b1f1632227455b815506860d4c22080e7038a11ec19f8093147d04de58d8b0f162a13a42108b1f1632227455b8b21162205542b3813706ae232446588c107c504de5908567161e321458c89a508422c440aa835301cf2c7c58c889d156e230409b84e70731027e1d2809f0d9d021658e8b1100820212048c09103da039a09bc8c1028e099415440e781ce2c74590813396360ed41db84d10a29039e5878c8516422c6c2b38ab701ce108458c889d026e24cc1f9412b930a109a092cf251e4e034419e8a410da102460998b1901222c6c073cb2101930d040924091964202440a1813f028a2c4442786ff04a2195c0b9829d163502465908b1d01ce0ef40998b1900aa23d4064809081cf04cc0a28b11109e2c8458e8b1900aa2c6c2b38341076e099426883b5060a2c3c35880e708021a6c3d98ae3174602241e1857d072207fc09581f281cf2c545908b1b0ace0d041988c8501ce24cc41582ef06c616b41d383a1081e1024214414582662c640bf4133964210e40998137163504ce09983e8826f159c15f80dd1622143444e89a5028904ce17a843900aa2c6c0998b1b0872269444e8ab7121a1894499842e82670fb458d8b0f057e2c4406e842b0ace01540998ae3026e1dbc52d43ed88420afc58889a5113a2adc2e785670792134c1a983ec885f159c21083f386a60fca1f6c265085e077c0498933067e0c22099cb1b0ace01541da813307da10fa17ac439113a2adc58d8567057e0374588850d134a051413284bb05ea24cc1a981de85eb32145874145828a04fc17a8b7b10410bd65bd82f5118111061a980911a3d10fe58d83530936347c269835113e910e658e83bd16360d4c2b3847b00aa126c68f8351076e27d221bcab7113a293c4d2890d069e1894584442f838a0d740a9437d963e27541be41c3838624ca215c2c3054602d41008294880b126c1a985be836f31ac5364169963e0b04346840507c104de2e781b702d104b602a81370ee604b2092c1251641109e26e8aa719c510162ea83a686772c7c44e833a84a3050c09f8250824b159c09243f9982e0fe2200c0ad006d0fce13281de869b12ec263834d163d0b263e887d311a508365888a5107e62bcc16482c081c31c0c7508ea8810308340708081008a30fa1ffcb0f137e1ac4433840086870afc1798b10803f0d0c60b801f12c10ff67928a411e4d00de01b829287f3107457443f7962621a439a872e85670a7c15943f18d9e28ec25743eb8daa1b2a1e9cc1708390e9e2d68aa70b210e2624d801d063a0c32129cb1b063a0e220dbc1bb036e095a01fc03f074e18da01fc253007d0f0e58b86b10c0d0e3e2768c191a461ce41c78d2082cb350c0b243b99ce6154a1d9cda508990e7e35786ec86871abc44340b181622c7201bc343006d0b1e02a82c70d91037e16380950d9d037615f80de8103083421b80dc8027004c0404391858e0b0c4f0438b84ca0e2a1c7c1bf16250e2658d839f0fe50bf61e4859085bf22a416f41f7961e26fc0fb412380fa048a157c5b9055e11e417e4383855a193a1becb1f0dee0ac20b3c2930e9200d40b3436d873e094a12ecac304b9030e58c80410a9211fc1a480c284232a941088b1e806300c4443412b962604ac58a42a9963e226451582a886cf0d7436b40bd817a031421742a985522c7a045cb1d0bf60e5c045431580fe20d20fbcb0f10e207da189cb1f13620f8a176c2ed163d0c361d883d285bf24cc16f42ed823a0ecc5f28826836b013c0dd81b483932c3c344886703c226fc0e48cd485772c544338689153d0aa640f8bb9104d0a762b3838884d3152c17782f11631095e24d846a84232c4408d844083e72c7426b82608353190436481570581062658882ad03120c541b84085810a20ca0cac1a9032a1982058ca9d0bf6259c1604037816200dc0b341e383da184a0f0cb0f0d1226fc43386b10d95077e40f8bb70a960aa458841af9622055412b41a785c60a2206cc55d0aca2cb2045c847011603620cdc29d189d04965908545057e2c42083c49b0cbd034e24e85ec80bb173c32f40318e1a0f0a002c125000a1e34587402f8172066c02e84bb163e2274552857d0b12) (q (ReplayFast.packedGroup 6 0x2b844df8b1f0382243412f8b1310d2269c50e8c8b0c5e13241188433128e1f44158826481cf019458b80770f6628c203bc4bb01b6019458b8b1f00162c4c5878b1b00ee147c0a089b10c16173c55b889d04be269443486b113f22c441a9849b09a60f2413284d1026a19dc4fa8d1f09060574570898d132607f44698a9d143a0a844d587450e8627341d780e71a2a158c0b4416b961e16141528d1505820ca4193862d084a25b404a83ad0d9d05a602f832682bb2c7c55b889d026a2c5c28f89b10c16097c4d286b110d2187c483884311fe0c6c0d38935133e1fa44e083ee82830ed458d817e825722bc070c1ab11ca082c07040f99622075423e40e39b062c545f984ab11f604a40be40e182d6038a06dcb2101272c64036cb1b09a2134c33b401f95d23a8400f406596422c6c2348b1d040e01942108b1f156e12440e7406596422c6c0f9850d19622c64234820708422c7c4d88b1d09222adc05a83530792347c24284830126057c0928b13054628241d7849b0e362c3c032851f04be1414358840d04ca04d406d820716362c842348421016a0d4c1e48d1f08ea120c658850d02be0ebc151849b012604942e78201093e05a414a80f905fa09140368a3e81b732140738a1f0ac6346418d8d150b0a115419482c100be18b40a083f080cb081c58d8b2108d22c742108b1f016a0d4c1e48d1f090a32c458c850d0126057c0928b130546282438d85e111020a3459a80e104ca04ac2c082cd006a2c8c02a815d00ca26444c389950636039c163837d143e0662032cb1b164211a458e8207084232c458c8697163e14341e4809302be049458980b50546282424d871b06a607c406d854b00ca024417f837082bb2c8458d850d19622c64234820708422c7c4d88b1d09222adc34b809302be049458980b5054628241ed815c83e72c84103815f163611a458e849b06a6024c05a826515420f2411d824e81272c8405a812516262c540ff8201040e0a8c0af8295161e0af41628b1b06a610841d78b1f0a3e349458c8469163a143424d83c90b9e09944d880f918ea00bc17e806d15460c241948093064610ea07ccb1d06962c7c55b8b191626147c0f386b1121a26940e081f30c162734073862b143e2d9c07c420796422c442778b1d1a4a2c6425d869683ff194c5908177162a07e61e581c4803f11740828412800b34d46758031000a007a0f9c9a705a2147c26883aa82bb2c643058b1d134a2c440af82a316260b3401a835904ca161418d815d12fa0b0402a854b050a13220f8cb19163a227455b888d0842201a0e7c42104ca0f820e0cab7134a22740e040e1962a049449e40c99912038406441bf953a321a0dbc3290efd06b653e8a051d6a3adc5728ea912de25841fc8bf281cb361458a860301750126072841f0359002646d81290011011e0248046835b0ee446c40e58772235a042c1ad0109007e00f80e4806700cc58b41ad80fe0e3a0d3cb1d156e11620bec1d30c7101fe03f84b081cb2c4c69b81bf039d00267318e65173600240be80e5165d05a65e582991659059e40c833482cb35bc59681cb18ca123a010c019162a00841258b5d048d02ae2b280aa82c3097458a41478656051c674415183de07b4602401b99d212cc47d801b0faa29da093c5df024e2c720a3cd6f11f6006c09487d503a60f4a0a2c2e50ed60eca042c145028e06dc1a38084828f29b40a2cd831b1a2c5453b825513d504fe1818b62826f02d40f88293077e01e2095c4d109a62c5c3248206824b002c58b8b21024a13442698649051d049600581f5162d037634c88ae8017002c069cb1f084101fe1968a9500fd03267578ec28177144445f40ad84ca0d32055c5d101a500fe1b6803e814b008c1c4400980120294482881502fa191a042c085073d027e2a382ae812305cc16a40858b8a13b2005c00b164101fe0b28c968017002c03b84bb04ca2c6c15f8b1109222adc1a9856701ba01fc460824d0dee2c3c1a580c90a1a182c21b407f80ee2c6c15f8b1116f62c6203bc4d109a62c741de8214806f015400640338d62219c4f0400d961e1ac4188400b96420fa4006800b163a2aac1328b21024a05b448b825909a613442c48b150586192414f829480172c8409280330016108458f800d164204940b68b0f02560ce458a4033963602d4202400b9642049404f8b2109762c7c006858909a2134c2c3857d162204940b6864902a20a8c58a838b00161524042400b801a1ecc0928b2109a2134c324858902a22c54587886709762c7c5538ce3125a3214560816d05460a5404885870afa244c1328b1904be2c6c0b38079001601fc0198077028a025406f84270c1627044dc8619074a055c5238724801b003458a85cf024a08041618b2102da134426980bb05fa087c14a400d9642049404f800d01562c3c35888671636049459084d109a6192425d8b1f0dfe213c0b6809104ca0afc14e8b7b006e2c7405683d104120c5403f8c85012a1b3c16c85ad074e105413040ab9636003458c8b210976049434b8469163900365908125001a027e09b8b1a801b003458d813e801b2c3c4338b11163202ac58d8b2109762c7c55b8b1d076a2ee42d6812509a2134c324825f122605b404882650856059c642800d0412002c0fc83a700ee025406f84151382027c51483a1148e0f02055cb1b024a) (ReplayFast.packedGroup 6 0x2d54050893a80e700dc58e8125011211ec06b85ab055a135c04c8588807b0ab40aa811b0a8200f414d882e80a30ab40aa81cd01f500de5878005122e1efc5718033001a0ab40aa821101da2fea006cb19005d000e0858051162a078405c8125000601cc2488051162a263401b899913020554268811909a607144fa82cf024609e44608811161e003409880f8806f014458a835f006e054a039c2ad163a022423d83bd0aea03bc039802d89a201d2001c02d00a22c5409282ad00f60f344868925130e248458e808908f62c3c0f0800d01de15d458e8005070a175403981ef02a2000c35d4073963a16ac04482ad038a0264057807280f722c404981e7163601440168b0f137e0bcc03d88cb071a03e203dc99f134a2c7404483bd0b560e1420b8bfe805b01ec09282ad09762c7c5ed84d30afa00bc58e847b077a0fd42c484d1013227d4016407b8216014458a8ac10f7e2c3c15d86b110ce05840e489bf034a0ffc58c854906922b8c00284c70d7603b404882de80a301440f6406588aa0eec045405180a22c3a02ccbdb01b5014658d82f300b20194028405982162c6c17980590ace0d4c09282ad02aa2dec58c89d117b608ac318822717da047403880af07aa0da44608239046613940da8b1d08f6315a038cb1b05e60712032c5ad0d6226fc2b382f306a6055425d85ab163a243424882bf00ca036c0d784d31182269402383d5105609940e28395015e0da4499809511660d9436640658ace0d4c0aa811d11821dc202cc125055a015e0e2807d07ae02bc1b4822b01f9014658f83cb0435011e2d685ab1306071c22a404583ca0142020cb150e3621c433e87fc807b04fc58e40399d162c7453e8127035900ae022804110d90016590806503ea0a7c05a8071098e349458c81f5000a02d40158b1102be04e458d849f06a60ebc1e4849b01ce31d2015cb1b0a1a0f241328b1b079e2c6c65884bb000a2c6c1a9807f06fd001625d8b1f16360d4c1b581f5016a2c3c58a826509a2134c1e4849b15fa32c424a8b19005e0404589871b00562c5426884d302022c4c38d8b1b19622c64017846907922bf424d826509762c7c1a9807f06d607d45878005061e29443af8cd7130a0c6c09d8d1505f206da002cb1b19622c641e48afd09762c7c26884d302022c4c58786b11c7232dc6a180651ade0cdc45e865d0f120b746c18a5f1a6a00bc2348e8b162a188c78c8f0906a6393c03f8ca7016a2c44691815f000a33ac1d98ac50e0e051c01c804d16462e343958055083a1c040fb8ae91d42007c0708ea917e60c9447d812903a60dd201cc06509a2134c0808b131c9e35bc6c18cb70cba297c69a8d2319d62c6c2348e8b1622350c19b8789194e00141d98cb11c721c1c0a388bd05ba2b1458c83c909762c7c1a9815f075e02d40cd81f501ce00bc68f8483092a126c13286231e323c2403f81c5026e00f428c807b18ea077407881cb007205bc1318371030e2ba4192803b022a0124064872b14ba0374070403d879202d41b4809500fa0b3c58d8cb116322bf425d8b1f16260d4c0af83af03362c3c3588d1f0906121424a846909362c5403f836b03ea23044158105008e2c7c58c889d03ea0a7c05a898b130e02044be803d0b5a1b8c17e40478ed201543f7832908460c8c20581170b2100ae3298d1b09b205dc0b98523171e2c4409b82cf06d229443af8cd705f61dfc3f7802b0f0e1e0c02a80570212016453280f7008e0acc01e80f519021b7c05b87d682772c7c58a89850d6203fc5998ad30baa08f46434117913a16b40e18394820b2c3c58985050d622c7c58c889d0c5e02743a18d191196132436789871372298c4be8231016d04060fa83c9163632c458c80e706a602d468f8483092a126c14f89a102da31b42b382bf02762c44129853b037a0bcc09b818881f32c5456481010501038e5e889d101c5037e587867d07d501fe58d80f91622037c085849100fe10f207cc0df00fe26841ce40df87920194107407f962605041878b1102162c3c082811700fe320426a8b1d09220a7c05a8d131632055c0a48b910ca61d0441b81f5072618b41b583c901ce0f1203fcb0f028201945898b910ca620dc1c9862d01be02d41b58a3b07920da4364826d1d4212946b78cb71a860cdc6538105022e1e3403f8789066634d41398301028a22f4244830f1a4605bc352810b1622236c269835d08420d141b38b1b1c9e2c9c2388f09163238e44c58407075e25445748b1d1d16120c173845d069e3c64311804917e6152c4608ea9005e071403d80e1006a03e20a0cb0f06d60ddc5878b130c5a0dac2648b1b1a360f741e4839b02be2c3c589862d06d61324507814b0f2e056408583c681cf0c5c01740a184b6059c58a406f96261e1445984c880d70284035806f1659038e58c8b1f154a294411f404b86be05c40254033962e2b8c01940bb817622f43828d6f066d002e590800b021501de57480e2801712ec03b8b1500ca2c5c0058b130e36050458e8ab701b6068203bcb210976019458b800b01b62c4c58d807701ce05740a085cf163e2adc44e8b1704be1ec43d78b0f0d6221a41e4849b04ca04d41f0816b15c226344c98a0105922874158416b956e22744d28b1704be182c58786b110d2187c18d899f140207f44e0816a82bb1ebc3d8860b161e1ac44d281b31062))) (q (q (ReplayFast.packedGroup 6 0x58c0fc800102c6071425d8b1f00062c4c05c801f00422c6c24d871b000e2c74248800102e6001443288b10ec21ffc1108b0f0a0a31cc3de87bb1976056c00a80af0cee347c58c848d0c1a09942918031013a22dc3178a69020a261c4dc8a630992293405b821901622cba018cb0f16261c6c57b827d0b0a0c8c19482490efe015410c86cf1876117a004cd831a6a0f9432e87890932297c64d86730e0e006c13d8a7d01c20024754401f800205cc01080050425002669a8ceb1626021403b40018792008405c800316262c6c38d800109be00cc58d849b079202e40038b1d005600146d7800b1ade000c69a83e5196e19743c48c9b1626393c71c8707098e3c640008d8314be1264562802116361c6c58783c90172134426984bb0a2a27d458f8f091d16125468f86230036120c1d780090baa17042c085c70aee1b8c39987ff1666072c07881b10f7609ac53b808300fa184c57481c5194e045402482cd009a00c422d8a5d134e0cbc5f98699003e04aa004c0b900062c4c58d84bb163e0ebc1e484d309a227d468f8483092214541328b0f00421414000871b09361ac443282ad000a00dc00580051b5e35bc0018d3507ca32dc32e878919362c4c7278e390e0e00046c18a5f16360f2426984d10a2a3a2c00d84bb163e12442638623017227d468f8f0904ca269458780210a0a3c6424c8ac50e36126c3588865055a00d402680a91646261c4df898b13723a842de803b0a960bac0a685ad15661cac5c6859114fa038453b81ef1d522ba449d800917e500ee02a89bf1056287c1c0810900d2025c0eb809b056d00de03a81c50b220b3c03e85ad026a00dc2d68b1f161e1ac42a58a4f00b607a458686cb022e320449d860d010100de4158a1f0ac622dc01b898d130e07a457b8455149a05a41914037800a2c3c358826f0b5a12ec58f89a50a0a2c6c38d849b07922194586827d13262b6c0238455015a017c0ed4033963200ae23f8142800f0f243e78181000d00060018b1316362c3c35883c90042219400580b90b9e0f2c25d8001163e2794248803307960f2405c802a80672c6401789a50a72134c13284d1038a14144fa803501522c8c68f8987131601543908a9d031e0bac10b86cf03062934514885e804302e458a83cb07922c6c019800b1636000401780031626008458d849b162a002c58785cf03da12ec58f83c907960ab405c85390b22134c58e826509a207142d685a30922269409a89f50cee013459183af1a3e015432d8987137e262c4e085fb16920bac32788c1149a01742b1805e80672c64015c47f004b347c003400187922c740bc8cbd00021452010cb1502c607e200cc1ed055a16ac2ba805680272c4c06a83f6801b11fc006400381720ab4038807d015e0ba403883cb162a2c3c43386b1079202bc1b480950026034c0aa8b19134a000c586898b069e00aa001cb1904ca049403883cb162a2c3c43386b1079202bc1b4809504060b3c00980d3000a05540018999131618342068b1b0d7624ec2b3808d034a230423b400380e20f240578021003204940388b0f079202bc1b48095079612540fd8317040601f40698013055a120c00185ad0b22129c11585c7023a0fec1ce8b1902aa0094015c8c104f100962ea82650056061433680bf0a76146449980a100d6010413a87fe8007120c2288013163226941328125000601c41e58b1500322c3c43386b1079202bc24a81fb062e01e4101807d004a034c24882ad02aa0c2c0198019004a2c641328013024a01c4101830b134a0f2c58a8b0f10ce1ac41e480af06d2025424a81fb062e01f40698491055a05542ea85770b8e129c11583fb023a32fc079885f0a9602845168933063e06143ff8a9d00d6010c0968987035100ce01981b901b223040ef897d1266261c06f8080806709941568155006605542a588c100a202f40eb403380560b4a012c019079202e40c08007079208d2010cd1f1635004e58e81250112006423d80d7086a0f242d58087197a009408a82b700420e1420484150066118c009835c8067049465e8b2713ea1342012cb1d004a049458e8cbd055a16ac253835d01120e8c23d80d708122c9c059802c804b15d41c240218166012a00cc10b024a009458a81ed00320e0c02c4019804a2c5400c8b1d006616b40f685cf004212444e88037004a2c5400183c900322c7448b85cf006616b400e80c308aa110c0838b1a806f0adc1ce8289055a055401b403380322c7448b8003004a2c5405183cb0792042c2488aa5097600cc08e8115021e0a4c0f6803b01860c6422a8443032500ee58e8aa513a2217c5168355122e2c5409282ad09f20b6c01d8045163500ce09282ad03c62dac02c82268033006400183c9004a2c5409280a307960ab4044809f08f602ac1ec8b1b0936029401e804f0c6e00cc0668321061a045411285aa807b2c6c2b381250b360d4401f80cd06c100ce117864f021e135c1868293014e2d3200cc003004a2c5409282ad01120d6c58f89d102aa12445528033007a00640dd8b1b057e00da01ec125004a2c54001803d022a076201ec5cf04ae2c6a01bc37300a100ce0528b1a804b2c3c1e48125006e05e41838b1d08f600143df8033007a022406b828b0b56021c06280510a9601cc01d82ad02aa062c1768b1f10ce0b6c0518933145619f42c484d1004a) (ReplayFast.packedGroup 6 0x44c68f8b1d1d16121400f8d3517060bdc52f8c9b0ce6099425d8b1f1e121d7c4c28a51113a393c03787070c42006c380801d00122664306801880132c5458b898506362e7c5c18d350e6a1ce471c88651b0636bc369874f186217fc00487bd186a032400a401d962e00045888735000e2c6438d886509921df43bf8055143e0ca41988323186a11b40868031133200ba001c50d06a6001458b8003003e2c7401681c48007042c25d8b0f162a01b40e28b190a1a00045888cd70e36001458b87350052126c1a983c910ca0b3c0fd802d025e257c58e811f0836000c17d400b9636002c2864013800a2c5c17188fb00260f244888b1b06a6143418e849b0002131c588808f003e2c4c39a802b00262c6c28680011622001458b808f003e2c4c39a849b063a0d4c1e482e30046007401384bb004207e426983cb00ba2c7c2d680b303d60d141328b0f0886032c68f8b190ebe283c1c38455090a22741608055130e0652015cb151b06219438d877f15e61e1425d802b1b5e002c6b78d21173e0cdc5888b830f12326c24c8a5f0d6a29dc3528ea11c7206746d7800b1ade2c446908b9f1706297c35a8a77066e1e2464d8e390cca2c644d28b171626219439a8b1f1e12261444e8a511c9e1064574810d06360dbc07580ff119200540cb401396361434047890d00022c441718005162e0f2400f8b1b16260d4c24d82970e6a00cc0fc84bb09a600841e580b3163e16b41a28d1f0e422c644ae895712b608340098b0e806700045888005162e023c00f8b13006a2c5434385ef006500d6047890d00022c440028b17143e007c589873516360d4c24d803509360d4c0028b1716261cd41e481f90976134c01083cb01662c7c2d6834504ca347c3908b190ebe04841cb889d099a07ac0374035962a1a1c38d88650c1e01545ca8033827a042a004cd6f0bfa0022018c2b5055a1f34588402f8c8e0a0a016c3d700060602013c3b500060ae2012c0bb01c9005600180148043000c293400d8a72000e5908b0f001a2c5400188670f7e0fa457180050033001c000891e801b2c6c2868021097600045888005162e042c00c8aa517a2274423f848d08f6199c0068b190616038c405893702f62944459836513160902010cb1d08f6006600c8b1a803f0004588839c80330d4c1e483cb0049005658988951e32257c3118bf10e36218c75083291d521dfc07080ce801b11fc23d826680132ba40634007800a009a000c00100072c5c00240019636042c25d84d301822c3c000809501720f2424d87cf1a3e0da41a28b1d002a000c344800d05c1000e00a800903de2c641e4849b01721f3c58e80e70922347c241848d000202541b48495031a0ab4002800316262c3c43486b1000e07141668163006a2c8c11b895f00aa0ebc14380b900062c4c1e48001012a126c46383af09062c7400481ef161e21a4358898b1372270410280b916320f24000809509360ebc58e84910906123400481ef00160ab40038066802b00240f78b190792126c05c87cf163a039c2488d1f090612340008095031a0ab40018b13161e21a435880070b5a011c390801512a60b340b18035164608dc02a895f075e090c4c581e9042e063c4608185012e15dc2b1827f06110056000809506d20712004cf090012000c58980b90002001c587800b055a05cc00a8cb71a6a1cd46918ceb000a0ebc3a1874109a2134c4fa84070c463c646d7865d0b3235bc3c48c9b093202541e4849b0a2a19dc24a8d1f06d22c747458b191c72120c0e2802f1a2a2984339804d1c9e0ca4750842d0e0e109403085d50b0215dc4fb85cf0b8e1b8c0ee8695186e360c0b2826b060217f40298147151e08b401c85bd1d52045422d80e0802b134426989f5059e05ec34181c5162a01341e485150cee347c2e7817516322794394400989a2134c4fa800500062c4c5878869000e000405c8875001205ec3418b15079219dc68f852708e62c62004c00316262c3c43480050d621b044cc8ae115b626344c0876309a2134c4fa800b000e000404a80b90792145433b8369163a2c6408881c509220b3459180550d92190426482230ea6053c254885b0cea09c420183df1306190c4088aaf148e068a003c00700062c4c5878869000206444c98995079a0014005821c800f000c589800103220f3404a80b901d2002c00382d10f762c5425d8b1f1636006458e890d092213442e781f9093627d421289e502c62c8c0e883811181001e0018b13000202540c880e9001607bc05c8103000202541e682cd09a2134c0e289f506d1000600080b9000e134408882cf131a000c589809d09762c7c58d840712be008438d8f1910ca22c43b480550d962c3465b8b0f1976056c4fa836902c600b44cc8ae115b6260400f80051b5e07e428a849b0cee2c74248819f1c722c647458b1f01a2393c58d8f09001635bc2ea8ac915760f9c75082290a46063c004886f08622264523805a80131fbc6918411194e3ad400440079162007c25d8b1f000232ec0ad817300062c4c0108865055a001405c8c7303de1eec3de80070baa0a442c8826509a22c3c58e85ad13ea141458d84911576347c33b848d1632183400a8b19026a2c4c5878505163a2c7c432809d0c5e04144c386cf099229340d18064802b2bdc18d8585064624d402382eb1426293468440078002)) (q (ReplayFast.packedGroup 2 0x458c8485162207ac44e8a511aa21cd418d806f037d001e00185cf0792003458e800700c5000e0018b1d0265000e0018b1307d2001e0028b17003d000e58d806d1c722c6400584c71ade0f240028b17162a21946c180131b5e0d4c286849b0002001c5888d210e6a2e7c012850300060b3400780110166) (ReplayFast.packedGroup 1 0x19642000c0028b170792134c2e784bb001a00840fc8b1f04ca134458e85ad059a0d7c059800716262c6c57e86771a3e))))))
private def done : ReplayFast.Store4 × Nat := ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem outputs_ok : [ReplayFast.get4 done.1 11, ReplayFast.get4 done.1 0] = [0x48000004000000000001000000004080004088000000020000060000000, 0x48000004000000000001000000004080008088000000020000060000000] := by rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem collect (f : Nat → Bool) (c : Claims f s0) : ∀ m ∈ [0x48000004000000000001000000004080004088000000020000060000000, 0x48000004000000000001000000004080008088000000020000060000000], Replay.Sat f m := by
  have hs := ReplayFast.good4_fromStore2 (Replay.init c)
  have hg : ReplayFast.Good4 f done.1 := (ReplayFast.runProg_sound (st := (s0_4, ReplayFast.get4 s0_4 0)) 7 13 hs (hs 0) pr).1
  intro m hm
  rw [← outputs_ok] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact hg 11
  · exact hg 0
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch1 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 = (z 0).1) ↔ False) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x48000004000000000001000000004080004088000000020000060000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x48000004000000000001000000004080004088000000020000060000000 (by simp)
  refine peel_all [29, 30, 53, 87, 91, 98, 115, 122, 156, 206, 231, 234] 0x48000004000000000001000000004080004088000000020000060000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 15 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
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
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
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

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch2 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 = (z 0).1) ↔ True) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x48000004000000000001000000004080008088000000020000060000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x48000004000000000001000000004080008088000000020000060000000 (by simp)
  refine peel_all [29, 30, 53, 87, 91, 99, 115, 122, 156, 206, 231, 234] 0x48000004000000000001000000004080008088000000020000060000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 15 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 49 ≠ false
    have hv : Q7.OrbitH7.ext p d 49 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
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
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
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

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10
  by_cases e0 : ∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 = (z 0).1
  · exact collectiveBranch2 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 (by simp only [e0, iff_true, iff_false])
  · exact collectiveBranch1 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 (by simp only [e0, iff_true, iff_false])
