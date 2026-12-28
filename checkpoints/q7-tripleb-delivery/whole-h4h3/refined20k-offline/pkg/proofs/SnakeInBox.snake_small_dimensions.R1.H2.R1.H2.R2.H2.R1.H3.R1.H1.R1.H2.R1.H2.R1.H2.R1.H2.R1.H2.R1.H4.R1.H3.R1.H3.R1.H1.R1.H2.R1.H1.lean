import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x12622c41803) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x105e04406)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xd259d338)) (leaf 0x17a2b45588d)) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x13ae6e280)) (leaf 0x1ee39c63867)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xb2d5e2ba)) (leaf 0x1b627c4d88b)) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x11e635270)) (leaf 0x1b235c63857))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xeb5cf252)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x1021c436851) (leaf 0x153ea028e)) (leaf 0x1ea3946a8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1ea3545a895)) (.fork (leaf 0x16224446889) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x11161b268)) (leaf 0x1a233448851))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xdfdb824c)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x146685508)) (leaf 0x1e23b4728cd)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0xc357f2fc)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x12de54278)) (leaf 0x3e86f0dc1b63486505a))) (.fork (.fork (.fork (leaf 0x102139) (leaf 0xfadee25c)) (leaf 0x1fa2f45d8b5)) (.fork (.fork (leaf 0xee1cc33857) (leaf 0x161ebc296)) (leaf 0x4f01e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(prev h 24 4 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(prev h 9 6 (by decide))⟩,(up h 86 [85, 94, 70] (by decide))⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 39 5 (by decide))⟩,(up h 115 [123, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(prev h 0 6 (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 31 4 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 16 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 56 [54, 64, 40] (by decide)),(inc h 46 6 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 27 6 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(inc h 13 5 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(prev h 42 7 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(prev h 5 4 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 35 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩,⟨⟨⟨(bitC h 27 0 0 (by decide)),(inc h 21 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨⟨(up h 59 [57, 51, 43] (by decide)),(inc h 50 6 (by decide))⟩,(filled h 14 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0xde19c27847)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x154878))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x10c611266)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xd9dac248)) (leaf 0x15e2ac4782f)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x14167b284)) (leaf 0x1d239464869)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0xbbd702de)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x125e44274)) (leaf 0x1c23646b8c9))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x12c828)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x14a864)) (leaf 0x1ee39c6b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x17a2ec5a8b3)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0xb613c25843) (leaf 0x116e2626c)) (leaf 0x1e636c698c3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1288a0)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0x14ce9228a)) (leaf 0x1ee3d479873)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xcad8e240)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0xf21642b855) (leaf 0x134e6227c)) (leaf 0x1ea3b4728a5))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1005f93f0)) (leaf 0x17e2dc5783f)) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0x168eca592)) (leaf 0x11620c05803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 26 3 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(inc h 11 7 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 41 4 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(prev h 3 3 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 33 5 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 29 3 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(inc h 44 6 (by decide))⟩,(up h 121 [122, 123, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(inc h 7 5 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 37 7 (by decide))⟩,(up h 114 [118, 122, 82] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 22 7 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(prev h 52 6 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0xf61ac1d82b)) (.fork (leaf 0x19224444809) (leaf 0x152874))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x10960b414)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xd5da4346)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x13de74282)) (leaf 0x1e23a4738e5)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0xb6d66234)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x12263d272)) (leaf 0x1be35c4b857))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xeedd63aa)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0x157ea8290)) (leaf 0x1fe3dc798e7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x17e2dc578a7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x2bf))) (.fork (.fork (leaf 0xd212423809) (leaf 0x113e2043e)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xe2dbe37a)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x14968b514)) (leaf 0x1de3ac738af)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0xc758723e)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x13e84c)) (leaf 0x1ba3546685d))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x12f82e)) (leaf 0x17e2ec5b8af)) (.fork (.fork (leaf 0x1021e434859) (leaf 0x164ec2582)) (leaf 0x73066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(prev h 25 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(prev h 10 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 40 4 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(inc h 1 7 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 32 5 (by decide))⟩,(up h 107 [111, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(prev h 17 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(inc h 47 7 (by decide))⟩,(up h 123 [121, 127, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 28 4 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(prev h 14 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(prev h 43 6 (by decide))⟩,(up h 119 [117, 115, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(inc h 6 5 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨⟨(up h 60 [64, 52, 44] (by decide)),(prev h 51 5 (by decide))⟩,(filled h 50 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0xee1cc33863)) (.fork (leaf 0x15e27c4888f) (leaf 0x185703604))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x10e615428)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xdcdb224a)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x144681286)) (leaf 0x3e8770ec1d63885506a)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0xbfd782ee)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xea1742a845) (leaf 0x129e4c276)) (leaf 0x1b634c6589b))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x12d8aa)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0x1ea1d439855) (leaf 0x15eeb6294)) (leaf 0x2023fc78881))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1da3ac668cb)) (leaf 0x1722644b889)) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x11a62d26e)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0xe7dc8250)) (leaf 0x1ea2e45a8a5)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x14fe9828c)) (leaf 0x3e87b0f41e638869072)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xced96242)) (leaf 0x1d62bc558a3)) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x137e6827e)) (leaf 0x1ee3bc748e7))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1035ff260)) (leaf 0x1ca324628c3)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14f86e)) (leaf 0x7a0b40e80d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(prev h 26 7 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(inc h 12 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 42 3 (by decide))⟩,(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(prev h 4 4 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(inc h 34 6 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 58 [57, 42, 122] (by decide)),(inc h 49 7 (by decide))⟩,(up h 128 [127, 120, 64] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 76 [75, 68, 92] (by decide))⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 30 3 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(inc h 15 7 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 45 5 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(inc h 8 6 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 38 6 (by decide))⟩,(up h 115 [116, 119, 123] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 23 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 54 0 (by decide))⟩,(cycle h [6, 14, 22, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x15a29416825)) (.fork (leaf 0x18624c41803) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x132834)) (leaf 0x1ae31c61847))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xd45a1246)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x13be704de)) (leaf 0x3d8740e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0xb4d62234)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x139842)) (leaf 0x1ee37c6b8c7))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xed5d3254)) (leaf 0x1ee2dc4b837)) (.fork (.fork (leaf 0xea1cc31833) (leaf 0x155ea4290)) (leaf 0x1f23dc798b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1a22c448889) (leaf 0x2b7))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x13583a)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x12781e)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x148689288)) (leaf 0x1fa3b4668ad)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x11f80e)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0x12fe5827a)) (leaf 0x1ba36c6a8cd))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xfbdf03de)) (leaf 0x17a2d45683d)) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x14c868)) (leaf 0x5d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(inc h 10 3 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 39 7 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(inc h 1 3 (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 107 [111, 99, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(inc h 17 4 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨⟨(up h 57 [58, 49, 25] (by decide)),(inc h 47 3 (by decide))⟩,(up h 123 [124, 121, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 43 4 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(inc h 36 4 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(prev h 21 5 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 51 0 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0xea1cc2a853)) (.fork (leaf 0x19a2b44888d) (leaf 0x15587a))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x10d613424)) (leaf 0x1ba3346288d))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xdbdb024a)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x14267d4f8)) (leaf 0x3e8770eb1c43285506a)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0xbdd742e6)) (leaf 0x1c22844f821)) (.fork (.fork (leaf 0xea1642a845) (leaf 0x13b8c6)) (leaf 0x1b23544c859))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0xf4de2258)) (leaf 0x17a2ec4d83b)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x15deb4294)) (leaf 0x3f47d0f41d83705e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1da394668c5)) (leaf 0x1ae2dc4f897)) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x11862926c)) (leaf 0x1ea3646a895))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xe6dc6250)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x1468dc)) (leaf 0x3e87b0f31c434859072)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x121892)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xf21642b849) (leaf 0x136e6627e)) (leaf 0x3b0740e51c431052064))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1025fd260)) (leaf 0x2023045e8a1)) (.fork (.fork (leaf 0xf61ac2d83b) (leaf 0x14e8ec)) (leaf 0x12222408809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(prev h 26 5 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(inc h 12 4 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 41 6 (by decide))⟩,(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(prev h 3 7 (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(inc h 19 5 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 49 5 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 75 [79, 91, 107] (by decide))⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 29 6 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 15 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 45 1 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 38 4 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 23 4 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩,⟨⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 53 1 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0xf61cc1d833)) (.fork (leaf 0x11e23445883) (leaf 0x153876))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x10a60d418)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xd7da8248)) (leaf 0x1de2c4578a7)) (.fork (.fork (leaf 0x10218428821) (leaf 0x13f677282)) (leaf 0x1d239c72869)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0xb8d6a236)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x13a8c4)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xf0dda256)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x1e61ec39833) (leaf 0x159eac556)) (leaf 0x1ee3cc6b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1da3ac568ab)) (leaf 0x1aa2d44a815)) (.fork (.fork (leaf 0xb214424809) (leaf 0x11562326a)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0xe3dc037e)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0xf61bc3582b) (leaf 0x14b68f28a)) (leaf 0x1fe3bc738af)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x120810)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x133e6027c)) (leaf 0x1be36c6b89f))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xff5f725e)) (leaf 0x17e2ec5783f)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x165ec4586)) (leaf 0x2402803004003004))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(prev h 25 6 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(inc h 11 3 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 40 7 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(inc h 2 4 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 18 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 57 [61, 25, 121] (by decide)),(prev h 48 4 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 74 [90, 106, 10] (by decide))⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 28 7 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(prev h 14 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 53 [55, 61, 21] (by decide)),(inc h 44 3 (by decide))⟩,(up h 119 [115, 127, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 37 5 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(inc h 22 5 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(prev h 51 7 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x2023f44087d)) (.fork (leaf 0x14224447889) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xce12423843) (leaf 0x110619268)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x12689c)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x145683504)) (leaf 0x1e23b4758cd)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x11e80c)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x12be50278)) (leaf 0x3e86e0db1a43284d05a))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0xf8dea25a)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0xf21dc39857) (leaf 0x160eba296)) (leaf 0x85))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xb0d5a2b2)) (leaf 0x1722844c889)) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x11c63126e)) (leaf 0x1be3646b8c7))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xe95cb252)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x1478de)) (leaf 0x1ea3cc728d5)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0xd0d9a244)) (leaf 0x1d62bc5582b)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x1408d0)) (leaf 0x1ee3a4738a7))) (.fork (.fork (.fork (leaf 0x17a1041e82d) (leaf 0x131832)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0x2022043f841) (leaf 0x1706d929e)) (leaf 0xbe15c0f817))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 27 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(prev h 42 5 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 35 3 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(inc h 20 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 59 [60, 57, 43] (by decide)),(inc h 50 4 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(prev h 0 2 (by decide))⟩,(up h 76 [80, 68, 92] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 30 7 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(inc h 16 3 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(inc h 9 3 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 115 [116, 123, 83] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 94] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(up h 64 [63, 32, 128] (by decide)),(inc h 54 7 (by decide))⟩,(cycle h [11, 15, 43, 47] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x13e26c0f81b)) (.fork (leaf 0x18622c41803) (leaf 0x151872))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x106e06262)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x123816)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x13b66f280)) (leaf 0x3d8770e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x11a804)) (leaf 0x1b627c4d81b)) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x11f637270)) (leaf 0x1b235c4b857))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x12a8a4)) (leaf 0x1ee2dc53897)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x148860)) (leaf 0x1f23dc798e7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1be35c4f897)) (.fork (leaf 0x16228448889) (leaf 0x2b3))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x111e1c268)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xe05b9370)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x1448d8)) (leaf 0x1da394668ad)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0xc4581300)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x13d8ca)) (leaf 0x1c23746d8d5))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0xfb5ef3dc)) (leaf 0x1822f45a8ad)) (.fork (.fork (leaf 0x1ee1dc39867) (leaf 0x1626bd296)) (leaf 0x5a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 24 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 39 6 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 77 [79, 109, 13] (by decide))⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 31 6 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 123 [124, 121, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 27 7 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(prev h 13 6 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(prev h 5 6 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(prev h 21 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨⟨(up h 59 [57, 51, 123] (by decide)),(inc h 50 7 (by decide))⟩,(filled h 25 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0xde1ac2784b)) (.fork (leaf 0x19a2444688b) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x9611421803) (leaf 0x10ce12422)) (leaf 0x1d636c6584b))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x12589a)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x141e7c284)) (leaf 0x1da3ac6586b)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xbcd722e2)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0xba1642a845) (leaf 0x126e46274)) (leaf 0x1f23646b859))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0xf3de0258)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x15d6b3294)) (leaf 0x2023e47b8e9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x17e2ec5b8b3)) (leaf 0x1ae27c4b893)) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x11762744c)) (leaf 0x1b235469895))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xe65c5250)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x14d693524)) (leaf 0x1ee3cc69873)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xcbd9031e)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x13f8ce)) (leaf 0x3d0760e51c431052064))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1308b0)) (leaf 0x17e2dc4f83f)) (.fork (.fork (leaf 0xf61cc3583b) (leaf 0x1696cb594)) (leaf 0x14620c11803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(prev h 26 4 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 41 5 (by decide))⟩,(up h 117 [118, 101, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(prev h 3 5 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 33 7 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(inc h 19 3 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 49 4 (by decide))⟩,(up h 124 [123, 128, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 75 [73, 79, 107] (by decide))⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 29 4 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 15 4 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(prev h 44 7 (by decide))⟩,(up h 121 [123, 105, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(prev h 7 7 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 38 1 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨⟨(up h 61 [57, 53, 29] (by decide)),(prev h 52 7 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1622bc1882f)) (.fork (leaf 0x19226444809) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x109e0c416)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x124818)) (leaf 0x17e2c4578a7)) (.fork (.fork (leaf 0x1021842e851) (leaf 0x13e675282)) (leaf 0x1d239c728c9)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0xb7d68236)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0xe615429843) (leaf 0x12363f272)) (leaf 0x3d86f0d81ae34863096))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x12b8a6)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x1e61ec39863) (leaf 0x1596ab292)) (leaf 0x1ee3cc738d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1622bc568ab)) (leaf 0x1aa2d44a893)) (.fork (.fork (leaf 0xb212422809) (leaf 0x114621440)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xe35bf37c)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0x149e8c516)) (leaf 0x1fe3bc758af)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0xc7d8830e)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x13365f27c)) (leaf 0x1c237c6d89f))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xfedf625e)) (leaf 0x17e2ec5789f)) (.fork (.fork (leaf 0xfa1ec3983b) (leaf 0x1656c3584)) (leaf 0x2102202402803004))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(prev h 25 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 40 5 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(inc h 2 2 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 32 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 57 [61, 49, 121] (by decide)),(inc h 48 3 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 74 [73, 90, 106] (by decide))⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 28 5 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(prev h 14 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(prev h 43 7 (by decide))⟩,(up h 119 [117, 127, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(prev h 6 6 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 37 4 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(inc h 22 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨⟨(up h 61 [62, 57, 29] (by decide)),(prev h 51 6 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x2023c440871)) (.fork (leaf 0x15e27c4780f) (leaf 0x1568fc))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x1348b8)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xdd5b324a)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x144e82502)) (leaf 0x3e8770ec1d6388650aa)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xc0d7a2f2)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xea15422815) (leaf 0x13c848)) (leaf 0x1b634c4d85b))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0xf7de825a)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x10a175) (leaf 0x14b866)) (leaf 0x2023fc60881))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1be36c6b8d3)) (leaf 0x1722644a889)) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x11b62f26e)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x129822)) (leaf 0x1ea2f45a8a5)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x150e9a28c)) (leaf 0x1f23d4798b5)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x122814)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1386694d0)) (leaf 0x1de3a473867))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x103e00260)) (leaf 0x1ca334628c3)) (.fork (.fork (leaf 0x2022043f879) (leaf 0x16f6d729e)) (leaf 0xba1540e815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(inc h 12 7 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 42 4 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(prev h 4 6 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(inc h 20 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(bitC h 57 0 4 (by decide)),(pinD h 50 0 (by decide))⟩,(up h 128 [127, 96, 64] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 76 [74, 68, 92] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 30 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 45 7 (by decide))⟩,(up h 122 [121, 124, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 38 7 (by decide))⟩,(up h 115 [116, 119, 51] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(inc h 23 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨⟨(up h 64 [63, 60, 128] (by decide)),(inc h 54 5 (by decide))⟩,(cycle h [10, 14, 42, 46] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x620bc1682b)) (.fork (leaf 0x13224444809) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x108e0a264)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xd55a3246)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x1418d2)) (leaf 0x3d8770e81ce38853066)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0xb5d64234)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x12163b272)) (leaf 0x1be35c63857))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xee5d5254)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x1e61ec3b873) (leaf 0x156ea6290)) (leaf 0x1f23dc738b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1da394568a5)) (.fork (leaf 0x1a625449883) (leaf 0x2bb))) (.fork (.fork (leaf 0xa212423809) (leaf 0x11361f26a)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xe25bd24e)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x148e8a288)) (leaf 0x1e23bc758af)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0xc658523e)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0xee15c23817) (leaf 0x130e5a27a)) (leaf 0x1fa3746d8cd))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xfcdf225c)) (leaf 0x1822fc5d89f)) (.fork (.fork (leaf 0x1ee1dc2b837) (leaf 0x1646c1298)) (leaf 0x6704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 25 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 10 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 40 1 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(inc h 1 5 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 32 3 (by decide))⟩,(up h 107 [111, 99, 43] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(inc h 17 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 57 [59, 61, 121] (by decide)),(inc h 47 5 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 28 3 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(inc h 14 3 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 43 5 (by decide))⟩,(up h 119 [120, 117, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(inc h 6 3 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(inc h 36 6 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(inc h 21 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨⟨(up h 59 [43, 27, 123] (by decide)),(inc h 51 4 (by decide))⟩,(filled h 38 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1b235c2c857)) (.fork (leaf 0x13e2444788b) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x10de14426)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xdc5b124a)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x142e7e4fa)) (leaf 0x3e8770ec1d63285506a)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x11d88a)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x128e4a276)) (leaf 0x1ba36c6989b))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xf5de4258)) (leaf 0x1762cc4d83b)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x15e6b5294)) (leaf 0x3fc7d0f61dc3785f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ee39c6b8c7)) (leaf 0x13225c4a889)) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x13783e)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0xe75c7250)) (leaf 0x17a2e45a895)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x14f69728c)) (leaf 0x3e87b0f41e634859072)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0xcdd94242)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x13766727e)) (leaf 0x3d0760e81ca38862064))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x102dfe260)) (leaf 0x388690ca18c31061842)) (.fork (.fork (leaf 0x1021f43a86d) (leaf 0x16c6d129c)) (leaf 0x15222414809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 26 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(inc h 12 5 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 41 7 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 34 4 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 19 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 49 6 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 76 [75, 74, 68] (by decide))⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(pinD h 30 0 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(inc h 15 6 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 45 4 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(inc h 8 4 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 38 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 23 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨⟨(up h 62 [64, 58, 54] (by decide)),(inc h 53 6 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x20230440841)) (.fork (leaf 0x15623445883) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x10813f) (leaf 0x133836)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0xd8daa248)) (leaf 0x1622bc4782f)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x1428d4)) (leaf 0x1e23a472869)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0xb9d6c236)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0xe615c29843) (leaf 0x125643274)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xf1ddc256)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x15aeae292)) (leaf 0x1fe3dc738b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1de3ac578ab)) (leaf 0x1ae2644b893)) (.fork (.fork (leaf 0xd216424809) (leaf 0x13683c)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0xe45c1380)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x14be9051e)) (leaf 0x2023c4768e9)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0xc9d8c240)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0xc21642b855) (leaf 0x13466127c)) (leaf 0x1fe37c6b89f))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xffdf825e)) (leaf 0x17e2dc5789f)) (.fork (.fork (leaf 0xfe1ec3983b) (leaf 0x1686c9590)) (leaf 0x3f07c0f01c030040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(pinD h 26 0 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(inc h 11 5 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(inc h 2 6 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 33 4 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(inc h 18 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 48 6 (by decide))⟩,(up h 123 [127, 115, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 75 [76, 73, 107] (by decide))⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(prev h 14 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(prev h 44 4 (by decide))⟩,(up h 120 [118, 116, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(inc h 7 3 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 37 6 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(inc h 22 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨⟨(up h 61 [63, 57, 29] (by decide)),(prev h 52 5 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1da3345688d)) (.fork (leaf 0x1a224447889) (leaf 0x1578fe))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x110e1a268)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xdf5b724c)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x145e84506)) (leaf 0x1da3ac728ad)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xc2d7e23c)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x12ce52278)) (leaf 0x3e86f0dc1b63484d05a))) (.fork (.fork (.fork (leaf 0x2702e03c0400720d81a018) (leaf 0x12e82c)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x1616bb296)) (leaf 0x87))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0xb1d5c2b6)) (leaf 0x1b627c4d893)) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1388c0)) (leaf 0x1be3646b897))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xea5cd252)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0x108a0f) (leaf 0x152e9e28e)) (leaf 0x1ea3cc6a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0xd1d9c244)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x13a66d280)) (leaf 0x1ee3bc73867))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x105603262)) (leaf 0x1ca354648c5)) (.fork (.fork (leaf 0x2022043c841) (leaf 0x1508f0)) (leaf 0xee15c1b817))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 27 5 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(inc h 13 4 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(prev h 42 6 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(inc h 5 3 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 35 5 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(low h 28 [27, 26, 32, 12, 60, 92] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(inc h 50 5 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(prev h 0 4 (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(inc h 16 5 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 46 4 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(inc h 9 5 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 39 4 (by decide))⟩,(up h 115 [119, 123, 51] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(inc h 24 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 55 1 (by decide))⟩,(cycle h [11, 27, 43, 59] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x14622c41803) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x106605262)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0xd2d9e33a)) (leaf 0x17a2b45288d)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x13ae6e4da)) (leaf 0x1ee39c53867)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0xb355f2bc)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0xe214427811) (leaf 0x11ee36270)) (leaf 0x1ee3646b857))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x12a824)) (leaf 0x1ee2e45b8a7)) (.fork (.fork (leaf 0x1021c434851) (leaf 0x1546a128e)) (leaf 0x1ea3945a875))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1a224446889) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x11161b434)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xe05b924c)) (leaf 0x1e22c457831)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x144858)) (leaf 0x1fa3b4728cd)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0xc3d802fe)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x13d84a)) (leaf 0x3e86f0dc1b63486509a))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0xfb5ef25c)) (leaf 0x17a2ec5a83d)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x161ebc576)) (leaf 0x5602c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 24 5 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(prev h 9 7 (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(prev h 39 5 (by decide))⟩,(up h 115 [123, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(prev h 0 7 (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 31 5 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩,⟨⟨(up h 56 [52, 64, 40] (by decide)),(inc h 46 7 (by decide))⟩,(up h 122 [114, 90, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 27 6 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 13 6 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(prev h 5 5 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 36 0 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(inc h 21 4 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(prev h 50 6 (by decide))⟩,(filled h 21 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0xee19c2b847)) (.fork (leaf 0x15a2444688b) (leaf 0x1548f8))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x10ce12266)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x12581a)) (leaf 0x1de2bc5582f)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x14167b4f4)) (leaf 0x1d239454869)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0xbc5712e0)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0xe616c29843) (leaf 0x126645274)) (leaf 0x1c23646b859))) (.fork (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x12c8a8)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x15ceb2294)) (leaf 0x1ee39c5b877))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ea3cc5a8b3)) (leaf 0x16e27c4b893)) (.fork (.fork (leaf 0xd613c25843) (leaf 0x11762726c)) (leaf 0x1e636c69893))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xe5dc4250)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x14d69328a)) (leaf 0x1ea3cc69873)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0xcb58f240)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x134e624c2)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x130830)) (leaf 0x1fe2fc5b89f)) (.fork (.fork (leaf 0xf61cc3585b) (leaf 0x1696cb29a)) (leaf 0x12620c09803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 26 4 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 41 4 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(prev h 3 4 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 33 6 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 49 3 (by decide))⟩,(up h 123 [115, 91, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 75 [73, 79, 91] (by decide))⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 29 4 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 15 3 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 44 7 (by decide))⟩,(up h 121 [122, 105, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(inc h 7 6 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 37 7 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨⟨(up h 61 [57, 53, 45] (by decide)),(inc h 52 7 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1622b41882d)) (.fork (leaf 0x15226444809) (leaf 0x1528f4))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x109e0c264)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xd65a5348)) (leaf 0x1de2c4578ab)) (.fork (.fork (leaf 0x10aa13) (leaf 0x13de744e6)) (leaf 0x1f23a4738e5)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x11b806)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x122e3e272)) (leaf 0x1ee35c63857))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x12b826)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0x1498e2)) (leaf 0x1fe3dc798b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x16a2644a893) (leaf 0x63e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x11462126a)) (leaf 0x1e6354698c3))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xe35bf24e)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xf61b43582b) (leaf 0x149e8c288)) (leaf 0x1de3ac7386f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0xc758730c)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x132e5e27c)) (leaf 0x1c237c6d8d7))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0xfe5f525e)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0xfa1ec3986b) (leaf 0x1656c3298)) (leaf 0x79072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 25 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(prev h 10 7 (by decide))⟩,(up h 87 [88, 85, 119] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(prev h 40 4 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 32 6 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 123 [121, 127, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(finish h)⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 28 5 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(inc h 14 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 53 [54, 61, 21] (by decide)),(inc h 43 7 (by decide))⟩,(up h 119 [117, 115, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(prev h 6 5 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 37 3 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(inc h 22 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(up h 61 [62, 57, 53] (by decide)),(inc h 51 6 (by decide))⟩,(filled h 56 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0xf61cc35863)) (.fork (leaf 0x15e27c4788b) (leaf 0x15687c))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x134838)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xdcdb2362)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x144e82286)) (leaf 0x3e8770ec1d63886506a)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0xc05792f0)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x12a64d276)) (leaf 0x1b634c6585b))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xf75e725a)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x15eeb656a)) (leaf 0x2023fc70881))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ba36c6a8d3)) (leaf 0x1422644a889)) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x11ae2e26e)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0xe7dc838e)) (leaf 0x17a2d452895)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x15069928c)) (leaf 0x3e87b0f41e6388690b2)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0xcf597242)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x137e684ce)) (leaf 0x1de3a4738a7))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1035ff3fc)) (leaf 0x1aa334628c3)) (.fork (.fork (leaf 0x2022043f87d) (leaf 0x14f8ee)) (leaf 0xbe13c0f80f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(prev h 12 6 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 42 4 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(prev h 4 5 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 34 7 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 20 3 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(prev h 49 7 (by decide))⟩,(up h 128 [127, 112, 64] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 76 [74, 80, 68] (by decide))⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 30 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(prev h 15 7 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 45 6 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(inc h 8 7 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 38 6 (by decide))⟩,(up h 115 [116, 119, 83] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(prev h 23 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨⟨(up h 64 [63, 62, 128] (by decide)),(pinD h 54 1 (by decide))⟩,(cycle h [7, 15, 39, 47] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0xde19c17827)) (.fork (leaf 0x18628c41803) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1328b4)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0xd4da2246)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x141852)) (leaf 0x3b8740e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0xb5563234)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0xae15429843) (leaf 0x1398c2)) (leaf 0x1be35c63897))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xeddd4254)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x1566a5290)) (leaf 0x1f23dc738d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17a2d4568a5)) (.fork (leaf 0x12e25449883) (leaf 0x2b9))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1358ba)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x12789e)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x102169) (leaf 0x148689510)) (leaf 0x1e23bc758e7)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x11f88e)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0xae14c23817) (leaf 0x13065927a)) (leaf 0x1fa3746d8d5))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0xfc5f13e0)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0x1ee1dc33857) (leaf 0x14c8e8)) (leaf 0x6604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(inc h 10 4 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 40 0 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(inc h 1 4 (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(inc h 17 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(inc h 47 4 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(bitC h 51 0 0 (by decide)),(prev h 43 4 (by decide))⟩,(up h 119 [120, 117, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 36 5 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(prev h 21 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 51 1 (by decide))⟩,(filled h 37 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0xee1cc2b853)) (.fork (leaf 0x19a2b44680d) (leaf 0x1558fa))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x10de14266)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xdbdb035e)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x142e7e284)) (leaf 0x3e8760eb1c43285506a)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x11d80a)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0xb215422815) (leaf 0x128649276)) (leaf 0x1be3746d8d3))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xf55e3258)) (leaf 0x17e2ec4d83b)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x15deb4566)) (leaf 0x2023fc7b8df))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ea3946a8c5)) (leaf 0x16e27c4b817)) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x118e2a26c)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xe6dc638a)) (leaf 0x17a2e45a8a5)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x14ee9628c)) (leaf 0x3e87a0f31c434859072)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xcd593242)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x136e664ca)) (leaf 0x3d0760e81ca38852064))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1025fd3f8)) (leaf 0x1a631461883)) (.fork (.fork (leaf 0x102a03) (leaf 0x16bed029c)) (leaf 0x1322240c809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 26 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(prev h 12 4 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 41 7 (by decide))⟩,(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 34 3 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(inc h 19 6 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 49 5 (by decide))⟩,(up h 127 [128, 123, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 75 [79, 91, 11] (by decide))⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 29 7 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(prev h 15 5 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(inc h 45 3 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 8 3 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 38 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(prev h 23 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨⟨(conC h 0 (by decide)),(inc h 53 5 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1722dc1c837)) (.fork (leaf 0x13623445883) (leaf 0x1538f6))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x10ae0e41a)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0xd85a9248)) (leaf 0x1de2fc588af)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x142854)) (leaf 0x1f23a4738c9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xb956b236)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x124e42274)) (leaf 0x1f23646b8d5))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xf15db256)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0x15a6ad292)) (leaf 0x1fe3dc738d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x17e2ec578ab)) (leaf 0x16e2644b893)) (.fork (.fork (leaf 0xd214424809) (leaf 0x115623444)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0xe45c124e)) (leaf 0x16a2cc51833)) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x14be9028a)) (leaf 0x2023c4778e9)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x120890)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x133e604be)) (leaf 0x1fe37c6d89f))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xff5f73ec)) (leaf 0x1fe2fc5d89f)) (.fork (.fork (leaf 0xfe1ec3986b) (leaf 0x14d86a)) (leaf 0x640a813024043084))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(prev h 25 7 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(inc h 11 4 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 2 5 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 33 3 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 18 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(inc h 48 5 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 75 [76, 73, 91] (by decide))⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 28 7 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(inc h 14 7 (by decide))⟩,(up h 89 [90, 81, 25] (by decide))⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(inc h 44 4 (by decide))⟩,(up h 120 [119, 116, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 37 5 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(prev h 22 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 52 0 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x2023fc4087f)) (.fork (leaf 0x16224447889) (leaf 0x15787e))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x110619430)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xdedb624c)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x145e84286)) (leaf 0x1da3ac728cd)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x11e88c)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x12c651278)) (leaf 0x3e86f0dc1b63284d05a))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xf95eb25a)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x160eba572)) (leaf 0x7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xb155b2b4)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x138840)) (leaf 0x1ee37c6c8d7))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xe9dcc252)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x15269d28e)) (leaf 0x1ea3cc728b5)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0xd159b244)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x139e6c280)) (leaf 0x1ee3a473867))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1318b2)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0x2022043e841) (leaf 0x150870)) (leaf 0x13e25c0f817))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 27 4 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 13 3 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 42 6 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 35 4 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 20 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(prev h 50 4 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(prev h 0 3 (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 16 4 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 46 3 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(inc h 9 4 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 39 3 (by decide))⟩,(up h 115 [116, 123, 51] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(up h 64 [62, 32, 128] (by decide)),(pinD h 55 0 (by decide))⟩,(cycle h [11, 15, 75, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x14227c1081f)) (.fork (leaf 0x14624c41803) (leaf 0x1518f2))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x107607262)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x123896)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x13b66f4dc)) (leaf 0x3d8770e81ce31853066)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xb4561234)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0x1a214427811) (leaf 0x11fe38270)) (leaf 0x1ee35c69857))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xecdd2254)) (leaf 0x1ee2dc53837)) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x1488e0)) (leaf 0x1f23dc798d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1a228448889) (leaf 0x2b5))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x111e1c436)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xe0dba24c)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x147e88288)) (leaf 0x1da3946686d)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0xc4d82302)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0xb215c29817) (leaf 0x12f65727a)) (leaf 0x1c23746d8cd))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xfbdf025c)) (leaf 0x1fa2f45a8ad)) (.fork (.fork (leaf 0xee1cc2b837) (leaf 0x1626bd578)) (leaf 0x5b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 24 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(pinD h 10 1 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 39 6 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 1 2 (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 31 7 (by decide))⟩,(up h 107 [105, 123, 43] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(inc h 17 3 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 123 [124, 121, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 27 7 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(inc h 13 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 43 3 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(prev h 5 7 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 36 3 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(inc h 21 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨⟨(up h 59 [57, 43, 27] (by decide)),(prev h 50 7 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0xb215c2a853)) (.fork (leaf 0x19a2b44688b) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xa611421803) (leaf 0x10d613266)) (leaf 0x19a32c6288d))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xdb5af24a)) (leaf 0x1de2bc5382f)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x14267d284)) (leaf 0x1de3ac5586b)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0xbd5732e4)) (leaf 0x1822844f821)) (.fork (.fork (leaf 0xea1742c855) (leaf 0x13b846)) (leaf 0x1b235464859))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0xf45e1258)) (leaf 0x17a2ec5583b)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x15d6b3564)) (leaf 0x2023f46e8bd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ee3cc5b8b3)) (leaf 0x1ae2dc4b893)) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x117e2826c)) (leaf 0x1b235462895))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xe65c5388)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x14685c)) (leaf 0x1ee3cc59873)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x121812)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xc21642b849) (leaf 0x13666527e)) (leaf 0x3d0740e51c431052064))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x101dfc260)) (leaf 0x2023045e8b9)) (.fork (.fork (leaf 0xf61cc2d83b) (leaf 0x14e86c)) (leaf 0x18620c21803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 26 5 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(inc h 12 3 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 41 6 (by decide))⟩,(up h 117 [119, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(prev h 3 6 (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(inc h 19 4 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 49 4 (by decide))⟩,(up h 126 [128, 110, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 75 [73, 91, 107] (by decide))⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 29 5 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(prev h 15 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 121 [123, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 38 3 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 23 3 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩,⟨⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 53 0 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1922a444809) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x10a60d264)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x124898)) (leaf 0x1622bc5388f)) (.fork (.fork (leaf 0x1021842c821) (leaf 0x13ee76282)) (leaf 0x1d239c728a9)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xb8569236)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xe615429813) (leaf 0x13a844)) (leaf 0x1c23646b8d5))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xf05d9256)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0x159eac292)) (leaf 0x1ee3cc738b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x17a2ec568ab)) (leaf 0x1aa2d44c895)) (.fork (.fork (leaf 0xd212422809) (leaf 0x114e2226a)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0xe3dc024e)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0x14585a)) (leaf 0x1de3ac5786f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0xc8589310)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x13365f4bc)) (leaf 0x1fe37c6d8d7))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xfedf63ea)) (leaf 0x1fe2fc5d8af)) (.fork (.fork (leaf 0xfa1ec3585b) (leaf 0x165ec4298)) (leaf 0x610a212422843084))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 25 6 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 40 6 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(inc h 2 3 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 18 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(inc h 48 4 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 74 [76, 90, 106] (by decide))⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 28 6 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(inc h 14 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 119 [117, 87, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(prev h 6 7 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 37 4 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(prev h 22 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨⟨(up h 61 [62, 53, 45] (by decide)),(inc h 51 7 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x2023e440879)) (.fork (leaf 0x12223c46889) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x109145) (leaf 0x10fe18268)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xdd5b3364)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x145683286)) (leaf 0x1e23b4758e5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xc157b2f4)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x13c8c8)) (leaf 0x3e86f0db1a43284d05a))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xf85e925a)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x14b8e6)) (leaf 0x5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ee3cc6b8d3)) (leaf 0x1b22644a889)) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x11be3026e)) (leaf 0x3d06e0d81aa34862094))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1298a2)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x1de1bc3384f) (leaf 0x14785e)) (leaf 0x1fa3d4798b5)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x122894)) (leaf 0x1d62bc5588b)) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x140850)) (leaf 0x1ee3a4738c7))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x103e003fe)) (leaf 0x1ca354628c3)) (.fork (.fork (leaf 0x2022043f861) (leaf 0x16fed829e)) (leaf 0x7e0dc0f817))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(inc h 27 3 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(prev h 12 7 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 42 5 (by decide))⟩,(up h 118 [117, 120, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(prev h 4 7 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(pinD h 35 1 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 20 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 50 1 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 30 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 122 [121, 126, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 115 [116, 123, 99] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(prev h 23 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨⟨(up h 64 [63, 48, 128] (by decide)),(inc h 54 6 (by decide))⟩,(cycle h [11, 15, 27, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x7e0ec1782b)) (.fork (leaf 0x15224444809) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x10960b264)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xd5da4246)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x13d673282)) (leaf 0x3d8770e81ce388630a6)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0xb6565234)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0xae15429813) (leaf 0x121e3c272)) (leaf 0x1ee37c6b857))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xee5d53a8)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0xee1cc29833) (leaf 0x1576a7290)) (leaf 0x1f23dc6b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1a625c49883) (leaf 0x2bd))) (.fork (.fork (leaf 0xb212423809) (leaf 0x113e2026a)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xe2dbe24e)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x14968b288)) (leaf 0x1fe3bc758e7)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0xc6d8623e)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x13165b27a)) (leaf 0x1ba36c6685d))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xfcdf23e2)) (leaf 0x1822fc5b89f)) (.fork (.fork (leaf 0x1021e43a869) (leaf 0x164ec2298)) (leaf 0x6a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 25 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 10 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 40 3 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(inc h 1 6 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 32 4 (by decide))⟩,(up h 107 [111, 123, 43] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(prev h 17 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 57 [59, 41, 25] (by decide)),(inc h 47 6 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 28 4 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(inc h 14 4 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 43 6 (by decide))⟩,(up h 119 [117, 115, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(inc h 6 4 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 36 7 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(prev h 21 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(inc h 51 5 (by decide))⟩,(filled h 41 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x20238440861)) (.fork (leaf 0x15e2444788b) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x10e615266)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xdc5b1360)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1438d6)) (leaf 0x3b8760eb1c43285506a)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0xbf57723a)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0xea1642a815) (leaf 0x12964b276)) (leaf 0x1ba36c6985b))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x12d82a)) (leaf 0x1762ac4d83b)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x15e6b5568)) (leaf 0x2023fc7e881))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ba36c668cb)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1378be)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0xe75c738c)) (leaf 0x1ea2f45c8b5)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x14f69752c)) (leaf 0x3e87b0f41e638859072)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0xce595242)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1376674cc)) (leaf 0x3d0760e81ca388620a4))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x102dfe3fa)) (leaf 0x19a324628c3)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x16ced229c)) (leaf 0x19222424809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 26 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(prev h 12 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 42 1 (by decide))⟩,(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(inc h 4 3 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 34 5 (by decide))⟩,(up h 109 [110, 105, 45] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(prev h 49 6 (by decide))⟩,(up h 128 [127, 126, 64] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 30 1 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(prev h 15 6 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(prev h 45 4 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(inc h 8 5 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 38 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(prev h 23 5 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 53 7 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0xbe15c27847)) (.fork (leaf 0x15623c45883) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1338b6)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0xd95ab248)) (leaf 0x1de2c45782f)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x140e7a284)) (leaf 0x1f23a472869)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0xba56d236)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0xe615c29813) (leaf 0x125643484)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xf25dd256)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x15b6af292)) (leaf 0x1fe3dc6b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1722dc5a8b3)) (leaf 0x16e27c4c897)) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1368bc)) (leaf 0x1e635c69893))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x128820)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x1d61ec3584b) (leaf 0x14c69128a)) (leaf 0x3c4770ec1d034058070)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0xca58d240)) (leaf 0x1d62bc568ab)) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1346614c0)) (leaf 0x2023846e8a1))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xffdf83ee)) (leaf 0x1fe2fc5b8af)) (.fork (.fork (leaf 0xfe1ec3585b) (leaf 0x168eca29a)) (leaf 0x7f0fc1f03c0700c0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(inc h 11 6 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 41 3 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(inc h 2 7 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 33 4 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(inc h 18 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 48 7 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 75 [76, 79, 91] (by decide))⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 53 [61, 37, 117] (by decide)),(inc h 44 5 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(inc h 7 4 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 37 6 (by decide))⟩,(up h 112 [110, 128, 80] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 22 6 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨⟨(up h 61 [63, 53, 45] (by decide)),(inc h 52 6 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x14224446889) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x110e1a432)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xdf5b736c)) (leaf 0x1822c457831)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x146685286)) (leaf 0x1da3ac668ad)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xc357f23c)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x12d653278)) (leaf 0x3786e0db1a43284d05a))) (.fork (.fork (.fork (leaf 0x2702e03c0400720d81a028) (leaf 0x12e8ac)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0xfe1dc39857) (leaf 0x1616bb574)) (leaf 0x4e01c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0xb255d2b8)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0xc214427811) (leaf 0x11de34270)) (leaf 0x1be3646b857))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xeadce252)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0x1021c436869) (leaf 0x15369f28e)) (leaf 0x1fa3d4728b5)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xd1d9c336)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x13a66d4d8)) (leaf 0x1de39c53867))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x105e04262)) (leaf 0x1ca354668c5)) (.fork (.fork (leaf 0x20220430841) (leaf 0x172ede2a0)) (leaf 0x4207c0e81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 27 5 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(prev h 13 4 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 42 7 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 5 4 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 35 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩,⟨⟨⟨(low h 28 [27, 26, 32, 20, 60, 92] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 59 [57, 63, 43] (by decide)),(prev h 50 5 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(prev h 0 5 (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 31 3 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 16 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 56 [54, 52, 64] (by decide)),(inc h 46 5 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(prev h 9 5 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(prev h 39 4 (by decide))⟩,(up h 115 [119, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 24 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨⟨(up h 64 [48, 32, 128] (by decide)),(inc h 55 5 (by decide))⟩,(cycle h [13, 14, 15, 16] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1f1c1e1806d0359383e1e183c50b21383607080e31ad5382e1e3839e9c1319143248d689c0f0e7c702c29f053a359a6a5c7cf0cda352c3384e03876215e2700c05d016d37fe14b82951acd37f66218c529b6736cc54a4dfb9b662a4a6fccdb3152137de6d98a8e9beb36cc5464da99b5226b26f9cda9135537c66d489a89bdf36a44d34ded9b5226926cdcd9b133d37ae6cd899c9bd3366c4cd4de79b3626626f2cd9b132d36366c689809bc736344bf4de19b1a25f26efcd8d12f537766c689789bb7366448f4dd99b3224726ebcd99123537566cc89189ba7369447e4d9f9b3e23b26e8cd9f11d536866d088de9b2b368446e4dab919e36ac6ca88c09b9f36ac45e4dcd8f76046a6e5c7b7020937263e080731b8f0c2c0694dc5890616ea6e1c7cd06da091c1374dc18a6612cc2864dbf8942128c3ef4dbd8bf61c543744dbb9ae2115432784509b73035c3e04db7954e2aa46dac2490f9936ce5448d75151536c62cc859b0b3a167c6b6863d0c7e1f7a6d7c7c101a631bc06c4d9180ba016a6c5c46b00ee1f1a6c6c9751ae625da6cdc993132a365e26584cd0f8e04643e84d93930620244c24d8f935e26c46cec14509c21f0a6d4c9a11af6268a6d1c9490186252a6d6cdad12b625244a58da31b5a369c6cc895b1b52243c48f89311b5a257449c89429b47248c40289249b53252c4a489050ff6241a6d6cdad1b5236644908da71226368c4818d9f11e636746c78d931b2e366c6c68d8b18a2313c4414d8b9b1622426c6cd8d113d366e6cd88a89b2f365c45b4d939b26231a6c7cd8f11ad36766ce88e49b5336646d38da51b3e368449a89371246249448f890f1222241448388ff11da237c6d48d951b2222fc46088bb115e342c4564da9919e232446580cd1b5136b649c89469b5736ac4558d6f115936ae6c888ae9b53123c3e04d99922a35e448b4da79b4a368c4804da59b4a369c6cc8d951b22234446988cb117e230445d88af1a1222b26d3cda111c136966cf88ee9b47368c6d08d9d11c5368e6cf88f09b4323646bb88da9b3f239c6b888e89b3b363c6cc88d49b1f364c6c788c49b27365c6c988b49b2f366c6cb88a69b37366c6ce8c4f189a22026cecd8b111d366e6c6889c9b33363c6ca88c29b1f364c6c788b29b27365c6c988a49b2f365c6cc8c4d189621fa6cccd8b1119365e6c6889a9b2b363c6c888b09b1f364c6c788a29b27364c6ca8c4b189221f26cacd8b1115364e6c688989b23363c4508d911b26311c62288789b27362c4434d919b1a22526c7cd8f1b223124623887a9b23362c4444d8f912e36363dd88929b171edc4424d89801220ec0054d87801220e40054d85801220dc0054d83801220d40054d81801220bc0054d7f801220740054d7d800a1fbc0034d7b800a1fb40034d79800a1fac0034d77800a1fa40034d7580021f9c0014d7380021f940014d7180021f8c0014d6f80021f840014d6d8f7a1ee43ed4d6b8f761edc3ec4d698f721ef43eb4d678f6e1eec3ea4d6580161ed40044d6380161ecc0044d6180161ec40044d5f80161ebc0044d5d8f56002a6adc7a7001535663d2800a9aaf1d740054d558eb6002a6a9c6df0015354630980069a9f18440034d4d8c1e001a6a5c60d000d352630580069a8f17ac0014d458bd2002a6a1c5e70015350626b80069a7f13540034d3d89a6001a69dc4d1000d34e626780069a6f11e40034d3588ee001a699c475000d34c623980069a5f11c40034d2d88de001a695c46d000d34a622780029a4f11340014d258896000a691c449000d348622380069a3f11140034d1d8886001a68dc441000d346621f80069a2f10f40034d158876001a689c439000d344621b80069a1f107c0014d0d883a000a685c41b0005342620c80029a0f001c20b80049a0b001c20a80049a07001c20980049a03001c208800499ff001c207800499fb001c206800499f7000c205800099f3000c204800099ef000c203800099eb000c202800099e7000c201800099e3000c200800099df00241ff800a99db00241fe800a99d700241fd800a99d300241fc800a99cf00241fb800a99cb00241fa800a99c700241f9800a99c30fb40044cdf87a2002266ec3cf0011336e1c1800899b30e040044cd786fe002266ac3190011334e18b800899a30c540044ccf84ba0012666c25b0009332e12c80049993095c0024cc784aa0012662c2530009330e12880049983093c0024cbf849a001265ec24b000932ee1168000997308ac0004cb78452000265ac227000132ce11280009963088c0004caf843e0022656c133000932ae0988004995304bc0024ca7825a0012652c12b0009328e09480049943049c0024c9f824a001264ec1230009326e0908004993303f40004c9781f6000264ac0f90001324e07b8000992303d40004c8f810a0012646c0830009322e0408004991301fc0024c8780fa0012642c07b0009320e03c8004990301640004c7f80aa001263ec053000931ee028800498f3013c0024c77809a001263ac04b000931ce024800498e3011c0024c6f808a0012636c043000931ae0028023000d31a60028021000d319e002801f000d3196002801d000d318e002801b000d31860028019000d317e00080170005317600080150005316e00080130005316600080110005315e000800f00053156000800d0005) (q (ReplayFast.packedGroup 6 0x12543e04f778b6a1f227bac5b10f913dce6c483f09ee30ce419f87dc9edf1f0c26f873f0a153db66b9855b032a12ac26187c69eaf21bc3184f178e8a356c3724d9f805a1f2c21587c29bc337846cf896912d625844af89390f7e03a43e08949129e24f478b8923090a24926cfcd9f12923d5c3df8939127a3c5c491809112493dae3e485b310b616da7b4c1630f853d9e13182691acd3d963e883c90fa2045c6cc4f638d6e21bc35e4f6193c614ec4f24f5f9b120f841f84f5d81b21f027adc7510e6221c43944f139e2623326cfcd9f12a53c1e7838c169eb33c1c60a4f579b3e2552781cf0311f13bee77d89089eab1f1c03982171e013d4e31787ca9e9f2fc45f98f4f06ee1f427a8c37306d61f727a7cbf10ea62fca7a6ca330b4228d27a5c6d90f813d2631a86330e8a1f0c01687be9e8f15040c68d6d1afa35aa7a2ca6f1e5229b27a1ca41148628cc51a8a271036287a7a0c58b0f8d3cfe2ea85b09e7b35d41458ef69e77120c2d84f39848e0cd279bc0a307ce07aa79ac1150ba21f1a799c7770eea1f7a798c69b0d2e1f7a797c7c708d238c2796c37102760d8a795c4e509da35a2794c5d90f92083410a87c70bca1f02793c7c903e23a82792c7c903e20784791c19f033a359a790c46909213c7e264852a9e3b1f2c68c8d210c553c6e21a8f1984ea1f326d5c4fb09fa35a26d1c32f0fa136661ba8edc9b4f35bc2104da589ee13c46b44dad8f8e13042cd858e9cc7398c3e34dd98c9e192c6b44ddb8f8236e43fc80dc9b1b1cec7724d9b85c20b743ee4da995ee0a1c57c4d938d7621cc35b4f159e2a364c6d48d9b1bc626446c68ddb1bb236b46d28da71b3225c44af8973124624e46d1892312be23d405287be9b4723f44888da3124a248c4b0895f120a241c060848d0f81368e48f890d123a24cc4a18da312ad37666ec892d127225026edc9391bb6250c4ac8dad12e5364e6c789ba9e2b273c4e68f15137a364c4df4f159bc626346f58df31b43363c4dc4de39bc636846cf89591e2a376c4a24da192de367c4a98949129625b44b0880712bd367e78a893912813c5e6eb89289e2b375c6ec892e9baf375c78a8f171b3e36847898daa9e2f3c0c47d4f159df6242a789cf130f82232c21a88c89e27232475b88ca9e2329ec6bf8a7c9e1f2ad46be8ab69e1b2b0c3128ac49e172ddc73f8b789e131f2c5f4874717cd3c1e6098d5b1821374e6198d8718693c1661d8d891879376e6ec89331bb63bec6d3890e9bb337647828f031ba53c1677d890c9e0723d43e288f71c661efa6c7c9af1b1e1f2427f89b09e0306b43e34eff8f8a1dec25c85789dfb1f1c26485d10b253bee4828d8b120d390e3e384c90ba2390a77cc7d30ef615343b74ef78482098c1174ef58f8a12e43e2877b0b9215fa779c57f0f893bc625c857e9ddf1cf43974eed8dd221ac3754eeb8cd61f3a774c5770f893b9e0358d6a9dcb1cac42e87329dc70e943e94ee18f82120c2ea84909dbf0b3c66082d49dbb091c1954edb8a121f0a76cc03b04dd3b5e6be8721069136766ce84eb0f91356e3c187c49a8b04540d64d539aa635146ad87de9dab024c04b8d669da70ca41938d669da30d941b387dc9d9f1f3473f82789d9b18ec3208d6c9d971f3c2ff86c90c9a1de47644d2d8f82125469684909d9319b43e74ec797921c645e54ec58d4e1aa46b64ec38e7618643954ec18f92083c75fc1371c4d3af612387cc9d770cd4405832e9d731f1c08881b7035d3ade02087cc9d6b08fc17582d09d67198c24386b69c83198c7204eb1804e1efa757c6171ad13aae3308eaa9d5b30641e68c1a9d57185c35c4ea984e61f32753c9e913fd3a9606d87c09d4719d43e74e5d8f123972750c1e10f913a7e2718d31895e12aa695cd2b1a62125a74ecbfb1b062ff274dc81703c13a665a182e516893a5e06e87c09d2b35b42fc86749d2717742f08db89d231f043fb80d69b1701d46c587c09d1f2c645954e8d970a36045c34e83983a3a0a745c31d073d3a2641483a69d0f16543e34e858f9a0dc41394d859b0a309a741cd8518493a0638987110fbd39fe18687cc9cfb13642628e2e9cf71e443c287de9cf3186c3164e778e161f42739ce73092d39d63e58d4d1aa218aa739c83f093139c63e381a10f8a39be2cd85949cdb1f341b682749cd715442554e618f423982734c37d023d36166108d851845398e2ee8e629ccf0db43e84e658ad2159c6b44e638f2e3986264858a9cbf186c35d4e578cbe395a72ec7930fbd396e3e481951c91396626f87349caf19746b44e558f8e1654433858c9ca71f0c28388550a0938e671c87c69ca317fc3bc86e49c9f1f2427485b89c9b078c3e44d4b9a961f3a725c5f50c5939260ef87c89c8f0cc441183329c8b17542da4e438f8e158c3cb858a9c8319846b44e3f8f9a38f441082729c7b09dc3e64e3b8f92083c0f44e398ac638c271bc1e90f9138d61d187d29c67018c22c87ce9c270174709877d0f9d38c63e387990b1538be6b98559095a12aa716c117065538ae3be876a9c5335cc25684e50955389e0f4881903c5389617182df1ad5388e3bb87490f5138862e285c70fbd387e3b787d29c3b1f241f2819d02a6077a70dc6d30dae1f7a70ac6991c29386636586c50fbd385e3e8878b0c0a1c6c3834d4b9a9619c470ac69d1ad9384e02f85789c23) (ReplayFast.packedGroup 6 0x3c467888f0e9e8b28e4527505d9472295282fd04f144541865078a22a0cb283c5144ddd9bba27fa833c9c313b5363e6c789d4a0c7270c4ea50699e1641a45dd4f0b9e16418c8338b989e173c2c5d35063a0c63c0c8328b6ea0c7416c8318b5ca0b7416c8308b4aa0b7416c82f8b34a0b7416c82e8b22a0b73c3482d8b129e1b3c347a28afe9e1b3c346db8aea9e1b3c3482b8df11bea2a7a786cf0d15ad415e82b8df720b2299282bd05520ae294282ad05320aa28ea829d04f20a62892827d04f20a22842827cddd209e28026eecde51bba27aa6f2cd8f1bca275a6c8cd7118b637fc6c84d8f9bda363c4e250999ae2024c02e819300b53d1e29e81851e8d425e3e484f30baa11fc2d84e6b89de35cc26284b11cd53a7e6b985671d3d3c1e18982369ba70df40834f0987d60d2a77dc3eb0381378e6f1894f1df63c244b34ded9bc637b46e989509d3b3a7478350719d3a41c2836d06d20e142565e28bd8a1272f1c5eb5091978a2f5a847cb9f176542365cf8bb0a1172d8c6ca5089967e2d52843cb4116a5421659f8b52a1072c64596508195ea2c2283fcddf15c136ce52c8db2a0fb296c6d9507b9462291283cca2f148941de5188a469e2b3c544fb4dd79e2a27d26f1cde31bae24aa6f1c927127d37f66158dfc9bc330a46fe4deb985630ba6f9cc29185d41d683a89de9b4341d44ee4f15a0ea3c544f04def9bde271a83ad0751b4237cc6f58de11bc6263a83acdef139541ce6f789c89bfb30b46fe4d85983e3612783cc0f1e0d41c66068f069eb3302c7ac506f98123d6274ecbe51d3941b65f18e9c9e272f84789506b97be3c4a6e7cbdd1b9d41a65d18f0ba0ce2e526cacb751b2937465b98dd09d1b2dc47468f0b16fd3a367468b8ca0cf41948338b6b1e162dea833ce8d171141965ac9063968e4186598905f963e4176587905b95f63d165738db79e1a2b4a6efcaa51bbd379e5518de69bd32a846f44f0f953a37c2786cdf51e1a3c3c54d8db715553c3e7878ab89e1b3c345634db394d636ca6fdca691bf537e65338df89e23298c6fb4df5a0b237d47888a611e8a29c2788cf1114fd41665269057946e41565109053941a41464fe904f93ce37764e98de59b1e27026f6c9651df5363e7848d8f1bda37944c389631bb9363e6c789b29e1325346e9c9271275375645d8dd49e0b22e46ea4dfd9bfa3c146e98c389e0b3c146204dfd9bfa3c246e98c369e133c1461f4e9d9d3a2fe47848bee9d3b3a746014f139e262fdc7848bec9e273a746004dcf9b9e2fd47848bea9b9f3a745ff4d959b2a3c2c5c14d959d1a2e426e8cdd11e162e026e8ce8d171d3c0e7818f0b16f93c0e7468b8a9bbf377c7818db715653c0e7878ac09bbf3c345674de79bce377c6db8ab09bbf3c3c55f4de79e1a2b326f4cde91bce36dc5574de79e1e2af26f4cf0d159537c66f88de91b6e2ab26f4cf0f157537c67868ac89b6736cc6f88f4514f137c67888a869bf737ec6f88f4514ed37c67888a849bf337e46f88f4514e937c67888a829bef37dc6f88f4514e537c67888a809bdf37bc6f88de1131637a26f7cd8f136d3bee77d8def1bce377c4c44efb9b1e26d26eacdd51df63c0c6e88d951b9e3c4a826c4bb0f89412e25885591f79412630b87ca9c0f1f4c1e08e06a08f1f4c1e38e06a08b1f240a18f26a0871f242ea8f3aa0831f441e08f38a07f1cc41bb87cc9def35d477b503d9ae20224036805aa0773cec3e44ebd8ea21f443ab8ebd066934c66b98d30a07335c402e828f00b540de6b98149022603fa738c1951ce137066e087c2a06b3ca410d50338fa60a847054e758fa61dec3b54f579a9a1f2c6a88f571ce940c629e818512c2257c24f8f4701d61efa641c2d510460b5a6ddc4870aa636ea645cc8b19060b4a817cc85191a0b4a816c2d90ff20b4a815c6b910921b02814c7c91d42203c0f250278fa60ea440c83a29d233a447524d2b9a561f02812cd79010d408e1d387d2a0430e7c3e9501f87521f4a80ec32b0fa1406e2c987c6a033163c3e350178afa1f1280ac57b0f89404e2c087c4a02316443e3500f8b1a1f1a806c50f0f85402e15d87cea01335d42f64d839b061d7a803c7090fa140166be8614a0071c143e850018e1a1f427ffcd8707dd3ff605d87be9ff716dc3e44ff98b661f227fbc6730f9d3fd633787ce9b9b365c6e64ff39aea08ba7f8c6350f953fbe6b980fe9fdb0af43e74feb857e1f3a7f4c2c30f9d3f9e6c0831a9fcb0b043e74fe39ae2016a7f0c0b50f7d3f7e05f87be9fbb02dc3df4fdb81721efa7ecc0bd0f7d3f5e6b780249fab35f412f4fd3865a1f427e8c3350fa13f3e19987d09f9b0cc43e84fcb9b060e127e4c16b0f853f1e0b287c29f8b35dc02b4fc382c21f0a7e0c1670f853efe0b487c29f7b35cc2554fbb83621f1a7dcc1af0f8d3ede6bf82209f6b06cc3e34fb384e21f327d8c50b0f853ebe28287c29f5b14343e14fab8c561f2a7d4c5070f853e9e31687ca9f4b361c3d44fa38c621f2a7d0c2790f993e7e13787cc9f3b1dbc3e94d899b121eb27cdc7690fa53e662dc87c89f2f15e43e24f958ee21f4a7c9c76d0fa53e463b587d29f1f03543e04f8d81a61f027c5c3a10fa53e260f287c89f0f079c3e44e279c4e1f227c2c4970f813e0e6b884509f03126c3e04f7f89221f027bec4990f813dee24987c09ef3))) (q (ReplayFast.packedGroup 6 0x3b6e3e1900d109a3b6a81fd03f0e6248be3a887d0a45b38cc3e2522b8fa6158c3cc8f9aa45343f41e492278ac61f1a912c7c70792045c7dc52238f920534910c2071f0d487e5e491df179548763e48209011a3e2290dcbc917961c7438f8e1aa43347f48ff8de51ec23a9a90bc61d242b1b2435c4da7885a108c6d352138a9a15543e38197040e38da908caed15a22b62907cb0315a236da8fdcd8520de3a0c8fd520da01e217c7a0520b8a9e1f12904c59d08be4062903c719068e1f42902ce7f1f3d3c5639d8732a3f316fc3e252038bee1b926ebd1ff1bae480c4e8920123f23c52901cda11e2948068c389bca3ff260c82689849e9f3d3c3e651fd9e0a1efa8b3d1670f9545963df91650f9547ee6188dfca3f337bc83a51f788fa118c7c151f5828647ce1b68362a3e3120421990e4a3df1efc04b81f100523f728f6cf61137d47ae3e8824723d30db480e51e783ea45647cb51e5828246da8f1c7cf08ae1aa477551e180623ac47eb4d999b321f428efc7230e4235b28eec2f905f61f728edc14d029e1caa8ecd0a705ea40aa8ebc7c108fa118c7c04ec18f9202347604c8b991640bc7ef51d59b1611a416951d38f2e1dca8e8cd691b4a47328e7ce7f0db20b628e6c4810866369a8e5c37906de1cca8e4c23f05be40b28e3c96101d2257a6a4cd4920013db66b484b11b4a1f147b68d68a38b0bd417951c3896e47062fa86e4a37f1f048dec47d090235a27b7c7c30a6e137c7b751bb807646da8dcc2b505623ff28dbc0291fad345668a8d1f1ef546d685382f50d7d46ce3df82f901e63ff28d8cd0b1a123dfa8d7cf851a263dfa6a8c7cb1ada436c2fd8d511fe146b63cc83cb05b144b63e3845f225946ae1b78362a3531f142cd84b71de5469e39f8e589ca71f0c3a284b91ca546961218ff2a34708cc37291a18e761f2a6a4cd492005467e3e481f1028639328cecd3f0a61466e13e8d6aa3330f0c1d54dc18f8614cc2598dc1107a40328a2c7c9040e451280bc77d202d465e2998d6ca32b2ef45e751938f8a167422b91918f8a405442590169bc724e46f14dd59aee38928acc1f122b21f12782cf051b3e37528c7cad915d946367fe8fdd205e31d46b5518b97921c8c5e551899ffa31d47ee518793c6060c4f251858792091c167882d05b5460e3e88da310423f3a8c0cba91779457678f84c922b945fe4f1854113c945f65058a129a7b1f1c25e852f1a7a3a1a8bdcdb505b145e63e384bd203634f4297517781c61f028bac20f1c993b165a18ec5168945ce7518d351d9145c613382611acd45be1018e4ca2db019c812516b8f9207c409b8e4ca2d3278c29e89e4a2cf2a5c3008a98a2cb2d9c8548b68a2c728cc2d18a34a2c307cc0f787dca2bf13243a88f1f22bb3454297514b8b32452a8a7d14f0fa1456e25b87170dc543ee3e3859b21f5456625c87c29de307c43e181f51de21f128abc4551ad145567198fdca2a725844af80eb01de35aa8a8cfbd1ad1453e1228ebaa29b34ec779514b8b3e1f7a8a4cb3b169d451e3e4820f228b053472450bf807a42fa68ccd191a223dea8a1c2091cb545067d48d1b1f5944fe795872a9edf3dbc4258edaa27b1d4478f513b975a44e65e08bd2a26f41b48358d8520de37cc7418de09d833b043e451359a2e34847bd4ec183e23b02899c59d1ad944c613382611e4544be5098a26a25b1674808512b88ae19da894cd751ad1449e3728d3b0dd944962128da6a2471f1c25e859b203544866a08d392035447e7c088451ef144763e5873b1d2b17fc68ecfa71a3a3fc26a5c7cf1a96385422b8e94a2371cec8835111832a44443e351198f9e17fc3c08ec8a22f0da41b1511589be13e479387c2a2271f240f782011c4d444625e8e70a21f1f1c26484690f423d02886c7c70792045c7aa510b8f82028c1048f8ca2131f3c22b90a29a673e5c6998ef2a20f432c86d50d1a1a21f1a882d021078e1f1a881c0950132359a880cd6921da369a87fc4b70e461b8a87ec3c107963e6a87dc4c12035395680e82cf1b2e362c72a50cd832a433287ccd8b00de3dfa87bc7390e6543d62df90f389b616ea878cd590fbd43be07980f10fb943b627984ef1ad143ae09f8d66a1d30c1404782f2a1cf139c2718d68a1cb109c6d350e39af63892870c7cf08aa1e0485150df9a5e34dc7c250dd89c634c2851c7cf0bfe428a737c7c7098239ba86dc6ed0dd617ec86cc4b71ad935363758d4d0dc9435e36386cd1d0143562fa9008a1a716fc27485baa1a3117c2ce90cf9d0e214c80850cd813642ba865c7150e2e35b2864c31d218f1dec7c850c580c61efa861c4e90e7a1cd2860c7d10f2e1f1a85fc029013204e47eb50bd848a3fca64acc951926408285dcff90b7606542e987c6a173066c0cc8d66a16f05ec0bf8e24a16b07c40fe8ffaa1670c941918d669f873f0c4068f68a16305ec0bf8d6aa15f081c0f8813703d53aee75d87d0a15b1f4c3bc8f90a15711ec7c150a985fa1b443e750a78d9e1f2a852cb4f16a23a6459b8b1b1649428e3e786c91d9142863e484db0b7e3e6284fc7c909e612247ba4e238d9a361c2e38e22a13b1efc7ef87f51fb5426e3e883c9022a4072828c0611ff9373e5e68dcea0b32e945dc4f03972e2db47814df796922d6a6facb21167137c65908b32a0af2bf45884db795aa2ba2787cad515dd) (q (ReplayFast.packedGroup 6 0x170c933528d9a3a3542947d1eb0f994a6682087cca537044c80e513787c60f94860838d072e1f242448d73090e35a424187c10f9e19343e586170d921b0489b87d106da1f32727cd8b252301cc7214ffb86163fea937c7d102163fbc6538da2a26f39fc2f986170c9a40243e6868d1b6a3fee92e82cf1b16390a936c607201149de3bd8772a183430493b83e507a60f6c1ca838d073249b293dc60724f54a1630b90d4a4f7182480e526da4da49ec09f87c324fe1f1293dd26d24f61f247f792850f923fec2df87c49ff71f242748ff90aaa1f12942c7c3250a1f142aa8ffb226d49ce94987c0a4ff1f242aa85bf1ed53fee0c3818b1b3544de3e491371ff649fc93952978ea2469a93dc7c90f8a49ec2df9296a4f71f242aa927b0b863daa94bc7c909d23ddc7fc8f350fa21d4486186230c4239928d3c61b234d49b63e4926d252e15543e252978f8a324464b87bf252e49bc3e892911c9e1f242448d73090e35a431084e90f961d4494d4e4f8f861fc40fb8fc11b3632740c58e24a5231f243df929709061f0424582df24f64a447278e251c1a3ca494c928ea4db1f2424187c124da04fc3e19293251a15543e2528da1421f12936c7c9091235cc2438d6909061f043df848b05be3fbc310926d0f924a3489b87c909d23e642aa87c4a4db1f0c0808103250a38343e28d77248e48cc2aa877b0b86429c9368d3323524a543e5529b8e7e1cd294ccc6d1bb549ee64b8c9124f54a5e64b8c910f921f142df85c324f731dc7df8c9d1c494a4e79485d125254a5639d8d50a51b16fc3e250c1a4ee0f8c1f283d307b60e1c1ca838d07320e5c1a990c0a26f3ca42ea85d10f824a4e94987c6a1831f1486087c30f961f246b987470ef612e489b928c9c8b136c7224d8f8c0e18247e851378912121c8e0d1c11ad14a363e485550b7e3daa93ac617201149f693e87c8a5231f24084927d0f8d43066b987c906ca43043e5874706ca35cc3e292910f9232446cd92750916120c3df928d0f814a467f7815b020605743e4928f0f8a1dec2aa8d7725221f143bd87650dca394430085f52016429c35c861d0f9a35a489b91eaa5234a4488387731b1e390484f90971e52174494a50c1a50a43043e285550ef649ec76f8772a4f71f242aa927b1ed54a563e0929380e63c02948d1eb0f9944de3e2877b0f9215548838453226e4052947c48b22ee3f7a946c1f7248d4a26794901aa4eb1f242aa8f6b0b7e49d293fc02b0f7d49de1aa9276a4f735cc3e492850ef6170c7f790c10f7e1dcc7209097213e38946cd87c11e52327c64e80e51f6d44de3bd87c9220e1b9469785a50bea3e0c89b90ed1ee931d601a8f9ea4eb366c0c381f91f9200ac3df52818f9a3c647d08ecf0fe63d8c945c4830f8149de86283e50f920e541cc927725160f943e483d307b64a048fc87c3027e1f143df802b24e6061c0c58d9aa5031f2493b90c5250204fc93a8eff18ea3dac245927aa5031f2493b928122ee3daa940c7c3250249fc3e2528ba5161f2493b92890f894a2e3e191f91dfd4a2609f8d730f924a147f7877b21821dcc7208e2502121f1c943c5d1213d430609f8fef1c4a49c408490c0a4f31e643ca9278a50b040471252838f2a1dca63acc7b18ea3f028bbc48322ee1efa93fc7c91ed6122c93f52818f92136c72287c1006a1f3293fc7c909b639148508f291bb549f62e890a0a4f71efc86287c3005642740fb92751f82062c6cd52798fa249143e352758f8a040c93a4fdb8f7e16fc2e187c300563f6a93bc5550f8949d63bd8f96a4e716fc2e18fc6a4e3042c09f8fee9b7336e46428f8ca4df315c62d926721663fba76fc4891c8149969328daf1dbe35aa936c7c700e61f247808f2909ea3e62935c091090a1f0272bc7951cae1dca934c3c3079a3e72933c7c91e6a13d47cc4d4f9fe234746a78d6ca417482c0cb87c6a4cb1f0407080691eb9498e3e981951c154986144809b0606471292fc9e313ca06140c68d6aa4bb0c2c03982ce99473da46518fc6a4b703240628c82a4b31f047bc88431ef9495e6cb84c91b45495607280e70fb9494e6678d6aa0d3175487a4ded9bc637b48e38948a26f3ca42e88fb49bbb17d478b4e45890639126c7ce431a5e3bf2782d1ff13a21efc78289391b1e3a9c8f68ddc9e9f3d3c89b5165a2ca2e4c8fe916723fe41a2845d16521153c0e5c991651e05373e7a78dce9e1747fc5c9916523fa459c7858bbe9d1b45947465073a3fe41ca788d1671e2137a68b38de8a0ab47fc8fe905514a9379e8b38de6a0ff459c83f4da1a3fe36826f7d1ff1bdd41d68ff9074a0bf47fc8fe905ea0a747fc8fe90529e1b47f48ff91671e1a2c42928d1fd23fe363a927d1fd23fe4154527524da3fe47f46ee4de5a3fe47f46f24deda3fe47f46f64de3a3fe47f46f1504fa3fe47f48278a28a0db3d3c8364e9d9e9e3a72838cf4f20e13c4e7a78f12a0d73d3c835508f9726423a846cb93211937468b28dd09b2b45945b28d94a4972e4c5cd524997262e72923c7bf01c600ac7ef5245822a3fba921c245059d31de7b48c771f7d49060a4814b1acd3cfe79f87c8a4631f3c6b492310be63b2291fc15302aa359a91ecf431412284a91dc5a50b4635b291cce7f0db21f3412382cea46f1f0c0f881431ed148d62ea84f50b7548ce7ec87f11ff948c632986551ad1) (ReplayFast.packedGroup 6 0x359a935d26b0f7d4236845908ca5ab186c3e552d3811604e48db52c3a5864b043ee52d19bca4934753918713a13a5e3e08f5d0fe63a5a746cb4d2497492c5af8e8ca59f4b247ba51978a6e465a966c5d30b754b2e01d8e3ca59315842af8d689a7f34fc6b652c798d2319c8a987bea5832bdc9608af8a58b17dc80452c395f22bdc14087cca5830a143e64df79bee3c0a95fc7c909b617447cc52bd8ca20a343e752bb851a1f3a757c61d1d5d4ae63e98f8b1056408a95bd01110a2406295ac13d0282359a919d2330f7d3cd625c873d0dc93ba642f8ee8a48b332c6b54c978f8e28747a6926f944e28f26f6c7bf127237b289dd06b249244ea8bdc77b0dd93a063109008a2db38348b64cc3a03a330c7e75217896a1b92730ce610f8d38c63e384670aca38c284bc6570cb635a27b8c0e501ce3dc4706529d89064a627a1ca431e8628745134e499f0e200472452998cb249ce36c8f629d531f3478c881f1d5139ce73987c0a42b193490a50bd863e42f2948cd671daa3f5a6a2c7c7079235126abc09f24f548ee519923b1469363e3e181f11f8d31e663c8c7d1fc149ee0378fe2a54702240458d66a56749245d6528f848e40b294fc7bf253e4a3c6b983e307ca1f241c38395071a0e641cb87cb25664a8c93d8c911b1e41343e2877b0dca355c3a1929124e63902948c7c50ef63d8c3b98d591aba4a4293dc7cb25464a3c1f28395071a0e641cb927b0f8a1f249598d731c824a643e1813f1fde4a743e490970fa2196490b92670f99425e84b87c0a4e7425c939909ea52339fc3e48f6b0b7a386c3ef87cd05aa1b548f58d8b25221f0293cc5c10e863e9272bcd8b24cd485e6c580731c8549ee93d92a3072e0e341ca83e50f924a3c9598d730732485c95183e307ca1f241cb838d072a4a3c959929f0732395c3bd87c49caf1f347b18e7f0ee6395c3e887c524fe1f0c09f9279048e0b6290bcd690f8a1dec94c9217027e1f0a72bc7731aba33c473f8d730f92395c8e182d50f8e01cc3e08f6b0daa1f142e085bd1d0149ee9518397071a0e541c383e307ca1f2494787bf25660e6433086171d563d8c3648fed2552402493d87c11b6a473a951c7bf251e35cc1f287c9070e0e541c68399072e3b7c2418489090e4a8c3e08d690c2e45ec3648fed20121f3493792a6a2f70f8c1f287c9090e35cc2448d690c2e120c3e08397071a0e541c3928f25463b7c95983990d8249ee73f90090f9a49ec953917b1b2e324464b86890d161f449228f351e814ace2aa87c4a5633aac35c861d1cc94abe3e8836f20394ab61a287190fa1401e24484871ad13e3e7c687ff1f1d38e685386c91fd5399e3e484892531363e95485ff1fd94a7e94783e50f920e341cb929f09061f043e68d8f1cce0e5c1c6928f07ca1f246b9929f1dbe120c3e08489090e35a41ca838725461f341cc926f0c4240226c7d02d24ce091c6c580731c861f42937d27b0c0e180c3048d971922325c3e8926f24f249141b68f350f8e363c71c85631992118480d8d6b1aee35b42cd87c49ccf0e5c1c6928f07ca1f246b9929f1dbe120c3e08489090e35a41ca838725461f343df83991fda399c80392ad24f6181c64b87d124f249143e385630ef21dca956c397070e0f943e4928f1ae64a7c76f8489090e35a495190090c2e1f2a955c563254b1e643b950078f9a40b4933824700e61f443e387792385399e6b98d690f9a324493d8621201149ee953927b0c0e399a953cdb520594a8e2448d73090e35a43df92a90bee3fb294fd29f0f7d499e16a881f05a54a7e1f2929f24ce4a8c95487c5254e49fc3e152a3a4ce4a8c94f8d73200e390494783e50f920e541c68399072e4a941f2927f0f894a963e1813f0f8a15543b9927905b20b546da8d8b1ed61f2c30092a50ae61b9a954c6010f954a9e08186e6a54b35cc7208f83250a35a2933d2a3253e0f8c803928f07ca0e1c1ca838d07320e5c9338397070e4a3c7f6929f254a0f9493f87c4a54b1f0c08186e70bfe1f2a933d26724fe1f12933cfed1ae639043e487c324ce04fc3e58eab1cca35a43b9927905aa362c6dd87c49fdb1f3c7f487f51fd94a8e6b983e3200e390473f8f630f954a86662827f1ad54a7e3bd87c4a2f7181c8bd5007a00e1dec3e25007a51e0f943e48395071a0e641cb87c50aaa4a643e1813f200e040c37386eb10d21f2a94cccf519e24a643e450079fde365c90b86590eca4a748038db5205a425c3e0529d8f923cd484f52178f921dcc93c84f31e7e4a1c3e087c700e60b5418587cca18300fc742513780e60b52947d28f226e0f8c86087cf0c9a35cc3e592171ad21f3c32690e10f894a5601a8e90a45b48b43df52678d921f2a63bd1df1aee35aa943d2870f914a662df90e71ff14a362aa877d0ee54a3e89b83e321821f3c310928ea387158c3cb877299830bac6b5528f8c9a1ae436487caa26f43043e783e50f920e541c68399072e122c24184890f7e44dc3e287c10c9a35cc3e485550efa395c3b987970f8e01cc9478f011e5242843e1813f1fde040466087cca51f1f0403981090f9a33063e08ffb061633046b58e0d006a3a9289bd13707ca1f242448d73090e35a486087cf0c9a0e541c6928f0f8a1df43e587470c2e1b242f9910923864a32947d28f0f8a1f242aa87d11922325c0858f3521424a646678d6b18ee)))) (q (q (ReplayFast.packedGroup 6 0x3ad46b58c7b1f8e3f243a3904d27094f6e0858fef82023fba9ecc3cb07820f2477c87c6a44f0f041e492270fa53ab675693d90fa230643d18c1a9d5b3ab43e353d998320f2c60d53d78e06387a860d0c10f9945366a0914ca7ab16840dd87c6a7a727e490589faa47b1f1c50f8a2b24794f461208d66a79f4acc5e04e199c323a8a7adc4f51eb54f3638a86eca1d7051c8754f459e8a3c4284cc071051e42629e5cdf11bed4f2616b87fd05b14f1e51981b714694f162aa87c9013604dc0f89212a78706ec5048a35142649ba9e0c209028607c404683e503d537969df87c11296471c6f250099ad2425c8044f55878e3d526f6cded277f248c9358924a67728545139386a417482c99d87c8a77b1b246ec902aa7774c4c57852758cae49d29dcc6190c3e35a29dbc73b0dd93fd62a885531ad13bae3e78eeb10e63fd29dac7cf0d923a8a8f8c61d23e14ece92a90ef1ef14a6e3e890b3048e4a6a81bd0b3206d39de73b886d2001443e3e385dd221d4ec63df80e327294ebe12383c924b94eb6171806919054eae03993a4a75337e451e8a52a74f0a2c6b353a5859e209c16853a1a7423e6a9d1ce2523920b540348d6a9bf341d46fc4f11a0ea3c426fdd0751bf541f683a907c9b6741d46d94f0da0ea3c32801c7d10f2e400a764c7cf0efa3b229d0c8631f294e7e3a387ca9937327464d8fbea73b1f441239041194240729cdd2a922f61f127ffc3af1ffd4e663e483e524454e5e3e385dd0992117c90653958f7e00ac84e53938986412a9c8c2910ca21f3a9c7ce7f239e3224922538d8f9213bc821538ba67a35346a08d6ca54b19649524e438222390a644c2d919120b3a8bcc3c107963e72715c7d30c9a38aa8bec7d30cb23e6a7a1ca411e863d348be51458f8200fc6ed52899c9a3a6c94452078ef61f12956d2ad240e35aa911c7c9244620048a24d3d8f8e34f44239178a7131f1c2e892c91ad2130c7435163a2c61f129c3ca3f1412418263bd20718ed34fe8a08d3f1f594e1633486670dc94e0e3a387caa4fb151c93e53818bba13242cb4da995ee2be46d4919aa6ff1de494152b1a562159c803500da01a20f47d6537d8d921f2a70dc5350a72386a834c55520d131de9568c76a6f71f1c1048fbb193e3c029bcc7d123d20db49bbcca11fa14dd61b68336a6e702343e04e659cca4a0a78fc4331e3d47a68f487d0a6e31f4408b92ae9d2f019c74b536f8c361b24815503f86da40fa9b6c7cd1f421fcc78c536b8e721d3439a53698ab215746b45195975246529b3caf71d9a2be29b2c7cd06ea00fc7cf536389863ef29b0c4c71f794d7e30d9214a3a715348e94e2d9c5a1f429aed311069a1cc2716c3751c594d6e3e993231f354c7e98f87d2a6b31f1c3c6859f203141d652f90c514b9423e847907526ae276283ad07513e14d5e4f189e5102a27429aacb0d16160a4432887cea6a712e42ff86e4a6a3356c3bc8feaa69f1f3411d82d9199638f29a6c49f094a35b29a5cc7118da3f229a4cccf19923f92700c7bf1ace440c700534784723fca716c7d1078638b29a2c61d22494d0e30d87510e761cd29a0c14723754cfe9518d90a67b1b9c43486eaa677155c3e2533988f611fc6b453378f9a00fc1838f9ea66b06040be87dca6671ccc42c8728a6631f041828daea65f26fc83387c313da27bc8c389d120c53a6e3e48e9b1c994cb63ce8d88a6571e5c2a6877b0ee5450e8a187c8a65317cc6ec9008a22f0d9488b5327a4d6390435b53258f8614cc25a8fac9d6f10d475b87c0a0071f44264875120054c8e148864d0f9d3c7e2ee8f1ea6432f3c789531f8c9a41da98ec6590db21ada98dc7c91d42200c7c350778ef2438a89fc73d227d41ee83d9077146628d45158a1f1036287298cc3e51da6408298bc77b0dc937a614882891ec54926311872aa1e31f143bd8d32a43b065490e4d5d9aba43c2871c7d31f22219c7ca4f7da4d63fe2690cd211a2e3df26ded1072196356c42787810dd236f43008d6d21c63fa2845d08b249136566ca92489bf337e46f44da19b4227c2847d07513e54926924908e9bbf49245d74de79bce459c6ef8ae2a62b379c56f53139bce2b72988ceff0ea21f4277fc3770f99431686281fd0f7d43163e185c90f8947e68fc90c51dfd46fe80387c9013a393410791bea5c333fc97052e598ba4b928b6cc6922d93f663df80e325463f62987c64d251949c60809270a3e313748f8515983e207d48ac8faca41348243e351bb811646ea986c7510fa21f34123837720394c2e0f881f522b23ea288ac4f5222943361f390cca20b15543e985570a8e4412855c55308aa42aa7a4cf490f95364662a8d90a613356c1d952eb84c64baa969c03925a54c1e33092849c9339243e451e5812e4792982c54b08a6116c7c15303a5521edc11a5067a0e6419a980cf290ba6389a828d0510f7d4bfe7948209241b48343e352fd8c4618846b452fb8f2a3e5297cc5ff0e763e9a7b6cf6d0f894bde3be8f92a5eb0c7c1908d66a5e715547c852f18fa63b4c7c552ef863a1f42976c5ff0f954bae18f91a49ba32d846e852e9807a3f5a973cd691b4a130c2a492dea5cb42cc8d252e389864b7a970d0cb096e1b9a96fc4b11f794b7668f8d130a614b6e302915f1ad93ba63e28ee91f2d479e3e285c909723ba48f352d9860e0bca96bc09f0142) (q (ReplayFast.packedGroup 6 0x37a27c3c1ed03fe3e1a781c1ed04023e1a83ac6d30d16452c80c52d1840239328b7c7c903da45ba9dfce051ded41be8378e82a7a74f4c9df92d0a6ab4d549df93d320ea3c0c8b391fd23fe416c5ad4f05a77e4f4c7825219a7a64efc90c4ead9d5a3d3a8b2d3d3277e4d5483a91649e174d549e993bf20ea3c2a82bd35520ad41569df93d320a9420e9aa90829d1f4d54747505fa77e4f4c82f5053a77e4f4c8295251a77e4942927d3bf27a6493a926d3bf27a649326f1d3bf1bc53a9e9e98ea6a09f4f4c9df904e9baf4f4c6eb8a07143536167568d849d073ab4741535da6aa2c52765d3d314094c769e98a02a07f4d5458b4de9805e3f5a73bc7d1097e1c5c73b51338b3644ca786d3d326aa4efc5728f0ca3f73ab483891faa7cf4ab46bc91de99a7365c8f553dfa7be186c3e54e43a09a1b9a9efd3df011a1f0404d80970126075c0ee926b1c86334c3e593e71bd248b481f809b011a1f04935931d0f9a390c9ef82470e763b2c3e284f526ba1cd47128c8d27220a349794c8da39e499c35b8d8b261a3b846cb843320963902669c7d319a60f043e78c8d0f954f9e27a87cd1c864f9c6f480ab26ea1f2c9168ecb0f8a15548fc92270e761f2a913d03f06da4f7c913809303ba071c0ed873519221f149ba80ab06da091c04993e91daa3d9c79e91a3209a12e47e4934b18fe3c62648c7c719221f146bb835727b231c463f8ea8a7b33f2482693d9209a1f146319013202a3f6c6ad877b0fa64ae414681d71926407c6e583c71ba606940d14c91a3e648dc7b38c9126194f662ce938a9bd34f9c6f485550f8937a63e5903f0f9a390c9ef92270136024c04681d703ba071c9358fe11b3e37a47b384f51ae6367c93581dd03ae026c04687c127be4f643e7873b207e4c743e68e4306da091c39a92051cfe1b549d28d8b0baa48d48e6934326d64c34720909b1b2e1ae43e38e871e821b346a152059ae602343e0809b24d61adc759866123a137a63e087cb27b21f3c39d931d06da091c6f4931d06da091c9028ecf18da3d5c9bc84f527093d5e9c79391051a4bcc3e24de98d6e3acc6f486611b561cd49ae8f570f9e1f2c39d8c791c4a3f949a892a9198a408c3768fa31ad634ec9f24f579eae31b478c4f578f9e1f2c39d82471c4a3f9493393512552362c81186ed1f4634ec37a8f571a423f446b68d7925594fa608a930ca7cf40fc04d808d0f8249ac98e87cd1c860db49ef8247038e076c05690a720561aec3e593910c9a198c3308e7f0e76473c64487cf1b560b7c152935d1ad63cf476a8d731c824f9c1ab93e91f663adc63890e51f8d4fa63e5828718fe3d4c2138fc6a7cf39fc7678c731b85350e6a18e5ca7cb35e4766535da6864de281fd03f0f89390e772873b0f954f7671287cea07f0f2c1e083c91df21f1a77fc73b0f954f7e9ef87cb0c3636329bac77b0f8931ee9568fd299bf1f4c32690aca6e30f249b84ebd89624c5a642c42d224932d6830905da0ba37e29ecd35f0fa60f049ec52f38fa61dec9795023a6be3f94954873b0dc9489e91384f520461cec3e550238e56186c3e552bb8e7a1cc2641c73b0e55489e27a87cd048e489c9ef809319061f1c3e592bb1ece4d0c84d52bba4d607740eb809b011a1f049ef8c830f961f1c1e492bb03b6077491393df06c64e0c04d926b011a1f0464187cb0c361f1c1e487cd048e1754811935f253a1f3c9c2909b1daa3cf465a82d326f232146c587c11e7a08c465a8d6b239e03bc7c252bb8fa6498c64692ba99a71f4c1e0828d26314e163a8873499074f7c04687c10136025c04981d703ba49ac64193850f95320e3e983c126320a343e787cb191b186c9ec53858f9a023493593850136408c3e287c1253a362c2ea85630b76091c9c98c8d272239042198f7f1cfe473c41183c907960b5c6c590110ade45e2646d35f0f9e091c3e08f63191a0f046414c8d8ef63e42641c28d239d4e162b187cd048e02343e090230152029404d926b270a39fc36c8c8305a24e4487e53858ac61f3412387c1270a1adc98e8d9327223fac1698d5b22f14e1630d87ca9a8b0914169522786da1f32811d02309d2489c9ef873d0e56186c3e55227a046489c04687c1012e075c0e781dd24d61f149f18d45058e41a48104d459a8a41a470353e38ba6151c86953e186123dca9ecc6c9242a40ac95e9020a44f408c04687c124d60f2491387c70ba6434c3e25023a0464f643e25023a0464f7c9f093e2a0471f2c935809b0126023405380a903b6071c0ee81cf03ae025c8119385014a323412387cc991b1f0c6468cd30f823af466f8cab1ad631e46378c7b1f8e1d1c9ba8eff207e39fc71e87cd0c4a209478a503f9ec6198c33090ed207e1f329baccd70baa4dd473f8fb2a6eb1d1c07787c11ef24dd478d83670c4a3b9275ec7c1253a323475e8e7f27ba31f49af8d6b0f9e328c9d287471b16390c27a935c9d7b3d8c33086630c361cec6d58ebd0e694f8e3e5861b1dc94f8639d87caa7bf0c8418f8ed4995732ac6538fc89c870cdc7218fd0a6eb03b43ee8f7306121f329eed29d1cfe4d7c3e793a51b164f743e6836d26ea3f447d98e4318de38929eec61b0e763b929c2c2df05d61f3c3bc864d0f963ad62ff93b4a0471f0c64687d3216640848118e0705920b1441392bd058e356c9ed87cb0f9e428c2ff86c91d46) (ReplayFast.packedGroup 6 0x1afaa40ca1324de4d42a3fd0671ec2501a790c5d31e4151f63e883c125353a5e3e080e11d2d32f665e8cc526d93e3e3e0830b1f1d51ee18182f2a0cb282450990650f893df60ee8f7ca8f343b499d50cfa19e1f1aa3bc7bf12723792a3ac2ff2669417e3e2905f1e9a3d128b5c7c9013645aa7d3c3e50c9a1f4a976d2ed1f4d51ce35a8f74a8e31f1c3e884c922ba35267a0901b1a5e3522a37c5d1218a3e62a36cda91af24d9a890ca13192d362636b879f0bbe36228d2c261234935268008d49224235b26fec45f1d0d40c63e08949206136166c28dfca8d7186c39654698906404a752c0691d49519e7919426a2471f1c2e885472245508e82e942320a945ce8b98d4f1d45509e0469426a8cb1d0438886eca5b3023c96c5463a62a2bc2a12d42526cd4dfe364937ea8c3066c81e4fff83f63ffa891c7c7097a166c891545f9da64efa895c69d225545468769150a8bb1b6c996545b908e3a1aa2cd2851ad134ee9c186ed0dca34ec6a754579b160b5aa2acd6928a712c43724de19e4607c40f55065a0ca50ba885c7c10112442a6f9cdf31bc137a63e48dcb26755046a088de8a15348cc85493f4a2473a1c4239122a8a3325c9a8534d92c24d344af4f8b90623e2aa13c1f1026e509aa27cde320c551365828ecaa4431f2409b9220a5632584877895ea0b32e8482c537fa6fe4ac430b860721a94e1e5689386a89743b47bb4dcb890e401c8769392a21701bc7525083967a2d3a8fec79f23f941fe4f1818913c94e1e787935d15ca36da708c19b1c214f0e36493b51fef21047fb4e118f8e085c7085411943e1f1ca0893c3270d500ea0189e29bcf2f2463b8bcaa6531e643b9516793c6459c4f251a58546469283ac6890dae41d294dcc5b18ae4a6a81bc19d18b640da99fcc5b18ba4cfa67dc61719f64ca26d9cdb31bcd41f683e907e9bd736cc83f4d859b0a37aa6f9cd851be540fe81f90829e2340fc5944ecba07e2c9a6d0cda11d95423e8478ecaa63b27bc98e501787961f443d183cd0f8d38ce3e28fe3207238cc80b87ce9ccb1964732538f8db24e3a98cd3190fa5474697e91d0a177482c85d533ba6761f2279dcf3b0f913dde7bb87c89a87350c3e74f559eaa1f1a9e0c19527814dc69b887d09fbf1efc01580ef1fbd41a62419068a43b48743e452e19a064b82972cc5925c945b6633916ca3ef193c8fb53758a924dd293ed27d0f91391e72387d0a4e30c8493850dd8abe131c86e524fa49e3c427c6cf8d2216372aa24c4f52675511e3e3856108ce174473052958f82038c94a5445885e4492a0ec96112be50748a95443a18a07c47fc54418ba646baa1fca4926a137e62e885470b753ed67808c871f693d663cd8f58a67717442a38f74a85f50bc99d50059c2a432c8028d6ca0ab41546fc4f37832a082479b543d8d921b6435e50138db2404aa1dc4c520954bfe6d28e2708ce4bfaa1cd255213941d683a87c6a49f282492754378d92186c36050058c0a17f480254358f8e1e8423485dd09924832a19d3b11c493f067df87f11f814cbe997931ca6bb2c0c9ae54318f8a12dc3718d412029324627a8c90a85f508c51e5245a48a0b62a16c23f20594f0e7538d7d2786497aa15c61b1e2940c6753903113c94fce18593f2a853188c31092e6a84f083c0f54f4f8f023d3a689d0d121f635b268fcd1f1a2614b2a12cd7b1b51508e7a68a1ea8431cec3985031937e40c43e1541f80ba49eaa0ecd7d2699506e7e4904d0dc950663e48e491c4e025c79154179b163a1a7c7cf8f0f81416e0db905aa1b343647765137860a44daa08ca1f147a4e1ca08923a9e77174c79d54159bbe2f02a09c1ed03d5374e2a48dd2a82345fc753540f8f923b54793540d8f92026c79351f9a3f21f02a05c6c90c361ae2818cea727a640c44f14dfb94ae37eaa04cbc9255a2f2a921c3c11ace38149215245991231fc922540793da4c7283bd0770fa54fce14f93f2a80b01a417682d0a8073d1c4f251f788aa47daa00ce0525ca359a9ffcb0126b94ff6935935e9b7f36fc86553fba0c63a9a9fcce7f05e21b029fbc6c920554fd66cf8fa6a3ef152c8fb53f380de0b3a9f8cea714294fbe75390609dcf389477353ed96024d74592520fa41e4d729f5ce7b0ee54f962ff93b6a047278c4f2925f1af2459a773c2d905aa08ec773535194a637e29c2cea7142a289a929c2d91912494a7abc241059d31b6039937aa73f4e7c3984ead8fa64da47154ff384823fca89cd091256644e47564d438bfe1de48b9520597924f9c5e54dd3898e4b7a9dfd3bf1acd474e3be91d29f1f01cc7c74dcb9e523dd27edc42f2689404e364861b0d8542ae6b4846521553dde2ea8f3f10c23dda754c5ff0e761e043724c7195a23c32946c7952519415e6db9056a7b317748684fa58b8e3e929a5c5490a9635a279ecf8f0f814fa630d8734a7ab28cc9ea8a349eb3175c6c452bf8f92158c95f4dcf8f9213a42aa8ff89d073a0c6e78f589f7b130c7de4e0b8532382a648c5d10b75489e7948e48a3f349546ed51ff93a247fa9bac4f109864b7a646cf2320413d3e88e911aa3ff49448ff51fb9e2647ea82dd3d51ad54dfe323937ea3ff3a9c8f693d2a41f2b9456d8aed241d47f636e8d889fdf04247f753cd8bfa4f328b3c53d0a8235b26f4ca3314793c0e78187c89f0f3e1c3e44eb19d62))) (q (q (ReplayFast.packedGroup 6 0x15543318e189d4b0f8c75286b90c361f2a752c3e50f921efc24187c10f9a3a949a094e726fe359c94f8d73200e121c2aa903d1ed60e5c1c683e30bee4bf474086c127f236d43448c889ed7539c1cb83870f9e38e47f6537f87ca1f2424187c10f7e49ac1cb83990ef64dfc7b5922d21461f2a752c3e50f920f8c24187c10f7e49ac3e683970732189436087cb1d4a4cfc1f287c90f9a09a424187c129ce53c299fd33f0aaa35cc80390d50d1240f299fcf67267e3f8c3e7922d0efa428a81ec77b0ee53a963e6826907ca1f2424187c129ce53c43e687cb07ca1f2431293f904d2120c3e087bf24d6539c1cb838d24ce0b3c71c824704da1f3c3e88ea50efa470c94f87c7207a3d9aa78c06900de53c2752c7c101c23a929bfc06f267d3dae0378fe29c730e64a0f82e329e13ac6a73839907ca1efca0f90eb0f9215541c683d307b60b8c170929f2546359c6b780291d62389471c84871ed64dfc8628365287138e63df87c90aaa43b471c929321423e64862909d19460d9492a4e399b2e31baa0fc06f267d4b4e95192d3283e359aa78d29f1acd539e41994e729e153be82684b91f7d53c662f8c5918ba4efc3e652838ef64a0aa73c3e50f921f142aa94e70f9e35d41cb8387071a0f8c1e983db10664aa46588cb304621f2c3bd94f10f8a539c3e787cb046232cc65883e51aea0e5c1c683e310660aaca7787cca9e353c46338e39091249ac2419007090e4a043df87c10962383491982a505f240b432c928325561f4465e87c729d2524271cc7cf05c61f343bd87c90aaa3fac71c936d2532473c9338f630d76362c03586630eca18743e394ed098635a29b6c7c1205a196494186b90fa247a430e836d1b2e3f449b687bf19a2336c637916d1c621f1aa78c7cd0ef61f2c1188cb319624aa43e485551aea53c41188cb319624aa46ba87c9054a53ac3e5861b0f9a1dec3e587c90aaa3dac86285c10b7a31e4a3292831ff61f0470c86631e323acaa78ce3929e21dec2aa84890906401c24387c1096240b473291e91b2e4542a78d4f10f9a0c2c81692830fa24de41b68c751ad553c63e091cf1ec61aec331861d1ad212c439d9316a2db45b40da81b90fb931be2aa8d690962454278cc7730daa39ea63cc7bf0f9a1f449bc836d1ad631e40158f1918de3f82941c659250553ae3bd8d75200e12c48d154ef8f921554a77877b0f921554816865925061f449bc836d0f7e01846b5803529d553be3e08483239e3d8c3318e199c321f22a76c7c70ba64832a75c30b1f3d386687690429e633cc470c5281a00e12c4373537f8f9215547b5927f218a328a65ecda31b2e4542a73d4e7196632c495483e30c9a0e5c1c683e50f9220cc3e58cbd26fe120c3e0902d055a331c3e2877d27860bb43e6925d06161f1c8e19280a6ff4d7c3e552818f9a1f449bc836d1b8635ac6399280997b0f943e483e30f961b2432694e7196632c49548397071a20cca4787cd0f8232f41f1864d07ca4dfc3e44cbd8fa247a49bc836d197a53ac6ba90071b2e13bc803904b0f8953ae35e830b1f3e00d433f8d6b00d20b6c15693c30f8953a60da916ca9cf0e5ca7187cca9cb13148a84e318ba238c28a6cd33229a35b292ec3c724b939e63e585ff0f961cec73c4db18fa60f048599026a96f52dc31b8db0a9c70c9c77b54e189f21d443984ebf8f9207c475f54dfa6662174a674fbd8a923ef2a6ed24125d1536e30d86bb0f7e018471c4f43942648f45168f42a9b3319c63080691c4a0b5295dcd9d2575535e145824520594096171806901c24092a17c62519061f2a7b4d04d218a367c2818f68a09f37b483989d9280e2854827942f0f89329e0878fc1194e3f4aa6ac7d1048a0c7c9b854d38fa619347c84dc18f86136c6e052d985ea4b62a68c5531f05533e39e872aa07b066c81e87c5245a017488c54cd8f8605fc015941aa8471b4417a9172a2af12c48ab5053a0a6508a7e0cfc10f85532e3e68fb3104a38f2a64c31d1e2943863e7864f21c1531e17b87bea98b1f4c7208f90a55f0c74957525fa4be3d843e154c3995a32847dc54c18ac63e6a8bec7d30f2a45f2a5fce251fd9327664e8ca91f714ee69dc92c51ad152f67899059a0b22f4276dc4291db552ee18587c0a9730f0412393f31ecd52de8a586391b6152d63e5874525d952ce11e8fd0a9631f4c3bc8f90a3370a1c8cd54af8d923abc8154fd781163f5aa56c73d0f8a1e0425c86e50bfe1f2aa55c48327c543e687c9038a9533a3c84254a79cfe0c1c6c954a58276528e8588178a9434d046b3549f8c86523aa4ec5bf09723eb27a5c03f1e95353e29b8fb0a42f1f2c2ff8779242e353a74ace950f95526e6da9336a6a71e049a9549988d21f1a69fcd3f0dd5525e3e985551c554d4e3a293529a5b4bf48614f799ef234b46df5495806e0a0c13d4e518e8a12bc72854938e7a1b92a48c343067a1f7297bc7d30aaa4bda895c6432255523e36c84831ec552367578d4e9fef352c70a8ff6a1573824855539d8fa20f049ce548b8f8200fc10b8f8ea033403c80c88650f8d5226244848728b1369e6d38d68a90f0efc3ee54858fa20f048f5529b9cfe0dc43e8929b1b8536fe38887131b7d4e3e1df93e09d9f3adc01f8f7ea8ab1e04a2a4ff98b7e3fd47fc529b8fa200f401b83c1048e4a6c9ce8ecf1c0a4e3aa41c6c91d5e) (ReplayFast.packedGroup 6 0x3b7c96f8587221944a693583e5215e1efa78cd26b1e320f948948195215e1efa796cf671e5944a63e38f1907ca16b42d787cd0906121c24487c10f7e4d0426487c528ce4b7c8944f198f8a1f4c3df84830ef64a7c3e3948b0f993fee76f92f2a9631f4c32694b0a6cb1f34185824726c931e65da86f5176d4bb63e586c925d953ae25c873d1a99456639e9158a9331f04794820729323dfa97dc79525f6218c7cd524ba4963a645a64e31851247128b6c3e304ca4b62872c4e721c93e2e3e98f8b1dc5334635b86c124d6429c919536d848e0c2c16d54e99ab61dca65ecd97022e3d02805c0ab015a402a7d4c7c321ce3ea296cc29325b14a0610b803f02f148ce3df8e0d246635aa9c6d38d1c81328e97987c4a90f0ee4a4354398fa2091c84d4cfb9b6a33ea8ffcded23fd486690c93d30f854f766338c61264619349ee9266a09f341468191c7269a1f02880cd69086644026d0cda113c6423c6f789bf137a204c4f24f319e621f3a829d0530f89539667994e49fef3fdc3e7546fa8de1f2282ad055249b493482754dd98b25372809c64320254ca632c9328a85f0994a1754e182865382790cf210f813ffe17d8ffea8bb176ca2e4f598eb23d62a24d4490f913ad675a87ce9d131f4c74490209fc71f4c7ce88771f214ade95b87c699970a5c665502580c24092a2dc7c728b6406aa71c29d29c542fe13390bea68309a49a051fd8bc647f28d2c323234940de62b903699f733d467d547fa8fe4cba7c3c7c9032a3e1a97dd2fb0fa54cfe6328c6124bd4fe66358c6724bd3bbe26f8eeea1ef1d2c87b4cbb996e32ec80e53eb8d8e4faa740c77b0f894f0e9e187cea7d73ccc9f54f6b9ed609943e64f6b8f9618946c64eb19f4231cc7cf4fc39f861f0aa57c77b220d4abe90590170ece4082a60d4c10fa547fe8ff92ae9d9346bc6b651a39ab6468c25887c4a9b345048a651fb979e30148fd4feda552402a824c13b0f8538662aa877b1f394cde3e68265266d3bd63e187c5097215348628ef5228244ca99bc371266d442e3e08307007e36e2752c15902ae3f7271cc0e120a14d1e1189346a8d3190ca344e339c661f427f5c2e31fd553c639d87ca9aaf01746ab52179efe03a424e4ff99cfe0c0c7b14e678f9215547338ff8a77f1f4c915c6592455534e3bc94d2a5971f142aa87c5097216fc8784ccb80ba5182918c4b90ef61baa709c7d1216638ce11e8e2ca353317c62c8e05078e0b3a7b4ce7f060a1aea69dc73b1dc9392e1938329073a503a957c9d10f8626f47b093faa6ef4ddc80e54e78432366a69ad2a5200e121c3e787790bee4bf469a8f350f894a962448e41200e120c3e092a529ce1f2c9838db5255e1c048e1910d24161dcaa73c77b0f894a962448e41245134d62448e412452045c3e385630f8604ec2448e41200e1efc93d8d35022e1f1c2b192a5021e120c3e087bf051a472470687cb0f8604ec803848909061f043df926b260e1ceca7392a7209a389485b943305c20b740198fc103ee376c10c8ed09a6b1f3c2fb87cb0e76539c85186c91d6a34d472591731a763da48d4527b8ef61f12725c487200e3abc7254cc78d461a943ef526d8bea49b294fc7d30a9a1e5c70f527f8f82039c1808f5ca96738347b894b2a51b4a343e183e50f9249fc3e084830f8a16fc6e7527f87ca1f2493f85550f893df63a891a6a4ff0f943e4928d0f86136c3df90430f9a0e5c1c6839910660c2c3e285bf1cce49f493f90a11efa1f1c2438f29252601cc94a8e971f764a7c64f8d6b04760b6c66382df24f638cc3e7922d1c2615c43e586c9095a48c2663c7cd1ece0c2c11d8cc719964b2c9df50a18f9215548504d438f9e1f2c36487790e8a3ad46a19216a9cf121c8e052778aaa49da95fc7c90b7e155495f90a11e523eea8c4d1891c4936ee6cf8fa2a5471f049518d670072376a946d28d0f894df616f823b239d4a3694687cca62f12e498b523380c248ca946c3e50f921554946937d0f9e36ec3df83e50f921554a738397071a0e64185941f2942315ca788e3905b6091c94187d0a51b1f0427a9042a6fb36ec1f2937d0f921964946537d87ca1f242aa937d1d4a20cc3e8836d208233249ce82470efa36ec32c83e50f7e4aa43e48555072e0e341e983db06163dc4885806905b61a7c17193b50f95442e18594e7072e0e341f287c907c64a7c6b594a1006a35c4037910b1c3248e424190490d6d4df63e084f5208536ee3df94e7072e0e341f28dbb06164df47f694d90d921f2aa6cc3e50f923fb4326877d071a3a9495487bf29b20e5c6dd8e4f24ce470c3e394e71d463b24176922d253e5184a50537d8fa2091c9f98c8926f936ee3e485550f8213d482154d99fda3a941f287c90aaa0e5c1c682ad29b23fb41f287c907c60e5c1c68ea5055a499c6c58dbb0c9a155472787c1271a52bc3e554d98fa24a3c3e084f520853fb63df94e7072e0e341cc87cf1fda0c2ca0f94d926f93fb61f287c90aaa1f0427a9042a6fb4a7ca50cf6729413fa608694a49d4b3a947f4937d0f9d4dfe720932a9fd33a948538397070e4df47f483e505c64a7c3df8ea5214e1f343e4855529ce0e5c1c3900b00ba3d9c6b393410f8213d48214ea58f9a0e5c1c3838d07323a9432686590cc21f3c9bf87c10616536494f87bf1fda507c7b38eb0a6ff0f9475286610f92)) (q (ReplayFast.packedGroup 6 0x4c1c9ef87bea60f1f443a881d703ba45f498392a70fa2132480052a78fa24a9c0eb81dd22fa4c1c9558e7724d61c54915808d0f7d48ae3e085d308d240447c2c7c108d2174c7c252a7a5564a9c91587d125061f12915d2a703ae07748be93072556196491594e9051a4662680cd051a02446a953c1d703ba45f43e983c71d1134de6b6913308c2165a7c2cf850db234dc76452ab8a8e1f1273bce7727be1efa93dc7d307863a2291dc7c50aaa3bca73bce770fa145766b48eaf22b93dce1bd8f72a2fb1f148be85550aa2154c3e9923b24f60c941918ed50f7d49ee3e892fd20b934d6376884f0dd1535635d88750d7148ee8be85550fa60ca41938ed50f7d415625c8510a2fb1efc04b809322fa13d43e58da38c361cec395517d9da61f4c8be86591b45414e50490529ba713ec6e9511fa23e1f02914d2290fa5331e6638b449cef1d4473b505d89ea1d44394547fa43228248308ded28fe41943e2905d20aa4f5491d8d7d24bd37162e68dc4a4ab1f0c2df8e529ee33dc419d834124a93d1e4f289e3146628d49ea85a51e8d3a069a1939ca00736d412390029fd71f3c0308feaa7b735ac858802b1b1d49c64348f52a54b06740cf945f1ece00f48f24c838c36320aa5bd4b71ea5496e25c8fa89ccf198433187c921ce399a87ed2f11e89368e86487d0a5e34f549784faf90ae3ebaa6bd1bd1d5e1aea85ed2ad276d53063e8836d063a4102807c28d1c4a0b6a697c5d51e5217446e487c6a59f17449674e8b87823a2a80dd01b1a5e3d02957ce87255e403aa5ac42729694bc67a6923b0f8e35dc9e38d6aa8e333c475790e4a44f53b4913920c9f0b1f0423486d90ba6120c7c252cd8ac64b327a8c6610cc63904795924899cf0f749c74ead8c42188c7564ce999d2339c7a8938ea1530654890c7c5141244826c8d13328b5507e11f82df05a5328e3e184b90e7a53ac7958d3ea86f190ca1b52a39e52174472652e3a4521f4a8bbd17725c61f4c32c92f30f894b8e97187bf2782120c3e052e38912121c3e685af0b5a1f1c97187cb07ca1efc24187c102864a8c39d926b0b5a45dc9a081f1200e3abc84b8d750bea328c0f5941f0f7e01746c880c721524272a0fd41f29414b8e97187c4a83f1f143e88d73212e0c743e39307207a0f047445307a02e1e647444ffb8d9a1b1c8a552a3a5461f4c3df91771e3216b42d585af09061f049e087511cc1457684b926c9a7b44cc3e24e618f8e398423087a1099234f48ae8d6d2196181438752a3a2ee16b494187c4a2ef120c3e087bf22ee4d043e651778b5e16ac78c91770fa24a8c24187c10f7e3fec2d687c527821f1c9719307051a3c8ca0f9319202e1d44a384ffb9ff6356c8bb87d1091216b43e98f911c8239ac3e24ffba2ee1f443e28e6b1ff645dc3e887c51cd6120c3e087bf254616b49e087c7260e4bc49a087cc9ff73fec3e952f1851a0f94791941f25e14c1e3cb8edf20794a8e6ba900722ee1f4473587c4a2ef45dc2d792a30906121c24487c1260e530462e8d7518b20c7c12290bd1ad2535c1e083c90fa61f1c65d87c4a9af535c71282a91b62368c6e587c49b471f1c10480730f8a0444a61943b1b45530698392a30f7e07c424187c122ee49ac0a194c11c4a43f48db802924b6427287ed1772982389498384830f8243f494787cca9834c1ca6087bf09061f049a087cca98343f4a6084830f824a946b38d7324e23b7c65154c18fa60f9418e8c8ca1fb120c3e08489202e0f041e487d30f8e4a9487e94c0a60f4e4414692f30f8943f66b38d731c8132d63e38a1d1e9a32d2951d2a309061f043df93410f994a8e95182630f994a8e24187c125464a946b381430b5a120c3e092a30f9645dc6b983211dbe401c87e8ca3260e4f6c7408db51c4a53547c852a58f7e0a3c84c8d570f8a1f1c0cf8cbaa9ab0a3481652a38fa60f9418e83c1051a40840ce819f1ece1f3265dcdcb0cc24bca903c3c1051a47227d3c28d1f21328e7918ca2a2ef49ac3df81f122ee4e52914c77b1fc544a617a9232a5a700cc6ed4f198b5a3c643e792d307ca52c2969d2d31e321f3c89487c720ee48a43e652d39e321f3c9698fa724521f32969cf190f9e19343e954979ab61d8c80f4f199e32525a98bc745262d3c6678c866122521f1c6e587c49e333c643e992290f993c6678c87d10b5a49ac2d781c907ca07440ec87d30906196476f93230f821efc6ab92d3240e45e2969cd730f7e1f043e8836f23924b4c6b98cbb1b2e412c3e252d3a5a60c7c12294d726ee50ca65dc7c10fa20dbc65d8d67254600e407094a4a92f525c1f292f30f89525ea4b87d324521f327afc30f1ebd48a63df84830f82509c0cf819d0f8a44a43e385ad0b5e52846ba900709864b7aa4bd49722521f1c78c87d10b5a16a42d792290f8a1dec81e92df09625352914c4891c8248a495281170f8e043c1b7831d200e12247208d350f964c1c93d8db509061f043df926b23864aac7e8828d23924a9c7068e25216e50cc019802b1f8a07ec0fb8ddb19b6539aa6ac5831de5525e97987c4a2533c642d685a90b5e081c89481950322064c3e294970f7e120c3e087c50fa61f443bd92f31c3e3f8c9348edf2646472496f84b100e653542c38ef31d724a8aa4bd4970f9d3ae675c8e0ca2533c643e891290b5a16bc3e287d309061f043bd92f31c3e) (ReplayFast.packedGroup 6 0x3a9c3e1910d1cca1f343e28f472902379485492812152379499f93f922fe1f147a39481090617444f189e50a86063c83f920b09ea3cec64887bf03b206540cf81d70b8246ec890824324de11a48fe9257077a0edc1c78e0f25ca44cc2b6856f22964aa46be8d810d421f7477582fb2465495e12184831922278c4f2854323fa1efc27a84830ba24fe499f830b2802381492b92a908d217044f189e50a7e3adc28b8e3f1ce653b4662859f0b4215bc343925f204a3cc292bc52b24ae332492f8069201e404c3e7526f8f7e46ec1e0830b1c0a49bc9228e3ca503189490584f51e76067c7b38728a027404c3e5526f8ba213d429587bf24ae46ec70292529bcb315c62f9120a7ab4cbc854920b27aa1f1c83289bf0f86461c75387bf1272379427a8f3b033e06749b28625221a1f347b38728a7ab065499790650f86461c75390a9137e482c3df89391eb63792886ce65137e1f0c88687c7032a0f0c3e28a0914924d446f6932f20ca52045098f4727aa49bc753906313a24c443a88cc30f9a42c4940510da21a42a46f6932ea21b4434a1f8c5c99731f3c03082ef05f23f92a1fc6250ba24c4473289bf0f86482ca1f87510eaa1d3465c8cb3196e1f348d287cb1bda4cbc3df893920ca471c9fd9219032a07140eb894b0f8a120c91a85c10b7a529c1e0930d06164e7416c82cf1b2e50cc8db54a788d2535436387df22961e3c95b4c5d8f961f348869311137e1f0c905943f0eaa1d3462e8c5f048637b499787bf127241948e393fb27a607640ca81c503ae252c3e28483246a1704a5387cf25b21f3418594a70f9e1efc30d84f51f3e032c067909d2486367c8e69388a94f120c30d87cd28d2529c92180cf1f3d4fee4df87c30f7e24e48e38ded27a64fec79d894aa21b443401d87cca21b4c4473289bf0f86482c3df89390052022c8e38ded1fae4cbc312906521524f4c2e8910d12964fec3e682670eaa1d342418f5b2176510c0ca81cd0f8a17041e0824720824c34185939d1f66365c6668e0d213a037c8dbc7cf1b16364c74386d522954e262418469291e535432b865b0d8e452c9c453fb8a46144c4e889e527f53ace77f87cea21b189488687cc9e93038403480de9ccb39943e887cb063a3a22732c7c51cca3d244a48de3265e42a42ea90651d66482c8db819503ae43446c78c590f86315495a939f069e1f0c3df80291292378c4df93830f9645448b38ea720c64ba44e84d8f9b1e18941ae905c9b1f1efc62c87c318aa4ad40148d8f1292378c4df91e502e627448318939206146de7a489491bc64cbc73290a924163d6a9cfc75109ea4e7a7adc4f52085539e6358c65297e1f3a8a8c5fb0e2a34d27a4ceb31e92022c3df4f499e923acc3e5915129ce1f0c7ad8147236e1efa7a4d0a91bda4cba938d2711e91454601d87cca9cf1894a73835d20b939964df894b1bc64cbc83287c10f7e471c49c9218a9031f1c50f819514122924a405411a8224d42759ceb31bda4cbc89090a9064e0c8c82e87d09d67186c3e550a98f92292c8549350a87f44846f6932ea5d34ba43e651219e464484a1f510d84d241729a7d34f1f3e32241b8925f13a24fea890d0b922413ae64ec9406a4df1f1c50f81a724dd32d649c9218a4df28cc9374c97833e066c64b943ea45f1cac39a831d245d41963e28a0920ca4d4465a81951491539e3e48a4b26a242a46f6932e98db31b43e34fc5a5fa4172722ce450f9146667b590e8a1e717448794dbb8ef632a29add01707224d6a910c19524413f863df92171ff93c6e0ff820b0fb943be1f48f74a72b366c71281f701da4e52783cf070769382e3e983e32172382a86fc7cf0c863a8aa3ec7d106ea51f2739c5dd08d24aba804c6030be24022888c5dd08d24832800ca2b148153a675892529dff1f4c1e0828d204d3a2630d8d3aa4571f4c3e4922b033a1efc3e88093012e42cc1e08e891dfe186c3e54eff8fa61f241f28eff1dc948ae3e487bf0fa21f4c04980971bfe48ac3e494e90f7e02343e085dd1daa025c3e98dff0fa2024c3e68f6725d6090c3e5861b0e76400495487cb0fa20db43e987bf0126025c85983e5191e49ac04687c110020f048558db1208252140e981cb22220eb41d782b105520ad46cb91f3271e473c9578cd71efe39cc86f90ef1e363f847668dbaa9d31f2c30d8d3aa4571f1c0ca83c326321f2c30d8d3aa0031f4c1e08db105524752647c7d3032a49ea643cc87191e0b529c0d38109ea1f449a187caa7034f7c3df4e3d9d6e38f27c2c2ff05ba4f22953c5cb0b753aae85387cb0d7a3aac33194d6999f333c8ea4e158c4a4d929eec06b27b939de30d8f149ef33de43e052ab8ef24f92823c73b27d13a2e74587d2a1571f4c1e08e889b8b16f46e2517d8fa6498c4158e88a60f0a2414c829b20ee1f3a654d017078e3e727dfc7c50f7e026c04687c10db249ac7df86b70c46188465487d1012e4c1c3e3917d03ba075c7fa928321561efc04d8ca90fa202343e086d924d63efc35b86210c463fd494192f3260e1f1c8be81dd03ae0f1c74450ab8f9e42ac6b990469f7f4c1c3e3917d03ba075c32c9032990b321488d4ca9a7be1efa652cca519523efa97dd2fb0fa54c1e983808d0f7d4c1e98387cf0c864aac73b926b0f82174c23486d9235e385495387a10d2a18147c29380a54f1efc9ef87d0a60f))))) (q (q (q (ReplayFast.packedGroup 6 0x285a8c3cda11431375e6d08dd6a11f423c50c5061a11e375a90cd21920c1419e90c8a149bdb37b483350739bda41ca6f1cde320cd4f269e49186a01340246b44eab85ea3aaa9edc13727b549369269052997732ec3e94ce399c633a299cd33922013b7676e87d0a243099489051d38c9a474a9c8c659272149c693887caa44348843e4519985124662a69d4d30fa54f7632c93dc9c3338643e94e399c721efa7afc2131ebd49e63bf9278a933083ca4c4cf399e651c26abc28f1aad373e6e787c8a7434e843e952959e52362c0688f809c6b38d43e954e5a12e523a936c6170cae49b292dc7c30b7e496a7e2c6c71cbd3a6e0f88e9a9b6737ec6d950bf861642fa7cdcde320e540063e38a1d1e9a400273ec5bf0a8e43cc73e8edf0ac61e5c82e8f9a9f5f3ebc3e1530fa5fa1cd2824d4ad209131ce6398d6a9b9f16fc6e7500da01a1f0a92ec6270c521b027b9c21906223dca82ed05d09061f02705d16517a1417682e87c50ac6382c81e8dd31dbd466617a9198a0bb1f342418e0b20ba196493b87c4a0bb41749358e0b0f7e49742aa87c4a4bb4974991828d0ee61f3c3be87c4a4bb49743e7930f0f89417682e875109ea1cc470584871f8a1884358856729ca1b843b9525da4ba1f1c03983c7061646a46659295073a0ca4a5092650f894a5618592951dce332c8d48073078e1f1487591a9290242e2875d0eb24c9382e3df8e0b18b63a443e2943b0f2a1e5c3e384830f8201cc3b28761202e49ac8038487091235d43e692950f9633ec63682cf1b6a516267dc0731dce1f3c36485f319f63a8c1689405198131b63ca829f07361e5c3e3901718da43ac3e18e4f2142327c94950eb80e643ac7f78c7c9c9f1f1c0398e4f257d49963e187c121424afc7949293193e499285fc7c70f8201cc1048c6d24c9382e24187c106161f3262dc7970f8e3a443e2943b09061f043ca926b200e35d485c87cd29030654a40803b0f8634bc8504e91a876121c7e2543b89f650ec3e24c7da6823d5a7ddd2df09621be43754e4f8f8e08247278fbaa067193481954418f824ce4a204d418bfe1f2a69ccd391a823a1aa5fc7cf051a52fa93dd27b0fa53b761e08edc991b32343e952e18ef652bc6b6886925c14a9e2a385bd254d444688887c6a40b1f1c2a385d321a14cfe4f189e5267e15049025173a24e45ca639cc7318fa3a4295ed2bd26461f4a62fcc5f18ae316c3e98ed31c1536de71a928d063a0eaa9aed35d15ca36da967c61b0f9552069a094809eaf0c2c7ab4cf7a5523af2716c7d1048638b267cccf919e233dc3e484f5200e4b3a6c1c7111b053ebe7d78fb09f171dec7c54c5980ca0b4aa42cd9709924bbe977948498ab1f4497a91eaa2430fa49304de5a18a16fc7c44e85a4d64e047ba4c878e961ce439a4f5d8f820c147ae52f78fa6191c97b527b863a49ea9bdd08115a24c4a92ec08d0f8e08240ca925d00e60f1c185823b26f6321c6b580e3006a037a65fced529bb359c7b3802929b94be697c87caa39b13dc31191cca66f1f3499b8265060e00fc65f8e84a7234e443268de52791418e3e6824120c53a6e0a18e9aa30f0b5c8168d8b202e3d02831c2631f3d3d6e7ad87c8a7a727447b08eb89c6b3b8c4198e34a063356c3bd92b89ccb17fc364915b22e547fe8ff90609bcb0b7c3e74ee7878e3b9a9c7c37b271d321e3e3806b190e3eea773c28d1dcd4a9627a87510e694fa627893e8a90346a485c506589ea4d0a663ccc716854ebe32c9323275d42068408ae515e14cbe8b892d8a7ab1f149ea89491bc64cbc83287bf0f8226fca4092a527aa25246f1932f20ca1f0485485d50f7e379473289bf0f86482c49c903127a6418c4b0895f13a212a425387cd230e448462a8c59027242fc014803d1eb632440ca92910b821f2c312945d0fa2091c667828d257a502c3e75121a30e1f349ea8949137e1f0c6f1932f20ca399485487bf254a24e49e989610f82257c25384a92062418c4e885d5241644847828cb10c4a32dc3e58f5b192206542e0945d199d32c695293d5129226fc3e18de3265e419473290a90f7e24e49e9903120c627443e68f05224213d47f98cb10ea25082a40c7c72902458c9e3941d1969333e3e8837507823aec6cc939d1b2e50748a98ccf1ce1517627a875128ba1cac39c914b192e1f7a782d3d51292378c997829d224132c665887d107820dd49bb8f05229d461e9ea89491bc64cbc85484830f814a969ea89491bc64cbc83289bf254a2744831893920614a963e193d51292378c99790650f8242a43df8e65137e482c3e684f51eb61f2c49c93d326860dc49529041273a3c166649152a7ab26fc3e193d51296378c99790651e0a461ca3b8ea69e0b4f544a58de3265e41943df91c71e09325e3c68efca7ab4f546f6932f241642a40ca8f5aa7ab482c9ea87bf1bda4cbc83290a91bca1f145048a13192e1f343e890430ea213d4a10d4210f95410e18589bf0f863d9ca50829d0482410c3e8875109ea443c3e385d522be44f46a48eb7269d410e01f83711f3d539e3e7823129cd35263e885dd0992405c6a44f579ace38147ab51a9861601cc12091a8a7ab1efc8e393d5137e1f0c90584f9127237b4997906521524f4c0ea9043129544366f69062a7ab37b4997906527aa44344a587bf238e3c12886d32f20ca26fc9ea89d120c6) (q (ReplayFast.packedGroup 6 0x3eec76f8d691d5e4394213851d20a95016a0e94950f863c643df83e907ca1f4c97986610cc638643c894050f8e49e43e6948b0fa636ac6e28c86a0771f043e6903b20ad3d26185803f1e9140ee0378dc6a38b0a247b591c49e671f0c0be81f72835321e2aa861b1b563f146438f32a0f7375c83d8a091b413cfe8768f3ea83b341ca0e87bf29161f32a0ec7c7283a40eca3c941d0f8e4bcc33186611b5637a2a3cc7c128f23a44a4a5395848e43247c99017235a4de49ca503b8aaa174c27a903aa8f350743e3877b23864a7c331866120ba51e2a02d28d280950763e6941d26ca16fc3df8e45291550763e3927d26cb341c9b287bf29161f328c5cbc91796462c1a3941ca6cb1f343e3854726ca1f2ca4a87d3244a0c741e087bf048e1cec90387c10ba64f343e7828d29721f2c39d92d5254952e6a5c8d7723d152e6a4a87d3063a0dbc9ce828d0f82174c2418247078238948e791d528763dfa9e6c7c7292a1efc9129365240e1f042e987d30f961cec18e92d50a8e0f0436487811d2a4f348f594c11b2e37f486d53cda40a4f32903c7d30f961f0c09d873b063a0f0401f934106163dcc9f99207061600fc12387cb063a0f041b785ff1f3e52e4089947d1e3a0cda903c7cf21560a347ff9207275a3b2c947942d075a0b74154945f0226324c7e094a49e3b1c6469a4f818f961f3c2ff87810d921ceca2991729b871f2c3e785ff0f02091c364831d0782370c16c82cf1d6e478c6c58f7f1f024a6c78e93cc98fb51445048a12a6cb341c3e09495244a0d7c9b24fc19f8208147684fff86ce3ffa7a7cf4f0f9548963e890650f9543663a284e309ce47029e6c781279a432c86c505ba0b648927f7cdc70f81341e27a8f76a8af1b5436386baa14b2cbc8524e579cfe0c0c6c954958f96186c69d5395848e0dd49ca94951c49536e7128e7f29b5509667e8d0526ce50946898e6f05c6405c72b50a5a14a515c59d4cff965e42248428b3b1d322c6c6ec5457a8ae3c42894cc6918ce31843df808f22514fc603582e324cd3e9e95e8fa6a7f3289c83393f927e137162aa8dc49f8b1b547e24c6b98d631a46d44cfd99fa33fc9b34d059a0a341c9b3529398c2318c6d44c9f8fa21f4c7c990c9202e330aa58d4b10f9d42863e992f30cc2198c6d587cb0a52411a727d3bf0fa650143e887cb048e0c2c3bd855525e64c7c33086630f9e45e46d593a5190601bc9a0905702263152660c7d30aaa48a2a02c7d30f2e38626b0cd610f953a8e86e94709b6b1f3c58e8e99279549e6366927898db362c67d54d188ba114ca684d2b9a5640528f4d01f23d23aec6ad8d971bfa436a67dc28d1c4a499a6fec59d1bf944e66e88c07227150ee3e5861b0e76148429487349d231f343e893f328fa415a62dc10f2949360e3a587371b054fe69fc941ca15f4e0485750b9a7be42ba924d1d5235d343e6879248a9031b2486f50558b7e1d1482a54a38f8e151c230859d202134461dd83aaa5170c2c9458ff89a2f345c68850dba3be436a69fc7c30b7e12e46998d3ea55f117c9574fcfa7ce3f3a8a6d33d1a9a45327dacfb5294534fe3e184e90e7a12e4a758d3ea06f390435c4c95992a40da881c2f522060994a3d50eba6ba2c9273dc9d91cf53b9e8a5945aa20f06547df90ae9a0733fc6819106a4cb15543e95351943e4d42a38ce410ef6470a7aacf550f8144062aa9282a4ef4ffc78854558bfe51527f6cd351ab63fb276dc73b0e554ca63bd9328a423518c9084dd995b237629a8d3f126a137666749406a8a71e04a298dd8a32f4af43614ecb8fa60f0418e901e98e733fc6818d0725c136e66dc8c72a42348447655351944e4d427b7c4291edd352e3218d4aa64b1f0c3a29325232e3b6c6b64f778f92120c7bb4ed98f9a0db476c4d6587720eb48134f43a002282c7a1505395b2414a9b0cd691b564d826afc7c1041e4512759cd5b0f021dec7594dc18f8616fc6e04f0f95b63c3a688cd111f453f363e88fd310623f329d3c28f274d3e963a2877f0d9a3e92996c74f265945d63e4808d22e94b1e90c93ef258e500a7c5cd5b1f15431e86387d29f131f2471b88111f114d9e9b387ca9b5336a43e653578f9a09949b2531da8ae40fa9e9cded27a626fa9d5c24707920c2c9d5536d80e64db26d9c9d11b65501e765945795ca2bb26d7c7c100e636ba6e4c7c100763722750d0c50b7e3a828f0c15523c1406632692bd1d154046808852520314e4e2779392a5a71f0407192d298f71bec63d511f9f02447ca2b4ded9bda501c98e935722194d4650487c527524d447a68a1f27dd39eea0392011bc53cce7998e7b1f393b3e18f824323d1415e3e68f6726c950b6858942d266b42c417382e92669493e9279056a96b52d43e553f38782091c9f9525b8f861d1492d4f4b9e963b3a76cc24706163b62a4ed49d0f853b663e68f671db2359a647c7d307ca323a92dc42724b5371e01f8dc69ac317fc3648ff09e831f1c2e88f40a94b0dbca524f7589ea3dd26b1cd631ac2357c6b28e7b24ed378e6f19407263a4d5ca274db39f36276498e93d3137e513a830d061211e41ec8008db2a1034184847907b247a36ca642c61f190952cea5987d0a72b4e543df4ecb960e3b2a788cb071e2140fe583903ea62b4c548404ce9a62a2bca989d3132101414e9898af2a6a328fc9a84da19b42) (ReplayFast.packedGroup 6 0x3554377500d8f961f0c2df84b90c3613a4806851f2185384636386c09faf00fc0a882691fad384e01f87c7042e1f4470987c7022e3842709ce130f8e1f44716811707860dd409a81991f6938b63e890b31c5a359a790c6d91e41519e1f294669fdb3fb43754f218f82120c7905495a92a42bc7cb831d0fa64b5c83487cb292a42bc7cb831d0fa6155471587cf283a1f0c3df93df063e0c8487c87cd0f7e5074a4a90af1f2e0c743e985551c561f3c9ef831f06421f0ca6e8e01029a4b5c3bd917921924c8c94f85d32876091c81c8f192672387c96685a7048e1e243c986610cc64c8c0f881eb190248e4167830b24b23dfc2c2904b1d5e535c9b58d52a59b5074a4a90af1f2e0c743e985550f864b5c86486610cc63c646d592cca1f31f1c84c94dd0f9940e602e87c303e24f7c78c836f029a07341088201207243e494a91cf1fbe46cc17090b71c4a3b446534e01a92a0d6c8575339a15e52547cb831d0fa6155486486610cc638ac3e7941d0f861efc0f892d7063e0c8435982f527264ce47208d9f1ade380296bd41d292a42bc7cb8321063e1f0496b820f20753e5e3e890650f9542bea4a941d215e16fc25c87bf1f2e1dec873836f27be4f5c6618f55197642ba661c7c7040e045c1e48cc3247641a43e387c125a601cc82d4f55a1ce3e5c857941d1eaa4f5c857949529563a443e04f558f8e045c0ca90691ea94f5e8738f970ef6155485793d721ce50743df8f970ef61554a0290b91f2e39f485750b98f8e065485c8d3ea7af386497993d70dfa198c74f8d2ca1cf3e5c85787d121ce42bc7dd90af1f2e3a8c3e39405259643cc2aa8dbb283a065414683ab0fa24174a1d877b097216fc3e587450c3649e4a578cf3267a377421487111f5e3a8c3e387d11f2e470ca584fafa2823ebc7d484e30a8a198c81b8d6327d53eeea5687cea1cf386497986630cc2439c3bd85550e7a48c47dd86f11a593a8e7cb87d128761dec857929f1d46417467987ca9f2f5014a0e94950fa63e5c1e090dd24c642bc8f994ad0f9d498e3e3820724c6045c9b8819505963c028f9c7cd0fa650747cb94052156067c0e68eff075e0f041468c951aca43743df93df215e52540a694c11ece47cc6718cd7295647e43e08d5f018a371a86ecf97283a525486e94ad215d43763e78c8f0f8e42bc86e8547283a1f4c7cb8eb3097216fc1468eff1dd23bcc6998d3f280a3e5ca0e949528763acc3df90af09723c643e5874524f233cc9c5933d1bba3c5c6b492a91a4a35c27cbd0af1f2e52b43e74f979f2e5074a0287d3051a498c3e39105215e52543e6938127c6356c8189027039a06740cf94ab29763e7a9f1c7cb0e8a12e42df8ef30dca17ec89984e922813e5ea0e94050fa60a3493187c71f2e356c81387cd283a525478c87bf215e50149f194869f2f42bc3e887cb280a50743e9828d24c61f1ca1d94951e3233cc93c87450f7e437488284b90b7e3bcc6998f970dca4aa42fd85f5226635a4692933d1ae31f346b892630f8e1f4c0a693811dee537462b8c8d1bc2519ca438f292882475c36d8dbea1e750743df90af0f9652549a987cf22421f32857d0af21e63d943e650afa83a43cc3e887bf27be42bca4a87c325aa1f2c2aa8f190f9a4d5c90a87cf284e4d6c96f811323d5509e3e387cb284e1efc9ab8e4f292a1f0c96a941d1e3242bc90a87cf0f9a174c87987d10aaa3acca1d8dc321e61f441239495283a1cec3e385d3215e155475987c31e324bcc8bc86630cc247ac75d8dab1b2e412c6fe94c5268a436a6e1c7d1048e1cec3e3836f07823b74a60939d1b2e37f486d93079aee494c67d8e7f1b1646ba727d4950f861f348798e911c9d4d5ea4a941d0f961f3439d94270f8e174c3df90af0aaa43cc3e887c31e324d5c890826506061f3c9838dc329a5509ea4a87c321e650743e0820f0f7e1f449ef9405284e1f043e8836f0f9a40ec1238f49007e0c2c64c94cb294a333472350af8fa643cc3e887c3280a50743df90af032a42e2857d41d21e61f443df93df0fa61f0ca4a87cd28fa42bc14f829d29b942be85787c70ba643cc3e887d3292a1f34a60947d1d2250743df93df0f8607c4a0292d50f961cec78c8ecb1d1633740e6819f271e3cb47b394dd06ce0d9494d94e328764ecc8dc87cf1cae370a857c7d321e6525474887c0a387470ca0e819523865074a0290af0f7d470e3e59495283a3c643bd87c72386198433192051ba636ac64294709ccb1f2c14692bd1cca1f3a879d0650f953ee63e5873b033a067ca6e94e3255234748658d34994b32947dc54b18f7e522c3e654878f82509c0cf819d011a357c79680e501ce0d9c1b294869f3f1f043e68371007e371c7b382cd1f3d50163e5940529623d943e654b1a92a50741f287c7296232ee2df87d30aaa32ec879502fa05e4142a58c7bf292a50741f287d30aaa1f0ca5887c7280a1f443bd81dd07b20f843e690d90c4a386480b91eb1b2e044c96f8c6f0cc64a2c9ca4c6f8fa6187430b8c6ea5bf0a2c14794dca1b31f1ca4a941d03a20f841ec81dd280a1efc86c85d30fa21f3412387c31e320f943e9877b0aaa4bcc39d91790cc619848f58ebb1b56365c96f90a11bfa531489290daa1b31f343e8836f0f8240ec6af81131ee2391aa02d495283a0f943e9877b0aaa386497986630cc2501425c874521b2))) (q (q (ReplayFast.packedGroup 6 0x186c3954d279bde3e6c4de8ec11291479e8f38ef11a4e44cc35b8ff91aee1b649295201a40237b2913c7d1201a1f243e788191d66359414683c1203e489c39e84b9032a1f1c90594df1e6a53ac37592a90f9a0dd46cc90410f96365c38e833d0e3e186c7d28ddd1c5246f48a08d9d1e56118c70187cf051a482c86281c31a66339c63b8cb922c1380e8ba8d2b0bc644ec36a86c70d7a349c70190150a0252da8a0c7cf0fa240343e4881909723acc3e6837520821f2c9ce828d0782407c6ee8d99245640343e4920b09721cf43e5914129be365c71491bd0f9a186c37587d1048e3cd495494eb0f9e0a340ca87c707824d4c6788463236a425c69390150b3a168469e8c7708523224812902f191639fc69090a724e14d4e80687c926a6537a695cd970f8e34ac65e8e870daa16646ae51b5a36a4c1473f86d9191231da695c7c71a5634e476451b588c61f3c8da8f8323123f92a6cd0c503e25362913c7cf201a1f2440c819f033a1f348b8d17124c134ae2ce8d2aa28343140f891412299369e97e8da69b5b1f1c2608dad2416489a8a2c327197d396e5e98f12a28f1f1c93591bd2602131c906540d8f920f9ca064e27a6d24a0aa48d49118ed44ee2e785e30fbd4296789919899ff109c9854cdd8fa20edc80f8cdd1d754c865d48bd3177a4c848cccd512331369e8de8da6a6a747c47b654dfa01a1f0476087c329be4d4c3e55463a8c62b6467f8aed211a4ffc84890a52275537e80687c11d821f24107808d29be05341f28e27228e396c862920b0f8e45147b987c309721dec99590f10cc619846514f73a01a1f24a6f83e50f8202348a39145073a083c3e683931ee600fc0a68e2703e652cc6ed5145a9be40343e487c1011a1f3c1078e1d07ca451c0cf814d1c4e1f347b387c1007e0dc40f983e5029a083c0469145271e0c2c0588fd725223b4c12083631aca09ec66c91f8a9bf40343e08ec10f86537c3bd94eb291640343e08ec10f861cf43e4820f011a4aec71384df1de9522e3e3948b0f994aee39e92bb23b638543a887d0a9bf537ca4587cca9bf40343e08ec10f861cf425c8ba117b62c743e7894b1f3626f46f1908f0f92083c04691c714961f1c50e900120c23d346fd94df1d8e1f3474c828d228a3fbc7f687c1201a3b043e1875125753fb671380af016628247f6893914264864a288f45262a2b6c7478ce9280e421c6f983e716ae483c8468b2521063744959906d1b0a338c8358bd3279e2ed463c8e15266537ce3e4820f00de1f3c7638ec10f862f6c724819d265e2d5c8468df30f9e3a6458e9083270e2c926f9cdd1256641b46f98ce320d62f4c9e78bb518f238547774e839be63a347418ce2a9bf40343e08ec10f861f4470a94dea1173744746908b282a4244849512998ce31a48948cd0a403480475c519999c637ca89cd0852292423489c5093a0da2f4c8498df29d073a0c835513ba0da374489d8df2a12741ac671513ba276338a741cbd323072ea48c15165a2ca3a0a6efcddf212552566ef8bc2a5674acc8495183a5662f0a83ccb3d16a1422659d90889baf375c83c5071980a41c2837cc0520dd41b6603906c9aa3301c8384ce3980e41ba7c1d22d1f053fb67768fec98f7405c63d4c95992a1f4a9edd3db0f854ca62a693289bfb37f43e34d65851a359292dccf124b533966728ce29fff0f4c7ff4d079a0e1f228f0c26923c13b3e76787d0a0cf37b48335127a24e3542a59c7d11ee20dd4a59810f230552b67479086a01b40343e5861b1a75524665c9490a01b4034a56949507c63302a56d495295a1f2c8cc94690f8152b6a4a94ad28764efc193900d06521f3c14991030f9950ee88087d2a95b4efca4a87d1063a33029dfc7cb20ca4efc7b287cca3331f2c8cc900d295a4efc10b808f292a50ec3e69337060e00fc860946906e236e48858fe8a877403413287cca95b1f0ca569199a01a46643e753bfa01a52549df83e319814efe3e393bf0f825254a1d8f20a77f4efc80687cd1a820dc413294950f8e1e0418392d92936525480687c70f9a4b6418393bf1a82412413292f70f020c748d593830f961b24860861b1fe23b3434e94809d9b449c766549b8fa21e84a4d94a30f961b24860873b0dca456c2588ecd200a3eac2128e09223211549dc52f78fa61e6497b53bf8f8e4034a4a87cf0f9a4b643e0943b1e414b6613292d9277d40363e5900d1d113b9e3e385471dcd40363e59065201a1f2ca4a92c5193e120c94e948f0fa6195c32d91072895327e80687cd258a1f4408b94950f824d0401f8217193e0c748838e331c26529474b9448993f4b143e082170f9a00fc80687d1022e0dbca4a87d30aaa1dec32c8c9f294a019c1858f3ca58b40343e594950f8e151c2e892c50db2120c23490b5291e527c32b865b0f9e3cfc7df943b242e42749ba8d9f23a14b1627a92c5090e12243e385d10a8e1f2c93c94950e76186c9ba92e7212e4dac86a87350a4e1d54a2d90751c22452a962c7cd0f8200fc80693410fa252543e393bf063a17442a387cb216a4b147df820f0c36519c9da94d504c60a549d890a7268e38e462d9232a58b51243e3534980ba4d22883c3e5220d3a5e241926b1d2d4ed630d873b0f8e151c93c94950f9e43843c085ff0c8650dc85193b528161b4c36b86790cf619f424492c5202236ac8ab914b0e6a) (ReplayFast.packedGroup 6 0x40046fd906120524f5498a8e8f0f9e3a640cf87cd033a2b446ec908715b245c45ab8d7b29be482c3e381372602434475f82112226433c5da828d1aca3b1c39d8d5b1af63b1c8678bb5163a40345258d271efa26fc3e18ec11292378c84787c903e248848008dfb20c240a49ea93151d1e1f3c74c819f0f9a06745688dd9210e45c45ab8ba1211a424456c94df24161f1c09b930121a2405c87d936715ca2bb49904d5ba03e356c1d7911b25862b948458bdb197e3ee4a718d750482429c95482a9056a468c68b91cf23aa46f47f050419da20aa48205321a7fe2c948418cad1ba23a349e79320a1172bb49ff8b25210632b484550cfa01a1f2486783e51d11433e80687c91af60f043e68375048e3df48678eb327c21cec64a93d90f920f043e7828d0f8607c409b810f066e1c64655939b067602b4055900b1fca0ebc1c58f031b354f668068f7d0f861f240f892210f8e15346bd94df27b21f3c80687c91efa1f0c0f892210f8e15346bd828d29be38948ea8e62992b40343e483c11efa1f0c0f892211d6635ec3e7828d29be408490593d90f9a35ec80687c91efa0dd412390cf1d661f0c09b873b1a0607c43e7828d07824f846b28093192a40840e58eff075e42f4a368ba101362d5c58e8a4b1a4e26fc76089491bc6423c91090011bf6418463e93151d1e3a645688dd9210e423456c94df0f8e4cb404b8ec726b213246bd5359a6b235fc5728aed27fe2c948418cad1ba23a349598ba9292a2f4c8cc906b17b6517c95486ed1e66435c9fa5359a9be1f3c14687cd048e40347be87c30f9207c491087c7078204dc1ba90cf1af63acc9f08d650126325481081cb1dfe0ebc85e8e2523aa1cec681946d1742026c5ab8b1d1496349c4df8ec11292378c84790011bf6418463e93151d1e3a645688dd9210e423456c920b012e3234763926b26b22b9457693ff164a420c6e892b3195a3a345d4949517a646648358bdb1e5a3d9ca2f8ed1268e4aa46c082ff1ad6519437682d920c635e48658f4b1a3a1b3489d53d98f8e35dc9ec911a995b2cdca1a8b2ea17b1f0c6318c6702f6043c19b8cab217a0cec65680ab014e4aa47db9190a19f1f3412383750f9e40343e483c11af60a347be87c3026e3b04a6f91131d7e3ca410382110f8e433c1f283d51d6639dc37e86ff241a362c22f91d52472446c8d78dd4a19f40343e48f7d0f863afc10387c70f9e1f341e08d7b051a07c409b94df2052482c0ce819f22e24cb475990cf1b0e0ebc7ff901f0f2e50ac99590f70dea1bfc330933d251212c48a591bd1f89433e80687c91efa1f0c3e681f1205235ec75f820724161f3ca6f8f2921a23acc88d8d77042204dc889824706ea0f0414690cf239e38946cd810f06760cda867d00d0f923df43e187cd03e240a46bd8ebf040e482c3e794df1e524344759911b1aee04dc39d87c7265a0a341e082112226091c1ba8ec1235e38948ea90cf1a2a346489a8d831ff63d4a8d7cd7718ce043c19b8719217a0cec99e85f51b3612c48ea91bd235d35ee6bd861b0f9535ee80687c91af60f9469d87ca9af735ec30d87ca9af71f441e0900d0f923df43e181371af633547fe87cd28fa091c6cc94c126f2365c7be87c3201a1f2409b87cb048e07c491087c70a9a0f043e7828d1d82537c3bd873b1e5e1dec3e7900d0f9244841468f7d0f8607c409b94df033e0e2c65f93291aea539ca7192a919ee53348de94da9e5f39247938f2924d63cbc6fe930721b531b676a8f2499ab0e741928323281d3ff669d87caa9b7494ca6d8d6a9af740347be87c30f921f441e087cf051a32546bd8fff06de0c747458ecb1aca067c3e68f2d048e4f8465f8d991ece538c1b282b1056a48ac3e481f1026e444c75f87dd02ea3ff417f8cd504f535ee6c687caa28f451c8d74d13a1a21f1c6898d6d0f4235ec6368e6e9b5b1f1c23487a11b593df63e58f7d1f494f861bd93e0a65b178c36d932ca19f1f1c8678ef126013e967d284b91d521f2a820c2ff05b13e963e88fa5063a1cf426f872b0c361f2a9f0c21127c146463e78d9b23ba3f927d2cfa523221f347b287c70a9a1f441e08d991b2e0dd4820900d0f923acc3e7828d244e537c772814d07ca36dc39e8e49075e3ca410882011bfa12e4372949124613b9639e8ee4a9234aa4a484fa58c361f2a8c8c7cd0fa20dd4820939d078236647b2900d0f92489c3e7828d20420f9439e83e71d6612e479a8d4d0dd6464430d87caa3231c7438f87d10f8e091c39e84b90f9e0a3491383c129be40343e491db0e56464427684e51e5646f49a584630f963e94a2b91e7227634ac0468e3aa32317d43e54c7798ee48b42ce9190a87b190ca1e522789be40343e481950f8e489c3c084b929be47dc39e819f0fa2464c85992031ade3db28c9d20b201a1f240ca87c7244e1e048c994df23ee3fe439e84b90fa21f341ba904126c6477c9018da6a44f1f3c146873d097240343e4819f033a1f44913839d07161dec3e68375273a4b3c39594931ece4aa47f99401297e490676a91e0a44f1f3c1468ff90e7a40343e481950f8e067c0ce881924161f44a6f9227063a0e2419187311daa490498891130f9a091c8ac9419260208440bb85271f9a37f41a1833d18ee47747f55159a01a1f2428f91589ff33fe425c873d1dd93fe639e92310e7a1f44913831d0f96)) (q (ReplayFast.packedGroup 6 0x4bee3e9865925f5320e80687c9029e053464150cfa19e186c3e550cfa19e40343e48f7d0f86537c3e59221032a4e6486686c920561cec2ff92f928a6368a910c7cb2442433c80687c91efa1f0c0f8813729be1b2475487810e7617fc74a92f9209a12c49f294cd224e4fd47e193e71f920d44858872b1a1a4ef2858cf7d0f8635e485887c7201a1f240f8813729be0f9c04d916b281a4c040b8816d241643443e8823f1f9931b6193832918d94886910861b0f95488680687c924420f9c1f290cf29be1f2c364873b0bfe368c81592f928a73434a295221a442186c3e55221a4421f2a636cc6d0f9148868068f7d0f861f240f892210f8e433c09b94df1d7e19343be936f22d650341c991d30d921f442ff873b27ea472c95594cd283644740b68fce9d7f433c75f828d1f021e0439d8d6f1cca3814a3e87cc9d7f40347be87c30f9207c4867813729be1f343c085ff0e763afc04d86c924d64fd4a1e8d271e9e1b946bc941b209a42c47e1823b266a1f34867900d0f923afc3648d271e9e35e47be87c30f0207c409b85ff0e764fd4a0d90b1047635840bd919b0dca41347e192ed012e4884a6f9017077e0ee495c878127ca1f1c8fb873b24163c8c9048d750de651546869046a573392495c817102de3384a3a8fb2a66b407c9f08ce1266a395c16c4d27a9be40343e487cd1d7e026c867926b287a3df43e185ff0e761b2488e8b570126025c3c08ba11496349c4df8ec11292378c0f8922120c2423c8008dfb15a24c4c3e88bb728fa0f0412383751c0e36c46cc8ebb19ba4ddc90593d51b2e43fc56c946d19d24c7457294630f8e487c2ee8dfca8c7518c5ed8f2d28be0d9c15b8cc926063c1c9844ebf8e76433c2ff8781201a3df43e187c903e248843e3813729be3afc793930124161b2488e93f51af61f441e082471b323aec6cb816d1bfa3f248ef8e429af743447a750cfa19e186c3e550cf8f9640347be87c30f9204dc8678d7b072a0e74793809701263b4c69d4d7ba01a1f246bd83e51d1135ee8678d7b0f9e3a6458e900d1a4e3df44df87c31d8225246f1908f0f9207c409b94df149648843e39061200237ec814809b012e024c9358b571da642cc5ed8bb517423b1c39d915126f60e247248a091e52284ca2893151d1e2b949089139165e1b6493694991b5a4344687934aa6f735ec867900d0f9240a404980970e763b1c5d090b3176a3b4c5ed809b16ae292c6938f7d137e1f0c76089491bc6423c0f89221200237ec83087cf051a3a6458e813729be2b949bd8e8f286a2cbc8b891391c923c0c7718211202e0ee456893bb289a4b049498cfd272e47746de51718126025c5d090b3176a3b4c5ed809b16ae1f3c74c8b1d27aa4c54747913915a23762814d00d1496349c7be89bf0f863b044a48de3211e1f240f89221200237ec83087c70f9a433c6bd87cf051a3a6458e813729be40a4980920b033a067c9ea90d122e24c545ab8e8f15a22b646ec908717423b1c39d908d22a245145ed8ae515da36b4597942522924ffc6e88b25256632b48368e829b5b1b646d65145833e06748a24dad8f8e36b493687a108d2451c6b650cfa01a1f2486783e51d11433e867900d0f923df4889877b1af61f0c0f892210f8e1534935813729be4cac7248f2921a2446c6b9937f09ee321288dd00d1efa1f0c3e481f1244204dc3e387cd0f9e444c04b8093219e4cac88d828d07564f841d68f0326523b541208d3b1e5a4104a2f532ba01a1f247be91130f8607c491087c7219e1f3439d8d7b2656026ca6f926b1f8a4cb43bd8d010f2e024c04b8ec1033a4e5c9708d3b28be4aa469a94651a2e347438986cd0d5644ec7bc511ba9be35ec8068f7d0f861f240f892210f8e433c2a681370726392479491130ef64344935911b1ae64dfc27b8c84a2373df43e187cf201a3b043e481f12442444c86783bf026e0e4c7818d7b0f8e15347248f2929be43443e6926b012e024c69d8fff0ef6446c39d932d07720a3476a82411e5a517c1b28ed12552366c17f8d351a2e347488f84a121ad433e80687c92226026c5ab87cf0f9a292c6938f7d137e1f0c76089491bc6423c0f89221200237ec3e39061219e2ed46bd828d1d322c74a6f8a091742284c7639451262a3a3c7dc83bf163a40345258d271efa26fc3e18ec11292378c84787c903e248848008dfb20c21f3c5048a1328a24c547478d7b22263b1c5d08d6501362d5c8678bb51d3204dca6f8ae52422356c6bd900d0f923df48898ec7219e2ed45d0809b16ae2c745258d27137e1f0c76089491bc6423c0f89221200237ec83087cf1412284ca2893151d1e3a645729211210e423484894df202e482c568939715b22bb487d85dd0f8d43ee87d93672641356e78192b9075e4b0c6ad9435165d3ee6810920b15a21cec56c8dd922a2421c846909115ca2bb47dc8b2527fe4a4c67e85dd1a253ee68418dd1279e2f4c8528bcf177a2ea46568e8c9ab7421c84690911bc6284ca2891491ba24f3c5688bd315b242945768bcf27fe2ef45928ba9195a3a32889c7cf201a1f243e68f7d0f863b040f892210f8e35ec146813729be444c75f902926020844905819d033e43446ad83930ef64cac744911b1ffe32fc7968fb904820d9435686ab1b3649226adcb1d201a292c6938f7d137e1f0c76089491bc6423c3e481f12442) (ReplayFast.packedGroup 6 0x3a1e3e3859d290a050c0f890452546482c0cf819d1d0e406c8688f671b16405c3e091bb1ead45369b992a29edf3dbc3e14d439b6627443e189bd1ec2513c9c24e518f961f3c3268e511d5e350a9fcc7d30ef64a64240847d25c615648e04cd3a02e334a9fbc64d27ed378e4a48de327f21f02676c7d30ef612e48f887451c8233b48e04ded9bb24ea46f6912e9ca712e4729874508524532678c7d319e21574a624ced8aba431a677c7d326d25312675cceb19de33b47c393811e3546566718e8d232a396a8fbd1f71e3e4b9a839d073230d3e6e7cd91869e3f1d4478f4f598dae3d626e4c2091b91389e9368e26a1d73c3c8754c6b98d6341487e4ce786e6082c6735085a70248aa785d4391c0939ee5e78f12a7974f2c82c5201851a3b2a839d07324024f4a7cdcdb31f3639ea9aad35517563c2a6a8cbd51aa13a765ea8e9c9e272f54789508997a63542747ce8f211140fe81f9084a6bb4d747885429a852402269bc5471a6d3186630912898db20cc63652c9a5924d82672c3dd19c9438e87187d09acb35943e9525b99ea496a672c21319c936263aa8d88a0b32edc5d58bbd17aa416485252b387ca3a2a8d4c7d1063a1f349f991a906da50e476c4dc99b921f02804d37520114dfe9ba937ea49b32049d24c9984d232647b35149965e3a648a453c99e52080c6cd93c89933326462a4db5965e36d2a3fd47f22fe4932a0acbb7282a2e84959544da89a37646358d0520464d42833d067144d438e1e482691ece045462a51278fa615343bd93752989347668e9126a19f1f1c230859d256d492e1d683b71b6d34de3d084c90ba234daa09d34309ee4dfa78dcf1b28261f72688c3ad1a2137d66fa924aa1073a64841506fa1da51ca9c8c23b272137260508dc89e3f369478f54bd89ea1ce43a6946aa0e32eac5db9095177a2f548388d85297a41ba9e9d07327a539d63e986611ce9318e63190cf0fa640343e490e303e204dc66f93c524264ff43e54c63a19e318c3e593e98ea21f4c3bd873b26864fa427b8e41298a15749b494590bea1f4c8bd877b0dee3e52631d00d0f92318c3e790990f9a438c3e88f65022e0f246a28ecf283d35163e5861b1a754ace5e98ba9177a4aca9d3cd67274e3512631d0cf0fa61f1c631877b253d318e86787c7263e318a6d0cda12001318e3e587cf18c60b8c86787d30f8e153491487d10ef645e43e68fa7048e316480687c921c63a24634831f283d31a680690cf21c61f3c63187c90f9a1f443e987c70a9a48a4863877b22f2319c7d382e3251e31a46af82471df23a2430d873b0cc2473c8ea8c590f1235e41ba8ebb203a436c0898cbf1dee4aa467b93b71a3a345c8de871d0d8e1b3489d8f7ea83f0c8465f4c638f96433c3e987c70a9a431c80687c921c61f343e887cf24521dec8bc8fa70cc23be4123873b1d12318c16f91c9283e46b43e08e7f18ca0c7c1ad8321197e3b54640904498cb31943e787d106ea433c3e9900d0f923aec80e8ccd1992044c7ea92eb237a32fc755934898c73a2480687c90f9a1f4486787d30f8e1534863877b22f2318c30d873b0cc2198c1238d6b1abe35dc2ee8da525ce1cd48f8852727b637f41a890db1d75318e86787d30f8e15343bd87d122f23be43e6824706ea40343e490e303e204dc631817b021e4ddc63d94f10dd61f2ca7783511d113f563bd8ebd09624aa499e92ad1fa94ace95991faa1c7438c3e190cf0fa63d44311862126d2387a7a8d0e31ea21f0c86787d3201a524c999835b2446482c70f53338f86438c3a89332a927438c86787d30f8e15343cb877b1f39387e25c877b0e7a1bac70f9492a1c7433c8718ead201a1f2487190cf0fa61f0c32690770f8e081c3bd8f511f221cf425c920323b644fa871c7cb0c36433c3e9877b0f8612e4a4985f50fa2438c08b900d0f92081c3e78f510e7a1bac3e6837523b644fc7f190c71f3a49a4991824727e231ec01b81791b1a31fc1ae8e6ca27f482c2ae8e4906b644fa871c7cb0c361f343e890cf0fa61dec7a887c70a9a3f8c1238ef90f261e2480b87c30972524c8718d4726461f3c39e8d4d0dd60dd480687c923b63cac3e1900d0f921f3486787d30ef612e4a4990e31a8e44847be4f2b8cc63df4795835b06420c7c82394d927c23b546aa91751c9a4b443e08f291c521f3c1a28347067a0d0c8ee902f18ee4632714cfd31b2e38a46fe91bf19463f147104f7d8fa63df4a6784ed0fa61deca6784e529893d463e190cf0fa612e43bd873d0dd6524c7a88e1f0aba156497e8d471e561d4498752fda19e1f4c3bd873d09721baca498e1f0aba15649d086f1261e13b48e087ca9c3f1f4c7c88e1f1a8e198c37886f91e5638a49874f519ea2433c3e9877b0f8612e4a4992fd1a8e198c79587d10e7a3534375900d0f9215348bc8c831e52081c10787c10f9a091c1ba8d9926c63f446cb8da70e4637f46b64f518f8e3d943e64c83a01a1f243e184b9219e1f4c3bd873d0dd63534a4992fd1a8e198c795854d29b21f448bc86590c9a1f3c99192a919061f3412383751b324d8c7e89377022653147a883451ade4bac6af8ed51ace46f471b805d1902463491c8eaaa5fb433c3e9877b0f8612e439e90c70aba156497e84df1cb2147c3e58fb1084e47027bec55d227d357e3e0808d1c1a357a968c7c903de4b42641cc830f95)))) (q (q (ReplayFast.packedGroup 6 0x3e9c3aa87df1ab24cf49db84b1255239049758d6f1ace31529bcca4b07922b949bc809718aa044408a9230a6f32b943e5937f1e6a1f441b682470792292c74d835b26f2426c9184d67822a359a918d37f17422edc5ab8c6313a21f449d589490f9648c44df944f1e6a4acc7cd8db3247a37ec647861b0f824fdc58e8ad1277651348a48dd1279e3a64597907b20fa4c4ca54908d2132438c6738a1f12724f746f18da92822463c9f68b371d1a5054838933f2316493c6da52318fa242648718f3519ce323c3bd873b27561f041b682470792137c9188ced1ae638bc2ac8d971f4e3f4c7678c5527e249049564ce782860654146831d07ca339c9258f8523ea0d946758ed09e6b1f44647877b0e764eac3e0836d048e0f2484c87c309be47c49188f35255217d49b48fa727e24baca629099247e1f0c3e88c8f0ef6065418e83e52136394c76a8ea0a98b53147ce8d731a623b546b38d9723c231ea959d2b30f96186c69d53dda7561f041e493dd23b20f2484c806b00c20b8c8f793a6a5671f349bf87d1191e4acc3e5861b079242649d587c10e7617743bd8fa71df2521467d8db70b3a117c27a9279090637142cb936b28ae39726dbc7d106da091c1e49099032a0c7497783e51b6e426c0d481ab1c92499c0aa82a928bd3be63e085dd26ea1f441e48ef91cea449c678858923a235bc8d88c55035648e2647c7d3063a323a9bfd37f0f993a7674e8d84a567482c2a687d3051a4aca9bfc7cb26fe13d49a187cb2702186c6c654338f8250cc94753818fa2091c9bf93810f8e151c27a87cb0c364dd493c90170f961cec3e88247051a0f0418e8eb31ef647248164f7b8fa20c7475987c707820a343e5873b26fe151c7bd50178fa63be473a92f30ef6405c6778dcb26464dac6b7925b254e07c472e8fc50d8e1f047b4928f249a4de4a19537fa6fe0c2c3e587c70e764dd472c8e890a9a1deca0990031f4e1f441b691791ebe4e9416c806f05c20b748e494c51ade493479c937924a653a401a835f06c23264a65931b0506458272cc7cb0e764dfc185808d0c361f1c3e9828d1cb24dfc3e5861b205a34ea72cc7d10ea213249a18e771cb213e41f287c3208a3ffc9a0919f241606740cf8c6d1e4a084c7b38241222e4f228e4c7d123920db4185808d0f8e530418e939d24a638346bb80351d2639542ce90daa05b1f4c1e0828d048e40b49f9830b011a0db41f2831d203e4084154819d28be538ca5091e10f864e8c26f8e80a6ff1f2c3e387c10bba4dfc39d937529923a242a6877b1f4e45e4a098f7b1cea531467891bd1b4a47446b791f11fb6367c97a8cd2a9931f2c30d8d3b18c64dfc52587d3051a53248428bb717420f043e387cb0e76091c56889d11e9a28746eb8deb12923e6c6d98f431bf64c4c3e085dd0c363a645978b5707ca4bbca60831d290a3b2c745937921523594504920b033a067c64c90531bfa373408e8f091dae1f4c9bf8a4b051a53249778c630782091c18e937907ca3a2c0ce8dcd1cd208740cf8c991d960ebc5048d65210a1f1c7a68a1d129242a41b694c1176e2e849ba8ad113a2375c6f58f9b1b663d0c6fd93130f821f2c30d8e99165e2d5c7b091f1277a2c74a7494a91bb20c2484691491ba24f3c84a9153279607c48cf91f5206a057c657909c9daf1f0c4df81f123ea513c1b28ed722ce4fbc7a28f0f24ee40fc8a4908d1ba24f3c84a8fdd20b14bd63e1814303e20d6c1a8831f06424bd491b8fc71daa503c02e8ea51902429c91c8e5e99a73ce466990da9ef71f1c3e085dd063a52146698cfaa8274dd4a094cfb863a091c3e08c6329824de486d8d770862494c67d8e7f1b163dec68f872725b93f7658e86c90bfe4fd47ee505993a22524a2793ef1e8a2edc3e08b5721d62cdc7469059230237dc6a88df11b0a338c7898bcf231624e47865153a2a60ce495854c98fa61f2c39d87c718c61f042ee861b0ea213249a18f1522a253248d384f707ca3a2c75987c31a0635b42188d1f0a5a475c6918d1b1eda17d47d1537f95a2318c4e887c71e9a28746eb8a4b1bd625247cd8db31e8637ec98987c10f96186c74c8b2f16ae1f445da87511d8e4dd49a191a709ee4dfc9de8b1d2952282489793a91bb245246e88d952122292c6d9912f27522c744df87c31d322cbc49c91ff17423d149e790eb21122cdc8ca8d84a49b4bd48bc924d1aad419e83391ed2709334e6fe8cd3225947fe4e8944f23fe413c9634de39bc645a49c24da198c627446d053198fa6065474d8097263149ee3e993c10f821b6493d87d10f9a06540a19099078e0a348be9319064e0ca46b78269281e47947358eb722ba1194770527b8fa6065493d4f85848e3e12a1ac73b03e25384a1a52ff8f961cec30d87811a8550d63e38c630ea21324a1a926d0f421f04046931b25fe4a8c9058e60a3ef318c8fb914d227935b63e384c91ada44cc74392af26e53f7615982b91fb94abe95787c69a871f2c36485ff1a3942a66d98a4b21514f2e7a68db3225e4ea456889d1137a24e482f8f0d21d637d49e54f398fa20db479c4e518f96438472854d1a12e53448ae4d4f8852353a6a5c6c91a9552363e587cf21c23ad436485ff291942a69d490a9208a350a895c7810d9217fc8954c6ba4b645726d0ca4b1bf628246d05277a4ee31ac9ae52ff89f24bfa957c5dd255d) (q (ReplayFast.packedGroup 6 0x478c3e894e123ed411671b87cb0c363fdc04d90451a75478e3e787810f960f048f182d89d5b1f2c75687ce98c71cec2ff878103e238dc04d8c630c861b2430d90a327ea4554a1192ed1f0212dc25e8d09233a1b8a756d12b25fd3dae3e68e371ed618949308ead0f9d478e3e7873b0bfe478c68e4f6b9ed61f1c74d931f0f9d3a6e71b87cd0f96448469d4f6b8fa63dac3e7864d25e638dc7fb809b1d363a243e54f6b8f9a3dac71b4ff78f9a1f2c7fb94b50f853fde71b91211d113dae7b59260a4ff01cc93f4d4f89721f3c3a286c90bfe353c7fb4dc98f821f1c1e381951b92381485f4d4b9a961f3a71bc7cb1c6e1f3ca0590e10bfe3a247288eaf0e4a3af2728ce510f96502c71b87cf0d9219342ff90e11e6a1df49c98eaf0e7645ca728c7c71c6e502c72887c30f963a243e7864d1e6a4fdc3e093c125e5502e3e5940b0c363632a05c7cb0c3638dc3e787cb1e6a1f4c3e690e107ca502c95e864b0c8643b47c08dd70e7635bc24487d125de53049178e5706da0f041238ca129d2098c646540b9c6e502a79ace370f9e3cd43e9864d28153cd63e58e891e6a065471b87cf07ca375c3e89019281542fe3e0808d217e1f0279ace370f9e3cd43e9864d28153cd63e58f350c36363279ace370f9e3cd4326940a9e6b3cd471b8dd78f96186c7c084f726853cd679a87d107820c745db8ad11496318c4e887c71e9a28746eb8deb1eb20f946d09313165e38dc3e78b1b1f5a26fc94e92bd2032525c90593d51bb23a3c95e8a090f96186c3e38f4d143a2cbc3e786c916362b445ab8ba11f0217fc39d8e79223a42346b78d0b191a44346c982451cfe0b6464491e31bce500c84893ef1e8a43ac59b90791ba24f3c8448d8519c6396c5e791811d1a2d14762866528614a7671b940a9f5b38dca5a4f598f8638dca5a4f359c6e1f3c321940b8f961f3c364861b28163e046858e78a96b1f2c30d87cf0d9252d47c04e379c6e3cd47ac8fad0cb24bca7d6cfad1e6a1f2c7ac8e37253a1f0474493c126521f1a7d6cf590f961f0c71b85bf09b6155479a865909721d1492a8fad207a388c32c87871c36497498b4e379e6a38dc97d87cb1d123d6479a87cb07ca4a0c935928307ca3cd47ac8e370f964c2c3e1526b9d364f0493592990f814c2e9858e26a5073cd47ac8e370f8e15349414e378f963a247ac87cb1c6e3e2473b8f35253249ac74d8f591e6a1f2c946929909021964971936927421a4c9424e379cee1f0479a8f8903e208240a1808d1c6e482c9e092289f133cd43e58f8923e21f0c25c874527f147c67ac8f350f963e2494c847d0f8647c43bd84b90e8a47043e6855909b234c46cb92ee9f131f0c73b87c1041202343e88f351eb21f2c7c48209011a1f0c1f28195199638748a18de502aa48fc6ff8d751f164c2c9b48e529f131cfc26f877b245212e490585590aba3e2467f91c09cef1f1c7ac93291e69353e6a787c29eb31f2c7ac8e77297a323c3e983e51eb23cd491587cb24f649b4735900724f21f0c92d84db0b7e1d1484b8ff529a2527477e8f6321ea4c9470d85151c2d3d66a5e87d1191e3a243e54efd8f86496ca4e85bf1fea146c2dd54bd9e6a52f491587cb0f8e1e842a38efd09923d64a2385d1224649b493c8e6b21da3abc8ae90071bf25354a22856f0ad61b1c69b8ee70bf61d0437254bd8f8e1f2c9158f351b1213d430d85d10fa61cec9ba9279245e52f43e393751ede07c43e5922b1e6a17447df91771ffe1b6423494e5242e47327ffcf3524563dbc3e087cb0c361f4c7ff83e509ea1cec91781f10fa23efc14690ab078206740cf87cd06da4d041238ce51fa2517aa5ed4bd28d63b0c3e69311200e53543638ee71b2e3b727b7c7cb24563cd430d87c30e7e3dbc3e385d10a8e1f0c8698487091213d4a4e90c32852364628c8d90a4a34f4c4e8925120cd48ae3e58f3524561f4c73b83e5286a06549a184f109ee445484b808d24d649cc3e04e778ea239daa1acf3524561f4c3e583e5286a48ac3e592970f8548ae3e687d10f9648ac6478e88a4571f2c9158e88a42f10cc6cf921721393f463e88fd1204e3dc48dc522b8fa20db43e9831d07ca1f1c631922b1e6a1f2c14683c125de5304a4292011d1635949ce83af033a067c64c8dcd023a3bec9ba91110f820c2c6728f711e124d040a1916f23ea517c81292a118ce1f143e385a1037d4a863e287c70b4206f2812ced105520ac481292a11fcd3c2663187d30fa20f943e387cb1e6a0c741b69485051a3a2c0cf83c1193253040ce92ef273a373408e937522221f04185873b1e1235941238f6f1db23e84758934719b64f9c1a45111a2221b6434386931ec646f42fa9274a6171d148f884dd084e1f04985921c9e6b3cd43e593e918c61f2c79a934309be26fc6f787c309ee13c427c90651496186c3a88f150e763b1c9bf90991d322cbc5688b5713a206541e3828d07ca4f047ff9319222a39247c38ba122a21f044a4941318e6392c9fe932704164d346d98f9b143e48f484089390f9a2b946888b1d26fa37eca3f93f114124b0c92f92f1262637b48c78f0d295245249f6908d1ba237d46ef93552306382c78991651d393cd679a87cb0c3634ea79ac7cd0f964dfc84c87d1191e4eac3e090e31e6a339c9bc877b0c361f441e484f50906371493c855525e63864823936b28ae) (ReplayFast.packedGroup 5 0x13d4a3787cd25de530465087c91eee3a14a19500d9c6e1f248068dc10f8e17442a387cb2246341c26487a1288e516c86787c90ba2151c27a915f25b63e649438d370ad64b242f792749a0f38dc3e487cb1a0e38dc3e484f52685341e30d84f51db54d0e9a187cd1b8238dc3e487c70a8e1f2c68387cf290a50da683ce370f9240346e087c724fa26fc49c8d070f82471c4a58a49143a27442a385d119f24a1ca1487cb208e45fc82f87c31f3216f42e0861b28de3a149d892e70cae486c6c4936b198e2b94994873b1bde4f4c8309073200237ec7a6925127524c549a18b571742484458e87812256350a908cbb7242252b4846909121d6420c6e893cf211246046fa8a0918e145fe3e389e522fe364290dd21b18c25022a42c7c7290a1a3c3488f40a68738dc3e487cb26861f346e08e370f8e341c3e0916d1b454d0e27a861b1db5368e71b87c90a8e4a1c3e5861b1f01370671b87c91b821f2c27a8da29b8338dc6e08d070f81370671b87c909ea37043e59343235137066e087cb19961f3c32185ff278619fc3408073078e1a7c3649119245a438471b87c91cd644048ae87cd29123abc6b7830b2906465c62f946127a20b6a6e0c3c719961f3c3e586430bfe4f0c34f8dc10fa20c743e6934126da0db47854ccb9c6e1f2466590650f95332e3e687d100e60f1c665830b25de438c1b6824702223ac480754838c86520a8aece6b22b937063e58e370f921f0c6e084db1a9e01cc1e38e370f921f0c26d939d0b7e3e642a985510aaa482c3e5828d1c6a495492d87cd18d6367c6b4830b0fa24bbc6ba824726da044408a900f054e0abc7ec4d4f8f9e190c6a7539d8f9638dc3e4885b268646a43e887cd06da0c743e883c31c6e1f242ea8f290f964e7418580731a5e3e3c12394391c0a00d48c2900f0f9e190c3c08eb4a113422473d8ce31b0934be71b87c90076022c6974e379c6e1f2c7b583e90c3634ea875cad121d53dae71b8f6b05324114a178dd6a08b1f447b5942f0f9e41143218e370f9a0c0c12386af0d66478a822d04525fe1f1c2a387d1285e1f3c79b84f51ed61f347fb8e370f024dd43e58c6322121cec181824707825234167859b097a505a97fd045285e1f3c27a8f6b1c6e065497f86b32066468491752ffa85e1f3c3c087cb22124bfaa17ce370f9a411427a942f1c6e49843e64f379ed638dc3e68ff7208a17543e085d10f8e07c479b813d1b923ab4665932ea08b38dc7b582990f9a1f2c30d83031fee07c404d873b208a482c0ca91310f8e4984a3d8f810f9e531c67a8d6f09ee1e042ff92ed223a3c8c684824129c21f1c6a590df0b361a0c34292b6a9c3))) (q (q (ReplayFast.packedGroup 4 0x3ef62aa87c49f3b3e743e98fbd0aaa1f127decfbd0f9a1f047ce87d30f7e3dd43268e75213d3dd67ce87cd0f7e3dd489090ad0f9d3dd67de87c1090617547ba4e75a2421f3a7decf9d0fa64e343df808f060a3ef473a8fbd060a1efc0478f9d0fa61f149d085551f2636bc7c884870cc63e0c85a92469f233e44330906e9f273e743e993a10f8a15547de93231f2139d63e385d10ac639d47c9864d1c6136be79485d51b5d4c8e3e9855500e60c143df808f2646193433086590cc61ad484f8e670f9e43b499d8f8d05ea510ca398f2924661efc039808f1eba039493f8305238a0f5c1ef8ca9226e4e9464e94c305c2366c7688c9b06b23f2c13587cc9937326c6525233a4664e443e64fbd9f3a39063e9877b0f8938c633086630d6a1f3c87690ef1c613e763df900d0f894e3613287cca13f175484f938ca7431f1471b87bea50f17442b18e750f8a1efc8068e37250e4e847ce86610cc639048768fbd0aea3e6273ace750f923b6c3e24e758f7e38dc3e24edb9db61efc4338e371cea431c9c992870cc635a27adce371eb53dd67ba87c89db71efc3e2900d8f9638dc3e4900d09ea186c76d500da01a1f2c71b87c91b821f1c2a392870c363e02806ce370f92403483287caa01b40341468e370f9237043e3927d0f8617442a387d10782) (ReplayFast.packedGroup 3 0x373c3e2535fa6be33043e2535f8f964d7c9328f5b0f9a1f3c27a93ab0f8e4cec3e24f5ba0ca1f42932c7c10f8a49947ad533b9c6e4cea7adcf5b0f7d373e71b8dcf0fa538de71b87bea50f4a1c3e953afa75e1f4a9afd35f0fa5403680687be9f7b3ef49d087c89f7b3ef43e28f7525e53ef63df900d0f893dd67ba8fbd0aaa1f127dec7d30f7e40343e24f758f7e3dd43df8fbd011e3e7469486b5257a362c9c6864d0cc21f3c87682f521d20f8c1f490ef213e3ca42e893310f8e390499187c49eeb1f4c80687c49f7b1efc3e08fbd1eea193484f87cf22421f327bac7bf0fa640343e24fbd8f7e3ef43e9900d0f89)) (q (ReplayFast.packedGroup 1 0x1f4483287caa50f4a1c3e687c7275e4bcc3e2500da01a4d7a943d00d250d4bce80692f2a75f4ebc806d00d0f894d7e9af8e890f954d7e9af8fbd0f86) (ReplayFast.packedGroup 0 0x9438e370f894a1e3e492870f82120c8065287a50e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400082408004000000080001000000000000010008010000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400082408004000000080001000000000000010008010000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400082408004000000080001000000000000010008010000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 76, 87, 100, 156, 175, 206, 219, 226, 229, 235, 250] 0x400082408004000000080001000000000000010008010000010000000000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 38 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 113 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j7.mp hpred)
