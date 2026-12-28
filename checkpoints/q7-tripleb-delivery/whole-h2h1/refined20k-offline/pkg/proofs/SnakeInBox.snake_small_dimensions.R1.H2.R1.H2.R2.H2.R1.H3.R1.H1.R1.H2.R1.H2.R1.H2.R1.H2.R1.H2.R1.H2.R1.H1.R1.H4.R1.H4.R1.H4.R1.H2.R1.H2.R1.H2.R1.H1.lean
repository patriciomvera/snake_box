import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xde1a433863) (leaf 0x121812))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x13a26c4681d) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1c23646a8c9)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x130830))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x17e2c45782f) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1be33c6584f)) (.fork (leaf 0xe21bc35867) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ca2b452825) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1d639c71863)) (.fork (leaf 0x16224447889) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x1ba36c6a8d3)) (leaf 0x16e29c4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340880d) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1d21a433849) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x19226444809) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1e22c457891) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1e61dc39853) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x5b036)) (.fork (leaf 0x1d62ec568ab) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e23a4738e5)) (.fork (leaf 0x13225c4a889) (leaf 0x125643274))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xbd5732e4)) (leaf 0x3e85f0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 38, 70] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(prev h 3 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1a632c61883)) (.fork (leaf 0x1ce1bc33827) (leaf 0x123896))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1de39c678af)) (.fork (leaf 0x1ba2744681d) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1021fc3d85f) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xba15426845)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1b635c69853)) (.fork (leaf 0x108a0f) (leaf 0x12a824))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1622a453889) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xb4561234)) (leaf 0x1f22e45b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1b6334658c3)) (.fork (leaf 0x1d61ac3184b) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1822844e891) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x2023846e8a1)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x11161b434))) (.fork (.fork (leaf 0xe214427811) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1e62d4598a3) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1ea1d439835) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1322240c809)) (.fork (leaf 0x1da2f4568a5) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1762744d88b) (leaf 0x12be50278))) (.fork (.fork (leaf 0x10aa13) (leaf 0xc4d82302)) (leaf 0x1fa2f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 1 2 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 5 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1ce1bc33863) (leaf 0x122894))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x17a2844e81d) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1be3746d8cb)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xda14426845) (leaf 0x620bc1682b)) (.fork (leaf 0x17e2bc5388f) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xde1ac2782f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1da3a4728a5)) (.fork (leaf 0x16625449883) (leaf 0x13783e))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x1ee3cc738e3)) (leaf 0x3d85f0b816e2c853096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x19231c62889)) (.fork (leaf 0x1d61b43584b) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x14227c4e891) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1be36c6789f)) (.fork (leaf 0x13a2444688b) (leaf 0x134838))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1161b1) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1b235c63897)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x640a813024043084)) (.fork (leaf 0x1d62bc5588b) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1f23a472869)) (.fork (leaf 0x1b22844c889) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xc157b2f4)) (leaf 0x1822f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(bitC h 23 1 4 (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 4 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1aa334648c5)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x124898))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ea3cc71873)) (.fork (leaf 0x14227c4d897) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x18622c41803) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xee1cc33863)) (.fork (leaf 0x1622bc56891) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ba3646a895)) (.fork (leaf 0xf61d439853) (leaf 0x12b826))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x2023c460881)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1ee39c53867)) (.fork (leaf 0x1ae27c4c897) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xb8569236)) (leaf 0x17a2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1b633c6588b)) (.fork (leaf 0xfa1b43582d) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1f23dc738d7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1d6394718c3)) (.fork (leaf 0x19e2bc4788b) (leaf 0x114621440))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1ba354668c5)) (.fork (leaf 0x1e62ec59893) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1b235c6a899)) (.fork (leaf 0xee1cc33837) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xd212423809) (leaf 0x7a0d40e815)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1b627c4d88b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xc8589310)) (leaf 0x17a2b44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 2 3 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 6 7 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1ce1bc34867) (leaf 0xce595242))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1da394668ad)) (.fork (leaf 0x17a2844e88d) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1f23646a859)) (.fork (leaf 0xfe1ec3986b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x7a0d416825)) (.fork (leaf 0x15e2ac5388f) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfe1bc35867) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ee39c6b877)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e63ac71863)) (.fork (leaf 0x16228448889) (leaf 0x11862926c))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x1d239c728e3)) (leaf 0x3d85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ce35c63847)) (.fork (leaf 0x1d61b435863) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x19623445883) (leaf 0x10de14266))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1be35c4f897)) (.fork (leaf 0x1e22c4568a9) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1e61cc31853) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x79072)) (.fork (leaf 0x1d62bc558a3) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1d239c72869)) (.fork (leaf 0x1422644a889) (leaf 0x126645274))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xbf57723a)) (leaf 0x3e85f0bc1762c85503a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 4 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1aa334628c3)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x2023c4768e9)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x20220438861) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xde1ac2784b)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1e636c698c3)) (.fork (leaf 0x1021c436851) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1d22a452889) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1aa2744a815) (leaf 0x11f637270))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xb6565234)) (leaf 0x1f22e45a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1d63346588b)) (.fork (leaf 0x1d61ec3582b) (leaf 0x12789e))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x3e83f07c0f51e43505a074)) (.fork (leaf 0x1c22844e821) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1ce394718c3)) (.fork (leaf 0x15e27c4888f) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xf21dc39837) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x10c147) (leaf 0x13a2340e80d)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1d632c5586b)) (.fork (leaf 0x1b62744d81b) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xc6d8623e)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 1 6 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(low h 122 [121, 124, 126, 106, 90, 58] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 6 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x2023045e8b9)) (.fork (leaf 0x1ce19c31847) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1fe3bc758af)) (.fork (leaf 0x17a2744a81d) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1021f43d85d) (leaf 0x105603262))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1722d41c835)) (.fork (leaf 0x1de2fc5788f) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1e635469893)) (.fork (leaf 0x1de1bc3384f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x110a1f)) (.fork (leaf 0x1ce2bc53827) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1da394628a5)) (.fork (leaf 0x16a2644a893) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xb255d2b8)) (leaf 0x1822e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1d232462889)) (.fork (leaf 0xf61bc3582b) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1822844f891) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1be35c4f85f)) (.fork (leaf 0x15a2744888d) (leaf 0x110619430))) (.fork (.fork (leaf 0xc214427849) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0xf21d439835) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x12620c09803)) (.fork (leaf 0x1d62ec5582b) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1da3ac658ab)) (.fork (leaf 0x17627c4e89b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x10215d) (leaf 0xc357f23c)) (leaf 0x17a2ec5a83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(prev h 0 5 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(bitC h 45 0 0 (by decide)),(inc h 5 4 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ae324638c3)) (.fork (leaf 0x1d21c434867) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ee3cc59873)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ba3546685d)) (.fork (leaf 0x13224444809) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x2023f44087d)) (.fork (leaf 0x1e22c4578a9) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ba35462895)) (.fork (leaf 0xf61dc39853) (leaf 0xf15db256))) (.fork (.fork (leaf 0x9611421803) (leaf 0x7)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xba56d236)) (leaf 0x17e2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1d636c6584b)) (.fork (leaf 0xfa1b42682d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e6394718a3)) (.fork (leaf 0x10d18f) (leaf 0x115623444))) (.fork (.fork (leaf 0x101153) (leaf 0x1ba36c668cb)) (leaf 0x1ee2e45b8b3)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1b235c64859)) (.fork (leaf 0x1021e43b869) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xb214424809) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1622bc5388f) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xca58d240)) (leaf 0x1822fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 2 7 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 91 [92, 89, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 7 4 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xd219c31827) (leaf 0xcd593242))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1e23b4728ad)) (.fork (leaf 0x17a2744d81d) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1c23646a859)) (.fork (leaf 0xfa1ec3983b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1422741081d)) (.fork (leaf 0x1622bc4782f) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xe21bc3384f) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1e63ac718c3)) (.fork (leaf 0x16224446889) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1be36c6b8d3)) (leaf 0x3d85f0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ae31c61847)) (.fork (leaf 0xf61bc3686b) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1c237c6b89f)) (.fork (leaf 0x11e23445883) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1ba3544e895)) (.fork (leaf 0x1e22c457831) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1e61ec39863) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x72064)) (.fork (leaf 0x1d62b45588b) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1d239c728c9)) (.fork (leaf 0x1722644b889) (leaf 0x125e44274))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x11d80a)) (leaf 0x3e85f0bc1762a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1ce1dc33847) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x2023c4778e9)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1021fc2f83f) (leaf 0x10760740c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xa213c2684b)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1e635c69893)) (.fork (leaf 0x1021c437851) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x2023fc778bf)) (.fork (leaf 0x1d22a453889) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xb5563234)) (leaf 0x1f22e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1d636c668cb)) (.fork (leaf 0xf61ac2582b) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x14227448821) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1d639c728e3)) (.fork (leaf 0x13e2444788b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xc214426849) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1762dc598a3) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xfa1d42a835) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x19222424809)) (.fork (leaf 0x1da2b44682d) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1d638c6586b)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x11f88e)) (leaf 0x1822f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 1 4 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x2023045f8bd)) (.fork (leaf 0x1ce1dc33863) (leaf 0xd159b244))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1de3ac738af)) (.fork (leaf 0x1ba2744a88d) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1be36c6589b)) (.fork (leaf 0x10817b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1622b41882d)) (.fork (leaf 0x17e2bc5382f) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1b635469853)) (.fork (leaf 0xfe1bc3384f) (leaf 0x1298a2))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1d2394628a5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xb215422815) (leaf 0xb155b2b4)) (leaf 0x1722dc5a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1d232463889)) (.fork (leaf 0x1d61bc35863) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1c22844f89d) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1be35c6789f)) (.fork (leaf 0x15a2744688b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1da394568a5)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1be35c698c7)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1d62ec558a3) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1d239454869)) (.fork (leaf 0x13e2744d893) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x11e88c)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 0 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ca354668c5)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ea3cc59873)) (.fork (leaf 0x14227c4781f) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fa3746d89d)) (.fork (leaf 0x18624c41803) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x2023c440871)) (.fork (leaf 0x1622bc56831) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1b235462895)) (.fork (leaf 0x1e61d439863) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x5)) (.fork (leaf 0x1762bc568ab) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x16e27c4b893) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xb956b236)) (leaf 0x17e2ec598ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1d636c658c3)) (.fork (leaf 0x1da1b43584d) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1d639471863)) (.fork (leaf 0x15e27c4780f) (leaf 0x114e22442))) (.fork (.fork (leaf 0x2a43483905a0ac14c21012) (leaf 0x1be35c678c7)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1c23646b899)) (.fork (leaf 0xfe1dc33837) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xb212422809) (leaf 0x13a2540e815)) (.fork (leaf 0x17e2c4578ab) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1b627c4d81b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x120890)) (leaf 0x1822fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 2 5 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 41 [43, 45, 33, 57, 9, 105] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xd219c23827) (leaf 0xcf597242))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1422744681d) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0xfe1ec3583b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x7e0dc17827)) (.fork (leaf 0x15e2ac4782f) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ae35469853)) (.fork (leaf 0xde1ac3382f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x10813d) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x340580a012223846010) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x1ea3cc728e3)) (leaf 0x3d85f0b816e2c853036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1101c7)) (.fork (leaf 0xf61b43582b) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1be36c6b85f)) (.fork (leaf 0x1962ac45883) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x14227c4e89b)) (.fork (leaf 0x1622b448831) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x10b11b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12d82a))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x610a212422843084)) (.fork (leaf 0x1d62ec578ab) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1b22644a889) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xc05792f0)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 5 (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 4 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ca354628c3)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x12622c41803) (leaf 0x10960b414))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xea1cc2a853)) (.fork (leaf 0x1622bc568a9) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xee1d439863) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x2023e460881)) (.fork (leaf 0x1d22c454889) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ee3a473867)) (.fork (leaf 0x1ae2644b893) (leaf 0x139842))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x11b806)) (leaf 0x17e2f45d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1d633c658c3)) (.fork (leaf 0xe21b43584d) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1f23dc798e7)) (.fork (leaf 0x15629451883) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ce39471863)) (.fork (leaf 0x15e27c4788b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xe214426811) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1e62dc59893) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfe1dc39867) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xa212423809) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1b627c4d893) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xc758730c)) (leaf 0x1fa2f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x19631461883)) (.fork (leaf 0xee1bc33827) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1021fc3d877) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1de2fc5782f) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xeadce252))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1171a7) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x16a2744a893) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xb355f2bc)) (leaf 0x1f22e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d61bc3584b) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1c22844e899) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x2023846f8dd)) (.fork (leaf 0x15a2744680d) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1762d459893) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1ee37c6b897)) (.fork (leaf 0xfa1d439835) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x18620c21803)) (.fork (leaf 0x17a2c45682d) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1762744d893) (leaf 0x13c848))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xc3d802fe)) (leaf 0x1fa2f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(bitC h 18 1 5 (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(prev h 0 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 5 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ce35c648c7)) (.fork (leaf 0xf21a433829) (leaf 0x12581a))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1e638c59873)) (.fork (leaf 0x1be27c4781f) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ba3544e85d)) (.fork (leaf 0x19224444809) (leaf 0x1338b6))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1822c457891) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ea3746a855)) (.fork (leaf 0xee1cc31853) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xc611421803) (leaf 0x4f01e)) (.fork (leaf 0x1d62b4558a3) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1ae27c4b817) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xbc5712e0)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1da3746684d)) (.fork (leaf 0x2d83b03e0700da1a83202c) (leaf 0x128820))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1d639c718c3)) (.fork (leaf 0x12223c46889) (leaf 0x1368bc))) (.fork (.fork (leaf 0xb215429845) (leaf 0x1be36c678cb)) (leaf 0x16e2cc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1f23646b859)) (.fork (leaf 0x1021e434839) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xd216424809) (leaf 0x4207c0e81b)) (.fork (leaf 0x1622bc5382f) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1ba2744d895) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xcb58f240)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 3 4 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 22, 118] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 7 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x17e2ec5789f)) (.fork (leaf 0xd219c31847) (leaf 0x121892))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1c23646a899)) (.fork (leaf 0xfa1ec3986b) (leaf 0x1308b0))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1de2c45788f) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1be33c6384f)) (.fork (leaf 0xe21bc3584f) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e639c718a3)) (.fork (leaf 0x14224446889) (leaf 0x11762744c))) (.fork (.fork (leaf 0xba15429815) (leaf 0x1ea3cc6a8d3)) (leaf 0x1ee2dc53837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1d21a433829) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1922a444809) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1de33c5788f)) (.fork (leaf 0x1622bc48831) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xf61cc31853) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x6a054)) (.fork (leaf 0x1762b45582b) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1422644b889) (leaf 0x125643484))) (.fork (.fork (leaf 0x109159) (leaf 0xbdd742e6)) (leaf 0x3e85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(prev h 3 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1c632c61883)) (.fork (leaf 0xee19c23827) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1de39c5786f)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1021fc3b86f) (leaf 0x107607262))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xde19c27847)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1e635c698c3)) (.fork (leaf 0x1021c43786d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1722a453889) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1aa2744c895) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xb4d62234)) (leaf 0x1722dc4c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1d6334658c3)) (.fork (leaf 0x1d61ac3182b) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1c22844e891) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x2023846c8a1)) (.fork (leaf 0x10e18d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1e62d459893) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xf21d42a835) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x15222414809)) (.fork (leaf 0x15a2944682d) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1d638c658ab)) (.fork (leaf 0x1b62744d88b) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x11f80e)) (leaf 0x17a2ec4e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 1 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 94 [93, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x118a2f)) (.fork (leaf 0xee19c31847) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1ba2844e81d) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ba36c6589b)) (.fork (leaf 0x102a03) (leaf 0x103e00260))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1de2fc578a7) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1b635469893)) (.fork (leaf 0x1de1bc3584f) (leaf 0x129822))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x16625c49883) (leaf 0x1378be))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xb0d5a2b2)) (leaf 0x1722dc5a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1b232463889)) (.fork (leaf 0x1d61b43582b) (leaf 0x12681c))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1822844f89d) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x15a2444688b) (leaf 0x1348b8))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1ee3646b897)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1d62bc5582b) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1d239464869)) (.fork (leaf 0x1b22e44c889) (leaf 0x128649276))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x11e80c)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(prev h 0 2 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ca354648c5)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ea3cc69873)) (.fork (leaf 0x17e2844f897) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ba36c6689d)) (.fork (leaf 0x14624c41803) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xf61cc35863)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ba3646a855)) (.fork (leaf 0x1e61ec3a873) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x20238460881)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xb8d6a236)) (leaf 0x17a2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1d633c6588b)) (.fork (leaf 0xda1ac2682d) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1d6394718a3)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1ea2f45a835) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1b235c6a859)) (.fork (leaf 0x1ee1dc39837) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xa212422809) (leaf 0xba1540e815)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13065927a))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x120810)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 2 4 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x17e2dc5789f)) (.fork (leaf 0xee1a433827) (leaf 0xced96242))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1da3945686d)) (.fork (leaf 0x1ba2844e88d) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1b23544c859)) (.fork (leaf 0xfe1ec3983b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x15a29416825)) (.fork (leaf 0x1de2bc5588f) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ae35469893)) (.fork (leaf 0xde1ac3384f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1d2394718a5)) (.fork (leaf 0x1a228448889) (leaf 0x118629450))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1da3ac728e3)) (leaf 0x3d85f0b816e2c84b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x38c398670c818e30843046)) (.fork (leaf 0xf61b43584b) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1be36c6b89f)) (.fork (leaf 0x19623c45883) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1622b454831) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03806c0900a) (leaf 0x1be3646b8c7)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x2102202402803004)) (.fork (leaf 0x1762bc5588b) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1722644a889) (leaf 0x126e46274))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xbfd782ee)) (leaf 0x2f85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 9, 5, 29, 45, 77] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 4 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1ca334628c3)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x2023c4748b1)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x20220430841) (leaf 0x10960b264))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1a233c2884f)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e636c69893)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x2023fc60881)) (.fork (leaf 0x1722c454889) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1de3a4738a7)) (.fork (leaf 0x16e2644b893) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xb6d66234)) (leaf 0x17e2f45d8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1b633c658c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x10f1f5)) (.fork (leaf 0x14e29451883) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1ce394718a3)) (.fork (leaf 0x19e27c4888f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1e62dc598a3) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf21dc33837) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xda1341680d)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x17627c4d893) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xc758723e)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 1 7 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(bitC h 57 1 1 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1ce19c31827) (leaf 0xd259d338))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1de3ac678af)) (.fork (leaf 0x1ba2744a81d) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x105e04262))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x1722dc1c837)) (.fork (leaf 0x17e2bc4782f) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1b635c698c3)) (.fork (leaf 0xfe1bc2782f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2023f4768dd)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1aa2644a893) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xea1742a815) (leaf 0xb2d5e2ba)) (leaf 0x1822e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1d236464889)) (.fork (leaf 0x1d61ec3786b) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1822844e899) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x116a2b)) (.fork (leaf 0x19a2b44e88d) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1de39c578a7)) (.fork (leaf 0x1762d4598a3) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1be35c63897)) (.fork (leaf 0xfa1d439855) (leaf 0x12e82c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x14620c11803)) (.fork (leaf 0x1da2b45588d) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1b627c4e89b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xc357f2fc)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(prev h 0 6 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 5 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ae33c648c7)) (.fork (leaf 0xf21a433849) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1e638c69873)) (.fork (leaf 0x13e25c4781f) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1fa3746a89d)) (.fork (leaf 0x15224444809) (leaf 0x133836))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x2023fc4087f)) (.fork (leaf 0x1622bc54831) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ba35462855)) (.fork (leaf 0x1e61ec3b873) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xa611421803) (leaf 0x87)) (.fork (leaf 0x1762b4558a3) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13a844))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xbbd702de)) (leaf 0x17e2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ba3346284d)) (.fork (leaf 0x1da1b42682d) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e63ac738e3)) (.fork (leaf 0x11518f) (leaf 0x13683c))) (.fork (.fork (leaf 0x10c153) (leaf 0x1da3ac668cb)) (leaf 0x1ee2dc598a7)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1f23646b899)) (.fork (leaf 0x1021e43b839) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x13e25c0f817)) (.fork (leaf 0x1de2c4578a7) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1422744d895) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0xcad8e240)) (leaf 0x1822fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 3 3 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(bitC h 40 0 5 (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 7 5 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x17e2ec5783f)) (.fork (leaf 0xde1a433827) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1ba2844e895) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1b235464859)) (.fork (leaf 0xfa1ec3583b) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xd613425843) (leaf 0x14227c1081f)) (.fork (leaf 0x1de2c45782f) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ae354698c3)) (.fork (leaf 0xe21bc2782f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1a224446889) (leaf 0x117e2844e))) (.fork (.fork (leaf 0xea15429845) (leaf 0x1ee3cc6b8d3)) (leaf 0x3d85f0b816e2984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1d61bc3686b) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x13623445883) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1822c4568a9) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1e61ec39853) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x73066)) (.fork (leaf 0x1762bc558a3) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1d239c728a9)) (.fork (leaf 0x1b22644b889) (leaf 0x125e44486))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x11d88a)) (leaf 0x3e85f0bc1762c84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1ca324628c3)) (.fork (leaf 0x1ce19c23827) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x2023c4778b1)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1c23746d89d)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xda1ac2684b)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e635c69853)) (.fork (leaf 0x1021c437831) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1622a452889) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xb5d64234)) (leaf 0x1f22e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1b63346588b)) (.fork (leaf 0x1d61ec3584b) (leaf 0x12781e))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1ea3545a875)) (.fork (leaf 0x1822844e821) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1e639c728e3)) (.fork (leaf 0x15e2444788b) (leaf 0x13583a))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1762dc59893) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f81b) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xf21dc39867) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x101147) (leaf 0xba1340e80d)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1d638c5586b)) (.fork (leaf 0x1762744d81b) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xc658523e)) (leaf 0x1822f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 1 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 31] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 6 3 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x2023045f8a1)) (.fork (leaf 0xce18c23827) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1ba2f44e895) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1021f43d86d) (leaf 0x131832))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x1622bc1882f)) (.fork (leaf 0x15e29c4782f) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1e6354698c3)) (.fork (leaf 0xde19c2782f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x10ea1b)) (.fork (leaf 0x16e2bc53827) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x13a2644a893) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xb1d5c2b6)) (leaf 0x1722dc5a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1b232462889)) (.fork (leaf 0xf61bc3584b) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x14227c4e821) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x13a2344580d) (leaf 0x110619268))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x16e2d459893) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1ae34c63897)) (.fork (leaf 0xf21d439855) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x102145) (leaf 0x11620c05803)) (.fork (leaf 0x1d62ec5588b) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1de3b4758cb)) (.fork (leaf 0x13e2744d88b) (leaf 0x12964b276))) (.fork (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0xc2d7e23c)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 0 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(inc h 5 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ca35462845)) (.fork (leaf 0xe21a433849) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1be2fc5089f) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ba3546689d)) (.fork (leaf 0x18628c41803) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x2023e440879)) (.fork (leaf 0x1822c4578a9) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ea3646a895)) (.fork (leaf 0x1e61d439853) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x85)) (.fork (leaf 0x15e2b45588b) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ae27c4b893) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xb9d6c236)) (leaf 0x17e2ec5989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1d636c6588b)) (.fork (leaf 0xe21b42682d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e6394718c3)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x11562326a))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0x1ee39c6b8c7)) (leaf 0x1722dc59897)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1c23646b859)) (.fork (leaf 0x1ee1dc33837) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xd212422809) (leaf 0xea1541a815)) (.fork (leaf 0x17e2c4578a7) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xc9d8c240)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 2 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 7 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xde19c31827) (leaf 0x122814))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1e23bc758af)) (.fork (leaf 0x1ba2f45089d) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1101d9)) (.fork (leaf 0xf61cc3583b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xba14426845) (leaf 0xee19c1b827)) (.fork (leaf 0x1de2bc5582f) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b6354698c3)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x10a13d) (leaf 0x2023e47b8e9)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1da3a4728c5)) (.fork (leaf 0x12e25449883) (leaf 0x118e2a452))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x1de3ac738e3)) (leaf 0x2f85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1181c7)) (.fork (leaf 0x1d61ec3686b) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x14227c4e899) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10e615428))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x3603c0600b11582a048030) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1be3646b897)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x2402803004003004)) (.fork (leaf 0x1762bc5582b) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1e23a472869)) (.fork (leaf 0x1722844c889) (leaf 0x13b846))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xc0d7a2f2)) (leaf 0x1822f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(bitC h 29 0 4 (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(bitC h 34 1 5 (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(low h 88 [86, 84, 96, 72, 120, 24] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 4 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ca31461845)) (.fork (leaf 0x398370680ce18823026) (leaf 0x124818))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ee3d479873)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x14622c41803) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xde14427847) (leaf 0x20238440861)) (.fork (leaf 0x1822c4578ad) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1e61dc3a873) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x2023c470881)) (.fork (leaf 0x1d22e454889) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1d239c638a7)) (.fork (leaf 0x16e27c4c897) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xb7d68236)) (leaf 0x17a2ec5989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1d636c678cb)) (.fork (leaf 0xfa1b43584d) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x16629451883) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e63ac728e3)) (.fork (leaf 0x19e27c4788b) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1e62ec598a3) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfe1dc39837) (leaf 0x12f82e))) (.fork (.fork (leaf 0xb212423809) (leaf 0xde13c1780f)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x17627c4d88b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xc7d8830e)) (leaf 0x1fa2f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 2 2 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 6 6 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x19631c61883)) (.fork (leaf 0x1ce1dc37867) (leaf 0x123816))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1fe3bc738af)) (.fork (leaf 0x17a2744681d) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1021fc3d86f) (leaf 0x106605262))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x20230440841)) (.fork (leaf 0x1de2bc4782f) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b635c69893)) (.fork (leaf 0x10116f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x15229c52889) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1aa2744a893) (leaf 0x138840))) (.fork (.fork (leaf 0xea15422815) (leaf 0x11a804)) (leaf 0x1722dc54839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1b633c668cb)) (.fork (leaf 0x1d61bc3582b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1422744c821) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x2023846f8d9)) (.fork (leaf 0x19a2744680d) (leaf 0x11161b268))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1622bc568ab)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xea1cc2a835) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x12222408809)) (.fork (leaf 0x1da2c45682d) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1b62744d893) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xc4581300)) (leaf 0x17a2ec5683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(prev h 5 6 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1d21e434867) (leaf 0x12589a))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1e634c59873)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x15226444809) (leaf 0x10c611266))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1822c457831) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1e61dc39863) (leaf 0x12c828))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x5602c)) (.fork (leaf 0x1762b45588b) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xbcd722e2)) (leaf 0x1762cc4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x19e32c6384f)) (.fork (leaf 0x10716d) (leaf 0x1288a0))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1d639c718a3)) (.fork (leaf 0x14224447889) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xb215429815) (leaf 0x1de3ac678cb)) (leaf 0x17e2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1b235c4c859)) (.fork (leaf 0x1021e42c839) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1de2fc588af) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1da3ac728ad)) (.fork (leaf 0x13a26c4a81d) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xcbd9031e)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 3 5 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(bitC h 53 0 3 (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 7 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x249456a41ef83de230c1cbc8f104810c1e183822a871b2b04278809f04410e2e08e811f04790e0e58c877486f3221c445823a86ef2b041148b0f044907be56188bf03de230a1b1c37306e208aa173c88505cd0d7e1ef835d910a24721acc34f06aa08f21a6cf631ee50b5e16b8db8867b0b5c6db433b85ae36d219cc2d71b650aae1558cca866f0aac66443358556331a199c2ab19890cc61558cc285630ac465e432f856232ea196c2b119710cae1588cb686530ac465a42b5856a327a18cc2b519390c5e15a8c9a86270ad464c4311856a325a187c00b191d0c2e1608c3885fb0b0461b42fb858230d217cc2c118650bde1598c1685730ae460342f58572301215dc2bb17f10b1615d8bf6855f2fa416282af17b50bce1628bd685e32aec42542ef95761a6a051cab901450bb641b8ac485d724645be891c85d32274173c947122d0b963948b430e4d0b8612e85a11126165216ec11315790b5e6d680011b5d0b56044807e859b26144c3823a80830c7c020832685871bbc59e86ec857b303c60882b78b52025c56142b5992609e464a42b1996232cc0b3c6971582059c56342ad99422c2c65142ab997e0a04660429d98fe31f45828c5281d3319c0748c688017002c63c8c6718d20a9c00582bf058231e414e8c291872312c00582c1056631e414e8c7b18be31846298c47186e0b3461342a7987a2c0c61f429d98d2319c60f8afb1841002e16a82ab058230ec15f8c2d057a307415c8c0d056e0a9c15682b1056a0a740058f711ede2e72005c00b17550a7614e8bb8856b0ad45e142b185622f42156c2ad17c10a9e1538bf0856f0adc5ff42ab85820afc15982b90576313c6288c3d187e30e46148c2b183e308460c8c0717f20b0c15782ab17b22f6c5ea8bc902f62f1a161cbe917c62f9407b82c285ab0b0415f82b318c6319462982c7189630e461582cd982e303c57a8c10858f314c61e8aff187d0b161628bc504aa2f1a162c2ab17910b0e31c8abc858330bc13e8c30857f0acc15e8c1a85670afc16082b3055e0aac5f58bed17ca2f645ed8bd5179205e45e342c185762fea15fc2b918110af615e82bb056e2ff215ec2b918150aee5f9800317e90ae6600825d18050ade15382b317dd0a9e15682a717bd0ab615882ad179d0ac615a82b117810ad615a82b71ede3db45cd42b780162ea215ac29d176d0ace15382af17b90a9e15682a717990ab615882ad177d0ac615882b31eda3dac5cc42b380162e9a158c29d17690abe15382ab17950a9e15682a717790ab615682af1ed63da45cb42af80162e92156c29d17650aae1538bbb05560ab47b38f6517250ab60058ba085570a745d742a7854e0aac7b48f6717290aae0058ba2854f2ec414ecab91759002e55a8b9e8013002459d800a8527002459c800a8523002459b800a851b002459a800a85070024597800a800f002458f800a800b0014572800685030014571800684fb001457080068007001456f80068003000456e800284f3000456d800284bb000456c800284ab000456b800284832aec55b8ad0847b2ae455a8ace84772adc55d8acc84572ad455c8aca843f002c55980088437002c55880088433002c5578008842b002c55680088427002c5558008840f2a7c00542059526002a101ca9100150806547800a83ff2a3400541f99452002a0fbca27001507d6512800a83e7216c00341f190b2001a0f7c857000d07b642a800683d3214c00341e7903e000a0f1c81d0005077e40b800a83b31ab400341d78d56001a0e9c6a3000d07463508006839f19bc00141cd8ba6001a0e5c5d1000d07262e68006838f172400341c58b8e001a0e1c5c5000d07062e18006837f170400341bd8b26000a0ddc58f000506b62c480068353161400341a78b06001a0d2c57f000d068e2be800682ff152c001417d8a92000a0bdc547000505e62a2800282ef001c2a1800482eb001c29f800482e7001c29e800482e3001c29d800482df001c29c800482db000c29b800082d7000c29a800082d3000c299800082a7000c298800082a3000c2978000829b000c296800082870024294800a82831474004413f8a2e002209ec4ff001104ee2548008826f128c004413587d60022093c3e9001104961f2800882370f8c004410b85fa0012080c2fb000903fe17c800481fb0bdc00240fb85ea001207ac2f3000903b6178800481cf0bbc00240e585da001206fc2eb00090376163800081b70b1400040d98586000206ac2c10001034e15f800081a30aec00040cd855a0022065c2ab001102de0bf8004816b05f400240b382f60012058c179000902be0bb8004815b05d400240ab82e60012054c1710009029e0b680048137050c000408f8282000203ec13f000101ee09e800080f304ec0004077816e001203ac0b5000901c6059800480df02c4002406d815e0012035c0ad000901a6055800480cf02a40024065814e0012031c07d0001018603d800080b701e4000404f80ea0002023c06f000901060368004805f01ac002402d80ce0012015c063000900a60308004804f00b4000402580520002011c025000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x1ca32ec2790ce1088e1118ac0844b08945604227844e2b0232dc9a1158919664d18ac48ca32694562464b85262a72324ca471591191e0048aa88c8b2904564464394922b22320ca45159118fe5218ac88223044455e410f821e2af2266c4cd159118ee3238abc8c0f09742ca45f58c962af2293c64115790c5e3218abc85f7191455e42bb8012149a060c3170182321c14e8c7d18fe322432b8c6918da315c15d8c3d0bce30fa153cc3d0bea30fa060c60705f631a463382a705f6319c30380c10576316462082f90afe0af417a82c50b4a0bcc5e98ae917a90a9e6298c57054e0aea060cc3d018230fa31cc29b04d518de6be87df1af518d673885171ce518ce3e18b650f8d14963ed85248c6324b42f282ea8c4b245c5bc891c8c23340439a8d0288231044562450d801214342934115822a2af22d2c5a517cd0bee17d8c708b1b163479b460f8b1a3cd2303c2fb18e50af615e8c128aff15fc61146039e223c4c24c8ac68bfb12542428ad286af38841ab8e228bf735443cb8d528baf39c44798e728bab35443cd8d528ba7252c55e45d19266148448c88670475173e48c81e30a6d173643c89188b97001411e45c99b26201c6c845c79abe35846a88d531a8a2c6c69e45c58f0a2b022e1c8030f8117062f987c08b7f1f4c3e145bd82ca10c22d9c32715ce0c8a2bcc9ff0af116be0b187fd158116a61ce891c8a9f23bc4758ad4885b222444683bb87762b22187cac1045a089a17ec491031211aa17bc6bd0d8a08ea163c5bb0c810b062658ac8857f0ee44798ac2856b15cc2ba834685671b5436b823a856310b456342ad84aa153a155c6d10d9208ea074c893111e08ea071c91b1702245a005c2ad0b520aac15882b9195e0ad417e82f700160acc15f82c1191e31f46488c3d058e038c61f8c7f0bf63042071cc17185603a461f8c3d18fe31f460f8c2101c618c455e40e99872309c61b8c4d18be03a463a42f785ee311c187829d18b50bf6187829d05fa317c63b800b192116a62c48cd8855b33b467585a919b60ab22d4c2b919560cbc19b83198b12335a15cc3190b520bec63b82b905fa31822d4cc8d05f631c46338c69191631fc5838c7c85f70ae462e8c5b058e0aee1578c4285730abc17b8c48855f0bec2d485af05720aec2d282ae8b5f0af460a45a98afe30922d2c5a5157a2f942ba8be28b4b2f8c02f8be48b33367c0038da08b2f37740028dde8b2737ac43c8dec8b233a844a68e9e8b1f2b147838a0b1e1116365628f3309c23cc22c5cf5305263d52185cf5b00123d7217ec2f7189a0c2c2bf82bf18510bde17e858b057a0bda2c5c57f184d162666686d9199d161e6e88dcf05c62b1a2c2c231041a160e048892d158508861108ac08b030fac11d886b122d09466a882511aa515fe60f80a1184115f663e8c7f0cca197c120457b8ab21bc22bcc9f116fe27b22bbc5d70aaa153a21ccee708723ba21b7cac513422dcc4d141cb957a07140e5864283a31c840e8872286d30dbc1b4823c8ad72b040ae853285df1c84391816703a20bba114c2291581159603280690415158e4f68b6713e515862708ac489a31344564455f957a17cc40186408aaf0d6411e855380a20fa22a8c97112e608ea270ca5509c22b222a6cabd0c8a07042a5c65104811526236846f15a5151e57b820e8a8b08bc0a782108a870e2c11e803d01c115060b182208187030c062822a8a7f0ffc1fe822a8a7b0d1c1a58aed12b22af229dcac311862dcc46241c1957a19140e086408a730d641904537917e2b0a29ac99d1589138e47484e311bd14ce11782268a63088411280a90a5f08c411e452d93fe2b12295c9fd10c627b2294c20b15e2083a1f5c8ab07d5149635d876f0f85129e3ed84a68a47143c2f287db0d6a201c3e245219152218448c45138fb6144a28fc5df1156246228ec72716821c9228cc7db0f85145e47f88f9048112b640184ac8a271ad42ec88030f89141e6838d1a8a03354411a8d52822f045c55e44ff918e2b0a27ec8e91696239a27dc597081d13e635d84f38cee19c2277c7030e161baa272cf1b051a3c7208ccabd05360462271c1c50829133e08c8abc82272af457c8112814302842de8abc8993391472d44bf9d560a0c75644a59e7a129225bcabd053e044a25acb2d09a512be3c78ac0895b1f6c2ec86c108ee1f32254c4910689129e28785d90d6a100223dc47b1e8d129623d8f44893f127c32344a38bfa181c249849f9682192224ec8351585126e36089f0892717f43038646891f122c1a344898baa1652243c4df09a1120e2f2891c89031cbc3998ad488f73d041488f4288ef1dc43b7823a884f22942134463957a180c307864688bf073412044578eda1dac11d443d8fb61764313443b8d721f6c40185d90f8910d636089f0884f228c11d442589160b8c1a344218396090220fc6e916be1b9a20dca6f14f22b5220cc8e7170e238220ac1f30481104641a8a51133907be0f78ac2881f22ac3b685df0b29102644e89471241100640187c487d722a411d43e986922c8c1a243e78d022b12050c0a10b7e2b021f1c7db0d820f8a1f2c4cf15910f8e2ad8a030dd10f66182830104550c1e184830683d3237c0f488e487af2b0453f8784878f059421443bd87de0eee27884ca874724fc4a48ad4874313cc5458ac0872f23b41cb439d9256)) (q (ReplayFast.packedGroup 6 0x206e6938d2e903335443d18d52902f19bc0e985c4902b280c4f6481389fe072429b480f813a02e2404c4f7158d071647481c511bd199e2b98abc8397072c33347f98cba08ea3f9cabd053e043a3f6ce691cf5020604086628fd736ec1698dbc8fcf1ba40d486ee8fcb27e45008ad48fc70bdc4f647d99dbe3bc23e5c2f70dd10afe15f823c8f7f1c3c2c8847b0d260c6425283368f2b1e5412047b39a5e35123d7c5a10c0d07ce0f988e688432af42dd88e503d2108431d47ad957a255455e85bb0ae6149a3d5c59d0c0d1ea655e864f0b6218ea3d3cac90f43137c266479d8b6e181a3c7c7db0f1d0b4e17682d315851e6e2398043063d1e661118b0d04491e5e3e9878f8d6a1f323c6c7c116c21f1a365c6cb0d8e08ea3c5c18d04551e2614c826a8f0f1afc35d823a87f7262456483fb158d1e160a5816107d91e060a5818307d91dfe35d849283e319640f885348efb1f4c3bdc6c10f990fd61fa83ef158a294c31f44e189be138431f47798d8227fc4fa47739592137c2684487890e2b223b1c3f907ee08aa3b0c1dd03c208f2270c4e1158915e636085788ea32b24528896f0c7d1d3e01b819d0cc11d362f5860687a70f4c49c8ac28e97024c561474592ee25e411d4743907e19aa3a0c877122d1cfe0a582088e7b24bc1e78ac28e772b0c49485368e731ad43e987c88e6f1b2c2fc87c08e573b1c76c43399d763a5c19c47179cea3a12388ce4f1cc11a767138e3c8d3337f4708432b9bfa385a17ac2f506551a566ab8d6a8d23355c6b845c99a5635022d2cd2b1a8d0c461888cf88b33338467c4597862233ca2c9cce119e5163e2c585c91ad9162e2c485a51ab116262c485991a8516262c485971a5916262c485931a39162619885891a110cc6188833119e90b5612e801306c60b52188c3290622338a018c00f001a095402b83d9006113ee12e85ab09f513e613c89790ede13e2250c8130d390f8654c890e85532a6442640a5855202921e1c3e1078511fe250847e855f0abc34c42c5855e31b4162858f19090ca615783290b1631ba2c6c6910b19139627286948e1f1a4434a470b9dca3bda384cee31ded1c167728ef48def3b8c77a46f59d823b4a372cec11da11b8e747833c8dc339bc74046df9cda3a0236cce6f1cfd1b4e7368e7e8d7b391472e46b19c8e3972357ce1d1c651ab670f8e328d57387c71a46a9866a3822346c68d1c150b5e6bb82d68d4f35e416b46a59a9e358a351cd4d1ac51a866a78d648d3f348c69b400b8016345234dc00b1a251a666368328855f1a641578c448d33310462c430b9e960c2a19bcf4906150cbe7a58f4e86333d247a740c1818233f2179c0c119f5002e060800b19fd0ae61798ce481831a6418c8337065e030415c8cac8d330bcc674469785e6339a185cf4d061511ee79f847a8b1b3cbc2c646959e5a1632307cf2b0c1d1a4e794860e89cb3c1427246919e0613922c3cf010b0d164677f85868aff3bec2bf433d9d3a0cf219dce9b067512fe74c84bf0b223a9225fc4bf1d610cd66e583348d1b373419a43339b920cca196cdc506590cae6e0832a85af363416b43139b120c4a17ccd8505f10bd66c082f48b9335542d2cd3f0b3334a42cbcd190b2734142c4ccf106630c4466f432999060b12188c58f0b120cc41948ca519020c422c4c58919a1163e635858b9882315215ecbd505790d365e982bc86170d34185858b1eb10c2e1858f60869b0d342c7858b1ead163e1858f5e89cb139478c858f1e1d13962728f228b0f161c78b858f1e19161e2728f208aff15fc78a858f1e1515fe2728f1e867b0cf42c88ea8867b12fc75a433b86761644753433b897e3aca19cc3390b223a8a19cc4bf1d5d0cd619a83390b0e376a19cc5971bd10cd62c98df686670ccc19a85871bb10cd62cb8de68667164c6fa432d865a0ccc2c38dd68667165c6f2432d8b2637ca195c32b065a161c6ea432d8b2e378a195c5931be10b5e16b832b0b923672195c5991b550c4e19e83130b92366a189c5991b510be619d82f90b92366217cc5991b4d0bd619c82f50b92365a17ac5991b490bce1798335018232a419642f38b123352162c2c506660cac1898ca6858b162466942bd85f215fc15e82f5058a0bcc2d243f587ea2b1a345ce951d261a2c74983cf1d291a2e4978ac287bf25641ef8abc8a6314c4560407f84ba027c03f459584ba166c2ca468184ba021c03f457b900617022bbc49913e1151e398857a8a67097405d809f00fd13ce4ff86810ddd12ae117814f0a8e1512251c2550aed124e13c84f282b32b040ac8532828b09e40ca8161028900260048aa889130974244443789262af2207c25d081d0ef62518abc86b70ef4564428d890a0a3421b835b09551a1e2fb875d05c1028e3148b450c5d018603080a10145044e0898116817309f405c44d389a62b22265c4cb159110a62148ac68d071e3456046718f122b02337c78b158119b63c38ac0800f001c40d43a7874e2b0a335c0011049146e4cf8ac485230a4454a42938526146a334c8c115850b2600082c88ccf230c56143ed84f205121d2c3a515850ea61d48ac287570eac56143af875e2b0a141c28307d90eb61d68ac28cc7097403f466184aa00c217fc00505fd10ae2158ac6886710cc563443188622b1a217c42f158d060614081808cbf0a3425540738006) (q (ReplayFast.packedGroup 6 0x2b0c1e78b210c4e025c1d449018e7a2462176c3cd07620eac17683d787ae2b12431c3df1296218c55e45b38ed22b042348902878305341c7402980522b0c44883c1120211dc43b887c8a370f9c562851b0cb20bb450585b29207234456349018bca143c47cc7db0c65228e028811290af0ed456048459296155c55e479b8faa169c31347419086000c11e45bf80f202a448085288237046c1a545af8fa61e1c3e14539923a0bac29e43d78a362d5432843c387da23442d783d6878321d42f2802915862244496891887730c0c29c43b5829208bc29440298052122c563439194a6292a1c7c2e9128e03364388580805303341c8850f0a06142425984c509760c0c014428f90ae1f243b4828b9582089c57c82228287017455e413d829609fc10441358bca049e4998918824b0f343cd40298bca00a2065c905064101ee422842880531b04014875f0b7d00a63ed8029031a052c48483ec80531ad431987c5147a1d04319876915821ad43e2880714722274047807b0196215c1108209027a08bc05083b90c6628e444e80290036000c35a8143024a0d8447c4125826a0494562828b0aba0a3c37883c30e5a145c1e0412586da0e3a014c90715a6049c08d8125076a0c84472802912050ee611e80e701fe0ee447289470a791d0648483ed158a13cc37f88a2888b245c3a08444871f0c841c7832292171d7c3e9863292131b043e285af158d228e3bc844b90ee111643a847682770a1c104413586da0f3401e8320819b0e4428785030a1212cc26284bb089a112c22280cd08e617941f6814911460fb43ed8135024e04ec569813d10ae1ad43e2413591f20f9c09a48a381961e3440387fd061d032e3af876915820c3c11680cb041920be40382a307af228c3c64135958a282c31986b5083e28f451a87c50aba14d442b82d3027a20bc0928548819b01e406683d7158903361058209027a02a43ef80cd0bca23ec55e8549026a046c1d9823d0c661ad43b487c51582201c10b8051022123ee35a840091f3227431283df128e252c1a288f9157a014447d490795a6049c08d83b3113a08f4312894712960d140288abc920b00f411e4903928e0d12480c15511ea2b0247fc7fd04410f5e03c816714a61d7c44e839514962b1c2d7816307ae2b042dc87370e890e46227839091f7039c11e48f9868e0d2c29e8aed0c4a17cc55e439187221794499889d10ca24621caca7f072923d63fe8738872b2b1c4688ac08723143c25984c509760c0c1c88395064e010407f823d0d9f179447c875f0ed22b040a4822f02aa083c1f686cf10ae23d247cc7db0c6523d63ef87c4821f0b74033810e87a70f4c13880e1126e1d2a2f6c5ed0f3923ce5648809113a1902327c34d0182343c308454b8c9e152a470c9331235237610480af0419048e1688326824304840918ad291b705240ab83ec91b319fc4ff86e891af200c3cb47739592235c1ff877291af2b2426f84d28ee70d8c3b94857900e1ff4113482f863a2c9c19247bf89be0e9a371c9510be6245a200c5f308011a5e561882f0cd11a2e2f286328c07180c3df458d8c0616322c5c68b0dc50ce642b868b067115fe301857e897f1a2c25f434d869a1a5a17ac7eb05e90cb63f5832c857b0d3415e858b1ae10cce3f583328d531fac35442f3869a0bca15cc34d05710c4615e834d062103061a680c08b130d3415e85888b2f0af41a685968b1f0d3415e858e86630d3415e833086530d3415e8328853b0d3415e829c8d3f002c34f470f8c061c3a272c60309c9161e30185868b23180c2c846f590ae1bd2372c8570dc90cee345833a867b1a2c748833c91ab215c75e48d390ae3afa2f0c5dd0bc208ea468c16307d906663ea88be832b06540cc822a918f2b1c462c165044d230e0cf81a1045523062808d5e916f27dc4fd8ad48a9b2af40b985690a99151e2a385590e6222da45fc8030d9a1f32378c6f1116f2d543754831925a20c245ac8070ffa0dda459cd51049e354a458c2e311d122be1aa803d064922b62bb8ac691572b243b48a7f0c89228e3b48ac0913331fc32b8c7c8e53200c39448938e8a214c11d488d9de63b5c76d48819dce210c774487f857a0d3419886110a0d21f649685e3123121ee190887386a20d4c5694869928e248a431c231045e155c29bc35905b60d2a04ac093012a14da430c8671252246242fc08d0462084242ec3571c5d216e23d8693094a215242cc443158d214e5628a510d3720b429a400b869a1a6c42c8cef03ca214c005485985e6002a0f2c1e519b5215e75b83fb1d710d3665083e719450af615e855d069921567a8830a90a70ae40604851817e063c32a484d8322212e245846a9093063c01a4847809a00cc330484393aa274c120484184760aac41ec5f10ada0ab241bc5ed0be208ea32ac057006905ee4b78a4a806b00d4330417982f605e429341f38c76069429341ed83da07ca329c6530caa2b52418c5a70a6d20be5a284fe809700cc02586608b6b27f456244898b6a1222164c2df059120ae1e7893d1585072e01c8660837f06fc0e542e58e5a1a2417243178e5a09020dfc1c7037e0c5a162cd510f3e354a157c6111a150a76157829d058920a671588259c023852411cee713aa3ba20f2cd0103ca340a3f2c7e50dd5208656382b1164610c240fc8f10b62239240ecec91db5) (ReplayFast.packedGroup 6 0x15942f2825b1582175436088568acb17942588565003e005c25c8521041e1fc412d86c10f55218652f864a90af1f7c422c7c516da1f0a41fc7c70f8a1d9c3c3483190de16b2408c2d30cd5203e73b8e5f1cc91c5e7108b2b1c450ce638b83389003228448b47af90ea0aca3d5c7c50f86201c5b682248eaf0174088474b957a254429346718f822d3c3e4466f8cde2d64338473b893a08ec43a89168d9f1d5c2dc87aa8bd317a461f829d18d2319c44c80bf18a60ca235fc5df0b3a1d5c22f46b78316063c115462f86f21eba2eac20900de083a2e6cac11a7617ec2e3cd451ab516ce469833b1d1639ec7348e5710ba390a093c5e9024d10261748b51081116b64908b51122d14be4188ac28013204400445238716203a290c22f0a5d0a0e43982828a3723a447380a11696138e05c8231158110c621480ed086112ce562867b0a69127e5078a190a9d127644d889f0475119643a889b1231117e44f85b90c0d11666a88d530baa1e9456a443f86e20b3c18082c8884b06840068309006e0c8a208cd610b8e34ec6a243c3893e2af21e0c3df113a1892191c22b01861982176c57105c71adc2aa82ac858b0b1440c8240850f10fc56941f99122078e496891883bf1adc25140f584d2359a066c28704e21002058c0cd122d028e1718ac6812b0c8c590832080f7205c337845f11c5010605d80bd045500a6562889d12de131c25d84c50966143c014804101ea025405181e300f6131c259802901ea078c3b48a7f149501ee2f280b100f6078c05882eb04f20f041f38079131e0b4c2d988531172224c23b86070142088440386cd0f8101ee0ef82790782201c03d84770f19077e175873d04f20f041f3807903c60884050807b08ee08ec525860714f208043198535056e07e41d5839d0f9d02c656383e700f20c0c41080b108820d6411e803d03be0b4c457873d123a0f7c42241df860614d422789db12020c820e4c73d123905264698ecc8147179428784c508d20f0c563409581ea00a425984c7039202540f183e7158a282429a841105d9025604a889115860f3404983aa812b11642f284c7096600a407a82790146179428781c9098e1314259802901ea109404a8a5314a21d2c09d8632812b053404a82d30c66242c0a4813a814708ec43380a31231072622c85e5098e12ec26284b30a1e00a407a8425008209e45188a3b146e1194433823b0392077c56241c980f22b145638821091602c42208429047a0b8c00188430b5a238c0e4860688cb179451d84c7096600a407a80a3123111662f284c7096600a407a80a30a41109651f80a30bca1092051c9290e96028a212c5211232219c23b42ed85a616ca141c46d0a9204841e483db0505078e52882ec81eb00a428784b3098e127428d8a35158a03d41f389ff02961f6c2f285350d7e078a07ac4c50966010426384bb0a1e00a428d8a3f0bca09e43b885d1158a1da456086cf0b9a12ec262850f0082146c51c8a3f0bca09e43b880f50ed22b04562823d00061cec0ba8ac711a2058c23284590fb623ec2918abd044e0e3c43184e306b2014421245cd86060d642e68359056e0ea42d1862f000608f422082ff05b62b1a2e6c801089a0c9c19187db0b9920063b48ac111a22b1a35fc6bf0aaa1ba22e6c55d0e7a189a07ac5e501be0b4407a8ac30c6224b424185cd0a7a122c563473b90862b1c468816308b210c236dcb21075518be4218ac70b7f058c41045af8b46090228dc5e50fb618ca220c441158d12762f28a3d0fb618ca020c50f008228f42f287db0c650a3e2fc85f70475077e319890b02760524049849c8293024c15b873a81471cf449483aa812f17e42d740418bca0102047ca7f149501ee435883f0cd50106014850f0966131c05181e3008209e405183eb0052143c25984c50976131c03d87db00f20f5c51a878d0f86201c5628a51149e29341f3865b140a1b6c04b83ab056e07ec313862f044e249c0ef880115a901ee3ed88fb157a146c047846508b21b0c47c828f0ed228e423b852315820884050807b0292237a28dc3c3158d078e3ed827907d60b4c56281e3105a146a0f1c3af0e7a24640f1851b88ee18ca1dac59f105a08ea020c3b500820b4c1eb4149928e218c5634041876a028c014850f0966131425d84c7008201e41da827901460fac014850f096612ec263890502922b141eb882d106a11dc11d878d100e1ff411080a10c0e22e448c887906b2146a020c095029201041e18ac68083023c226846500822b9c1ac8322812b09e41f585b3121624a4290847714960e543618ac50f8620d404a813a8b672b0c1d78af3075101061f6844d08b20c9c020823d01ca10a20a4c50f0966131425d85b30b7e215c3e981490f861b0c1f64857829214a405480b7086211641f645b38ebe1da442b43b58966131c01482ed14a22b12051c50f014628d40a9814d05661462176cac3079a024c1d5418d8f0e1462051c50f01461d7c2d740a382a605342878907005212cc26284c70ed228fc56080a3031a024c176418d8ed22b041da8ac310c20c0c1ac851b0b65028e0a9814d0f0e1f6c2aa8909125a028c31381c7121e06340a58902921f1f6c56283d70de220cc0d6872d0481242604b83af05a60f5a483c7870fb61f0a482cac3079a0eba2d7c153029a16ba254c7ff0b890f3e02e84a8812f)))) (q (q (ReplayFast.packedGroup 6 0xd6202fc57500be2af2446c093041120ce41986969093054c424487b9dda161a431c20f15ee084242ec89d1296245a424c2f709450ebe6a8824b1aa50eb656183ad15ee0eba3f1c87510ee115a352c9ff0fc51a8635286a11aa2354c6a48d3d163634ea314c87713d9071e31481c70c4d196e138826a840714d4101865a854f2af463382a705391bd62a4887a8dcb251c431433d867a1bd2196c33d0dc90be617c832c85e70bcc68747eb8182344237ac8d30de90cd64698ece86670ccc3f583351c1520fe1998e06905f0ccc702449989322b1a27bca8b09ee2b021aec55106b918be0b4862e8a47007c29141998bb20662004ca1900111e1627888f28eaf0a7c417474d94fe2b0440488c68a9b05c42a64655817a19522d0c75d0b421d323a7c1830f0917b6184874e8b7b2b1c27885bc85ab003416a403580aa00d221fc3f7087d077e2b681de8873227c2f642879dce3ba421c82868e17031442446bb8eb619d435d865c8b330d342cc46b18b3e103e2dc840e8d1b24b42ed891c8cf320b4464464f90ee21d411d4637957a0a7c3ab43f394fe19021f8c3f107e608aa2c5c75f0c7d160e06386628acb179425cc7fd0ed21e3a19dce8b067512c602c866086bb08ec155868f0eaa094a12fc5e7022d095e2aa88d884a719e432e418d84e2083208bc92d06b9045606380c9045504462a88562821f162c37240f58ffa21dc366883e806b02f40c3803481af228406b886f128e245a06bc18d114212c4446891707be043c450888d1232245c1ef8e0d158a063428789ff1df230fc0948565116618dc68b8d270d3e38e425c8f391d06131c79384b101ae2284446894b122d035e55e8c6900ae017414e8cef069a193c3088cf71a42342c6998d1f0d4a34bc6a584110d4e03d42c183e718a6035c13880bf0e7a188c310889301c103d62cb85070b4a356c07a814b06c623a207acd7519b60c4c2c483330d221a3417c832d1c0e3864355885d1c861ac408880f504c6096c03680650229044630883bf022224cc6fc41118c6e22cc6938d17053a0d3467b8d0b1a3e34bc2c985070b4a356c6b782f9065a380470a8ec30252228471c85890d2a0bd434c8e2d1c82396436c858b0dca1c2c1ab869c821f252c088825704a6043a088c06d00ca044412f8116877f0efc2eb8ac28e173b0c385488d831a12e4258887710ea2232385ce551cd639ec745870a91d324b456148d591420d8c561894b117324b448e4893836a107a446c01f002e09a4131825b00da019429882a90ffe133e55e811515da133a032c06500d208320c6c18d09721b043ed8584901f21dc43a81b28fbf21ac43881b28c1339dc25fc8d51d0e12fa2c2c01f002e1f143e1880716da14c404e8ac0887b1f6c422418d8d82159400f8017097212c455e818d161210f43ff87db0f8910f656085210b0a083415b808d00ca0c5c21e86090f55063645086c119b62af40c68abd11421ffc3e0880f1296245a0c6cd3d1ace252c48e818d0fbe2b0a407c87710ea06ca385c33b11a63b3438588d5097e203c743483f83661f023efc92d12391e6600f80171582148404e87988b67273c77444b7957a017425b451b8f322b02038c07100ee0832036c06d00ea08321f0c01f002e2b0414d8530862f18ac59e862c855f1cc418b42a98d821f6c0d987cc83db1ffc3e641d9803e005c29080b9013a174a0d9c7670eca08ea0c6c8a11002159425c84b1031a3be428789e913ca276c2c183e10b061cf41f3827d003e005c49687db074a1f143e182d3100e2db432d8ac10a62161405081b303da0b0c3f381d8831b2284312880110f2160c39e856507ce18dc25884c70b66314c4968927126a188c31080d7031a14142858271041a1614437887500ee09341228ac1074a21cc1698ac513fe0aa437481b7036a02520c6c4b10b0618dc2d980d718a60efc45086251bf2200474184c71e4e12e40c68c530c4612e403b806b0d821eaa0c6c92d0b06392c309861b0c46007c00b8f391a2e146c7618e5f1a4e1a7c45986a30c6e0b5c35482b9187e38e40c687ff10ea20fa0c6cc69053a193c2cc82af1a42347c6998d2f1a9210446a28d731ab60c4c6b7833305f238141968e011c361aac26486d30b161b94446886b107e2db422f818c8a372b042908855017202841e143e180ee01ac10687df0f5507660ec824085532b144ff827d13c60bdc32d85350b7207b41018a6914d60aa41f0890d0a36028c17840d798a601d406b820c911b3b0c706885d06ae38547218e2b1cae39047348e531cf639947458e7706763a1c46984bf1d9a23543854855803e007400b88548b6704a41df85b3125a392a42ac5210a45138e05085bb09c50efe73883bf1ce504a663f8c7d0252226455e45b39cbe22843128df9057230fc4598d271c72345c74183290c9e16641578d211a3e34cc6978d49082235146b98d5b062635bc19982f91c0a0cb47008e1b0b66200442a886f1c19215674188a10c4a12e42638f2706ae37e44598d271a2e0ae461f83290b320abc68f8d2f1a8a356c6b782f9065a380470a8e5f1c72193c6908d331a9210446b983130666381434f86a305ae1aa470d86ab09921b4c2c586f51e7238ac7208e531cca39dc74384bf11aa3b3c385cec31d923b84385870f08f621542528693111a1642433c8a11296245a2b2c4b10baa) (q (ReplayFast.packedGroup 6 0x69e0d386268b9b17342808d5a925324a44328918852b2b0414a830e940b35cc1894a039dce21647744a018ea61f543e349f9856615444f849f39a1621a24f2c9ef171627aa4f1c59f0a7527861a781229203052c46845ab9c5626f22cac5ab0b290c7e480831e86cb0d9435849d98b26141a4ebc5df03c527563b48670939f082c584820c8c1f141c698457f8a0e1722252c57f0c1e12924d2c8b713e1088e4d28222939b38ac4de8e52939706b400282c48b9b34c42e649af8ffa241a42dc1491e4e216a2e6cd3b0b9a35144d749c99cca18224e3ca51149526c66b782f885ff08f41ac82fe931f141c6988d448107020c331485b9dbe3bc42c8885a826704cc56946618cc226f2479c32715d60c922c7c58f05e91f66479864e8c071bdc0a485ed8fb2180a27fc98f09fd17ae77389b11dd115be396867b0dd9015602a80bd0bd90ab62f5823b0ade0ab24a7c03700610a1614283d5129d1c4634e8710938b02fc13886388b4308ec2db85a08b87200c2e18b690f89270e26c84d28d3b1a6434e44898d821d7c3e1445788ae12224e0c09d04791f9624087e4937f193c0fc499f88ee22fa3bdc7690ef51976347865c933b1ae44ff88c692cb2b543fa89b4905b25d44b245978ece165a414c7fd0f991d0e36087c28b5f16bc29d46c9929a1bc2315c7310ab21baa2b4ccef0ad1069e0d3862a8cc338346fc8357105118b6364868f04a5165e2dc88f28ad3165c2b445a3872e168c29d45718ae20ab22fac82d0e8515a6283861082ab2214330414782aa051a0f7c7f903dd153640484f10c8506b66a8824b1aa506a62a5854d0ad22d242fa41a582960fb20d1c1a50c5a068c0d48722834b06940d68722809300cc024452f905a14ba48fc885128e247a349c693094925ee49688850bb6252c48f468d910a252c346487f9a2e25ec43f4603933e180a34ec99d0d390af64bd8d1705791af64ce86bc89932674264431192f60c422c4c97b1a2e16222cbc97b0b2d163e4bd8d170b1d0cc64bd8330853b25ec14e45079a2e141a34fcd170d3d002e68b800b1a4634e223dc99f08f512964cf84a4937b267472049bb9a2e3482434cd171a3d1e564ce8e428cc321bc4344049809219823c9c7930f2926e649685e5123126de01c803090d324b42f28868936b17943e6485b933e139442d49b38a0234ea4d8c85904fa210a4d7cd5d1a4e17224d6c9ff0d8227b24d5cac911221d424d4c951134f21bc48d46918d220be24d2c1670e41268e48689ec8b172b24529858a93431ffc3a9877c82af055c0a3c14707d91c5e38b8e0c933f2b1c79c84f71e75267671b88a11c7110466a584108497093c125823c91832b0469e8d491181266e17d860b05591fae76d8e770fd526661aa8930932f00fc1aa8094932700fc1dc487182923b7a435c86b10e208ea3c5c1930f1526262558988932300cc04a42ed8bc621c417649898a4208f4048821093070a6c0c88275017e143c135498184fe217a4b5c5e512d519ae11d849d0cd525fe2488303068125f6290822886530ca44bdcc3d0bce30fa4bcc82f1c3125d63ad875d047525b61ac824510e50ca6194829d113231a24b5c7db0f8925a60cd8788876b2b0c34b83b50a7505163b1814492cf1b5432e49658faa18ca4b1cac10a42083a1b4ce2106d2388a4b0c2f91ab635ba04dc09b04411fae25f8ec885f31fac17c42f58fd60bd2189c7eb06251a9e3f586a685af1fac16b495f8d9a200c39144db879a2b0a149c4db0525023e44e808e92bb016c110495b84de1e223f9cabd00ba1fca4accac9113a19124a9c5d90faa1f32129c97304a5206e6af84110bf6206a42cc44110b208f23a0c8590e811eb63d6880b1579253e26e829291eb1d4c47a47dd8f9e1f7456a41ef83de2b0a4a6c72f0e660e8a4a2c0050481235e3af88d68e8311043a0408d811a0382054cac105360894054822090ab02ac21941ef8b5e07ba419c08d10a91fe656188ed10651ace0a881690d6619dc34787f880eb01d4112494192f2124a1f0c09d07c11ac6119822d15a5034e069886f0811036604e84ce81a722841b88ac3128a034c3588ac1158e1304450837115860364000893d0d9a25341a7835906aa02741f08531100e1794338894103f1253649886cd158624b44a685e5090607e449f887708ee2b1452889f713f605ec20d87f50fa21f324a6cac7126e25bc5624945957a252c34645f190ee17c24a0c87708ed24f6560822f02ba0a2a49bc48b115924c61a58aed068d1ac61b88ac3126229fc450893710ee1f8c52586b1059924de1b88ac3126e07e249cc49700ba0d0249bc5e30002228453f893106e22b0c22b8a4b0d620b32498c3711586294456243c7878e2b1a2f8c5f110b9248624c844713e1245643782e6878f125c1e3490f846202340c6490d958a27fa3f5cd7d0fe235ea060c7eb0182242c67b40c18182343a485cd011a062c5c67747f98e8a1fe2484c56114a20eaa483c6cd0ce12416049827f0411240e270896f15891e862dd81f2878f2b1c27883c68cab2b241b187a08bdf064c32a45eb8bd617bc11d48f992de11dc52548f38b3e181a158c013001e2b1c3b184f102c60ac205cc23d0a420244036807100ca02e2469c9f316c627aa0f1c0e903c51dee3ff85d90ef523262ec87cc918f1cb4449c67b0ddd15d610785d50166) (ReplayFast.packedGroup 6 0x12ec28185090f6a161401485e50a4a1f6c3da8585060e1eac2f28771071e17441818769100e0c1c1108ac106ca08bc1168aa3156a1cf4563848b12622ac416d840d0aae0f6c35886f50a9200bc1b04ab78d821f12559c93d15650c1e2f287710ed22b0451c80a1013e0e3c5638307087e24f4245822b06b224c402b80a3068a0f7c46f4ab58bca193c48c4ab38aae006c55849918a1e1b043ab41c7838e0aba1b6c307132208aa035c01700d614c21b3c93d0aad0d96117823106ca0d9c1b6823c956324f4557c23d06b22ab616d8930932711cc00b8019132528a613f888c8a472244318406f80de28a2040c099010108fe2918239047e2b4a4a2c94515912a565928342950b2b1443b864f0aa22a12545c22b07b212c236dc3fb11a62d9c32f8ac48963065425843a995861b6c1d44a29958601dc36d8a28903734bc4608d4b1035238643288e0945301dc03783a89413176c514455b8ab6282437949b38eba181a32fc9ff13d90d861b0865e90c300341b1808b0cc52136560822b02c6089a348c7690c8916263af89ce8a0f24ac43042bd86520d3467b89f30b26141c2d28d270b120af44d98690874311cc42641f3957a0e842788ac10b7607ca4e2c8c3138925fe3c5847308d508a61818228928b13c41f24745959229443a2488390061e3a3a2c7450c7d02d655e82dd016a0e2a072c883045502d607283ce815702d405581da9107010404140e581ca0d023abc7db1289120e051888306810bae2f989a084532b145458ac90d1a2af402e892d0bca224417584830eae0f3c4bf8355069e2b2452883f3158e2b040b282df0a422aac4bb8aad08ee08a412a809f013a08ac12683fb15292ab6564874d0c812aae564874d0c852aa623b863e954f13243694a07940e24ea545ca8b110a18c2545ca8b0bca24b43468abd06be0f3c1aa834f15822af41518521118a2b1a18bc59f062d2a2e3fe88850b2e2a2a142c50305092a8e56084e915452a961ef80e2954708cc1124243869e0d5412141f383e61082550c50f0f892a7e3b081da84931f4c33f86ee848709241214a9d814614f254dc62b072d2a6631588c704812a5e0508a8889532b040d984a8952b236c16d823c8bc31f6c2f048c98fb623221f9cac90ed20fca2f0c5e10f85037e07e80de9527014c1a24535958a27fc4b7853481bf037c215448387be120a548cad30d6209ec1064237846e21ca540c73503b516861bc85a0849b06745404249849a092411e4a8f8a7e11aa342c3ef0d092a3656082a3151116ce2d98ee695171f6c36089b9136a1d9432749238c9e248a293c05f00ba149a544cac109e2059411048c5958213c446245c79a5e171c4d842fd88e60bf2142c46f05092a1e2cc861113e52a1633b853495071ffc1634a7d8a1e02fc53e40d9957a047406c45a9928616a2540c197045529f60cd829f0cb529ee3af87d314ef1f0c5a987c894e71f544a2c5e50f851e966ad831284971e7c4a2824a85231e941484a6b865229aa538c2b3141929b671786bc94d716644f9480d93ae27923a5c7fd0d9a298a323c949150a203432346678cce1d2a197c2c5000606b2185c32f061529a643289ee94cf23945ba88e294c71f544da47b78f6e0baa098c13118fd06a60b881a8826702fc09944af907e3862144c28905250cde5a584ae86330c6419b4a618ebe1f543454a5d966213322fac9710be904ce13a81850265296e14e859294af38bc4a74a55813e198a524c29d148f1a346344a4589be024c10649c3806a08aa342c4e7138519ce4b987650ce61a144b34a43809208aa2e6c05100e516966938d2f0b4a1732520ce6b1cf528fe3a989ae92db252c2f9891c86d723c447343658d620dac1b2424392da090c4394a3b803e0274298482d95820a8c1c645dd8bca21dc43a882c8b2f17742cb4a1786b20fa23f5c7eb1dd9062e0c58900936f3b9c3a08ee88f2b29fc0bd477b8fc6023a3b5c1150d1a2af222bc16b029a115a0a2c01302891ace3ed877a8d5305344db46a782da1dac35944258022003c21243338d4e0cca23dc6a70d510b5e16b86a8865f11ec197431988f60c6235ec7950d7926ee3ca8e58929f1e5472b42f385e626ea060c0c113750c4e6ba831290d33434434428388de0a0a443c0bf142d210632788408beb221c2fa4143928e0f7c4a58143068921262f988d68eab053442440f590ea03d2317c14d0c5d148e00e85228c5b1d5431640bd817a253a490c90d12410bc605182f08d2b063c34a48a3957a047c4514a1784ea285a51bc0870a6512a656085bb095101fe045807e810702640414a2b945612fa49dc93b10c1256e0c2895a9467061c0c1822a80d308840348226945f1dc43274a2d9ab61a421b2c3650a4128ae73b82f99cbe39920d4cabd02e606a215ec2bd05f120d656289fd106a14d2514c94b1239289e25584df017128962ef85e3047520c64a388308bdb1bdc2f64a238a0e1692510c92f079a14ea41bc94b106e24724c6c359064913fe4c684fe943f16dc1e149bd9c5a26f250ec5d90b85285e35b8638942b17dc32748298d9a20a2509c8d1045500fe01f831c942331fc0978c7c93af21dc43a835c936f05a44eb4695819226da099c29f04d504c663e813102650bd634a82f4941b21bc4f2469d8ffe170219ac3351dbd1a562bf86948c4f37e470683570d39))) (q (ReplayFast.packedGroup 6 0x264407d89ff00b1029e4a585e711c102960fe8aaa80b702941bd405983d60162013cac30bce252c01381c91142137c134873d15be271c56340279586137c1f382690bce009c12e8063014e1b5403182690c96018c134826100b622742f6405b87f6016c5988ac680b7016c031894b0bce1344222896702ce257456785bb08c607b2325cadf138e2b1a053c94b0e7617c42f6402795862b8c26f894b00fa026c56282610bce0964013864b04aa004401184370dc2219c45084bd10ea25b405680a68dc310dc56184df12962b44053464b8ec62b1a2f6c9c7158d138e1a78ada815b252c00b801f00ca01c4036809109c614c43ff81b308c626d2053c3fb014e112448689f10e3e2b1c2af83d1152d029e03e83fb06420d644ff80ad014e17b422a8058886f252c3dd87bd0daa1cec24e85b7087210dc4b645ed86b202b405386cd115a01621dfcac30126137c4c8409b958e17b455e80c9018e0fc456283bf013621e4455409b84b209845628ae3158e0efc2f68abd0192031c44e88310dc2026c3b8864f1155026e36683bf158a032456380c70ec612cc560889d15c60fec1308259135619244418ac30ac215ac4c3809b07f60354325409b822a026c07b80f907d11b86366876309662b0444e83fb02a205a40b682790ede1d1455480270456220c561856101aa15ac4c3864b926224dc4ff45ed90060efc2f3889d129611143c745e993f61f8449a8a4f0c95169650789f713e10efe76b8ac715c6349c34f8cef05e634cc3508ec3158a09a42f38ac91e4e0fe41f783f71df2030c08a8e8318a62af463385e90d1a2264401894b069a2b0c7258569035223843d48cf709be37e444085bf138e397c40d85a500c6228421388d508f60c4c01381c91c1a008c41783571c321abc71784c9129e39a4370810f0bda052419d8e7b1ce20efc31a837d05022632571c5e715c61ee43de875f0eb61d745648ac707f20fdc08a899a95cf246c5c2891895cb19fc379499b957a252c39d864f0ada266c48d48fd85a223f2570c35915c12b8e562809903322af406380c90ec62b1a570c2d111e5026604c8ac8860f0c1c7394987869e0d5405c40db8d822322013c0db004e08aa3cec4230686014417f41279266179c0938b851235049e4328126884f2284418439589ee0e5426942cd930e0b34213879c95bf227450448f790de23da2e0c80705320a8c2e08abc90970fbc4254667957a200c2f98666932f11cc18189968a331b0428c4add8d8229ea56dc2d106491b9e5b086e68f1b143c2f9878c94ef0e4456441cb803e0084181835905b6122c498419383260c240e544b194ee2af2062c0c5006e12c256cc75315b118ee55e85bb12961ffc2f9863a95b31b0434e41ed8ed207b23bcc5510ef12b5e3c98336813325bc04c483b8c6a000c15f4247872e20ec4428246909711cc4254a9d89ee29fc25a4a8384821e4c3cf8a4490970c0c4254a5d81260e3a3a2cac911121d1204cca530c91021604280990cc5281e2b6899a8a6f14dc11e41798b7605e2436ca7f11a517d643685f4938f2b2452e84d091a722244b789c68f0f1e1c374488b854601740ed488389e21e12025c04b045520663b488288cd3126424588d289ef13dc563416f958605bc0ba8397111219a23f7c50110322b0237acabd0bb6252c1e142f385e6340406082b919b62c546814375959222741ba447d8dea11f23c2c785159112c600884b082bb2b1c560815d051602dc4104795913a1e523d1ca7f153901ae00f806a8e97176444146858d0a2b221e8ca8315790bf618182fc85130f4414446838ea61d2a265c3f911a112d656484b5099519265648649170e18fa337c66f15810ab61b982ac810302ec040433795820cdc341448387be120a2f7c7ef140d092e3d1824a861b0c342f745979116165a0a2c00f02890afe15f8e7095a301c404883a8959f201c3ff8220959b25bc2c54acb8fb619424c8c99115852afe2788ac68d231a445644abb850218d255cc67b0585297e52c8a5f15a9202624c89f08f0b20243c28b8d0c892aa65548ac8956f0d24577834a956b0f9c0a5841e953b2b044048ac702ca257254acac708662c3c2174a0b8116082215fce73077e0afa4ecc87306890eb607b837682472b0c168812301fe0eb24e7c0710a85264616783a691b31fa446c41eb847a1d840f582c292fb11cc04a488d911a2b1a47ec34f064a0c1447148f78be6254407147c18f8a2da43e043f39592256444e8b8d07e515163b4875f0a8a2b02463c49700ba2a5449c48ab92de26b2454c7db0d6a151a328c6b5118d16064be8ac08a672b24259c89d07e62e3445542ad811214ca117c5d9045e15542c0422f845e21ac45482ac80b308ac0ca805903b5105625984150ca1238e5638763111b0b6c1e348558122273a40ac6c110291ed644f88308f5709bc25546f594162b12371c3df113a16b22e8c9fd0ac516fe4f986108a9333bc66d861113b114a642a8428872309c426f888c871f137c46e436191ca2a74471430791ee23f456a42d9958e13c42df402985b21dbc3b885e5005226fc56142d98a1e1ad43ab427b9582148411e8529014e0a2a123c94709f9083613d8247041908be43586e2805300a455e84a6845b1d7c1c8402f92620d140288057047a0b6411540298a1e17943ed8ab7113a143c2f289910fb6) (q (ReplayFast.packedGroup 6 0x2e141ef85e704d2008c0338ac100d6013c562849902962b2403184f115860574269892d1372158443c81ef0006057c29b417182e21dbc3b8814b0c9e122c4f54171818e03240338ac1004609a41328261159213c42698171002a23440fe884c8393016c0338ac1004609a42f380f71579052e05780c70192019c0118ac504ca09843b787710c9e26b41ef8ac103960c0c372814b06ee0b7c04e822b11b6155a057c0671582008c13485e704be02ba07bc94b0d1a02be5618063113a111202dc1d70d9a019c5608023158a09a413282610bce016c03581c904f223440b187db136a1fd440281d90d9a2b0444e85e911060a2c11080af013a03dc07c835907d221e418185ad13da169449f8175116d07665648063077613c456188a1044226e405087d88393031c06486cd00ce2b040118ac504d2179c12c822b07b20b7c0b8825f1586018c21f82cf113a02643248785039205742b089871262248419341d7957a1d2a0bac41b149a05ea0b8c0c9018e08ac16f83d90d9a019c56282610296122c45689fe82bf0f84560414b87be2b041a086e50759019e2f380670ffa1e3a0a1c7e11275049e3ed80a6824716ec4a581e8814f1b044da406780ce029c561410387ce052c37440a78eca179c06a40678ea61da456487b10f7a013c011826904ca179c12c84b509be1e9c1b888a100ce029c573891707be252c55e8115126a2b1c46d807907da06941f3894b157a0f7c3b38ac509e627fc3f386e90aaa06cc2a88779135a07dc397830303960e8c2ab820304fa209c12040a78eca1d9c3274067928e1f7c400404f809e019c3fe8ac080cf013c56082690046179c0538abd04b2099456280c90ce60354561828100ce1ec43b487530ece2b2425a864f09be19543d3842710020f7c5638079034a2672033cac5009e029c55e825904d2008c5608ac7153a0fcc21f811500ce1a2419b407980f210742ea820907120dfc1ac840b0f39035649685970c9e2b9a033c17702e21e4c3cf81d701aa019a053c269158a008c02780a7158216ec3ff85e70d1a2b0c54e88170ed21d9c3d3864f10cd0376564865501ab137c0a5820e814f19cc56040a5948a2b0a027cac7009e008c13485e700d721bc41882e911420eea033c9ff0d821f6c449404f958a019c02787da80cf27fc5654063959213c425a404f958a19ec563806302c62c3c053830104b2179c1308269158a008c0278ac700b6018c587816502c6029c052828106b20d541a7800100ce1a3421689b9157a21dc04e80ad0a61019e56184b5087e25bc44e88190b1602e457b853100d6240c03381d9088902963668167014a26d445f87f5157a035416f8931093224b41af83e900be1c9439640d5958612d421f82cf12de22742f4864911e6169452683a30391029656382df0022013c366802304d2179c3dc80a515920eec46a8abd126212643968726814f1b3401182690bce04543b58abd158622fc40184b50ede1dc44cd4063958e0a04011826904ca09842f3890100c609841328ac50046013c563890100b60a0412c80d50ac229445298ac3130e029406e8301113a220c16f843f059e12cc4798227061e10a41e583c5014d03762f38115117e2af206ac89d158a25bc011854d158a25bc0ba81711042210c32c890c80c72b241dd84f100c6228425a83d915861a3449689b90ed62af4232835f10ee0b7c36680d506b20274056822081ab24e42f3853907d2126402f80f711fe0742056c1b31051029e11985fc814b2274562896f0bce1ef4222876f0ee2252c3278abd13d6031c08a849907b20b7c498409b82be1e02027c023158a09a4132804f060611ac23a84731595013e2458ac68047026c562826100462b2402780c9018e12cc44e8831158e2b0456483fb0bce0fc405384130f0a029446340a79582059402e879902b208841ac80f907d221e44d640a587be111203ec3fb0892268a032c359092e2a4c29b404f80462b2455e894b113a179c222874a804f0d6416d8346804702b4053886f10f21b0456289ff014a026c57183fb0bce096426f80230d1a045c1148abd07be27c402e8499068a01941ac402389be029c43b887510f21b0456289ff014a026c1fd82610bce008c4f8849900fa0d640a18027158e1d8c0648abd00c22a2438f804e815b2b0c3468abd0192031c3b18ac680cb01940368636809f02842af402795c6096402780c70412009c55e407d95c6137c12c80910baa01c403e802707522af4064836280472b8c26f8879014a016c12c844907fa0ffc08a8abd004e17541048359009e0254011853e814f1b0456289ff014a016c57183fb0bce096457389ed105624b4230844907fa0ffc561811509be2af4433802702461754104823d06b2013c1b640a587f62b144ff86c1014a2b8c12c80210032179c43a8877014e03240638763158d029e55e868d1586137c030802712c502964f683ef158d01863ff82a880b72194093405993fe15543c3402780fa026c05380270192031c081811501aa01643b18ac680b32b2444e8831118e2b1a013c09b07f609840138ac9113a01642b080a480b32b0c2f3894b004e2b2444e81c9158a12cc560809b15c60fec130825915be17c442e8445086e21d43228649158e13dc3a687a3092e05940fd80ad04422b2403e83e700b203741ba805b00c101660ac8909074e) (ReplayFast.packedGroup 6 0x140469986a108f6357c6a485651a7902ae2b28ac080cf1d7c04c8ac480cb00041a680c1159200d45608d3b0a9211ec1a680c10d06349c6998d491abe1f6c03289ff158901965648683075e22cc1ac806715861ff436085e5014e1d943b3864f13de1c7c56382e300ca03a41ef891680cf1b0466d80430fb60e4429683e7036e2b1404a8a690e0e156a01ac0350532008c66d818504ea09ac282850b158e056434180ab157a019c2f984ac82b32b1c1bd8165092e13c454488c502b201a4050836500ca0f7c0ed8ac702ca0e343b183dc83b72af42af805f056a076c16d876081ab179406a40ab82ca125c66d805d111606c44c080ab155a1d82033c151029a05e2000c29304d20a746338c6919b600d4360800105e633bc25181330a1e12b414e8c67053e31a45608a4915860ab456384f115121d8c0ae810708e900061498ac70d8209a4033829d18ce31a401a84a30002336c253884a80031d2c0058cdb095a2b0469e85010d4611ec6af8d491a66349c4ba800110ea1b6c433818b146e08aa256c74b00c21d9c43a8ac513fe04421f5c38b01c10a4e56386b909462b241348067053a319c6348cdb04ea235c693869f0e961acc11a84ad0ee22b0469e83eb0c9e261428086e30cd21a8c23d8d5f1a9234cc1798cef00ba0a4c0b283e90a9a222c2b0850c80cf336c0c881ab0d860a7463485d900ce1f6c14e8c69100626d45248ac30b7e1dc43ae8a768b7f17641c8875b0c9e252c0ef873a80cf2b240338ac489470a74634856d10ee128a208c76f137d00d618280350bf600d41a680c100160c14208800d1ace0314385869519de017c55e8cf70be616fc69a86a108f6085446045fb85ae0d34060800b001a1a842a48d351a66140469386a3081634f406288f4806b0c1430f829d18ce31a442880351ace33bc16b86cd143a17ea30fc29d18d209a4182800d19b60ae4060861f0182002c182800d0d42152469a8d330a02102c69386a3018a2b6469e461f85ae11ec6b380c5081634d440d88c11342349a2fdc2f31a4e002c69986a08a9334ec560800b0d461a842fd8d271a6510461a680c10016003466d8a871a6a1a8416b847b1ace104406285491a6117f632789f48bdb24cc2f28ae689131f4c24445d5802621822e8c7fd13a9172e3cc8064800f1fd4003459f8126137c09e4451945209fc0a7823d07161142094c1291422172c2be40d9957a02fc14d80d88b272b241b187a68b172af405f88a28937011402186e88227126c56440478b76252c46f402d805a011c0894119957a02fc1c581188aeb137c26ac3f300520fbc26a45738a1e27122b4c5ab137a1c5c34c43dd843e270a15dc3dd092a0aea1dfc3bf1585136e26d89908a831b1c4a9421f958e0b7c1e34215957a252c0eb4039845600e454542138d8210f2035c93f00d5001e10f821b042a084c39787dd000d146e37386ec8a1b06c42ba443d8bca10f227aca1f157913462f2879a846b1dbc40188c880ff031c03f41818f3e08d4560415b8536122c1ee84f50a1902ae24b83590486053c0ee815b01560602255c9ff058512a64f28ac489370fbc03144799c1a0d5c3574475820a027450b4461958213c42a043bf879a0efa228c03b01c10c9e2b9880b064d023608e808c886f1b4443b883c886b0104070442d8652314c1e68093053a319c05f8a5d0a85104e543832918a6188c504889b11421a3456f8ac90826187c420827915860ca462983cd053a319c3f887d5148a024c26f83bf00de23741d3804105a2150a209c89f02d605a414e832918d2314c3118836881733bc30882e8838f071c37543fd910a228456184df07e7134459983e487e31d944b343ed802e007c05c43e18ad217221e2c9750f2d0eee3e887e115a90ed643c890d08a2158a1d6cabb057d0dfe2aa86f0860f0c1c738429395820594151815f127a0884083806484ef09dc282847905250dee1fc874e86ef1aac35687171c310dd634784a886830ca42c943278b76255432643178bca2802187c6cd0af50ba667b89f2859f0fec4f683ef158d0b1e49685df062d09a614e85db18d1088e28d822284cb193c13c843f045505e60a98abd101621044a5817884c320e4413866a84b324b448f4233926a2b9a113c71f05c5083e50d8a0c840735246af41fd9422272a0fdc5510cbd07de573891d113e193a0f6c86515cd07ae43285d083c3226c15541d9904620ea0ebcabd10160b1a033c8ab0fb621d403340db935a203c06d41c99256249424041a3879a2b0c39e88911239052e44888b881ef038c496887701d22472059c9ff086902be4ff849a80d7249c48e406790ee267a02dc87906062792027c885015e2b0a011c26900462b1c0338ac100b6018c5648ac3077622540278261118a179c24b89b910f21b9408b405380a607840ed405b80b62af40338ac1158e008c13485e701ee1d2a02dcac512de019c560804f158e0594011826904ca09842f3806b113a125c445814b11060884145809d01f202cc0328879060622aa027c6cd00ce2b040278023158a09a42f3805b12de25cc5638ac900c60eec2788ac31142134c346892d022e26e42b08abd10ee277432781ef076a02fc2cf81a3119e1ee4303405b80b62b1a0b8c4ab08e6264c4f0823c815f227445087a680b71b340338ac1004609a42f3805b039201ac0578171015e))))) (q (q (q (ReplayFast.packedGroup 6 0x19663eb89fb0a0d0bf61f782fc8c9b1c3438f89f087bb17dc1ee464b87f625bc25a462f813e1d8a307c069153d03de34180f715862b1c38d8ac10c9618bc1fd83ef0c1e1d74327871f0e1a27aa317cac70e36018c3af870d14c5183e38d870d14c515a62b48e52894733dc251439b813e0e6c331417f8c1e0eba07bc71b0c9617943ea892d0d1a03dc442891908ca0f7c0bf864f12ea18bc3e380a100461fca325c75b0daa298a2d5ce4b14ad0d862d583608bcf179c01187c28bdb21942f645fb8bf618d231eca530f2918de25785b086273804189461f8c1e288a2fdc749060d0d9633f83e286731c4419c431386260d922e8c0231acd172656080171475171e44b8a510cf111d624c848b08e9170e4448a4a85eb2b0469e850105e912a62548ec88b7f230440d88f51a4d16c61ab8a568b3314042e345818a02258203acabd1582027403a45798be6170a2b3c0930f7d089640387fd0449156e43c83df122d11d636689ea85e73804179442f80be11d203ac075099d0cae701832a88572b1c2158b31085d020e06380828a9b2b044e085808a933b9c4e88ee88a83184452d857e8a5b08c442a436594ae0d9438b8e148a1b197c56244fd8be6217225fc5ab145a209225bc19104de09aa259c67f158905a60b4816b0ee21782256c80705361f12134c26913e621a44858340879714041e544a9897e20ec73b44a393e607941284491879a2b821b5c5b106d511d602e8720886f008c135442d86c60fca209c6b50f8a1b743934239852e08e404e822487fb2b24287806287e713c42ba43ed868215fa1eec947113e245a1e5cd3b0afd0f0605085b70b722af4560829b04410ebe5608d3d0a0235143d2425184a227cc434890b14b50e9e099840a86ef336c3088a6a862304cc18843659c62253a1b0ce3113750d3671886bc865338bc4dd4313907e386a184c82f06ed0bce4178e1a85d7357418942b59aba26c2153c2f31a650a761798d3480170bcc00540c1818234ca149c0c11a6909de060800a84eb21fc2e4426986521662130c3290699094614e8598848f098411d4059829a016211ac75b0a8108be1fe8ac883c7299c1b041db8d6a1fd43e787cc83431b342e84159803a0fb2057c96f015d04860bb8246818b0c1406240c9959a2b22024c0c90612068402440f187e62b2205ac3cb04ed0296476883909f9019e00085e51bf224cc4328ae6806b1b341074001806a03041a6829d18d2029401a8067000102963ed86b5100617643e2409b958234f428086a280cf03041a6829d18ce31a41798cef00ce2b2453e812080cf1d2c35a8951046a1dc411740358002002c01a80010136019c3418d2680cf2b041ee847b00ca34d40788ac9014a21bc3608a1b095100d669986a105ae11ec40d8065016a01946b38159014a34ec6a48d5f1aa6019c14e834d006a1ff433385e50eee1e3a0acc6c1041e2b1205ac5651591019e1d788b310de359c1388c6918ce23dc2f98951135202fc56188010e7a024c26f80670a85029605a80a482670a741a641218d82083c56240f190de102205ac19b04e2143c0118788814b102c05282a70699029e4b78578814b29f44c1840b19b60ae204dcd6705ae0f7447a8d26800300046b382d70136002c1ee86a11a66349c47a409b81820d3414e86b518d2200c2ec87db0f8901965608d3d0a02080a000c0010572030403280010572030405a80010572030400586831a4e34cc350847b10362a1c14e8c69082603c40608d271a66026c6a48d3b0149026e14e8c690ffe09a46af88b3014e1d943b3864f013503c656484b3158902d65608d3d07ba140423d8d5f1a9234cc69a8d27150e0a7413480b518d10196633829d150e019469a847b103623043418d26816b06643ae875b0c9e252c573873b0157188421b40a5853a31a43ff826904e2029c3b287670c9e026c15a82310149026e14e8c6904e20ad44338ac3079a024c21684df00cf0b441d3403594fa102a000c00102b22b2401a8cdb02b22b24181887900ce1b0466d809b069a128c0ed409b860621e413a804308161b6c04d85e5004602ac15688e915cd02ae55e868d15860f3416a80890526038204dc09b07b1019e5608d3b00ce008c43c827500860a741348c6918ce1ffc17587db10ce029c3b282b515860f342cf809307b2160c07880e080cf0d34060840b0d061524693847b1a6635246af87fd00461f6c2f280a70eca019c1d788b304a204cc2858505015609d402183cd0722024c0db81b101c2150c090828d158d02ae5618aa503c60ad417184b70ace047c4e54067957a077c2564035806a0c0c1b28d3500ca11ec40d86831a4d00d656080ab0d8203041a684a303b50006000834d0182002c23a8cdb030a00d4286803519b6010c011822915861f6c1e6849108e6179440c8ac10532019c2f286c1117e08d43b8864f10b9019e55e80d900ba260c03387ab016a0f041dc450d9592143c4258ac688eb102c69a86a108f6230440d8d270ea61f4c3fe80a687bb34f4560800b0a021a8a1b2c6c101820d3414e8269094612b463442b581c6078c31e87548527028432b86f483b70a746338c6910f229244a58ac30b5a0ab424e827907b10566181887911562b12055cd3500ca230423d4065801634d4350403580ca02ac0328001069a03040058159006a019c03241599a4e) (q (ReplayFast.packedGroup 6 0x2741188223844a088a2b6c93d0b9506e64fb856c836b06e40da89888adb283c2fe45598cc62b122a6c7e90ab1108600b854c83af15b40eb42578fd2095a204c15f15610c9e435840882471ae455e85db1296227453f880b024606a41978327084110462f287710821061e0c3860288830c0c1d042b59dce3ba42208ee71dd218444e982b48ab31cc42ac8ae484af1b1412b469f8c5a1a6e2a882468d33314c55e8c67113209d2349c2390b2211c2249c68f09251916189858f1ca61a4a320cac90c8a2e34320439b938e0e6c33c44d789ae139c26a44e985f20cea078c4d709d203c218bc7fd062d0c46499886506222b9a349c7ed1cca0cec19e86648cf31d8c03146658c120cd43848239061608d42c88ec308850c462ef811085f30be4188458f9cbe0bf22bec02312d10cbe55e894b0f510ad6197858e84e7314c1a08d2704d234bc6a282b484db09b4139404b87b2012a22bc2df06020d1a200c3d91485009e013823c85d7229422b42bd8d9a100215ac57f057907f66938c6904a234bc69d8d451582314c13080c110362af43d282eb03fa09d20c0cd2718d209446978d45157a314c0c08961056a00140d68a1104e906061288d2f18a635144b082b5030215f2225cae706be21e41b342bd98d22af46298a2d03fa0af2187c44b061d154e0608276805b2af401685528c3b2af4028802d068916ce49f89490bca0e8c1dd87f50f8909ce139887287db33bc1f645a398a616ca2a6cac10536007400f815f161e15321d6c35714d90d6e44288308673168c12043198c12110c76483191db60eb41ad86670671185e6938c530c0634bc6a282610182206c3d282eb03fa0f82074c0e90b2916ce55e8c6711320f821e5c7a507960baa2b8c6b512d50fb666d861107d912fe25f8e52864f0abc193454b92de18f20fec5b303f9117e4a385e50ffa117c4a385e50fbe1d9c3b2891b0b5a226c24e86cb0ae21874422445f8e6e19c431986c7093a245c48e886b0c2e117a21ec6b508790c9e33d84aa85cb0c9c172854a8c7b27fc35c89f08c1f1c2476b457d8afa09d227dc6a709f5181e44e883089f713ec11d460384c2102a2fdc29d118117164b7865e863b0ed418e400994f200222e0ca7f0cc916f6126830a8b07252c3d045679df21642293c2351de2161a1e8cdf906260f42065c1450195143656289710d350c662c38318875b17ac1d687ea89cb3b0c40e44d19db621ec18cc237063112a61fd850c8923193c352448d8d72083a241c3b3076e2b4a221ced7158e3bc47798ee71dd2208c76d8443095102260448ac487a319841e84471846a0c2a1e8ce5307a10c6611a831887a30bf4732810f06220f42226ca1508be193a0f2ce6506ae27320c3c25103ca061a1e8c6f70676216a1e2c6d30fda043c301431f9d920c7a1adc72b1ddd05260a48704863f052477043119cd639f217ece690dbd0ace7348e7c84ef09dc35042998d3e1a82144cf250e1d0936792869284733c9c38742379e4e139211acf270d25054e15b860680b3054c02c422f8eb218f210fc5671585067640182348337031c52a4179913a08ba0a6c14d02a205e20cbc503051105ce11c8ac0824305cc09040c5801a0312043c0870a85061e18889f28307132436c4161958e0fdc10f40f78c6a1d1c2fd40898bda0224331868301ee05842f98abd030e06220b0c0890d06060c561868d01121a0c07b8abd030e017456082a301ee1b343318ac709e213443e087150e3a279443a887712ea094c327825d02c1062602e8ac105462b1c0b0818595820594416416191c605820c1c0f70d9a198c0c4894b0af2200c5608299030a2b1c0b284f1092e2a2426880690142157c293871f0c1e016c0c14189879a03dc0218ac10cc62af4151805d030e0ab447e816083070084248416195822b1c065816509e2125c0c1860e81ef1b344ff82490e0e1c044f889e512e225cc43b8a150789032e5638763043e08aa05bc5e701c1022633180b7158e12341f780890312017407b8089016e01741818ac708e6010c24680cb13d2279c36a86d7093a179436785ad063e0acc241881081ef2b040b284f10546223430740cb958e022417e850f0ea629ca044cac7016e032c56080f70112143c47a408980ba2b043a987d3091a1b344ff8249011205843fe87c9053e2a02044c3ef0d9a27fc1248229158610fc560875300aa08ac1b1808911ea160c54e80a10ffa1bf42e240f781962b040cd88f481971f4c56383ef016e015424681650452087c35a8ac3055a0934115888b09961cd427940b78cc62b1c1f78abd091a03dc56085bd111a0f4456084f102ca08a456183cd0fa60c0c2f9819d0d86066c0cb8a7b06c60d6c26a85090a0611343e284d7100e01a44628237016e032a1e8c67315821f4c56383d10a1e23ea1e8c22915861f4c089875f15ba17042f3865a81ef2af44a583d108e203da339c5f312961b544f486d7093a245a332c5b911bd0f4655e85f307a113465608ac702ca0a6424b818500ba1a541c688e30c1d026e49684d08017002c04d44718ea61ffc3c6428988e20a2211bc23706b115e636685788a5725c429545b398fe199463e45498b66152456a415787f2055a335c75b0daa29ca0c0cd5303023542334c021003e0da2333c01700320da2331cac90ebe0262301c33b1e4e180a0c3c1870179) (ReplayFast.packedGroup 6 0x10fc26f8ed71df2012c49e83591582221449680d708960d7c43c801b05a214dc4798577070a069a025ce4b01f221e4761804b0c0634bc6a289611cbe070a07ccef91bf23a0c76b8c5313ca08cc507871d1cbe0c1c3018d2f1a8a25840b0404b958213c40c28a8d092e15b41bd8a33156203e402541a787f625120abc0070426143c108800701d6084c28781e11c9638341ab8ac50d72074c6fc8c5304c2349c2a980c1158e002c21f869503da180c40d847b0d5e132469784df1cbe09bc4ff8e831df23b5c13385e50fb607740d384a90cbe07ec573823313ca155417181df124e2864507870318d2116437983e70cf6262c1048ec31dd2022c115818b02ae34ec09486171a8a0f8451683d084232b14093c6b913fe1ff42f287db03ba049c4f28767022207be2aa84ef05c507b635c89ff06f61794115825d03ba044411389e483c32b144ff888501ae077643a88770ffa179415441d993fa0c420e9c52b03d607344b98a24839b24cc0f641c39bf219841e881d90c89069e12e85b9113e1d9c11581530e7d062626f894500fe1d8a0bec9730d1e0fc20b0c6610c8903ae003800b158a2b1c50d842701d6117c3668ac107e62832075c50f0f6a20c40f0820e80eb0dcc03f402d89be25141f984a8801701d40058ac515861afc442802c80eb002c56280eb158617bc4968ac3110a27fc35c85970ffa179445481270fb62b2c04d876500ea29643278923129a0dfc34d40eb82fa001c56280eb00162b1c137805d02c105f6561800b135e1d9406a40eb81d6002c56188850d7e2b14016cac3005a275c43e835c81d7001c075850f00162b1412d816195862214496859701aa17944dc87af02a205b44b98765117201ac05685a50cba25243e887e107760f9c52f854f14ea14ec34b82b7132a0a4410840eb80162b0c4d7876501a9035e354887d0221026e3ed85470ca207ba03ac339158501a6249823a80bb0fbc220402d95862994447852e8017002c35a85e50fb6001c5638ac109e212b456188850c6224b42f287db158a1724454899d08960e5c00285ae8017001c5638ac109e22b0c0058497030a0594151816100ba0624519888b060a014c0ee835b00d2009a005cac51c92314c3018cef0bf6002c0038ac7013617b46fc847b06ae2b0c1ad8e0d0d5e132444289b910ee21e42f28117129224b4232835f00d61a347418ac10d9a175c2788ed701d6008c14d80d7005a01d477c8a0302fa22144dc88770bca01ac366841114a225bc2f488f90b4a070a0bec17d0faa169c4ba8659136a14ec3fa88ef119e127c45b89b313f105f67068d271a5e0ebc4bc8a571d86397c1e240eb9c92314c3018cef0bf6002c0038ac7013617b46fc847b06ae2b0c1ad8e0d0d5e13242f28117129222144dc806b125a3a0c56086cd0bae13c469e8ed71ace17745028d2712f214046978a571a8a1b644b086611ca6290419d833d01d63b0c438870902fa21e41af86cd158213c41f7848b0396277c34284d3089613740b985c90b960a9402f89d882fb3be43498ef10bde25ac3fa854881d722144dc88770bca045c4a4892d08ca01ac1ad86cd082229444b788f90d1619c453783bb100e16942e481cb0895035e1f783a081372b04563800709e22b0c04d8497030a05941518161031228cc445830500a607741ad8069155d026e56285e5158622144968919022e035c3ea85a714ca026c0d3853b0b9e05f40f788cf12ea19f417087750d9608ec0e9825281af17945618885000e24b448c88790c6238341af868d18d23a0c0e68c530c0633bc2fd800b06ae175c5638ac109e234f47248ed71a4e140449e8d2f075e351419984790992035c287802304c6141428584211df200b41ac85ed08120fa46fc848512f2295c36c821b1ca6198451683e118fa04c40758aa281af392456188850c62314c3018cef0bf6002c6938d2f075e0ccc23c84c91a7a351456085011c1a3a0c0e685d71dae359c4b086370db20e540038ac3110a18c456085e5125a246443c835f022e2b1c27885090916140c0e586cd0dca0d9c145809d01ae05cc0b388b509aa136443983e913be10ba1cacef90bda19847298a4106760cf43328e5f1cc9086e520833b067a199472f8e64839b2b1400380290d9a2b0c444896f082217942f485a511a601ac53c81c394de06e2003c007157a1d2c2f28007157a2b244a5889d0889001e5628ac912de2274003863f0ac2190453c875115862b1c2998ac1110617f441885e90bda179403586cd0372086c4fb85a5141e24dc18189f503861b345628ac912de22742f2806b0bd217f4003864114f206e42d2875115862b1c2998ac1110617b441881cd0606122c4cb8408839b1b34003875683871f6c3c784810bce1f94403893d0b922ac427984ab0aba0d640288677012a115c3278449089e114c12e8395080106e636683bb12c9001e2ac8ac5159225bc563889d10621dc43b7864f08ea1794573844512920f7c2088ac30bfa17a4035853315821b340dc85b307460eec21080071592104444e85ed0ab22b1429985e5088a25bc2fe85e90ede1dc436681b9158216cc56384210c9e2b9c4158ac304de190c32f400791522674240865f09e61bc41bf83030396056c30582470dca0d9c003824110c613dc27581c3039a09b40f14643860605c22fecac9149a29bc32145cb9582))) (q (ReplayFast.packedGroup 6 0x25bc563804b016a021444e80dd01d6108426286b90cbe21e425d815d13fe22b4558801b0aae0f7c31e8a190b4a01ac48e8935037103be37d84aa81d729345378a4a81bb012c5638085016a1084017800700522b144b784c5001610fc56084c700fe035c35c865f10f212ec0ae89ff115a2ac400d855707be0d6449880a310ea227451c8a3511be07140de8491039e12ac0f882ae81af1a540c5822a816b00bc0038029158a25bc2f285e90ed21b342d2889d011e01ac52681b9015328643234085805e001c0148ac512de1b3444e85e50b4a01ac042876f0ee2193c45540858bca17a444e89070c6620143fa8175077501e63b78771088a193c1ef84751565012e303802e80671274019403f8a1e10f2019c94710d6245a017cac501ae002c0038ac7009603ac05a8ac109e2018c089864b07f200cc017800b158e001c21f804b01ae02d4560806307f20454278864b05361a5405483630cf20e6c2f689c7010a0e340cd8359080a105c1cc839f11e60bfc1da803e805f27fc35c867f13e2236425584990aba1cd40178ac109e20dcc243402f8cf2015c1ec8ac10536108449e840906b200bc039893101de105c110403380162b1c00380eb087e012c06b80b51582018c1fc81151d86044c77c84f10c960a6c69e8e8306ae383476b8c5304c2349c03c8421127a121c28080c10aa60ddc1ac837311420d8c72f820313fe1ae43ed8d2f07b2015c4f8899d0a8e0ebc6a283e9093220ec19983df01ba102449886af0066028c20b8a8b04420fb40508a2d11ce12bc1d68397078a392c2d840b58d0602d206ecee70bd6100c4cc40b5800e002c56380d709be271c72f88a106e6314c13080b519b609a41498d271036184413b89ff009603ac741843f06ae383476b88a9004617942f68acb024e07746fc863507de0ff4181848b118611ac34289b90b5a219c23d84b51a763b0c236846f1c960f7c63481fd0d5e13b409889790992295c36987ed021e0cec438870901ba33bc13986611ca63994304831908863b2415a84d081bb0c0c14f83cf04da09aa05ac68300f3012c0758695158e001c00580b501ae10fc26f826f138e0dcc45083630d6e1d8c0d288db096a03742f284ed00f2108c20e82430ab624c2075c0d70016001c56384df084e271a025c0d700162b1c02586cd0bca17743418a730f822b043ae81130205012e6b380d70016001c76b8ac718a6098469380c10aa617940758373084e3a0c7068e5f06ae17b46fc82d70d5e1b34083800b158e035c00386cd01d617b4213837106e6179426f8d271ace03e41098ac10a5a25ac40287f50095041e66d8377042627fc3ed85bf12d62b0469e82bd140a201c27881130cf206044bc856b0b92192c7618ef900ae0c145368359115a070c1a28e4b125a0d7a07cc78b109503ae0058ac701ae001c26f89c681af2b140a283571c1a001c07c850f020e37e4629826102c20ddc149827701d6055c460847b0d5e19fc4ff86b905861cd43f4841f0aba15344ce863519b62b04308800b158e10fc7418ef90a16141476b8ec3031209740c28cef068205fc4bc80d706ae3b5c563805106aa01cc096812b025e0a1c1638e4b0992295c2c7810f0dee08e418582350b223bc4438833b1cbe1fb206bca6d0bd6397c369810f0dee08e418582350b223bc4438833b0fda295c06b8e4a8313001c07c80eb0a1e058433f89ff0d720b0c12b81110aa2193c31e86fb0d75061624b8165032a222a0b0c0f9000e03ac28781571582002c563843f0d2a058456384f104ba227c2ef859d0456058c1e089b282c31a54560829b0d72002c563800713fe044443b864f04ca15441c681670d7504463f4811113c9055e35c89ff0fd218b435f880d0c9e044608885e30aaa0b8c3818ae4828b03e4003850f091904a63ae873a81532b1c27880a90c5e0572029c165092e014a083c1cd0bc6076207ccac5000e179456380eb147e2b0400580f90bba1b344b58a730eba1f5425685ed09e227fc167815d020e040c0e589970b9208f2083c9ff0d9a095c12486ff0ef1040e0fd89e50e320b8a07cc0eb0d9a286c2ee8a7305da1d743bc8ac481d72b1c003800b158a03ac0ab80f90a1e2b04278893d0206397c1ab8c5304c2349c06080650aa60ddc69783af066611e470686b903a637e44bc8a6d1a7a35144ff8cdb1d063be42808ed704ce22a456587db0c6a04a436980d71c96295c3f6833b067a19947328e530cc228b41f68275030a2a3424b8165111631a408387350ada13cc0a283d881af1f6c2f28ac7000e2b04278893d02be0d640058885125a035c225835f10f200141f481c700ae15740c4838509c5040e34a81890986062c1b140f9958e001c0ab8ac109e224f462982611a4e03040328d3d001603ac21f83571c1a154c5628ed71ace1b34502833308f23a0c2f685e51bf225e453689ff0c2210ec3ed8c690b0a0d6407c80eb158e001c0ab8ac109e224f436685e50fb616141ac896b0fea20142f68d67158a349c005804b0396119c4cb81b512f903e666d88a91596060431a81290cc20cc419482f50b1e189c72a82f906760cf407c8e5f1cc903e63328ef907de072c233844f08d20fcc11e809506e60db42ae810311a1012e5638007158213c449e89ff06ae314c13080c100ca154c502833308f238346fc897914da3a0c2808d3d0016) (q (ReplayFast.packedGroup 6 0x1d4c3fe87d3096627fc3be862d0fce285403c41ad95920ab429f850f0ae6005432a41a980ae10920d3ccdb0a8106660cc819d158606642f981a710ee21d42d041a79296038a0d0c88512d906660d086750eb61f4c55e819915922b1c27886cd15862b14532862d04a6059c14585a7070506964b980b283432b0c442819915922b1c27889b903372b144ff8a650cfe143414787d310ee193c4ba868703761e5c0508383044906663418ac0832b127455e894b0bb6282439d861309e9064639e832082af34f456081570b01062e51282588313047c01e83550b99061e0e58556830b392418988251c920794159407995821ff43a9877d0bee17e436682490ef201e437d8ad6830328940e6417795920fbc1fe41759592137c4e3415b948e296a0abc3a719de336c3088a5b131d054e1378191086d03a60d980e9047505362ee89b8825b04b414e4145925a221448e412f8cd2199c0d64129897e3992091cac9082226aa075c7ed05f2175c09140838676020a06dc5e50b3a227c4d94083867a054a030c1d715790026087833b0011014e1b080d7028a043c72586f70bae04ba005c32b0ad10026438814901d6041c2de400780162af40038009094e020c563800700120184560800b157a176c08983f310ce17c443a80528107002c55e868d1585014e3ed899e8013002c55e894b0bb600244018199033a1b3401c875d03ee193c50340399296176c0cc819d025100260058abd0876018469e8c5300162af444c8c67030e349c3d982610526230456085010f4a17b46fc8007029a1b34562820f1c1a25e43468ac3158e10fc1ab84df0bb2200c0d4832f110209dc19984791c963a0c00484f11dae008c131825b04ce142c28280831d8605144128a2d0b4605941bd803900a60a541b9808b1416289c1d481b703620a34241408380c22b1c0038ac109e20534131856b0d9a2b14107835700162af43468e4b1a7a314c44c8c67030e349c3d982610526230428087a50bda37e4706897914ae176440181a9065e09dc19984791d06002466d80830d3205dc516883b104a036c0ab414d80c22b040048ec300162af42ec880303521b3462982611132319c0c38293118209dc69e8d270f6614043d28333158a3b5c741868d0bda083c1978e4b1bf2383423c888112f20d5c0a28825145a258434c85a31ace17444ad8cda825723bc475849f1349020e4ff814c8013002c55e8009158a17c42ed885d10ea22744b786cd0b4a020a06ec709025603720a2c361139a031c17c81448247392c4e6410389e2121c1b9805c811f149428c8a2f11550186562800b00c2001c0478029158e0fbc0d084410245023e0058abd0bb601842dd8adf14fe17c44a5885d126a1f8c43a880b0dea00241de860b05d60b3442082ab011e1a3c3c88205158a169432940dd82060374185414d855e2ae412040698aa201a2098c81d0261049e7768126818f397c063406180162af44a585db0b762b1c003815b00c2137c4e388a11412202c0a68463015a21d440041618c3e0f2a034c1b300d1056e561800b0d1a2af2030c06100162af4003850f0bb21ffc2dd867312961f1434e84630eca07da030cac50016053403040db939a13a2030cabd01b625c40304157904a27347418ed702b60be40c1815682b7176c179831306c2392c412892d135238320abc33d1456054a06dc7ff01b50516087833b0289054e19a870901f20c2c11a84e5025504be3f680f9067604bc185414590e2052408a810708e104c67768526825f21c40838234825b0e9c09984a282573bcc2b341279de6161a08acef1046d041e778856682073be425240f99df208e2075cef90511037677c858c81af29b417e40c7869a0bf205ac4c905f902a653686d2810b1fc413887c280f3275c34f40618bb2018202ec6791591012e287805c80630fbc254402f8b062af2004c9570011002e0038ac700620214005802f009601e430381cb1582056c14d848b060610fc1f784f1084201d42048367118601241ed846b109a11b423786b080f300bc003808500622b041818ac7113a13c405485e50d9a2b144b785190fb6161403c40a98c0e00ba042cac5005e227435c896f13fe18a42d2863d1432197c43a808392de17942f4847700d603ac0dc407f92de17942f486cd0ebe08b403585a501d629e40dc4031958a00bc1178ac7000e01fc042800b09be00bc025805d0d4e0c0c1f7848b13fe29fc44e843f0c0e1ae44b780a9039600c4563807f005e001c005804b010a181c0e5805d0d72137c3538303091627fc53f889d04ba0dcc063808b0baa193c2ba84d70106028437184ed0aae0a0446e87f104da18ac0f18397016900c6461846b0fb62674315803111b6035c3f1887710ea1dec32780eb144a13ec52785b902a601ac120848103d213cc1ef84cb041603742ab40d78d7218ac4ce896f0c0e1a9c44e86e30b5a27d42ab827d0482035c12385df0eda147c207823301d618543644031822a08ac02b8031062a0fa41a383df0dc6028c2e0864e81bb093c33740d78bc607ba05ac517075101fe0178ac5113a02a44b7876901d601fa042c1a1005d01fe4b7889d0bca17a4366806b0b4a06e2025c007010a002c563843f005e00a426284c7158a25bc05a8ac100fe035c35c863d0cbe21d406e804b144a250433b80ee809700bc0038ac50052) (ReplayFast.packedGroup 6 0x1c047827101260e3c26f8abd003a0eac07d8071047a03bc09e803b09b6030c0cb80e1005602ac34080a10de903be55e85db00ce001c0478abd07220f9c56289ff000e217456f88750c46186c31084390f9502ae1ec86b70645023e04784fd1579023e1878abc803b019c01480070126137c56284c1011e006400e802111ba1fc413888ab0d8221dc43a80ab08ee09ec258408f811e00a4562896f03462b1401484c1000e019c1c883cd07ce137c049818d04e225bc0d380bf0d9a05742a1890f02be0234127877b0fc61ff402189ff066e03bc08841a790ea21dc0038abd0bb62b7c311899e8347158c4ff408f80522b142f2808e833b01041f5415d803e006c4b7815d0d9a27fc2b18809158e21e4557419b802e006c2ab4187843216a2014c0291582159207dc0fb075505c649383ba81630f3413f8170809309ec08c4029958e012456183f306e6034c00380b1118600a2058c04915860fcc45380b1129617cc36684450af500a60148023033a196a058c0b1157904663ed85848163012456183f3000e1ad42b280db114e122c27885e50fb61d5c0b485250b0a28d41938ac506b2052c18189ff1262028c05840498bca01242788303023102c60d1862506b228f451c87710ede02c45578931000622bc45882d3038a10520a5c3df0606036c4a3818682331ad429185130fb612e40a58abd0b0a0f7c0e5836680cf019c00340d1837e244c0e04049845201240cd8abc809304640258029158a27fc24581a710f2222443789e90362072c560842101b60a6c557855700920f7c12f80070cb6067c21687db01a22a6208ccac502322b1424581a707de222455e894b06d6207c05181e709ee28e45378a790852059c4ef89e90a3a25040e48836823323c413e848b034e21e4444886f0362072c56080db047a0d642ab805112620f7c051836b0832001c0508118836b166c0b741b18fc621b20d3cac5000e25ec55e80bf0606122c0d381b103f1069e56080db084217941738aa5034d06c602586a713fe001c35a892d144a18042ff86050ade2a6c2e341a78c3a14da0cec19d05362b042b2419d900e2af4360889d129617cc22288c88337252c2ed8116833311dc564414f84fe053c2a284e1120905c62968170832f195c07040c9959225bc064417b84e2215a0a3ca5114fe051a0bbcac306c60efa068cac314a21fe204cc38701a204f4036809882db138c168834f063903ee07d821e82d722745644161959219043248a4f08350576366820e82af1fec1ce414d84e215f20a3c76902f504be1898a57025e28b2098cac102da0dd2096c0a10b762b0427882208253158404d412791522b2c37783970cee0de44f1823a822b28dc2b940978c3e025a088ca3113e103c6002854281b72b04278893c81932b2453f8690818f018c516400f833e003c009850f151d02ae0558067000d02ae055896f158902ae3b487fd0d9a02ac0638093000d031e53f8769071e2562055c7f1136902163608084813f37e41ab80010d5d023605f808c8133030c07040979a4e18441e540899a4e04cc06083a7103633bc66d861114b60582019c8710065019e2f6802c80c733bc0d34033822a2074031402d806200b45308ac8805b00b45608031062d00b65628031005a1b344ff80970eb61d743278110805b00cc56380310af22af401688a109160fbc033814d1585019e181837306e2065c4bf8509013100ce5628031006600b4450814c806700c404486cd13fe1f4c33f87e70af22af41248735031217ac4ce8df900ce359c6778c69025a0e9c2df8a05061223d40ab8e831dae0d5c72583131cbe18d405a87ed06760cf437b809f006639943048335022a0c2c7618130806719ac019409f80622982031c12700c50266186847300860c0c1b983cd06e204941b1897d0f160e241be835106a608fc0a383b880671ad4019816b0eba1782016c02d00622b043a986cd14e5018e11a830a805b00b40188885029900b604c8ac9158e2b0c0188063158a1b3404b875b0eba193c01640978fa61b3439c80970e8617dc0fd8551142a18f4389877e813300c45304033939a20940198e0c80c72b0c04c8ac5013e00c435a87d311ea12cc47d8abd1592140c2848ac707de13c4181844f13fe126c04a806302ba21cc0b98358813f2b1c56483ef09e20b0204ccac30ebe2b1c56283f3013100ce2f282ed006501fe562897710a501e6304857f0251018e0788ac880bb0684492841a806300c4562805d113a01fa02ec05d158e012c3318ac480bb0174018822f1589017635a8ac700622b0403184f100ba01e456280af115627fc0cd82490df613e203ccac700c62b04018884900f22af444e80d909e20a6c05f87d30d6a1d7c1fa8303091606a40e5815d155e0e2c1ac80510312133c22b8735013e230c50984f315890176018889d00ba01fc562405d95862b04018884900c62af402e8ac680f300c444e883080c700c444e80c91589017615683f301a615ca004c361018e03ac00440398c02107a018c0310be6252c0ce8039015607da018cabd03322b1c3418ac115920ab414d8ac500f21b3421f89ff0062099c05e822b08c2028406d8265022100c64ff867f0fa62b2427882ad0d9a018c02e88870c9600c412a86ef016621d44ba86ff0df61dfc50a877c80f3066456386cd159205dc0258ac1158a)))) (q (q (ReplayFast.packedGroup 6 0x212012c3430696009411582b0810b27945624071888e11744f0406b8b6a27ba02ec03b10de251c48a89a710022b0c39e84df012603ea024cac70d9a00ec03384f1157a01745618049125a2b9a02ec52109be024c522815700e1012672f806b1c1a3a0c01d84f100ce14846938c690266030455e850110f221946fc809f06ae02146b38049010a00ec2908abd054603d44624049874e03d440d8d3d127a0a2c0248a050f6608f415f8ec309b2137426f897912c2027441985c902e601745618e490b6202a441282a50fda043c4e6833b01720c7c30780911dce0a1c203840d023502460198ed6810b036411e8ac5157a00ec43a887701b602b455e887510ee036c0d98619089a05f433b406b90de00ec50d806a80e305ec024406b89e2251c1ee8917113605e45388ac480772b140918ac301de00c44ff80a7000e1f6c360816b00d617f401d8071015e0314327894d12321884375403b827a024c05386c1010a076c0b7816104121ccc279403182d600ec048802d0192001c56280a70062010c1e6816d0d9a1694089887710ea0664554864103fe034c4f88a19024a024c1e6827f00860e2c03583bb016d049655e88bf077605c44a1891c822700ec56280a70ac627fa069cac513fd03265618113158626ac562409190ca05ac09a403b807621940b58134807705ac01d8091022626ac56240919586001c0168303024a2b140648ac1012205bc29640918462024406280d3072620cc2e9403b80762b0c08989ab158900ee0b580070bda00b423983cd00862b141dc80a7007501e669382b9018201942eb8e5f1d062b042808d3d02b601e417480970afe020c3d98979025e1fb205dc5f30f8902d649781a0811704a405a4081808609fc561801501260f342cf843480a7020405d808b09be03ec228404195860dfc09340318126053c5644015802200540bb402984e200c452e401d808200a2004c009003a014a055c043015501a617b8068830b09c454140e9851e03a20bfc01903350236138808c826305440984175803a164a0b7c4df12062b220b4c01d02e9050e4fd814282bf0d94016415d87de00741fe4157806206320a3c031031904f601884891591041e0188390812f349c04b40f98dee03e4083813d061500c60188006805b00b4003413d849a007411a403b80762b22019c01d006504ee00e81ac8107007404140f9803a03e2081c01d0205044e2088ac88223007408940ef8bd22b22072c01d138d037600e84b481a7162456440d1803a1a12065c01d0ca903162228ac8817b00743b940b5803a134a057c7711591029e4b78ac8810f0074266407f803a0f92038c76f159101761aa8531054a0a5c439402984560394043401d8052001c562805d0cee007413888ab0d8205a4327401d958a017433b807f0c9e00743b886c10ead0076014800700ce01741f3807f10de2b144b7801d158629440778ac110be222443c8ac709e2152c24c8a19141e01c406983f705be0b24294843305a60d641eb83470a7a24c43a089d100be2af4409815701a101c60578ac5000e017403f86770c9e09741158071017a21dc0ca800680e3019c0148ac512de00745618a5100fe03bc693800700ba0f9c4378ac10cee193c12e80a719de0a9c0328ed71d06184442f850100e2383404f83571a7a37e47248ec3031e336c15c82e90f661e944bc8a57016a2b0c5288ee9136e26542cd816e816b397c03c85d7103a1fb4776833b10e202d419680dc80f30ae417487b31d06397c2eb815b00f102be0338029158a25bc00e8ac314a201fc0778d27000e01741f3886f158219dc327825d014e33bc15380651dae2b1c741861110be14040388e0d013e0d5c69e8df91c923b0c00a84cb0d6e397c66d85d70572056c55382e902fe187c2bf810f145a20940c289cd067639944388609103a03747768ee9136e26540da40a7958e0314065407f80522b144b789ff0ac501c60148ac512de219440a405d805200745618ac500ba25bc52880ef0ac627fa02ec029003a2b0c562805d13fe22ac360807f10ee11dc3ab405d958201c4014801d15862b144b78a51106a222400389ff0a6a029c45586c1015e01fc1b782d310f221dc40481f508ee23e44578abf0402081c5638409157a17cc08887cd0a0e1fdc02e41118be61f743e7818681df29fc3f185c28173397c2eb89c880e30074561892f111203bc2f2801d1586222456281471582294443b8875157e01c443788f910f2001c4b7892f123a02e400e8ac3111224bc4b640ef8bca246205cc3df1582162c55e8ac3158a2b1c20486cd119a24dc27f836f121901c600e8ac3125e222403885e50ee21dbc327891880e31b043ab401d800e00740338029000e024c26f8ac507ce19dc1c888ab10ee21d450a813b08ee1d0a00ec3cd00522b144ff801d00fe03bc00e8029158a294429a800712de20d416989ff06de019c04984df04e206341c7807110f222bc0d88ac102b2261c05c8859064a00dc0038ac7087e0b6c1588363018608ac35c86811012085c21540ef91561b0443b84770ead01c656286b90b8900ee049814e803b019c014800709be0074049803b00e203ec1d58ac511561b0443b887508ee1d5c047c09309be09c41c780bf139d01c61e68006807700740338007011e0e441f3803b146a0f3410f82d30a6900ee00383cd00ce) (q (ReplayFast.packedGroup 6 0x232c4668ac1100e06cc03d403981260f34070403780762af4018811f06aa00f4451805107be00dc01c8145004100e601c887904e2143c212813b0c722b0c229819106bd00e61ef8aa51002008400a8114806f21941e9891a80630014024401f802e007c2f2811d0062019c04088850d1a00dc496804910ea21dc48e8ac1129200e456386cd01ea02b4562804b01aa1f8430c87d112e604ac5104039803e005c2f2811d0062019c040868d009200dc43a8ac110ee06cc021808d135d00de44289b88067052476180331dad00d61b080ea805b02a406b85d70b5500ae5608d3d0b31008656280210bca00ea013c60500710086010815f1a4e336c15c80c105322b0c3ed89ff159622a476b8ac70d82392c74180350bca38340138d67087a23ec5608d3d00ca2af4634850109e2281406d811904a20ccc23c83690bda18d43d98df912c218dc4128183139a0be404186091cbe3992013c0350bca057c3ed802709be001c04989ff158e1b041388029020e008c1f384f300b20f8c20f80450c1a18840708ae700da21e443a835909c608f41c5802b157a0fa4401874b07be0bec1e18703037a27e2013c3cd000d0086562802103d625c44b98180804b2b0c2cf836300a608aa010c021005a2b0c26f800704fe024c46e8007005a2b0c2cf801509be09fc04983cd00862914012801f02b201bc03b819d15820e9455e85db013203d4433402586b200b40038ac309be28a42cf8025079a010c013837306c60f6404a84e3035e08f40268847019e01ca013c007005a2b0c2cf801509be09fc04983cd008603ec0ce823d1586001c00a8abd004e200c2b84027957a00b42cf827f01260f3402180c301c2065c01580ab05aa028437a4025800e00b4561802109be28a40d540218bca00ea004c009000a01244a5811680130014024803b00ce14845618a450d820332002c05d0d82015c1ef8e5f00d600dc1a7887510ee00940048ac30bae39247068669003e00ec3088ac71dae13c416d8ac51d86280c4ff808500fe0b2c07e82b10042126419f8809034a27e41fd882102ce009c12e8cef0c221b0456185d71c92219404f8e5f154e37e443a88770cd2001401d80671006147415780e900f2336c0558412804f2af4496835e80432b1c16d834f000a007c0108931004e037c55e805f02ce200c03e872880ff022401d80671a4e33bc1538865013e2a9c05a88f319b60ae4205881b00fe056c04b4089957a24b41af4085958e0b6c1a7801f00420f1c24b816507f624c4013864d157a0754096855e80ff21946fc897914ae1fb419680f910e23a0c19d40578076015c2788ac680af009400f8021010a015c5918ac680af126472f806b006e21941a78df9004a002456185d71c92383433480050076019c2808d2706922adc02f8cef054e01fc02b80a1020a31a41d3881b01121ff469e87b30f4a25e452b87ed0bae027c72f8aa7003e3a0c19d833d14063b5c07c8ec310e102261a78349000a2adc02f86cd1586221443a887703a21c8c39882af072e02244888ac3158a243429d859b13f10226390800511ca239c3c182f1109e128417781a51589015e01b834f004a2adc706800900d60d2424c8ac31c9200ec5638485092a2b1456386cd00be21d443b8005003e280c4ff80b3034a27e41fd805700be1b04084880312be10bc157816701d2088202bc25d18d2015c1ea83c90d6222d4111872301d20aba02bced719de175c432809f1cbe2a9c1a78df90cd2019c02b80fd11e63b0c044897914ae1fb419680f910e23a0c19d40858a6e2b1a03fcabd1006257c4a5807d83820aba02bced700ae1844366834f1bf219a415888210456059c165842f11e61ff466d807880e328b4308857e80d700245618885004a007c010806b00e2002456183df117101c629b8ac680d7122c563403780122b0c442892d123100960048ac310f222144dc40098076137c04983cd004a002403580ed021603f408083b106e600dc43c830307b21b6c03f40378076228449484e30a7a24c41a3803701c62af402f836304f2193c2db855e80d7009401d83cd00d601c418189e1089e0444563407180760f34012800900d60d3c3668071007621e4182830101c6252c55e82ad045602444d68ac480e3138c4f0803700e201f416d8ac680fb2a54563876304ba01f203fcac709e2058c218407d921a221429c88bd11762a12038c07d158e0b6c54a406b910a24a2004c02500760f3426f849900d6009401d83cd00ce024c26f8e0d0cd2001400f85011a4e21e443284e313c237e404f8071008a00dc021890d063604dc66d8e5f0d820ae4442892101820fec03f83b106c63a0c13c864f1dae280c7618ac7111a040c24a8cef081604fc308815b103611f430f809708fe25e428a80090a2220940838a2d07ce2ad42bf851b0f6234f42ca82ae80d701ac45089b880d70214366806b08aa116c0434085893201c4366808481230fec16c407f8126137c1d983b70702021c03f8141027e2a42012c03b079a024c26f80fb11420dc41b982d1074a03fc08580e7004a0f7c2ad8625064a00dc11582b0804b00ec1e6809309be0b441d280e7021603fc07d837306e2009401d83cd0126137c16883a501ce042c07f80fb06e60dc4048887910ca0c9401b822b0561024624c83cd01221264366806b09162b1a048c0710d9a) (ReplayFast.packedGroup 5 0x5e0338ac3002a005a010c8850bca05144dc80f500a5005e1e68024801300bc0048021000a005c0158229158500ae004821315820164003401780ce349c0178c690012359c1d38213005500260048007158600bc6348abd000a2b140338d2704e229f405f8011012600a41e683a7158234ec3d9801700c628b46a987ef116622a40788184802f2b0c1e680bf00ce0054002850f096e020401280f3032500260198885000a18440178c69157a2b140338d27125a2b1c003827114fa02fc35a8cef074e1f6c0228cdb1152296c30f830313fe010c69d8071058a272c090803d009a005c0048039014a0102022c04b0009010e002850f02ba010a019c02f18d22af400280671a4e2b0469e85010066336c12887b3145a08a40314043958624b435a8005158a0fbc27889ff011500be2ed802f12960512017c05d000e01940178ac2802301d4008402f800a00bc08383e70086252c0d4813b15822b144ff817d03ee1f6c310841e805f041c1f3806704e229141e68093000a143c02186b51006252c5628c6700d216ec10a802f0786017c0cb8425008a00f405e824b09ee08744ff866d0df21bb2034ccdb04a2349c5608d3d0a0205343d980c68087019c00282710bda010c239868d1586137c1e68029007201b41dc406590061ad43ed80ba80bb008c3ed82bc80b703d448b4059800a17b4181806709be02c202bca591299014e0a58004806f00144ed89b88067143c14d81528043359c66d8c6904a2019c693843d005500462b980110275006630480328013062439a4005804224b400285e501aa11940a880ad0fb500162f28ac700122b040108005122a0064346802080332af401b8885002e22e2004c5e500322b040048006802f0f7c4a5817f1579001600b8007000a08f200bc007002e014c56085e500621a3401040538bca00844968ac500422b9c232859710ee01a2016ce5f00590146150850b09da0aea026c11f027218ea01bc04d0bca22142ad8ac5006e1b3402d404d86060082024c885007a17940288355060601241ef8947068a111c4948320809317940a2400390f200f44328355158a0c8456180210bca27a4224844f0076000c06e87db108a2b042788ac680370124181801b07be1b042f287db0076245c0018179108a2b042788ac68037006c00c80170aae2b1a024c049158e251c43786c10bca1f6c01d8003100221141f98ac080930554561403780a20d5424c803714360d1201bc303004200dc44289b8806f006c00c801710f221bc2ab8ac6800709c405f811f007a00e4561892d0bca038402882b7000622143468ae708ca0d7c0a2853b006e0b7443b88ed119e))) (q (ReplayFast.packedGroup 4 0xd22007c6b50fb6003a008cac100221f6c05d400f900602ea006c6b5000a200c0d487db0175002e0048ac3000200140058009000217cc56184df1006252c00285bb158e0fbc3ed86b51542021c54e88a103d20b92005cac10022200c35a87db0175002600085f3110a252c496891c800300140008d670012012c5634009958e002c0008d67000a143c1f781cb01a2122c02880090041002e0008d67000a143c56383ef009e20c2000c01f001a000400580038bca0014562802104260f3456080310092000c00d400b958e001428781a90a7e072c245805101a20084004c005035202fc138850f0606019c04983cd00522914065808f0a860914141800e800331a467780671a4e0a9c1d3881b140a007c66d8a5b0c220014000850f158e002421381688013009456140018bda37e400482f300020c2456385ed06ae179403387db0d6a2b144548947001200146fc8d271d06397c016843d15820bd4278832b0ae2045c3ab8179006a1fd44028e4b0f6e0cec19e8ec3001624d431089271cca1bc42a480f700310036009800d000a009c26f8363055a2b0401f80e5158d009e00f8020804b251c562886f0bea27fc0a2818b0cee009a010c6b50fb61794561892d110a2b140a280370286119404d80570081007e002830d002e007c56380450041) (q (ReplayFast.packedGroup 3 0x1456388030006024c14284df1296002456085bb0f5a0854030805f001613dc27384ed026212740f988df0d12028c336848f041a21ca005c00100122b0455e8ac7158600141f7894b01ba05e4287805a80132b0c0028ac700022af408884a680070c0c0024001800e00140008a7d00061f6c47d4003800e00140008a7d000600140008055002e08a2000c0070002002401186b510061f6c05d40098012002c56186b50002200c002801115860054049800d079a137c002800f0a1e09c401480bd00260ffc25e80fb0039004e002850f017a13dc04984df028e0c0c142804f02ea011c0cf80a30cb60a8408681090486) (ReplayFast.packedGroup 0 0xbca00ec0008abd0d1a000455e85db00022af40038ac300ce))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000840088000000800a00020000000000000100440a0000024000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000840088000000800a00020000000000000100440a0000024000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000840088000000800a00020000000000000100440a0000024000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [50, 53, 77, 79, 86, 90, 100, 157, 173, 175, 187, 215, 219, 230, 235, 250] 0x4000840088000000800a00020000000000000100440a0000024000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 43 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j0.mp hpred)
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
    exact (j2.mp hpred)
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j15.mp hpred)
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
    exact (j3.mp hpred)
