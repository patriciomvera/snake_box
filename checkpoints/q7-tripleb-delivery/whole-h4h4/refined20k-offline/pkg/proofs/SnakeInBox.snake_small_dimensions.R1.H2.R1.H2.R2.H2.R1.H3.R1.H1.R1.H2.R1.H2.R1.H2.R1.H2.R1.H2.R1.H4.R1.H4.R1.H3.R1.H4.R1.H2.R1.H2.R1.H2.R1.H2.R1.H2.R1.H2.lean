import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x144e82286)) (leaf 0x1ce2a4538a3)) (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1f23d46a8b5))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1de33c6584f)) (.fork (leaf 0x1021c437851) (leaf 0xdfdb824c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x2b5)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xba16c2a84d) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1be36c6b89f)) (.fork (leaf 0x3183305609c11a2284200c) (leaf 0x111e1c268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1626bd578)) (leaf 0x1de2bc4782f)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1be3646b857)) (.fork (leaf 0xfa1ec3585b) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1aa334628c3)) (.fork (leaf 0xf21a433829) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x101147) (leaf 0x1d632c5586b)) (.fork (leaf 0x1b22644b889) (leaf 0x12ce52278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x14785e)) (leaf 0x1d62ec558a3)) (.fork (leaf 0xe615429813) (leaf 0x2023fc60881))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xeb5cf252)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3783f0600bd1682b04e03c)) (.fork (leaf 0x1021842e851) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1a625c49883) (leaf 0x11de34270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1518f2)) (leaf 0x1762dc59893)) (.fork (leaf 0xf21642b855) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1ba36c6989b)) (.fork (leaf 0x2022043e841) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfa1b43582d) (leaf 0xd259d338))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1de39c6786f)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1408d0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 42 4 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(start h 2 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 70 [69, 66, 78, 86, 102, 6] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(prev h 50 7 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨(up h 41 [42, 57, 9] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x149e8c288)) (leaf 0x1762bc568ab)) (.fork (leaf 0xe214426849) (leaf 0x1fe3dc738b7))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1c2344678cd)) (.fork (leaf 0x1e61dc39863) (leaf 0x1288a0)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1762cc4d83b)) (.fork (leaf 0xc217c2b84f) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1da3a4728a5)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x11762726c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x14e86c)) (leaf 0x1822c457891)) (.fork (leaf 0x1ae17c2b853) (leaf 0xba16c0e81b))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1b235c64859)) (.fork (leaf 0x10317b) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x19e31c61847)) (.fork (leaf 0xf61bc3582b) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1be2844f88f) (leaf 0x13466127c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x15b6af292)) (leaf 0x1622bc5588f)) (.fork (leaf 0xea1742c855) (leaf 0x6a054))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1aa34c62855)) (.fork (leaf 0xee1cc33857) (leaf 0x12c828)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xde1a433863) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1d239c728a9)) (.fork (leaf 0x16e2644b893) (leaf 0x125643484))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x181efc2a8)) (leaf 0x17a2d452895)) (.fork (leaf 0x1b61742d84b) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x19226444809) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1d636c658c3)) (.fork (leaf 0xde1ac2782f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1662ac51883) (leaf 0x13ee76282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 43 7 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨(up h 40 [38, 36, 56] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 48 7 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩,⟨(up h 42 [44, 46, 58] (by decide)),(filled h 41 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(inc h 59 7 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x144858)) (leaf 0x1ce2bc53827)) (.fork (leaf 0xe21442784d) (leaf 0x1f23dc738b7))) (.fork (.fork (leaf 0x820c417811) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1e61dc3a873) (leaf 0xe2dbe37a)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x17e2f45d8b3)) (.fork (leaf 0xc21742681d) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1be33c4f85f)) (.fork (leaf 0x19e2bc4888f) (leaf 0x114621440))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x165ec4586)) (leaf 0x1622bc568a9)) (.fork (leaf 0xee17c2c857) (leaf 0xba1540e815))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ee35c63857)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x19e324638c3)) (.fork (leaf 0xda1ac3182b) (leaf 0xc758723e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1e23b4758e5)) (.fork (leaf 0x17627c4d88b) (leaf 0x130e5a27a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1566a5290)) (leaf 0x17a2b45288d)) (.fork (leaf 0xe616c29813) (leaf 0x5))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1b635c69853)) (.fork (leaf 0xfa1d42a835) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xe619c31843) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1aa25449815) (leaf 0x121e3c272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x17aeee2a4)) (leaf 0x3643c85d0b61682cc51032)) (.fork (leaf 0xf21642b819) (leaf 0xba15426845))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1b634c6585b)) (.fork (leaf 0x18622c41803) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1b63346588b)) (.fork (leaf 0xe21bc3384f) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ee3d479873)) (.fork (leaf 0x1c22844f821) (leaf 0x13be70280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨(up h 40 [39, 38, 56] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 93 [94, 95, 89] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(prev h 51 7 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 47 4 (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩,⟨(up h 41 [45, 57, 9] (by decide)),(forced h 1 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 57 7 (by decide))⟩,(low h 89 [90, 91, 93, 81, 121, 25] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x14d69328a)) (leaf 0x1d62b45588b)) (.fork (leaf 0xae15429843) (leaf 0x110a1f))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1a233c48851)) (.fork (leaf 0x1e61cc31833) (leaf 0xe7dc8250)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xbe15c2781f) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x16228448889) (leaf 0x1378be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x16fed829e)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1b23544c859)) (.fork (leaf 0x1021fc3783f) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1b232463889)) (.fork (leaf 0xf61ac2582b) (leaf 0xced96242))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1be27c4781f) (leaf 0x136e664ca)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x15eeb656a)) (leaf 0x15e2ac5388f)) (.fork (leaf 0x1aa1742a845) (leaf 0x11620c05803))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1021e43a859) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x202304588a1)) (.fork (leaf 0x1ce1bc33847) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1f23a4728a9)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x128e4a276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1887092ac)) (leaf 0x17e2dc59837)) (.fork (leaf 0xf616c2984b) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ba3546685d)) (.fork (leaf 0x19626c45883) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1da3446684d)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x141e7c284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(inc h 44 7 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨(up h 41 [42, 43, 33] (by decide)),(conC h 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(inc h 54 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(prev h 49 7 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(inc h 61 6 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x145e84286)) (leaf 0x16e2bc538a3)) (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1ea3545a875))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x19e31c4784f)) (.fork (leaf 0x1021c428831) (leaf 0x12781e)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x2bd)) (leaf 0x1f22e45b899)) (.fork (leaf 0xba16c2681d) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x15e2444788b) (leaf 0x11361f26a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x164ec2298)) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0xbe1642b853) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0xfe1ec3985b) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ca334648c5)) (.fork (leaf 0xde1b435863) (leaf 0x11f80e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1b22844c889) (leaf 0x13d8ca)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x153ea028e)) (leaf 0x17a2c4568a5)) (.fork (leaf 0xe615c29843) (leaf 0x2023e460881))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e635469893)) (.fork (leaf 0xfa1d439835) (leaf 0xed5d3254)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1822fc5d8af)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ee39c63867)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11fe38270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1776e75cc)) (leaf 0x1e62ec598a3)) (.fork (leaf 0xc21642b819) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1be36c698cb)) (.fork (leaf 0x20220438841) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x19e3346588b)) (.fork (leaf 0xfa1b42682d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x2023c4768b1)) (.fork (leaf 0x1822844f891) (leaf 0x13ae6e280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 42 6 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(pinD h 14 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(start h 6 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 51 5 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 46 6 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩,⟨(up h 41 [43, 33, 57] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(prev h 56 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x14c69128a)) (leaf 0x1d62b4558a3)) (.fork (leaf 0xe214426811) (leaf 0x2023e47b8d9))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1c2344678c9)) (.fork (leaf 0xf61cc29833) (leaf 0xe6dc6250)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xfe17c2d857) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1da394628a5)) (.fork (leaf 0x16224447889) (leaf 0x118629450))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x16ced229c)) (leaf 0x1e22c457831)) (.fork (leaf 0x1ae15c29817) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1c23646a859)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0x1d61ec35863) (leaf 0x121892))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1e23bc758cf)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13f84e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x15deb4566)) (leaf 0x1de2c45788f)) (.fork (leaf 0x1aa1642a845) (leaf 0x2402803004003004))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1ba35462895)) (.fork (leaf 0xee19c2b837) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x2023045f8bd)) (.fork (leaf 0x1ce1bc33863) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1d239c54869)) (.fork (leaf 0x16e27c4b893) (leaf 0x126e4648a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1857032aa)) (leaf 0x1ea2f45a835)) (.fork (leaf 0xf617c2d84b) (leaf 0x20238440861))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x13623c45883) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1da344668c5)) (.fork (leaf 0x1de1bc3384f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1428d4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 44 5 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨(up h 40 [38, 56, 8] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 29 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 53 7 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(prev h 49 5 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 60 7 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x148e8a288)) (leaf 0x1d22a452889)) (.fork (leaf 0xe214427849) (leaf 0x1ee3cc738d7))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1e61d439863) (leaf 0xe3dc037e)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x17e2ec5989b)) (.fork (leaf 0xfa1742a81d) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x2023846e8d1)) (.fork (leaf 0x19e2bc4788b) (leaf 0x115623444))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x168eca29a)) (leaf 0x1622bc56831)) (.fork (leaf 0x1ae1642b847) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf61ac2d83b) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1d61b43584b) (leaf 0x120810))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13365f27c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1498e2)) (leaf 0x1da2f45682d)) (.fork (leaf 0xaa14c22815) (leaf 0x4e01c))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1e636c69893)) (.fork (leaf 0xf21dc2b837) (leaf 0xf0dda256)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x17e2ec5783f)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x10f195) (leaf 0x13a844))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x17e6f52a6)) (leaf 0x16a2cc52895)) (.fork (leaf 0x1b21642a849) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x13224444809) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1d636c678cb)) (.fork (leaf 0xde1ac3382f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x14e29451883) (leaf 0x13d673282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 43 5 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨(up h 40 [39, 36, 56] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 52 6 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨(up h 42 [41, 34, 10] (by decide)),(filled h 13 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(inc h 58 7 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x14f69728c)) (leaf 0x1d62ec578ab)) (.fork (leaf 0xb615429843) (leaf 0x2023fc7b8df))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ae354698c3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xe95cb252)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xfe17c2781f) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x12e25449883) (leaf 0x11be3026e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x172ede2a0)) (leaf 0x1762d459833)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1be3746d8cb)) (.fork (leaf 0x2022043f879) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1d232462889)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1de3ac678af)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x137e684ce)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1616bb574)) (leaf 0x1de2bc5582f)) (.fork (leaf 0x1aa1d42a815) (leaf 0x12222408809))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x19631c61883)) (.fork (leaf 0xe21a433849) (leaf 0x11e80c))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1da3ac658ab)) (.fork (leaf 0x114197) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x18bf102ae)) (leaf 0x16e29c4b837)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x19a2444688b) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1da3746684d)) (.fork (leaf 0x10716f) (leaf 0x12689c))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x1ea3cc72875)) (.fork (leaf 0x10e1a5) (leaf 0x142e7e284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 45 4 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨(up h 41 [42, 45, 33] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(inc h 55 5 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(prev h 50 5 (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩,⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(inc h 62 6 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x145683286)) (leaf 0x1ce2bc548a7)) (.fork (leaf 0x3383705009e1282300e) (leaf 0x1fa3d46a8b5))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1be33c6388f)) (.fork (leaf 0x1021c436869) (leaf 0xe05b9370)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x2b9)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xba16c2a81d) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1be36c6789f)) (.fork (leaf 0x11718d) (leaf 0x13583a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x14c8e8)) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0xda1341680d))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1ee3646b857)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0x10b127) (leaf 0x1ca354628c3)) (.fork (leaf 0x2d03a03c0700d219832028) (leaf 0xc4581300))) (.fork (.fork (leaf 0x10c147) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1b22644a889) (leaf 0x12de54278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x152e9e28e)) (leaf 0x1d62ec5582b)) (.fork (leaf 0xe616c2b853) (leaf 0x2023e478881))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1b635469853)) (.fork (leaf 0xf21d439835) (leaf 0x12a8a4)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x10f1bd)) (.fork (leaf 0x1021842c821) (leaf 0x11a804))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1d239c638a7)) (.fork (leaf 0x1a626c49883) (leaf 0x11ee36270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x176ee65ca)) (leaf 0x1e62dc598a3)) (.fork (leaf 0x1b21642b855) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1ba36c6585b)) (.fork (leaf 0x2022043c861) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1b633c668cb)) (.fork (leaf 0x1da1b43584d) (leaf 0x123816))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1de33c5786f)) (.fork (leaf 0x1c22844f899) (leaf 0x13a66d280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 42 5 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(start h 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(pinD h 51 1 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 5 (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 52 [51, 50, 56, 60, 20, 116] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 46 4 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨(up h 41 [43, 45, 57] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(bitC h 29 1 1 (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(prev h 56 6 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x14585a)) (leaf 0x1d62bc568ab)) (.fork (leaf 0xc214426811) (leaf 0x1ee39c6b8b7))) (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1a233c66891)) (.fork (leaf 0xf61cc31853) (leaf 0xe65c5250)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xc217c2781f) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x12223c46889) (leaf 0x117e2826c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x16bed029c)) (leaf 0x1e22c457891)) (.fork (leaf 0x1ae15c29847) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1c23646a8c9)) (.fork (leaf 0x10817b) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1d61bc3584b) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1da3946686d)) (.fork (leaf 0x13e26c4781f) (leaf 0x134e6227c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x15d6b3294)) (leaf 0x1622bc5388f)) (.fork (leaf 0xea1642a845) (leaf 0x2102202402803004))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1b235462895)) (.fork (leaf 0xee1cc2b837) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x1ce1bc34867) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x10c145) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1ae27c4c897) (leaf 0x126645274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1558fa)) (leaf 0x17a2d452835)) (.fork (leaf 0x1b61742d81b) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1c23746d8d5)) (.fork (leaf 0x11e23445883) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1d636c6584b)) (.fork (leaf 0xfe1bc3384f) (leaf 0x12589a))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13f6774ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨(up h 40 [38, 48, 8] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩⟩,⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(inc h 53 5 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 49 4 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨(up h 42 [44, 34, 58] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(pinD h 60 1 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x148689288)) (leaf 0x1d22a453889)) (.fork (leaf 0x1a21442784d) (leaf 0x1fe3dc798d7))) (.fork (.fork (leaf 0x820c416829) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xf61d439853) (leaf 0xe35bf37c)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x17a2ec5983b)) (.fork (leaf 0xba1542681d) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x2023846f8dd)) (.fork (leaf 0x19e27c4788b) (leaf 0x114e22442))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1686c929a)) (leaf 0x1622bc56891)) (.fork (leaf 0x1ae17c2c857) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf61cc3583b) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ce324638c3)) (.fork (leaf 0xf61b43582b) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13e8cc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1576a7290)) (leaf 0x17a2b45282d)) (.fork (leaf 0xba15429815) (leaf 0x7))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1e635c69893)) (.fork (leaf 0xf21dc39857) (leaf 0x12b8a6)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x17e2ec5789f)) (.fork (leaf 0xe61ac31843) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1aa2d44a815) (leaf 0x122e3e272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1538f6)) (leaf 0x1141b3)) (.fork (leaf 0x1b21642b819) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1b632c4d85b)) (.fork (leaf 0x18624c41803) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1b633c658c3)) (.fork (leaf 0xfe1bc35867) (leaf 0x124818))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x10e1a1) (leaf 0x141852)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 43 4 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨(up h 40 [39, 38, 104] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(inc h 52 5 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 47 6 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩,⟨(up h 42 [41, 46, 10] (by decide)),(forced h 2 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(pinD h 58 1 (by decide))⟩,(bitC h 24 1 3 (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x14685c)) (leaf 0x1d62bc558a3)) (.fork (leaf 0xae15429813) (leaf 0x2023f46e8bd))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1101d1)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x129822)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1822f45d8ad)) (.fork (leaf 0xfe17c2b81f) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1a22c448889) (leaf 0x11ae2e26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x150870)) (leaf 0x1762d459893)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1101d9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1a232462889)) (.fork (leaf 0x1d61ec3582b) (leaf 0x122814))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1de3ac7386f)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1376674cc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x160eba296)) (leaf 0x17e2bc5582f)) (.fork (leaf 0x1aa1d42a845) (leaf 0x14620c11803))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1021e434839) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x19631461883)) (.fork (leaf 0x1ce19c23827) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1d239454869)) (.fork (leaf 0x10d197) (leaf 0x129e4c276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x15787e)) (leaf 0x16e2cc4b837)) (.fork (leaf 0x1b61ec2d853) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1181dd)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x19a3144684d)) (.fork (leaf 0x10416f) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14267d284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨(up h 41 [42, 43, 9] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(bitC h 39 1 1 (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(inc h 50 4 (by decide))⟩,(up h 87 [85, 95, 23] (by decide))⟩,⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(bitC h 45 1 5 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x146685286)) (leaf 0x1ce2dc538a3)) (.fork (leaf 0xa213c26849) (leaf 0x1f23dc798b7))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1be33c4784f)) (.fork (leaf 0xf61dc3a873) (leaf 0xe25bd24e)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x63e)) (leaf 0x1722d454839)) (.fork (leaf 0xc21742a84d) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x15e27c4888f) (leaf 0x113e2043e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1656c3584)) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0xb215c29817) (leaf 0x420740c815))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1ee37c6b897)) (.fork (leaf 0xfe1ec3585b) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ca354668c5)) (.fork (leaf 0x1d61bc3686b) (leaf 0xc658523e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x17627c4d893) (leaf 0x12fe5827a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x148860)) (leaf 0x17a2c45682d)) (.fork (leaf 0x1a61cc2b853) (leaf 0x2023c460881))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1ea1d439835) (leaf 0xee5d5254)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1822fc5b8af)) (.fork (leaf 0xd619c31843) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1ce31c53867)) (.fork (leaf 0x1aa2644a893) (leaf 0x1398c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1528f4)) (leaf 0x1762cc49833)) (.fork (leaf 0xf21642b849) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1be36c6585b)) (.fork (leaf 0x12622c41803) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1d6334658c3)) (.fork (leaf 0xe21bc35867) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x14227c48821) (leaf 0x13b66f280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 42 7 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨(up h 40 [39, 38, 36] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 14 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(finish h)⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(prev h 51 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩,⟨(up h 41 [43, 57, 105] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 89 [93, 73, 25] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x14ce9228a)) (leaf 0x1d62ec568ab)) (.fork (leaf 0x1a214426811) (leaf 0x3e47b0f41d03605c078))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1c234467891)) (.fork (leaf 0x1e61ec39833) (leaf 0xe75c7250)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xbe16c2781f) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x14224446889) (leaf 0x118e2a452))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x14f8ee)) (leaf 0x16e2d4598a3)) (.fork (leaf 0x1ae1dc2b847) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1f23646a899)) (.fork (leaf 0x1021fc3d85f) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x19231c62889)) (.fork (leaf 0x1d61ac3184b) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1e23bc678af)) (.fork (leaf 0x13e25c4781f) (leaf 0x13666527e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x15e6b5568)) (leaf 0x1de2c45782f)) (.fork (leaf 0x1aa1d42c855) (leaf 0x3f07c0f01c030040))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ea3746a895)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x2023045e8b1)) (.fork (leaf 0x1ce19c31827) (leaf 0x11d88a))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1e23a472869)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13b8c6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x15687c)) (leaf 0x1722dc59837)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x19623c45883) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ba3446688d)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14167b284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(inc h 44 6 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨(up h 40 [38, 8, 104] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 29 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(prev h 49 6 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩,⟨(up h 42 [44, 58, 106] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x14968b288)) (leaf 0x3a05c0b015229852028)) (.fork (leaf 0xe214427811) (leaf 0x1ee3cc6b8b7))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xf61dc39863) (leaf 0xe45c1380)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1762cc5589b)) (.fork (leaf 0xfa1742681d) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x15e27c4780f) (leaf 0x1368bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1696cb29a)) (leaf 0x1e22c4578a9)) (.fork (leaf 0x1ae1dc2c857) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1b235c6a899)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1d61bc35863) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x133e6027c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610f) (leaf 0x15a6ad292)) (leaf 0x1622bc558a7)) (.fork (leaf 0x1aa1d42a853) (leaf 0x5d03a))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1ea3646a8d3)) (.fork (leaf 0xfe1dc39857) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x17e2dc5789f)) (.fork (leaf 0x103163) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f23a4738e5)) (.fork (leaf 0x117195) (leaf 0x124e42274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1548f8)) (leaf 0x16a2cc4a835)) (.fork (leaf 0x1b617c2e85b) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x19224444809) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1d633c6588b)) (.fork (leaf 0xfe1bc3584f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1ee3cc59873)) (.fork (leaf 0x16629451883) (leaf 0x13de744e6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 43 6 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨(up h 40 [39, 56, 8] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(prev h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(inc h 52 7 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 2 (by decide)),(inc h 48 5 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩,⟨(up h 42 [41, 58, 106] (by decide)),(filled h 28 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x15069928c)) (leaf 0x1d62bc5588b)) (.fork (leaf 0xb615429813) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ae35469893)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xea5cd252)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x10aa13) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1de3a473867)) (.fork (leaf 0x16625449883) (leaf 0x138840))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x173ee02a0)) (leaf 0x1e62d459893)) (.fork (leaf 0xc21642b855) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1be3746d85b)) (.fork (leaf 0x2022043f841) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1d234464889)) (.fork (leaf 0xe21b43582d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1fe3bc738af)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1386694d0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x161ebc576)) (leaf 0x15e29c4782f)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x15222414809))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfa1ec3985b) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1d21c434867) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1422644b889) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x18ff1862e)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x19a2344580d) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1021c43786d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1131a5) (leaf 0x1438d6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 45 6 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨(up h 41 [42, 45, 9] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 55 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(prev h 50 6 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(prev h 63 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x144e82502)) (leaf 0x16e2bc548a7)) (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1fa3d4728d5))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x19e32c4784f)) (.fork (leaf 0x1021c437831) (leaf 0xe05b924c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x2b7)) (leaf 0x1722dc5a899)) (.fork (leaf 0xfa1742d855) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x11518d) (leaf 0x111e1c436))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x14c868)) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1b235c63857)) (.fork (leaf 0xfa1ec3583b) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1ca334628c3)) (.fork (leaf 0x1d21e434867) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x105147) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1422644a889) (leaf 0x12d653278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1478de)) (leaf 0x1d62ec5588b)) (.fork (leaf 0xb615c29843) (leaf 0x2023f460881))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1b635469893)) (.fork (leaf 0xf21d439855) (leaf 0x12a824)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x10e1bd)) (.fork (leaf 0x1021842c851) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ee3a473867)) (.fork (leaf 0x16626c49883) (leaf 0x11e635270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x176ee62a2)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xb215c2a819) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1ba36c6589b)) (.fork (leaf 0x2022043c871) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x19e334658c3)) (.fork (leaf 0xda1ac2682d) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1de39c5786f)) (.fork (leaf 0x1822844f899) (leaf 0x139e6c280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 42 4 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(start h 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(prev h 27 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(pinD h 51 0 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨(up h 41 [43, 45, 33] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(bitC h 29 1 0 (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(inc h 56 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x149e8c516)) (leaf 0x15e2b45588b)) (.fork (leaf 0x1a214426849) (leaf 0x1fe3dc6b8b7))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1e2344678cd)) (.fork (leaf 0x1e61dc39853) (leaf 0xe5dc4250)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1762ac4d83b)) (.fork (leaf 0xc217c2b81f) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x10d18f) (leaf 0x11762744c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x14e8ec)) (leaf 0x1822c457831)) (.fork (leaf 0xae14c23817) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1b235c4c859)) (.fork (leaf 0x104a07) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1d61ec3786b) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1da394668ad)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1346614c0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x14a864)) (leaf 0x1de2c4578ab)) (.fork (leaf 0xba1642a815) (leaf 0x79072))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xee1cc33837) (leaf 0x12c8a8)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1ce1a433863) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x102145) (leaf 0x1d239c72869)) (.fork (leaf 0x16e27c4c897) (leaf 0x125e44274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x15587a)) (leaf 0x1ea2f45a8a5)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1922a444809) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1d636c6588b)) (.fork (leaf 0x1de1bc3584f) (leaf 0x12581a))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13f677282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(prev h 43 7 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨(up h 40 [38, 36, 104] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 15 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 87 [88, 85, 119] (by decide))⟩,⟨(up h 42 [44, 46, 10] (by decide)),(filled h 56 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1448d8)) (leaf 0x1622a453889)) (.fork (leaf 0xa213c26811) (leaf 0x1fe3dc798e7))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xf61d439863) (leaf 0xe35bf24e)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x17e2f45d83b)) (.fork (leaf 0xfa1742a84d) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x116a2b)) (.fork (leaf 0x15e27c4788b) (leaf 0x114e2226a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x14d86a)) (leaf 0x1822c4578ad)) (.fork (leaf 0xbe1642b817) (leaf 0xea1541a815))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ee35c4b857)) (.fork (leaf 0xf61cc3585b) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ae324638c3)) (.fork (leaf 0x1d61b435863) (leaf 0xc758730c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13165b27a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x156ea6290)) (leaf 0x1da2f4568a5)) (.fork (leaf 0xb215429845) (leaf 0x85))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1e635c698c3)) (.fork (leaf 0xf21dc39867) (leaf 0x12b826)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xe619c31823) (leaf 0x11b806))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12263d272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x153876)) (leaf 0x10d1b3)) (.fork (leaf 0x1b21e42c857) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1b634c4d85b)) (.fork (leaf 0x14624c41803) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1d63346588b)) (.fork (leaf 0xe21bc2782f) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x340380600a113826048020) (leaf 0x13be704de)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨(up h 40 [39, 38, 8] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 47 5 (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩,⟨(up h 42 [41, 44, 34] (by decide)),(forced h 1 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(pinD h 58 0 (by decide))⟩,(bitC h 24 1 0 (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x14d693524)) (leaf 0x1762bc558a3)) (.fork (leaf 0xe615c2a853) (leaf 0x2023f4768bd))) (.fork (.fork (leaf 0x760d419823) (leaf 0x3a03c0700d119c33064050)) (.fork (leaf 0x1e61cc29833) (leaf 0xe7dc838e)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1be17c2b84f) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1a228448889) (leaf 0x11a62d26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1706d929e)) (leaf 0x1762d4598a3)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x1021fc2f83f) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1d232463889)) (.fork (leaf 0x1d61ec3584b) (leaf 0xcf597242))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1de3ac738af)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13766727e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x14b866)) (leaf 0x15e2ac5382f)) (.fork (leaf 0xea15422815) (leaf 0x12620c09803))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1021e434859) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1ce1bc33827) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1d239464869)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x12964b276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x188f0a2ac)) (leaf 0x16e2cc53837)) (.fork (leaf 0xb614c2581b) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x1962ac45883) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1ba3346284d)) (.fork (leaf 0x10116f) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x141e7c4f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(prev h 44 7 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨(up h 41 [42, 43, 57] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(low h 104 [103, 102, 100, 112, 120, 40] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(inc h 54 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩,⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(inc h 61 7 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x145e84506)) (leaf 0x1ce2bc538a3)) (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1f23dc798e7))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1de37c6784f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12789e)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x2bf)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x1ba1742d81d) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1be35c6789f)) (.fork (leaf 0x19e2444788b) (leaf 0x113e2026a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1656c3298)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0xb215c29847) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1be35c63857)) (.fork (leaf 0xfe1ec3983b) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ca354648c5)) (.fork (leaf 0xf61bc3686b) (leaf 0x11f88e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x12f65727a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1546a128e)) (leaf 0x17a2c45688d)) (.fork (leaf 0xe615c29813) (leaf 0x2023c470881))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1b635c698c3)) (.fork (leaf 0xea1cc2a835) (leaf 0xeddd4254)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1822fc5d89f)) (.fork (leaf 0xe61ac33863) (leaf 0xb5563234))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1ee39c53867)) (.fork (leaf 0x16a2644a893) (leaf 0x139842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x152874)) (leaf 0x1e62ec59893)) (.fork (leaf 0x1b21842c857) (leaf 0x1722d41c835))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1be36c6985b)) (.fork (leaf 0x20220430841) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1b6334658c3)) (.fork (leaf 0x1da1b42682d) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x2023c4748b1)) (.fork (leaf 0x1c22844f891) (leaf 0x13ae6e4da)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(prev h 42 6 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 14 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(start h 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(inc h 51 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(inc h 46 7 (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩,⟨(up h 41 [43, 57, 9] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x14c691520)) (leaf 0x1762b45588b)) (.fork (leaf 0x1a21c42884d) (leaf 0x2023e4748d9))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1a233c64851)) (.fork (leaf 0x1e61ec39853) (leaf 0xe6dc638a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xbe16c2b81f) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1a224447889) (leaf 0x118e2a26c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x14f86e)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0x1ae17c2b817) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1b235464859)) (.fork (leaf 0x1021fc3d86f) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1131c7)) (.fork (leaf 0xd618c2582b) (leaf 0xcd593242))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1e23bc758af)) (.fork (leaf 0x1be27c4b88f) (leaf 0x13f8ce)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x15e6b5294)) (leaf 0x1622bc4782f)) (.fork (leaf 0xea1642a815) (leaf 0x640a813024043084))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1ba35462855)) (.fork (leaf 0x1ee1dc33857) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x2023045e8b9)) (.fork (leaf 0x1ce1dc33863) (leaf 0x11d80a))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13b846))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x185703604)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1b617c2d84b) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x15623c45883) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1da374688cd)) (.fork (leaf 0xfe1bc2782f) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x140e7a284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(prev h 44 5 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨(up h 40 [38, 56, 104] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 43 [47, 11, 107] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(bitC h 34 1 3 (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 49 6 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨(up h 42 [44, 58, 10] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(prev h 60 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x148e8a512)) (leaf 0x1d22c454889)) (.fork (leaf 0xc214427811) (leaf 0x1ee3cc738b7))) (.fork (.fork (leaf 0x820c416811) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1e61d439853) (leaf 0xe45c124e)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x1ba1742a81d) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023846e8a1)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13683c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x168eca592)) (leaf 0x1822c4578a9)) (.fork (leaf 0xee1642b817) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1f23646b8d5)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ce35c648c7)) (.fork (leaf 0xde1ac3184b) (leaf 0x120890))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13365f4bc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x159eac292)) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0x1aa15429845) (leaf 0x4f01e))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1b2354698c5)) (.fork (leaf 0xfe1dc39867) (leaf 0xf15db256)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x101163) (leaf 0xb956b236))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1e23a4738e5)) (.fork (leaf 0x115195) (leaf 0x13a8c4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x154878)) (leaf 0x16a2cc52835)) (.fork (leaf 0xf21642a819) (leaf 0xda1ac2684b))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x15224444809) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1b633c6588b)) (.fork (leaf 0x1de1bc35867) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1ee3cc69873)) (.fork (leaf 0x15629451883) (leaf 0x13de74282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(prev h 43 5 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨(up h 40 [39, 48, 8] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(prev h 52 6 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(inc h 48 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(up h 42 [41, 34, 106] (by decide)),(filled h 14 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(bitC h 48 0 0 (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x14fe9828c)) (leaf 0x1762bc5582b)) (.fork (leaf 0xe616c2a853) (leaf 0x2023fc6f8bf))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe9dcc252)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1be17c2781f) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1de3a4738a7)) (.fork (leaf 0x13625449883) (leaf 0x11c63126e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1736df2a0)) (leaf 0x1e62d4598a3)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1be3746d89b)) (.fork (leaf 0x2022043f861) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1b234464889)) (.fork (leaf 0xe21b43584d) (leaf 0xd159b244))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13866927e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x161ebc296)) (leaf 0x17e2bc5382f)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfa1ec3986b) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1a631c61883)) (.fork (leaf 0xe21a433829) (leaf 0x11e88c))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1da3ac6586b)) (.fork (leaf 0x13225c4a889) (leaf 0x13c8c8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x18c7112ae)) (leaf 0x1ee2dc4b837)) (.fork (leaf 0x1b616c2581b) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1c237c6d89f)) (.fork (leaf 0x19a2b44688b) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1da3344684d)) (.fork (leaf 0x108a0f) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x10f1a5) (leaf 0x142e7e4fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 45 5 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨(up h 41 [42, 45, 57] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(inc h 55 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(inc h 50 6 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(inc h 62 7 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x145683504)) (leaf 0x1ce2dc548a7)) (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1ea3946a8b5))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1be33c6384f)) (.fork (leaf 0x1021c436851) (leaf 0xe0dba24c)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x2bb)) (leaf 0x1722dc5a839)) (.fork (leaf 0xfa1742d84d) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x13e2444788b) (leaf 0x1358ba))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1646c1298)) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1b235c4b857)) (.fork (leaf 0xfe1ec3986b) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ca31461845)) (.fork (leaf 0x102169) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1722844c889) (leaf 0x13d84a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x15369f28e)) (leaf 0x1da2b45582d)) (.fork (leaf 0xb615c29813) (leaf 0x2023e470881))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e6354698c3)) (.fork (leaf 0xfa1d439855) (leaf 0xecdd2254)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1141bd)) (.fork (leaf 0x10218428821) (leaf 0xb4561234))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1a62cc49883) (leaf 0x11f637270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1776e72a2)) (leaf 0x1e62dc59893)) (.fork (leaf 0xc21642b849) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x2022043c841) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1d633c668cb)) (.fork (leaf 0xe21b42682d) (leaf 0x123896))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x114a27)) (.fork (leaf 0x14227c4c821) (leaf 0x13a66d4d8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(prev h 42 5 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(start h 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(inc h 51 4 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(inc h 46 5 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩,⟨(up h 41 [43, 45, 9] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(bitC h 29 1 3 (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(inc h 56 7 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x14be9028a)) (leaf 0x1762b4558a3)) (.fork (leaf 0x1a21842884d) (leaf 0x2023e47b8e9))) (.fork (.fork (leaf 0x102131) (leaf 0x1a233c66851)) (.fork (leaf 0x1e61ec39863) (leaf 0xe65c5388)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xbe16c2b84f) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x14224447889) (leaf 0x11862926c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x16c6d129c)) (leaf 0x1622bc48831)) (.fork (leaf 0x1ae1dc2b853) (leaf 0xf616c1d81b))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1c23646a899)) (.fork (leaf 0x1021f43a86d) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ce33c63847)) (.fork (leaf 0x1d61bc3582b) (leaf 0x121812))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1e23bc758e7)) (.fork (leaf 0x17e27c4d81f) (leaf 0x134e624c2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x15deb4294)) (leaf 0x1de2fc588af)) (.fork (leaf 0xb215422815) (leaf 0x610a212422843084))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1ea3646a895)) (.fork (leaf 0xfe1dc2b837) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x118a2f)) (.fork (leaf 0xde19c31827) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1d239c64869)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x126e46274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b11b) (leaf 0x184f022aa)) (leaf 0x17a2d44a835)) (.fork (leaf 0x1b617c2d853) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1c23746d8cd)) (.fork (leaf 0x13623445883) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1da3346584d)) (.fork (leaf 0xde19c2782f) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x142854)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(inc h 44 4 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨(up h 40 [38, 48, 104] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩⟩,⟨⟨(bitC h 23 0 0 (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(inc h 53 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 43 [41, 59, 107] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 49 5 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 12 0 5 (by decide)),(inc h 60 6 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x148689510)) (leaf 0x1622a452889)) (.fork (leaf 0xc214427849) (leaf 0x1fe3dc798b7))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1e61ec3a873) (leaf 0xe3dc024e)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x17a2ec5583b)) (.fork (leaf 0x1ba1742a84d) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x2023846f8d9)) (.fork (leaf 0x13e23c4580f) (leaf 0x11562326a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1686c9590)) (leaf 0x1e22c4578ad)) (.fork (leaf 0xb215c23817) (leaf 0xbe15c0f817))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf61cc2d83b) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1d61ec3686b) (leaf 0xc8589310))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1b627c4d81b) (leaf 0x132e5e27c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x157ea8290)) (leaf 0x1da2f45688d)) (.fork (leaf 0xea15429845) (leaf 0x87))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1e636c698c3)) (.fork (leaf 0xf21dc39837) (leaf 0xf05d9256)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xe61ac31823) (leaf 0xb8569236))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x12363f272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x17def42a6)) (leaf 0x17a2d459835)) (.fork (leaf 0xc21642a819) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x18628c41803) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1d633c658c3)) (.fork (leaf 0xde1ac3384f) (leaf 0x124898))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1101a1) (leaf 0x1418d2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(prev h 43 4 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨(up h 40 [39, 36, 48] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(prev h 52 5 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 47 7 (by decide))⟩,(up h 86 [94, 70, 118] (by decide))⟩,⟨(up h 42 [41, 34, 58] (by decide)),(forced h 2 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(inc h 58 6 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1468dc)) (leaf 0x1762bc5588b)) (.fork (leaf 0x1a615c2a853) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1298a2)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1be17c2b81f) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x340580a012223846010) (leaf 0x11b62f26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1508f0)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xda1ac1682b))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1181d9)) (.fork (leaf 0x2022043f87d) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1b232462889)) (.fork (leaf 0x1d61ac2582b) (leaf 0x122894))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1fe3bc758af)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x137e6827e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1616bb296)) (leaf 0x15e2ac4782f)) (.fork (leaf 0x1aa15422815) (leaf 0x18620c21803))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1021e42c839) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1a631461883)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1de3b4758cb)) (.fork (leaf 0x110197) (leaf 0x12a64d276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1578fe)) (leaf 0x1ee2dc59837)) (.fork (leaf 0x1b616c2981b) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x15a2444688b) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1da3746688d)) (.fork (leaf 0x10616f) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x14267d4f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨(up h 41 [42, 43, 105] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(bitC h 43 1 5 (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(inc h 50 5 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x146685508)) (leaf 0x1ce2dc578a7)) (.fork (leaf 0xc21442784d) (leaf 0x1f23dc738d7))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1de33c4784f)) (.fork (leaf 0xee1d439863) (leaf 0xe2dbe24e)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1722d44c839)) (.fork (leaf 0xc21742a81d) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1fe37c6789f)) (.fork (leaf 0x19e27c4888f) (leaf 0x11462126a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x165ec4298)) (leaf 0x3b85f0b015e2a85308e)) (.fork (leaf 0x1ae1642b853) (leaf 0x7a0d40e815))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ee37c6b857)) (.fork (leaf 0xfe1ec3583b) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ca35462845)) (.fork (leaf 0xda1ac3184b) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1b627c4d893) (leaf 0x13065927a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1488e0)) (leaf 0x1da2c45682d)) (.fork (leaf 0xe616c29843) (leaf 0x20238460881))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1b635c69893)) (.fork (leaf 0xf21d42a835) (leaf 0xee5d53a8)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1822fc5789f)) (.fork (leaf 0xd619c31823) (leaf 0xb6565234))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1aa2d44a893) (leaf 0x12163b272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x17a6ed2a4)) (leaf 0x3643c85b0b416628849032)) (.fork (leaf 0x1b21642b849) (leaf 0x20230440841))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1b634c6589b)) (.fork (leaf 0x14622c41803) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1d636c668cb)) (.fork (leaf 0xe21bc3584f) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1822844f821) (leaf 0x13b66f4dc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(prev h 42 7 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨(up h 40 [39, 38, 48] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(inc h 51 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨(up h 43 [44, 41, 107] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨(up h 41 [45, 33, 57] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(inc h 57 6 (by decide))⟩,(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x14ce92522)) (leaf 0x1762b45582b)) (.fork (leaf 0xb615c2a853) (leaf 0x10ea1b))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1e234467851)) (.fork (leaf 0x1e61cc31853) (leaf 0xe75c738c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xfe17c2b84f) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1a224446889) (leaf 0x13783e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x16f6d729e)) (leaf 0x16e2d459893)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1f23646a859)) (.fork (leaf 0x1021fc3d83f) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1a232463889)) (.fork (leaf 0x1d61ac3182b) (leaf 0xce595242))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1be27c4b81f) (leaf 0x136e6627e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x15eeb6294)) (leaf 0x17e2bc558a7)) (.fork (leaf 0x1aa1642a815) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ea3746a855)) (.fork (leaf 0x106a0b) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x2023045e8a1)) (.fork (leaf 0x1ce1dc37867) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x128649276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1568fc)) (leaf 0x17e2e45b897)) (.fork (leaf 0x1b617c2d81b) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x15626c45883) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ba3446684d)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ca29451825) (leaf 0x14167b4f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(prev h 44 6 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨(up h 41 [42, 43, 45] (by decide)),(conC h 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(inc h 54 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 49 7 (by decide))⟩,(up h 87 [85, 83, 95] (by decide))⟩,⟨(up h 42 [44, 10, 106] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 82 [81, 114, 18] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x14968b514)) (leaf 0x15e2b4558a3)) (.fork (leaf 0xc214426849) (leaf 0x1fe3dc738d7))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1a233c668c9)) (.fork (leaf 0x1e61ec3b873) (leaf 0x128820)))) (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x1762cc5583b)) (.fork (leaf 0xc217c2d857) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1da3a4728c5)) (.fork (leaf 0x19e2bc4780f) (leaf 0x116e2626c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1696cb594)) (leaf 0x1622bc54831)) (.fork (leaf 0xbe15c29817) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1b235c6a859)) (.fork (leaf 0x102a03) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ce33c638c3)) (.fork (leaf 0xf61bc3584b) (leaf 0xca58d240))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1e23b4728ad)) (.fork (leaf 0x14227c4d897) (leaf 0x133e604be)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x15aeae292)) (leaf 0x17e2c4578ab)) (.fork (leaf 0x1aa15429815) (leaf 0x6704e))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1aa34c62895)) (.fork (leaf 0xfe1dc39837) (leaf 0xf25dd256)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x105163) (leaf 0xba56d236))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1d239c728c9)) (.fork (leaf 0x13e2644b893) (leaf 0x125643274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1816fb2a8)) (leaf 0x17a2e45a835)) (.fork (leaf 0x1b61742d853) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x15226444809) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1d633c6584b)) (.fork (leaf 0xfe1bc3582f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1e634c59873)) (.fork (leaf 0x16629c51883) (leaf 0x13e675282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(prev h 43 6 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨(up h 40 [38, 36, 48] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(prev h 52 7 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(inc h 48 6 (by decide))⟩,(up h 87 [88, 85, 95] (by decide))⟩,⟨(up h 42 [41, 10, 106] (by decide)),(filled h 38 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(bitC h 48 0 2 (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(inc h 59 6 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x150e9a28c)) (leaf 0x1d62bc5582b)) (.fork (leaf 0xe615429843) (leaf 0x2023fc70881))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1b6354698c3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xeadce252)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1021842f859) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x16625c49883) (leaf 0x1388c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x151872)) (leaf 0x1762dc598a3)) (.fork (leaf 0xb215c2a849) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1ba36c698cb)) (.fork (leaf 0x2022043e871) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1d236464889)) (.fork (leaf 0xfa1b43584d) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1de39c678af)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x140850)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1626bd296)) (leaf 0x1de2fc5782f)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x19222424809))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1be3646b897)) (.fork (leaf 0xfa1ec3983b) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ca324628c3)) (.fork (leaf 0xf21a433849) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1722644b889) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x2b3)) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x3183305609c1202344200c) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x19e32c6384f)) (.fork (leaf 0x1021c437869) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1161a5) (leaf 0x144681286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 45 7 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨(up h 41 [42, 33, 57] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 64 [62, 56, 128] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(inc h 50 7 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(start h 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 70 [72, 66, 78, 86, 102, 6] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2b946374429953a0bf21d1c3a305a1109e40587e2884322346838886883b04dc09c82ee8837332c475441998122fec31e44178cca18d2205c98b07fb2d7c59743f9947228f417643f58c6a0fc6225844905a10fbe14c8cb1052909866308a7304c229da1f6cc5907d61454168835b07910fae62c8515010603f21f4c441087e0b421f3c52d0a7628dc56e43e3881a104c17743dda1fa443219cc3391ead0f6e19c8f5487af0ce47a943c186723d421dfc3391e9d046608c8e6c8777046473543b9823239a21dac1191ccd0ece08c8e6486670ccc72f43af866639721d6c3331cb50ea61998e58874f0ccc72b4335866a39021d2c3351c7d0e8619a8e3c872b0cd471d4393866a38e21c8c34d1bbd0e3e1a68ddc871b0d346ed438b869a37621c4c18d1b790d1e1a38dac870f0d1c6d543498692367a1a8c3491b390cee6c78351067636021c2c3511af90e0e62987f68703314c3ab437f98a61c021becd2f15b90dee60c8367934a2d3a1b2cc5b014a14c409443638f2a24c21b0c5e306b32014445435398be175c1bc83fe869f1f243e58c6e86970c2c3a78a430e910d160968c5a86873dac7b6833d934e0dec62f43399e9600047a6433798b604a4014812e866b38d41878e368667394c4088e54835b390c6568e44831f39bc0d68e708233398418b8e62821738240858e0a8017002c70d8e091c16063c005833f069a386c08c8dcf1bbe37c40058e1d1bf2380a0c7cde3194a379208cce0b1c12371464c8dc680170d4c08c834d1bc20cfc6e9834b1b860d1c6d9818f066a0cdc19c833d0666002c88591091a85002e0058d5086670ccc6af433d868635a219cc33d1aed0cde19c8d86866b0cd46cb418f868a369208cc34d067e06341a383491bea37dc6f18de51bbe373c6e88dc51b8e36fc6d68d9f02320cec19b8d7f1b0235ec6b7818f1ad904666c78d891b1604641a743539bf2381a1a8c3511ad60c146b64351866e35ba1a7c7a318b50d366ea83151bad0cfe0c6834b1b8106361a6834f067e0cec19b8d911b26362c6bf8d811af635bc0c68d6c869f0d246d0434d868e36ba1a5c34b06920d146d1434b868e36c21a4cd990006366a1a3cda7061636a21a2c335067e365219ac339066a361219cc33d067235d219ec343067a359a1a1c343068a44248838d40868b002c6a743438666357219fc3350676360a19ac339066a35ca19cc33d0672359219ec33d067e441c8828d3e867f002c6a6433d8666356a19dc335066e35c219ac339066a358a19cc339067644148818d3c8677002c6a543398666356219bc3351ac20cdc19c910121fe34e219cc00b1a8d0cde1998d54866b0cd419b9103220234ea19bc00b1a910cd66ab833398aa354a005cc511a8900260048cf300150cc60048cf100150cbe0048cef00150cae0048ced00150c9e0048ce90015001e0048ccf001500160028c7f000d0c5e0028c7d000d0c560028c7b000d000e0028c79000d00060008c7700050c3e0008c7500050c2e0008c7300050c160008c7100050bf662b8c5318d50bbe62a8c5118d10bb66298c5718cd0b466288c5518c90b0e0058c4f00110b060058c4b00110aa60058c4700110a460058c4300110a360058c4100110a260058c3f00110a1e61c800a850b30d400542839636002a140c9bf000d09a64de800684cb26e40034261936e001a12fc9b3000d09764d8800684b326bc0034257935a001a12ac9790005094e4b7800a84a325b4005424f9036001a121c819000d084e40b80068423204c003420f8fbe000a106c7dd000507e63ed800283e71e2400341ed8f0e001a0f3c785000d07863c1800683a31e0400341cd8efe001a0e1c77d000d07063bd800683771d1c00141b98e7e000a0d9c73d0005068e39d8002832f1ce400141958e62001a0c9c729000d06463938006831f1b9c001418d8dca000a0c5c0070dc600120c4c0070dc200120c3c0070dbe00120c2c0070dba00120c1c0070db600120b8c0070db200120b0c0030dae00020afc0030daa00020aec0030da600020adc0030da200020acc0030d9e00020a3c0030d9a00020a2c0090d92002a0a1c0090d8e002a0a0c0090d8a002a090c0090d86002a08fc6b100110476355800882371a9c00441178cee0022089c675001104463388008821b181c00441038c060022073c601001103962fe800881c7151400440e18a82002206fc393000903761c8800481b70e3c00240d7871a0012069c38b0009033e1c3800481970d4c00040c586a2000205dc34d000102e61a48000816f0d1c00040b5867a0022059c335001102c61998008815f065c00240ad83260012055c18f000902a60c68004812b062c00240938312001203fc187000901e60b0800080ef057c000407582ba0002038c15b000101be0ac800080db02ec002406b81720012034c0b70009019e05a800480cb02cc002406381620012030c0af0009017e056800480bb02ac002405b81520012028c0710009012e0378004808f01b4002404580d60012016c065000900ae031800480530184002402780be0012012c02d0001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1b0e53a8c6086ab00041aa46c1814e315c3b8454994ee31820b1c30f02c511fe23f8c60890312046304485890a3182193c3270a91120e2418c608d7f0c2c03d40fb81f63162082c10518b103f607e8c5881ff03fc62c46bd860a00ba1cbc005072d066618b819880e7000c03946bb861e1f8a1a0c007068110062008c5e8d730cc461b44098812317a1ffc3ff18bd1ade0048c3c825704ac62d41298252316a35ac7bb18b51ace18587488d631efc62d46af8f6a316a356c7b718b50e863dc8c5a871b002435a434987420e347148e2b1c42387c6fc8c59027e316c7048e0f1bfa0d24344cde30f2e37921c6c38d1c121a2462c8df91bfa0d246f180c71bc91aae11486a7863a0baa27dd01109f6404a1d8c3b1076e0b42352cd2b15b91a8675088991d4504be0978c5a8d3b22441ac469b8842084444a82fc8d332a9c5568c6e8d232ecc347cb8b1a59181e3038d8c871b0e3470945fb8bf64342346c5fb219d1a261c68e148bef17dc6dc45ef8bde3722342cba717151a0e01e805107951a060528329051d19f62f285d118d919e68558bb5215919de7df84151f8119d677889071de519ce8088a9f202519c61e480d7079519be453822105fa0014177466b9e620c8479746679dfa3bfc7788ef31dca333476e46519f7e289c7e0464f955231ba319cc5901fa327407d462f87a2320c1e6462d97321732314c42b15b9188e54d8a9718dd040662c810519060402310c669051d184614e82968c1f06ac17982e68c1b17840d085b88c170bdc170424985ee0b84125824905a118263b787b4880b203c441438f83560b821c4cbb308a10d360b78518867f05bc18181d4866b1c6c38e8333880a317a0d6c84110860bb20c6c83d106a0bb208cca43147e0bb2085c4c1097a31b2084cae915da115c2a0400b835a182408c8333068e394419a838f0712002c0c6833f069a38c470f8e331bc637e40848de31c3e36d40748c58821336f46e8810b1bca378c7108e1f1b8a371c084879f18b5042e6ef8dcd1bba37cc701810b1c2d0e261c48ded1bf238021c7cdf9071e380c70c800b1c6518260c78e7a835b3a347458609035a39f2304c3471c9a0ebc1dd83a5831e39e21a3c3a50c120e3470c8347071e3812304ce2f071a384c7048e0b1c5a38846548e1e871b0d1c6fc8e0086930cec6f4434786760e246f7433b871a182430583470692181c19d460b8bee36ea304c5ef1b95181e3038c5b1b161c746c446079b1201646c546059e7a001c79f46039ef200147bd46019f0e27922ffc5ff18b6410c29b90408bff410425390428bfb42842e590a28bf7433432690ca8bf343b419890ee872343d400490f6871f0e246f983910bde0cfc6e74389871e17e42fb83888bf317bc6e645f79b6a31640478db68bdf37140538dc68bdb3ee47e68fcf1f7e3f047d98cdf1f51178e630843106b612122efc37307620d522edc98b14f5175640288888b9b2e2c69845c19022029c47c828e8b7b1144176457da10615f484245b79662348459945b394e23182216c22318d908464418211110d108e216842305dd16c64ae8809110516b614b828f013a0bbc15582a718d916ae334853d0b5314ec2d0c09d05dd14f60bc853c8b3f404480984c5155e31822cdc22103a5166662d87950b2f25543da40d3895e034c25a45958356170c0eb458596c616122c8c5bb0b7e31b22c7cc9304e915fe0b6820303b515e614f816d04ed15d620e82ef0076041a2b8c17f051d15b6116807a8acf275c4ee82ec8abf032406682d08ab7155c2aa82d08a8f317c20284091912129c62d454597ea14fa089c005022e044c1cb454398c229dc6908a788387316c3dc81c30f6915061f183ca8a7f29cc630453d853e0a5a29dc28f052a025429ac2a105dd14ce04680fc8a5b420c5b190848a5710a4258852995562ac417e452587c6101a28fcc6105fa1d342148a788a372284637451984e2323c13a450f864614360ce84468a17213c0ec8cb503a5016602c871f18bd0dc61b884cf0961119e33284668a0f024c177445d94b21172281d0d30cda4352280c88b19ea222227dcaa315420bf2201c40318bd13ae58384ea89f33a9c75e44f79de20a9477941318262316a27aca7b18c113ce0d9820d05d913c62f3840489df209c276c7eb0fc513ae4b18c3c86c317841b044e9838207843dd44e7a16a0cac85b44e5998e0b8222fc1d108bd131680884c52025138e841908516ce2da417e41338266316a270c4330c7504b662d8c950259137e7f18ff889bb4134193904e895b435c25644db8a9618d226bcce30c790cbe19790e0895b0cbc86f44a996ba2d6c63744a7962214cc62f449d9826302c637449b8c7e331431a44998f7633d43de44979826256c61e4495905a2e2a249c7f105f91246325847b845e18ea23ac8b30fc511c6325863a88db20844a48893111511ae449889718dd119e1178640865f436c19790dc88cb232c46482ec88c7231c46282ec88c320b45c5445f85020bf222eca5705d9116e62f840719aa100a203c40718bd1166197867888af0e7c1cc82d0812302443aa8c6087470eac1d144558bb2176c441445385ea08dc17244519016220a227c22905d1111e1748cc905c5110e26184bf05dd10f640f842688771a5412481bd05bd10e63318634885f2bdc57f8c6e88532a64214442b95d6) (ReplayFast.packedGroup 6 0xf223e5c293195e0a523b8c2410ee11f2649b882112611f06338877303ad043e053810f0d5d1efe332849a82af055c0aa8c6c8f7b199424847bb97ea1934117863a8f7307cc2a147b7977e10123dac29f02ee0a623d9c83710660bb23d7c1a705a11eae05380a50d5d1ea618d82ea82fb05a40be81628f4705a40cd81628f430a843cfc09d052513b641384ec8eaf31844c687568f3b1fcc17e478b966609945964789926e20b4498477181a21dc23c3cb5f16c20bf23c2c75f0dbd1e0e1038781807a076214cc29719360a62299cc59060614ca3bfc35b06a91df61bb83548ef7080c10384428ef305ec0b147778aa61544168477583a632cc0ea47738406081c177477186360bdc0ce82ea8adb028c040856c8c5b20b43164767860605a40ea47658f1a1aca28bcaed0a2e31823aecaed15d231642e1803f07951d6e80e901f098a1d668028fe71fe11d5e6308ae90a7d1d5662c8105192203fa3a8d06520f10f5e82d903907ad1d2680a90268e073fb480347019fda400237fcfc51fb51bf67cc8fae8c0b3e647da46018c0a180237dcef71e151be677b8f108def1ba477046f39d9a3b82378cecd1dcd0ece1d98ebc831f063c74c46ef9d023a621dfc18f1d250eb67408e9287170d0c380901686870d0c37f900286870d0c37e8fee86870d0c37d8fdc86870d0c37c8fc686870d0c37b8fb086870d0c1c583ad077e3d821a1c3431f350e2e376838b0de63c8a376c6ed0de23c32376c6eb0dde3be2375c6e90dda3b8a374c6e90dd63b3a374c3b30dd23afa1d9c3a707663aa21d3c18f074e3a520c7c393031e3a0a017c00f001a0c140298457005d01ee18580c9010608fc03d466f913e0864337447590660c3c40587ed08e913be18788c909dd1a8e58987028d3f2c4c3ad45fd978e1ff22fdcc310fad17e661887768beb30c451a45878d4617d21c2c69f0b0d089e34f822686770cec70783850bfa389a1c9c33b072617e470844e789ce17ea382c7050bf51c2627387088e8f1c143844745a10242423a1d07f21211d06840908e8e7f41fc847473da0c241c239dd06120dd1ce681885ee8e6f403c8114735a01a408a399d00f20411cc680690208e5f3f8c7fd472d9fca3fea395cfbb1fa11ca67de8fd08e4f3ef47e9472587823e92301c6031f490ce678b83388e473c6419c46f59e321bd2390ceef1e011c7e7768f008e2f3bbc78147159d8a3b62388cec71db5002e0058eb48e1f002c759433b8e1e0cec6f5470f9bce37fa1c8d0e507210eee8718390875f439487443a5a1c643a21a3c3471d390e1e1a38e9a80170d1c0058e9e86930e1c74243478e1e0e941dd83af06920d1c727470f870e3a22385c3871d0d0e468738390865f436419745fba19217ea384d0c70bf51a36862868c8e0f430c34644e7a13e139a382d09d09cd181e84d86068bff426430345f7a12a17da2f7d03f0bdd0f6e81e83da89bb40ec26e85ff208d137626e90528e033ffc37fcfeb0dfb3f6437dcfc30df33eb437bc3431f2d0f067b383c08c073da41e043b99eca0ee21dacf63076918067af83ac86870efc30086031eba0d0c7b746038c063df2300c6011f150ce679583388deb3cb419c43a99e520ea2335cf2707510e5679283948c0b3c841c543bf8de60efc3028f1f0cd63cca302c6051e811bce78486f19dea1bbe76f86ed9d961bae75d86e99d4a0ece74883a7831e39fa1c9ce250709063e2fe818f07660e9c7238e230725063e0c78e728bfb38342fccde71bf50d466bd835087bb35e41a8439187ba0e442fc90f287230e4487d43dd87ba17f42fc90f08bfb0e4487c44e789ce42cc2fe90a889cf139c85e46078c0e42c42fe90a68c0f139c85d45f78bee42bc2fe90a48bef139c85c45ef8bde17fc82545ef89ba415a1edc3db0bfe41221edc4dd20a90f5e1eb85ff20890f5e26e905087830f041eb83431eed0f5e3018f84878318047c943b987720f041a18f748783180c7c143b98c023e421dac3b507720d0c7b943b98c063e021dac6011f1d0eb61d683b506863dc21dac6031efd0eb63008f8c86730ce41d6866b1e750eb63028f4887530f6c1d4866b1e710ea63028f46872b0f5c1ca866b1e6d0e563028f4487170f041c5866b1e690e2e3028f42870f0e1c1dc83491c960eb21c3c18f1ced0e161c283b507520e547244385831e39d21a8c38b0bde17dc1c38351070a181a373c7ed11761aea29bd037206a14dc81a8517206d14de5768c60894f129c29b8c5a8dcb000c453834f0e1a1cda0e3c1c7039202b42a0451b95362a5c28d842887eb19841fa46e38cca0fd2327d0112026167c32746e18356182a36fc30b0e9a1d2236ec30b0ea21d222edcc61154a176a2eac8910ba91b6e185808100f51b662e68b8b0bd2317a2efc0010bbd027e18580bf013e01ea2c7c29f02da163c2bc459b807a166a36bc35b18c2263c5fa8a7489db0c3c27646d58616028c03d456d861615b2369c009187913ae00484ea892f002424b46d18ade15cc147444d889a105a367c2f5089d109e1878426887b0c3c21e46cd913e08647108e1f0f8e19bc0a68c588d971e6445a834a8d93019c02d84b28d8f017403584b28d530b8465c82e483b3075c65581d88c7f18fc6648638825b04b409844e989d2316a05ec315017911f623e8c6086570cac5e6433186621aa2362ca7918c1))) (q (q (ReplayFast.packedGroup 6 0x27b641a8bb3171527ae17689e0900f31646fc80c71bca201a1b3cbb106cd27a60d281a905a1279e06f82ee93bf09bc032827493bb3b9477d48eb98b237e440343bfa0f60efa2f6c5ed11d51b4e4b186d28a6b0a7c29a49d798b200fc18180fa91232244401888a93a72eac5db862293a3292c52782ec8eab293c3b686b2887f10fc1ad839910e5045662c80c3022a1d521d5c1bf001a0eac01a89c685bf0b9c64f82de939b1e1c5aa440398be0ccc66984028933126462d49c9863a0a8c32c80a50529271e168855f0d79160e2c18c6c8ae319a42b849c382d2077a486cef1121a3bca4e0c2f703ad26fe1e68cd10795087e2698458808b011402580fa8437086c10f8c6c937b028435f49bb8a2231b24dcc6710d060bba4dbc92720d526d60d3899893673344240412b8f361e6417641298252327409549b1983a2fb24d7c4b519a612ca0b5c16b165d26b66308485192211fa4d5cb571a0e2d424d4c04d0259269e5fa89949343029462d499d98c220ec36f408f811e31624ccc5c313110df656e837d0a8d265e45b8bfb17d926565978d031669264e4618c1b17d926465588787131f000c26782ee931300fc0ea4541873a15024c3c0db01be18ba4c1cbf717d9260614b8c95052525fe0b4830304dd25f628a87d492f7278c4f0846492eb0c844a8897492f3145423e497788ba2fb24bac0a5051d24ee60c8bec8f2f24dc49d81d6866f25bc19b80d305dd031e063879718b525ce7d48c5f1f923f2c3288f950df925c601f85c707911f863c787e092df316c09b809b025d25b607e806301fd218e4a7886292d7090420b49699d423a8c10c822105dd259e29880a5095d25960ea80a903ad256613780ab04e5251e1ae83d092871c6c1d0413b827604f4636416782ce05d40b1437788620ddc3bf492b92aa1f2242dc321063a1ad2403c33b125604fc70447398c9611f21dfd08b0bfe1c1a1c9c31705f90d261a88c590d123a3c1a48e9710b637e47558ead1d423a8c1d686cd07250ece1a88e8f18b2216c6fc83bf09f2235c1d946798cf2201a382c6790e0914de29b873887af416429b83d68bef19e42fb44dd8a6e1372385c3510e15180640c8600876b20641da43b990320ee2392c8190e490e1e1a88386927f0d441a4418f80860d440c7434786a20d1a37bc35100861bda375c35100861baa1a1c04310320d441a1492f80860d441df46ed86a2010c376492d86a2010c1d943a786a2010c1d3492b86a2010c1c9433b86a2010c19d46e986a2010c3748ee68e2b002c38a471180161c423a3c6790e8d139e33c84e68e1319e438446078cf2181a2ffc6790bfd1cf682c873c8e77416439d43db8a6e0f6a2f7c537206617ba494d05920b9249e82c905e820b316409c8039020924960bf8162836b0c7436741b1836206d4168491f85ce329c174491d837a06fc168491989ee3bf2487cb91172a31ba486c90f121a0bf248bcc5b0a6204bc1a280a100a60b42489c2f703560752488c955107224c2466c6c31a3a152237ac4c901b60bba268c8cd0fad132626484d118d9180e209803b079d0ea640c853720b219e476e84f70de63bec37c8f1507521bd41dc86031f421cac7db84df1f9a1cc47f087391fea1cec804873f203a1d1c816832f07b6239c82f84ad20d61c1c83d908b0bfd242e5d98b8a88f7199423d490982de1fd413b49078f0e2cca482c1b712070c6c17348ff93160bf2172c31d01860b9247dc3cb11eb103c2088c6c91e70f8c1b7840891e30234047853e91df021c150827691db316401f85150a6523ae62f86771f9923a61978707095a239a354c0d105ea1a5c354470f97ea0f764c28b2c80170d44387800b10a23a3a005c38700150d46721816f1c89010e1ee804306a1239e875839091cb1e3c3b486b291c3030c0d4887c91bf06ac2eb85b88067316406682f7006603f246bc6a11cf9234e401889f111523460d4887a8063012401886bc8a1f030c28744f198be0de427848c78d921b1c08248c5814e1dbc259489398362fb2446c4a7160212e209fce21027e387a12fc25f16a921fe5828c5e8f271e3c3c982ec90fb014c43dc0330d791ab60c981950d5921e635a81910d5d21ce1ba8354812f028c03d407d812e01f212fc25f169d1f163e287c318dd21b62668c6c902f0c6c40b486b91220bf2431c893110d07060f081c10d590cee6fc833a90bb02243b9485b87ba01041a848599f92215e7ce8fb290a71da417648519d42082c751484fa0221354809424f900a2d54127888a9097419c83b4829880a203c41448479d42229c75148459d923b42421d0110a52404a41dc1d103821522418c14f05dd08fe27a81e70a7d08f60a48340846b08f411f82d0846708cc11a82d0905f3a8444f8ea29057203c5d984051053064c44548278e36316a048c09101f9208e7108e1f103f05340a982ee903b1aec176481ba012407203ec07d0d7d20667ac835f1eb5205e0db82de902b2ecc2024813a0f6422a403c7470bfe0cbc38383a5095a0eea3fecbb70d6d143e17b850e8ff3240c17e47f79da23b923f7c74f0d651fa662d8b0b18b61dbc38d86ae8fcf2cb41218b348fcb0b7c65a82e48fc708dc32586368fc31dac35947df907e182a3eec70d110e06541d047db85e20c4c22347d985e20c4417247d78cca18d21afc98f06be31823eac5c3007e) (ReplayFast.packedGroup 6 0x3b0c388899514e23b0476b87171dd2246439187250e56418c1fe87af1e2a19ac50a8fb71f9a3f84396873111ce29f462c8517007e0f244df835b08d226bc04e83e305ea27a44b248e79fd210cc0dd8fd721823c543358a151f6e3f347f08ff5201240741da873f0e8e0cbc47384ad0e0e17fc845907b136e0f6c812864b141d2e6e3c389aa8f5f236c5c2469190721a4234fcb5f16690e060d787ae84db2e6c12e8b6d0312062c1fe899502de08341c187ff0d3e0e04325826d18b10e062d981b3070110d637d860080f7028c21a807a973722f45c44b9385a2157c1f886d4971f23d42044b8d8b9e042a5c4cbb31442083c12f499596be2652134c4b7193612e212cc25904d226aa5c3c4430866121a3cfc6650f3d0ab677882ad1de52e1676484f71da227725c1c31d03560bdc061869505d5097612e828113551ff658387fc96ef2dcc62d8e0b027e0e9a5bac8eb16e7378c0638de496e33b4c7728af496db095c13289aa89c319942704ad3814a2b4a5b5ca151f6d124633284330c9618e4675849096d3028c2574b67916622d417642b587c60ad447a45b398c216cc69986c296cb318457484f496a3317c1b6852f08111ea60db87a8969b023c04686c296931a5c5274b3d90821aea356cb531a4e2d521c4cc5b0e1a0e2421082ed0ed61ab259dc16f16590e3e1798237071d0e4e2678aab07252cae01c802b03a52c961bc866912cd108e7df84231f812c8e1ca8efb1e1d2c6e03b828e963312bc67084b0889f0bcc2274a358c0a28d248fc229123d0e5649383948c03249c300466b924e19aa391c9270e450ce64938338962f306c52a4b1598c20bbc221835d09050e4e1c982ee962720e44aa888686d30da41aa4b118a2a318242ec09300fe076a242c48509020d7442e4b0f846e0bd439043318c8e0cc2585c695102d2c261f88638911b129c446806113cd26c652689b080c312e403084ae96070bcc3d445ed9f7217b257ec03f1225028611d844b01421b6a57ccff120161cdc29b873f0e8e0cbc47384ad0e0e17fc845907b136e0f6c80e875b15ef19cc7fe48459dfa199c33a8844920b201444d888a902f241464f881694633efc5188fc095eb13dc77d47e98fd22bce4ae8c5a94cf19241984a6594ce299459645658aca41ca578c95d101e23f2577cbf512752b9e407888a95c724d449e8c6e869b2b441a64ae18a2e2ba43ea4adf916e24aa56dc06314012b66043810681f30c7414a8095051d03de07b80f907912b5e3b586ae95ab1c4c5254ad3863a0a3a4fec09913f92b46151829d18d92b3604c812e959722f41a54ac7907e0bcc3904ac5853e05e44c04ac198be10246448332957f22ec45e82ec957b0c844a884529577316417a8ab798b204dc5004ab58a3a26ea559c80d0d752abe07880ef079d2a8e5d9858d17152a86150808714152a7e14c829f0b51249e78e83071e350d1e493834715223a5a1a3c3471d5d2a467508ea3197e3a3a21bcfd71faa10dc5228c60951b1fd44c68b2c8f9b1f1c3e682fc84db0234181826f198209b2013c02b004e0772544cc5905ea25b2543c76f10f10dae1b58354950306bc43e4a7b98b2145401f86328f1b1e343c882ec94f308241028c6c94ef11945f64a7585de14d40458a7380c6019c02d80bc94e339f43778eab1d5a214474783ac89cb2d2c83942e389ca0b8a2a4cc6115da1522530cc210d6d22c660d88b117ee2fb252fc18d1105297638d8a4a8f5308a43d44a5b89ba295e80c901b0ce63ff4380471d85ea157c17040598e3a016462d4a55901e2ecc5a74a53811a09ba528c43714823182527c2f501a20b82525c95d080923fe5fa8787120e269c3f888fe948f42243034a3f84ea324c13b4a398f0e2cd215ccef105723bca51acfc90cee25ca517c9e113c6118a390c2e119460b9a38bc7210e2e3bc47798ee9199a3b72516c6950ab618d2514c2f5144f08dc17549fb84820b9247dc4a7160a12bc1b98c5e8d13316c704868906751cf62c888fa8e77273c4fd45ef8bde1cf21dac5ef0e750e561ca83b4870f0e1c7574927868e3ac239ec9270e790f06493906c87730ee440c83c11f4d28961dc8fa2942b0ee47d048a1898a318442188a51142193a2f4c5e9178a317a45cc183142921ce00a88728fc328dc3a787e08da72edc369487d818221f23efc8390fbd1dc634b87708faf22dc45c87d68b0722d43a7876482fb066c0be443f8aa210fa2bed083210a15f42c148cd919a3182468c0cd11a10e0604783808ddf1c2c3774a23886212ea3aac8af0ea928864f189e105d9287e0738c6c87b740b41ed4a1d8e36220a50dc0550d7928662e48330942f0bb40c68809115a284a439c77710e528563c387f3165d284e3f686ba9423097c17e4a0f8d2e18ea506c99b10560bf2505c237140b0bd413947558e9e1d5206ac0d501b20b42063c0c718b114de29b873a94070e9c49684f910a23a3a099c5c311ea26fa097cc5b025e3224099405b80b6017c1394a0198b2021c0804929a0321376494902909b927fe25485b680cf019c036827280c7018c034827293fb008400c831d0a7521ae44a886a93f727944ec83d111ea317a4fcc8c1117e0bb24fbc021003e208c62c46b998061ae24facfbf19be3f023a4c74907ad27ce522843318c118de31b8ce50c7927c662d8b050d5d27be0ee8c8503b5)) (q (ReplayFast.packedGroup 6 0x241a34fc98b0d3d214e38682fc9033227c45382fc8ff305a40b14367984a0d9a0c8c191032a221a3ebc3e307b2018239dc4c905dd1c1e80884cb20251af651582fc8bbf00dc35e83e50799140e1f885de886f1c1c25640e18b1a038439d43d787920f340708a1e87172dcc47543518a062be2136c26d16e6280a021c43716e609b449383d71032010c1a8838b204d0ea621b850307510ece5b9826d076519e628186788dff10dc37f472f886e1cba26fc43709bd063e5b9818e8def2dcc13686f68dd72dcc13686ea868710dc1368b73124e0d0a3d7cb73125d1bb65b9826d0dd91d5e5b9826d12590e9e5b983a686772dcc19d44f984da13e2374c26d16e61ba238ac26d0e29002e136800b1d8a3b6a197c503065d12b628184ac8df310dc7ef46d984da3b0a36bc26d1d81190621b8fe08c5b2b4463680b3043a0a5c2f4c811111517661f2812c8b9b1c4c52f4591900a2d84356454f92021fe224dc037005d0fbe28487d486ef140c38488e8829f05b44f780ad04e9044624d823907e100ae16e82d3029e0ddc16c82d3029e00ac49282d9057e00ac08d82dd05a60334088814f0a9e29044f089e308ca2fd45f689e50abe0fc4439835f16862cd21bbc66918c210cc3258640808b00fc07d402b818e0b6415f82dd05a6034406480cd008a04440a7854f148227844f1846517ea2fb433489e506f205bc0b4855f07e20ddc439835f06ae2cb42e58b99007e25944e08591150a00ac5cc851707de03ea015cadd094e0184177802b0e2116461af86d709ea023c28b80fa8ae31c344538b128a9f0fd40bf816902c515360b78b2e891f16dc59785cb08ab0d7c31743ef8b962e5c4b289c108ae0f244dc80b70d910dc62e581d6829f033406487768237172c5cc8988822f2fd40468c608223317c4ec410f80da02ba075c6f90729037e4088882809733641e34045819a032416982dd05b2037c16c82d30192033402287770095037e3bb83f50eee012a057c4a7160212c2025c1691249011606f8c61015e19844ec8c5f139e012c07680eb01d2033406482d3059a0afc16c855f08ae011441c8b9917662e2a022c045021e038c4b285cb06e1043e5fa805d00d20a5446189b107e226ba071c2ef07c60d5c1e740df8cd2033406482d305ba10cc32587770c8102be4ec80af091e0b7416c8c5f073a170c2dc40b581560a62057c0c318b6255407580c70bae317c04a814d0cd2316c4aa85d718be2c14063871b021e070c35785d90bd20b4c16682bf015e208441980b5102222143378594816b0a3c3b48258815f316c2eb8c5f0e3611544088c5b0bd217642eb8c5f160a1c6c357810f13b60a3c4ea814e812b316c582894280970444416804b091e2e645d98b8a8097044433480c318b6033416982cd05ba031c0258489012a123456f8634812b15c456f83f48097276406f83ef023619a462f8379016a012c04a80af0aed02d616c80df05ba0fbc05a839d18bd02d62dc8c5f06f2046c05a811701c6102429785908913254c455878881bf0444416811b016a045c33482d3059a0b745cc862d0db2317c4f28379091204444168b9913c227945c589e30db218b407680eb01d20b4c15f846501be290422e8c61061e0ddc2af40df98be0de403580df17ea2d1c5f640df98c2192c4ac804b0a9a037a244c6350c7a1224324838d171d15360148332809701ac02589e6823719a4088806b01da03ac07480c318b60b4c16682dd057e031c484882d173215344aa811b019203343bb411b8236153a2d8c52f0719153e2e686d918be27944e783790a9d046e08d87888a9b04445cc80c7057e0b7416682d3018603a4334890900d603b40758c5b091e0fbc4f289d9139e317c1bc854d0a9f09dc502864d165a2ccc1af83cf07c62d8c03f85768a9b046c49543ef8bae317c4ec414f8b62214a08dc8ab0fae12341f741118cd201ac15f82d90222123c2a6837082230b6415f82dd059a0b4c06480cd01d603b4088806b01d2046c02282ef02ea157c0a78c6106ee27922a6c0ed01d6172c5cb81d512ca075c4dc8071018a157a247c54f0a9a157a06fc2ef01b6037c4e783cf13c90dc641c8bb31715053e5fa8a41029e05b40ee414f815a024c14c88c3112501160228029008e075c2ca85cb1072173455189e50805046e25f80db01be133c6308bf51482046c1e789e4823726345b2411180d6038c3bb86350c7a0fd4247848919c227cc246864d022205d408d8c610eae263457484f506e20bbc02381d703ba2e940b78a6482371ebc0a7804703ae046c2e38c6d13b20e342f28c5e8f5f0bbc06d80df079e27920bac1750e5b05940b1471193b21492333cfa913ea3eaa2fec26d1d861c42271ceeb0ccd09b675b82311d71097676e8ee91231083e01e8413137d06ee01e8540836709741188b6d04da06ec10781b3092216ca234c9b720f509664ea89db05d9083e12c820f1766097a12cc1bb16da09b412e823108d22ecc12f880f16da09b4118825888d312442d9425983160ff44ca816f11b20e0c46785fd11a906ee12e8b6d037616cc0d98b8883772db40dd8b790d3d06ee136825d171227644f289cf1766097c4078b6d04b23f0486a8189030a2e2c5cd85cb086619940dd8fd71f56317c0d9830b1f2a3b74849901304623adc0c4818509c641cc19e899b12ce3ff4344870b068e) (ReplayFast.packedGroup 6 0xfc812867f023a08dc5d990930c26189c8608bc302de05b40b48bb11fce137c0908559000200fc2ae8bbb18b608dc181878f0ed22ed455083e30c5e0f442e385170a222b7456888fb140a0a2c07884468abb063450b8aa107c6276c1e645599dba0974789866b142a3edc7e6864114ce1be442c83951e1e2dc45c284f9180e3a8420581cf178d04865d985590abe15743678587062217c40908bc4978f2d0420683cc978b03941eb4bc39f56317c33b8f951cfa24fc1a385fd0db21a2453886d71dae1c5c19c87250e563a3c1d68e0918b631641819093023627bc4f681031442277c3a78bc11dba0974789866b142a3edc7e686410e5e299c37c8859072a3c3c5b884f91d461b341d94bc1915e23925ddc0c30369277e1818519029e277c56883e3177314441e84bb5915e0d2a10dd0112026241c26984cb04352ec604685150c062e1a340c17b0d0109c61388cab04e52eb62e585b6975305a45084ba789f23b4a5d2c9ff05dd2e8627c86f2973f110c25a4b9da022404c427839294cf41cc831852d14cd2e6e2fb868d09592e3e4878b8a97133e7c7d9439395620e4a2dec18d0b79037e06f829296e73ecc802827d9f921be47f8427b84f609f42574b6d8e1a22125b2c8290cf12846179819d13dd07a62e48c6c83c707a40f149ff98be0db4206840683c7317c645820703c6080c508829b013a0f8c4ff82ee968f05b41f14b419d423a8c4b4831510310dde4db90c106ed299e7fe8ff714cd16868028928896b12e425a836d0b412cde60d8a2f17ea2fb257ccf0f07292bbe17783e3072d0ae600f8023057225a477d8ae989f23b4c7724ae786e612ba3ebc1cb02da1f5c1e64ae1807a104c1e64a7d814a03e2533d0090e6e1d6c29b83db0e7e26dc1bbd07b211617fc1bb4a1198be0a8429a83e313ff0db420349db8b962e2a4d8c6650b5924f6168893586e60d52495c6550c8a18ea418c8590df10f461e88c85079d204e0a782ee8f2f2e5448784a918222d52376c6ed0c0119e61278a108c5b1cfc4db88130cf1169658f84f48a0702cc2eb8c5f13b113fe8418b6321090fbe14084f4816702cc2f08c5f13b1052618081d6825b203450940f78682052441840b3939e02ca077c50305a100be01a802e81c3111428480d109fd02ce0598c5f13b102ce0708c59007e1694077858d0c5e02cc2d383df081a0f9407b82410cca16742d1841916f6278c4f08b67025a00fc2c685a71766244417b879715fa25942b8816f07c626c4599412d98b62e0a094c0a5025103de0638795025a03dc62d40e187de168c62c85a70c5a02cc077879512560382316cc5b0d550fbe62f89d881df24f462c8303045e19942c685a50c5e02cc209840d07ca0fbc190895112aa0d9407785a887df168c2c68c59143e16943ea85110c5e039c2ee8ad101660c0c01f822f0cca20e42d38bb30c5a31642d385a313b62e6405985a518b20fbc57088390f2a2b7457d8b0701c224d449849db98b61aaa316c1d9067e25941f18315010e09cc3268645081618b440c8ae6927b317c4ec4935927a215449a89fe81c331642c685a50c5e104c20685350bba02cc17a85a3143e08bc332859d0b4e03840598bdd13b503863df8909089203844f0831113c627e414b82eb0b5205cc2af40f7883a03dc4b240ef81de15e207ac30307be0f941f1812d01ea15e250fc3090a3a299a355c0c305ea1aaa501c2ed0b071dac2c149439832265a484c65704cb191431e40b3846e168c2d38c5904ca0b7c484859d0c6e191432489cf023e16342d38a03007e02cc4e046ff8dfa1bfa132c265121216742d182370c9a18da132c2650bc2317c4ec42658b4e31642d1824105be0c7462d8bb3104a0c8413289090b3a2e6417a869f05c21a6c06680c70dc61e144a142658b4e08c42d18c5905be0c7462d8311104a24245bd83211766047c34f8a1f0d35095e132825716a528366128a0d14a9293e11b8a4e94cb22b445782ec943f31642ce85a30c6e1244322864914062ba44c6823e940716342d2862f01c3038450f492f8a120f22484c2371212316417b858d0b4a169c2d182df0c161c8408f80d118b6273c57080c70c5e1f544ec8add007e039c28e8c5f094e2c044e0896507b202cc1f183d70992195404e84b0921308dc50185a718b2168c16f83210b1a16945d982f5161e0b8462d80c7139e276431780ef18be1784209840d104a2e645fa8bed0a6a242421e8a210f0a1a6c4978a4793162cda501cc5917ba2f5c2d385a305be047c190858d0b4a2ecc17a8b0f05c2316c4e789d90c5e03bc62f80e70bc2103c4128a03062a0f8c4f189e1157e256418886450c9231b2515c12918b503be07880ef0791255e20e812c85633bc41588ef28687255c35b404380860d0c7fe86730e91283e3da85a8940706cc34d49e788ca244234dc69d05fa1c3434d49db97ea27844f18a76882f111420b49b1862a1e1a4c7c9511261262619082de92870c3c510421385fa1e1c10985b691b33a3c46c492f96821e1c386888290b33eac62f8f950cee2162496c8351012284a46cc7af11b1249e18882ea92332b4413b4907909e23ac1774901973223fa475d011099e404a474c2390ff1239e51d8aee91b313e446b826c91ab2c3435b48cfa11641dc5238376913f4044809884f131e210a396c1730e591fce0c181870fe6)))) (q (q (ReplayFast.packedGroup 6 0x316c83185c90b96409433085e50ba20de41798ffd1766424c006800f002203341cf887b0e3a0ba401883fb07ca0c441e881210a2e144428a8645054615f47f389e109be14943c782690ba2179409086610ac2189410f80490a861d3c0a7426984d21e3c145876909622ed426484cd102509a612e8f130cd628547db8fcd0c823fd480487370a6e1614246873f04d2404426990128b0b01242578639029e029c45e87ee8acb1564225808101921b522aec2190a1515663bb83d507ed12362b2857308b21234149407d846e00fc179876712ca15641f883f7019201f41f1862f13c9156606682268a570c2c4f08525831a2e2a25cc5cb1715123e2068946890f08cc3fc43f788ae09fa1eac16912490efe3378ea2872f112c5b44385942e0ae63a78bc084ff0fc443982d084f73f2437c4279807e270212bc3170f9908f61ea83c6844b1d8436f40e793b2039a0fac34f0f0d07160468486833f107c56840e781ce273a0cdc05f00da26ba073c9e504f620fc1128c59007e317c073830317662e2c2e58a1f079a0f7c0e285eb03ea32cc0cd819f03a60fc40b687d707c6195415a823d11e9071662f803f0b960f341ef830303520e1462f803f0b960f341ef840d07b20f2428a851715c220fc5d981c5045e199429a827f06062544407882b11a6222c10c83e3062a021c04e82fd04f214ac12b82b884ff09fc164438583a605a41f886650fad0ae632684f484ff2a7c04985a884f7316407389e5107200fc62f830317662e2c2e58965079a0f8c1ec827b0b96317c11380cc84f71d9c1ef83f10cca0182112c0e705b6316462f80e7044909a67fe84330c563f9c8608ff50e8e4024197901d075e0f6c1c889b7077e12b2113c39f0bbd089601f83031072242c2e589e50ece25941e683d907ca0f8c1ef823705ba23441f8806100fa187449e40e793b2273c4f280e718b22ecc112883f1716172c50f81a9034a0fc40ce803f18be08dc18183c9079a2b8428b851507be0f64206866504d214d403087d707c6074c10c8093042a089c54f8321023e222c1eb880b0c8a134c51085190e9e150a113c80f05ca2bcc445422593ca3164073823705be0c6c62c80e7149e317c11b860b018e03c406682df023e1994188822502de05b40b4871d07e200041b9827b0f7612e403083e30c5e0f44557848f0b9617242e38aa30a2e14544c88121031a150c322874f1409089611b8c5901ce0b7c1888665149e278c30580c7023e4094587803f18be3c1c181811b13de07544f681030b922784510822518b2039c5278303023627b4510803f03aa172411b82df0622182c063811f204a2c3c62d8c5f1e0e09fc59b876921822ed45e182770c8a23d455742258242191415189df178608948608093157e0ae414942259766316418189ef020617c42f98227023627b451089e1007e07542e489e318b6317c4ef8bc3180e430434f8abf0fe61e1417e88190006089215cc0a70695048647a812081cf273c4ec89e501ce317c6458c59033a08dc46882b90c4a0fc40b487788573039c62f8c8b033a1a5c11b8c590606199418d8447018e03c40f18a1102da05a42af837300c21492078c4a707be2b7428b83d081cf27644f280e70c564304225844913d218546728c5f18b200fc34b90250cfe047411b8f0706062eec5e1816f02da05a41f8855f138e00c42ef844707ca172c2e3831107a216dc2888b6315a231b422c84cd0e75039e62f89e318b200fc33f811d046e0c0c5d9866501e220fc1638b8b13ca27842e58ae107920f3428b85110a2a039c1ef83d9081a12e403087d705de074c0568093042a16b41eb864509a614642c3854281e3279462c866518be19fc08e823701e224d415c816d02d2157c367831107ee012215ccfab18be19dc7ca8f071cfa24fc1a385fd0db231645dd868914e21b5c76b871706721c9439582b918be03c449a8c59177613dc332803f0cfe04741c28169166e157c31f86cf0c8a0c441eb88f50b8e04821c2cc5b1f56317c33b8f951e0e39f449f83470bfa1b643448a710dae3b5c38b83390e4a1cac74783ad1c121a5c81283032126046c4f789ed13c22cdc5108793218218fc3b4864b176a3f9c76484df1da2138c789866b142a3edc7e6864114ce1be442c83951e1e3bec37884f91d461b341d942b984ba3c4c3358a151f6e3f34320872f1dba03c474783ad18b6199434b89e3204a19fc08e830320e62ecc849811b13de27b408189e114421e4c2f885f3070a156432686450c2e1a7c8608a670df221641ca8f0f05722dc42c284f91d462d0410e836d081a15741cb4559860627bc7d58c5f0cee3e547838e7d127e0d1c2fe86d917761a2453886d71dae1c5c19c87250e560974789866b142a3edc7e686410e5e3b7462d852d20c608dc7fe863913be2fd455f87f30d3e1e141a582fd014e211c27c8b711e1e0e5442c86f91fee402439b875b0a6e0f6c39f89b720f6422c2ff84e7065e0ebc1c884ad0d1a17dc844907720ce13742ac829f01260a4a2accffd04362ec42ac45878e9e285a1fbc0a30db501262af803f138e0b441fd804907ca0fdc2ef84b900c20f442e382ef0a2221b22aec4c718d915663ac9018824326ec1e840f19f56317c33b8f951e0e39f449f83470bfa1b6462c8bbb0d1229c436b8ed70e2e0ce4392872b1d1e0eb4332869713c6) (q (ReplayFast.packedGroup 6 0x8644ab44e189c2025c41c81b30092316401f814f0a122bb456e8b0113ca0f341f28c5b01860c741b244e198be276226acefb01d511be33a8b70833f067c29a43d988ca239a04bc9cf012d078e5cb898d1659025e0f18097033a0c6c179891e83c7316401f82f7012e0c6c0ce80490482143c22382df18b6031c06680c916021f5c4ec8add0a2e27941e7860301e2078c206846f0eaa21b20f1c3d91916090401f82f7033a19940f189ef02da05a41f189c707e22a843098354895b163c3258a7488df199450742e785e608dc1734463849e28321ebc80b0dcd0e5618e8446871741cc831852d0c590dee27c86f086cf2bb428a854286a31bdc27b86fa812f273c04b41b58e26220a072cb010f262b7204bc09718b2038462f89d8812f03944f18e8f009239f45d98c5907160bdc01f83ad012e030c11b81b506a2239a0dac9c90cca0c7405289fb036a0a5408e867f053a0f5a04bcf951e0e39f449f83470bfa1b641c58a710dae3b5c38b83390e4a31646fc89e3204a41cc02486731766316c70484e71da6138c789866b142a0d2476486f10fae15f433b8f0f0e520e547ce85ed0c821cbc04b84f71fce3fd4399836706a2239a1b3cedd0de61bec30085f30df23fc4805901d07b617bc231837b0d9a1c0c80c84dd078241ec3a2836687af27941eb446398b62c0401f8bb3101628843b5878f15ba145c0a784b910e221bc35743678a5a4094839909306f61b34381901920c613744db906720f641dc84590890bfe12b21a8c9a308c50d260248c1917f62fb445e88bb144103960728c5901c2317c4ec40e5846e2ecc62c803f01ca030c332831d014a2eec41f81b313b227941e483cd18be2bb4209840d07e6135429d40e598b23e547838e7d127e0d1c2fe86d901ca3b2476a871706721c947478c5b1c121a241a483ad1bf21b5c2738ed10de2138c2be8f131e1e19ac1ca8a151f3a17b47dc86410e4e1cbc7ca8f9d204a3b248608f0720e6424c3eb84f7012e3f9c7fa846f012e3f9c0249093101e0d9c42c86f906a111be76e86f30df618042f986f908dd11e662f89d888df418c5274097846e0bcc219858f012e192c0468bb112fe115a1a8d0730a5a418c1a84385963a1692072cc5901ca038462f89d881cb31640728c5b018600fc17b831d088e20fc0d983f318be27620d9c5cb1545039662c803f05ee199407280c3063a111c41f81a503521f5c1f88a2313c22abc02440e580923a3c73e838b075a37e462c803f1c12139c0d98e8f1cfa0e2c1d68df91c12139c120866514e21b5c62c90c10cfe1f5c23c811d00922c0401f82f7176614540a785cb01ca27b4603859113c62e2c34f883f13ca278451083cf0c061e4c1c2876b081a103c1ec8add093229ac3e68b350ec203fc07d8b63059611bc04485ad01262bba23cc9e11f2a3c1c73e893f068e17f436c8ed70e2e0ce43928ed309c63c4c3358a15007e1f5c33b87291fce137c0248a67031a2a0a0d9ca8f00920904580838b14e21b5c01f82f721822ecc3f0876b0f1e1264570851509c2193423c80fb0b221f443e787cd03662a2c34f4ae19fce3e547838e7d127e0d1c2fe86d91dae1c5c19c87251da6138c789866b142a0ae476e8b711e1e0e547ce8fb90e4e17b4320872f14ce1f5a547c9e1031a2abc5d985151716172c5474a238a62029417b809714f60b44237837314452abe5d98c071716172c5578b0115ba1e4c40589df0b4a1ab2557c517151f0f244f24a8b983e303c4874a839766301c5c58a210b96202c0a789df0d5a2bb42d24a678cee409483990930572276476e8fab16e23edc7878fcd072a190442c90631fea1be4527c52d06a1268e61289a314a928d61cc893494632a3c5458b4e93eb1dac24c49df95062a145a749bb859e0b54147498f94e21b5a4b9cfcb0df1038634b80e0928f27a4353493d83521b8a497c7991441234e41c898e8ceb19d477d43f386ca0f941f983cc836b12e441f81b487a70f8c1e9468d87c60f422fbc321088d159638686b089cf13e42b28ea284af388470f8257104512b627385f7065e1a341d784ad072121b64f189e1142d204e01f851d0b92053a3ebcc5f13b11eee15c87ba8937036424d47bb944222b449647b186460baa33ac6751db91e765cb8b8a8acb39f42b246ff8dfe18023c0c0050f991d860ee816f165904a60948c5a8eb327a4170473b8f3a16da39bc03707990526102814881c3149c1cd80e08dff2e8437d46d58482138226aca4b0f621e9456e439389aa06441c9412d915a04b2366cf9518be3eac33b86fe8d7b3efc7e08a310d7917ce7ca8a348be3195431c45df8abe182a2c3c6f913ea25ca2c2cfb304f5113e18e844e8afb13dc77d44cba022404c26584d318d9159627c826d0d9a3a82024c049139d1586789866a891b086c3c08906872f1ddc1fa40e7a1062d8c842407d89aa0e4a024c07d01ce01244f289d918be12344ec8c5f06f2279433081a9034a0e5c13f448d87be18bc62c407d81ce01244ec8c5f00fa3162145c03f125d09a60d68b8a8093172c0248bb310722e2a024c04913b108f675586d6829f08f41e4404981ce317c62c8237009206a40d283f7002a02045c94049846e317c62c80e70aca3eac62f86771f2a3c1c73e893f068e17f436c8c5901ce08dc5a4807d17761a2453886d71dae1c5c19c87250e56) (ReplayFast.packedGroup 6 0x1f8a0dac955036917b65128fb6813f091c04f45d98aae156c1f889bc81df156c077440592a220dc38984048afb1ecc40e456f90fa02841684565960e298222dc64908b515660d387f88a572fd44c94503901e20a4445815705f9119e325843308cd13f617687ed165911c60d5838f19460b9a1efc64d17ea18da0cfc237033d017e281805e877f1994122868087771ecc176871912a210121d2c96505dd035617980d484bf203c12f428b874a0eea06ac0d50d4d067e21984708223198408883f4832338843e68e1e82af226c44e8c6e829f316c0c88564827723c448c412185ee06743d8410186760eb2060cfcd0db102fe0ce89028133192428e8a1880bf273c02f8c5f13b1017e62c80990a12017c01f8bb3029e172c41c8b8a8133017c02489d918be02644f189e107b102660608bb300be025c41c89e50ba2179462c8813007e012405f809902ae316c061828a813300ac41c803f077e179440985d1033e08bc331830309362adc355831d158a02641f182650c5e04ec0808120877f316c07885170c02053a18cc64b011a09ca0abcbb313c2278c5b380f10fc2145c29285cb029d0306024805f012e03045d989e313c227e44a88c59060627942e885e5102600fc05f823702ae012402f8097107203045d989e518b20c0c11b89e113c617442f28813007e02fc061849b077e0264132813b02420f7c18c829d0d560404317415798b603c43b7879516020efc575851715ca126443c88d3019a03240a782530df21ddc2e5894504ca09a42fd81570f0a1f4a080c1c90681026618185d10bca204c3bb860101020264080845b8c8a04ea02fc05f18be2762212ce2102ae387a132c65304c90fce188861087cb067417343df87be176205fc5a3017d0d5620683d085ab1c0c52d42b59d923b44378857c854f402c80e417f9d42087475140bf817e273a08ecec90dd613dc21a40bf854e20e462c80bf023a276462f411d8a1200fc300814e817f0ad405f8c59007e0a9c5d9804905aa0a9c16e8c591026025c2e8817f017e0a9c5d98049023a0a2a16acc5b0b0603c428b89e1029e172c13442b593b2317a145c9e313c22d9c4f2866318b200fc181822f156e067c56283e313020f441e6881115da172c509826902561d3c1a58add14fe0d9a0bfc0bf054e030402440f196021e5456e40c193c627843738a1702561d5205fc2a7107203c427e82b501e2031c04b89e518b200fc02489d918be0a2c08e89e50ba2204c0cf822f0cc6030405f898102fe0fda145cc5b16022b7428b86010791067e0cf8bb915a103c64f28c5901e2180414540f1856a025c4f28c59007e0a9c02482d518b22ecc4ec8c5f102617444f0822f0cc62794181803f023a2b1455b83e307a20f3428885cb15a209a44c0830b0f3205fc078845b00a60fda16acc5b16021e5456e851703660f2215ac2a705ba1a5c5d989e518b20c0c01f82a70092278c4f083bf18b60b5462c82a7012e276462f88130ba227941818049023a2adc15a83e3033e05b413a8645024204ec1aa43bf93f22c043ca876f15ba145c1e480fd0b961b742924355863208541a042b59766276462f85e712a231644f089e5007e0f441e68aed0b9614943cc83e708b601644078882833f2b44212819e85670ad415988f4854f0a9c62f89d886930efc75042a780be273a14dc1a507a9089e4f4844681eb3a8440c8ea28133316456d85ed168e18ba02fc52b0092025c2b4856f0ae6174466a85e518b206cc409803f029e142457685110482026404b824118b214ac0d9805f063a03d401f87bb13ca0a9a07ac1b3063a00fc06183f280bf025c2f28c591026174401f852b0366053c28880490ad209042848aed05ee15cc62d8b0106921eec56e89e513c2031c3c983cd044e0c3c07a805f058e0fd207ac24112ca111c1f1831118da0abc3cf409995a227944f083cd07ca23442ac864502420c4414d809904822c040728add061e031c3ec861506aa028c168409998b6030c04c80f48ab3090417b8aa1168e09d2153c3cd00bf204c2b785730ba2179414b86d100be0f8c15582a7024114ae62c803f012e20d441f804917661c8c11b8bbb18b627945bc89e10a56039457683cf07ca23442ac448598c214542424723846e2d221d5c011001e0eaa1dcc72307710ce619c83b88e4b1c8c39243af86721c92197c32f075d0e9619783a48c83190439747fd8c823fda36cc6411fe90e1e1c386d8868f0d1c36c466b9e2a19aa36bcead0dad04266308315021208fa3f7c23517251f5e580888c89a3232c26843d584560f523e8c24117051f3e3ca8ade8f03061c45c4745802221ca37dcb0111f51be618389408573290c15c46e7915a24b2017c0c1005d1a264b187fc814302fc05046018b962a8a276c8bf101a13b21c1c16f0705126e0d4849a844f06a4113435186a2180233ac4dd0e064062316c951102917f612089468be7316c09c89a887431c341d045ed8476020413745ad8102027a270ce211c3e1e044114463984a118a04bc0970d221382121c8010d5a090c59e45a58eda1fba2c7c19d1605138662c803f09c207c40fb809710722ecc0ec85cb1715139e147805f052d0d0e60f834289c3316404b84e1107206cc01f8bb3121627944ec83cd18be1e544f0840d07be0f94095880b18b6031c41c892112361aec445816f0a16))) (q (q (ReplayFast.packedGroup 6 0x5dc05a4b93829a022407d4b8786e6151a1b1c94b06c511ae4aa846b11152e0e1af8b3496ef029c0528c5b12aa1e543404b738b860e741074a8398c20224541477b8ef6075a17dc2fb05d50c1e62c8307007e03f2158c09d135d0ab621a82b1055924362e1820303b11e461ae83ce8eaf13744db907b0f2100de01b87571372075a26dc433088612ea238c69508e1125e33084da855b243400182ad05dd11f65de849688431c3444a842081d303b4074847c836320944c74035819a00d40d84b71845e14625b4c9d9139e3eac7ca8b6a8d6b316c3b78b0112a61e5435a46a9846e1aa25acc68b0b612d5e5d98b8a9693067413c4129863a04a25a3c2fd0f0e266c5ac4b3784660ffc168460d811a296a1d8c3b10c192c6e2e1803f0ce12c563fa8b990f152c3e361808f01f923ce47982ee96132ecc34e460b93d2182a51dc4c52031289e41c87e4934720943f2465d85e6289a228c71b177e114232ac6550cb9257e33284b48e971d2c3af86b29287008400c82290b5524d611482f511dd15262a4835f07911d5e01b8964870f06240c3813f0322316a1bfc3871d420d1c49f8e7d197a3a8a020cc5900820dfa2bec1590af9035611480d4856b1d5c15a41b1802206c211dc0171269021611d8084911b06ac4d145398a72317a2ddc39d0b7520061ce888c8613200462f4099861202622d2ca3d0b4915964ad856486872ef41a144b98b8612e2492ca3b128509162a982451249135e26b8634813f110404f44279066109a490c08912bd16b62538920845b08b42d64a81876e2a022c1ca3d0b0521f643e898e9607022c23f4af3803a00644b44aef8046007c4b44ae1807e1d9a56fcb07175e125a1ffc64d17ee045c4bf402d881200b41ff454586be0d6c2a28c608d4f1a9c630407980f22c6a566c66d17d92b165fe8c0318dd2b065cc87e4955f0f8c5474aa390f20bf2547cc5f080e322c2044a8d9732124a545ca8b13ca2232545c9d918bd0da61ab836892b3170c01f85150a820e744b2897d06b60e02467cc61011a11f4240895901b622e23c8d0630f21066614f820303311e4683388ce8b2f316c38987910b2d233e839852d119d1a9e1ad847c846b08d43534a838986120253fc0c711d929ee2e18278813f020c04f4a7398c2145401d8b1484e30f8c159808b04e110f63f5843c94e3005c00883f10cca12ba2a3cc5f094e151c645840694cf08f4350898e8c6315542ab86310bbd294e17a864b046e294a52dc2370c962562527c53505de146403f8980884f2324213436b86ae0daa511cc59007604e407f4983a0361372283c8b7130501460288506943f0bbc1f1836f158106ee2e18019003606ea50dc0a10fe101b61818a5280cb0194036477b8ef612123f8c3b10fe122c622e88b08263316c09b8130941b2fdc503ca4d1275280e19089928afb202c2be49f1860614d445c816d0a3127b61ae8b8693bb07c40f783fe939305a41598274937b19944b349b38cc21ddc31f487390e6288249ac457126926a662c851512d9268e41f87e597662e2a125c55f0fca092c113499595da0112286c2f70a19258e1688457036306c450d447f98c226cc23f406d98c201b44d98962908b3b4412e8eeb1089089e17b8226808b316417b804493272044407828e92c701b4032847e92bf130c04d813701791ba61bc806088df316401f896d0f810ad65ba870b1d2e08f476986e908de0ad24abc0a7014a16624a3cb4320e51afe10380390ec1100662f840119ba101a042c00d07d2021435f46eb8d2a1f8a172c2f504520b9235ccc59011a0c0c53d44f995d61ae222ac3e308a90ad65ba870b1d2e08f41d684f9056a3b2437584f701d5237e2e188de928b247435549418702170c2dc42b7873a0ada310c1810c41066e04e819b052924b6366870092430cf450383fe89131e54244491f9316265215bc2b718b114e620685388cbf2e6432f452b948214aa33dc4df0e610ade34a888d0aaa155c15b45bb8b76104431745bf8cf616fa159c40d08260aca3f8ca8105a1197e3f88b610b6d0ade0db855f063628a2159c2b7056514e61b68408871b197c29c838c9233301c48c416782ce0dbc17744938f0e2ccc34f849292332e8c54648b98a6a22e4177490b97322cb20a8c14b02a20bba17fcc6d15a20bfc139490383360bba3aac7990ea90fe658087950d490aee1fc8a02856f0aec15b82ee84cb152c132417d847205f247dcc5b00ae0ca4409413d827a0c9a473c76f0852266c6128a949177193459648b9810e29ca32ec65d18d922b602c840283eb2d6c5ae81f48b6319742d848a580b2015c357489d814626ba06bc0cf01ae151a44dced113ba2be2446c5c30c1916fe2df8a1e90fb1bbc350823c87531bc41d448738fd62cb2437c66516111f6634a80c30fb1216662d81371599209e06780d71581204e62d85310251203657d86289003013c3f6c41308051f660db83231451096e77d866a849b093412d86388be319142f847d396ae34245a947bb98b237e45bb47b39f9a1902059c5cb1659025e05980968ca319447ca47b18606266239bc30f02311cbe1cf87368e3300fc0d287668b0b317c7d586770b091be621488a50c451b7657f8c2312be1ada340c82713e10e467ce8b72865f0cbc1c84131813604c230ac7690d5d184638d81c28243030c09045fb8866) (ReplayFast.packedGroup 6 0xd8417e447d85a60b740b586370c9507f60fe828e82d705ac0688c58850b0164203416b81d609540b5846513c505ae3b380c718b220e44e785c10186316c4888bb308fa255406480cd05b20afc4f2859314a22b74142816b18b22ecc06180c9019a0b7424a855b018e200426b416b897200fc13c83c912ca07544dc835f016e0c542af8b37071605aa3b3cc5f13b1164e41c8c591766273c4f280c70b82030c62d891105a60afc25c803f07960f24209835f0b261f3c42a890b0c9a2fd44674593907231645d989cf13ca031c2e084b9007e0f241af80eb05b20afc0ea816f0b260d6c0b4855e8b2731845fa8593167e2cba3abc5270a71031629380c48ddb3b2427b86ec8d6b03242af83a306b61f52335c84f11d62e743b9803d13de075c0b78bac8b831454630851714822b720edc1db10ba0a6224ec49d18de2fbc5f640eb81d6316c0618c588477199456940eb97663164075802b14aa19942e0419f8f0e1f4a075cc590cda08ec07582dd018e033406180c90056156c3358d0917661f4c0cf466b8cda2ecc2e0419f93c2278c4fc819f144209a45908b3c833f2d7c5b089530ed221e417e84e911ca290c0cf8c60825b0ae40968a208b83033407580c9004a0b6416982cd057e165e2ad8461139e00fc41c8a2713b2266c4f2811b18be2594141807107c60fc40cd446197321182148c2910f8607d224acb990929164e5fa8a4112f62fb22b5c35f07990cae2978c6c8507172c08d862f00e2094e05c82d0847703ac16982cd018e164c408880f0cd61ad411d866d0ad626aa11dc0c7059a0b4c075823b0b262044407880b0cd61ad462d847d12aa20e45d989930b821eac5bb8597093201644328c5f08ba27944f08add13ce0a14141825318b200ac4d58c0b093a243c5d1832b0b3a105420146b598b6255440586650b82165c43c845d14421e1c4bd84e90ec919ae56986648b27164c0158c588b2720e45d9823b01d62c5c5a9859305b20b4c16680c7057e316406680c90ab620e44e78b5713c62e6401f8b2104f22594213845d0cd518d618a81c307c622b22c9c5930b962d5a11dc0d118b103ae62c80c301a208ec41c80eb139e18d458b8bb305ba0b6416982cd018e0afc26b899b007e09e419f8965084e19ac22e89e28cd72b74332851713ca19c434185a889af316c4aa8839173210844f089e308ca10f4510845d088a318423344458f0a23fa075c63520e608ec5d9852d10723a3c1bf800b004a3ff483182dd05b20b4c16680c7057e430431b896b0c9a11142198ce5089240946308fe7100e273c3858f9513b227844f18e9718be3eac5338c590cee3b5c061855f0e2e316c704830f12aa288435a8a270d3e03ac4aa8b6705721f241a589b5014e01bc14740eb9d922114392872b09be1afc584842109ae210c0c88edd09ee1cc41d98b850a6e1bcc335873f01d62da47ce8fcd0b0a1b647f89009200a40743ab46bf93362b8235acb990b9600fc3b346358056316227dc2511115135e4a8880f111611b45a788970cda306c6088c2109ae18d46308445148a18a21c5cc5b0f0e07d41d0423b8d6a0e2c27d823b05ba3184233468586be2cb211dc2dd05b20b4c16680c7057e0f7c4008a4115ba25ec5f689e515d62b943368c59019a030c0648c5b15be14ac3da86850f460fc42af823b06d20d7c2d487910d7d1a166058b99105a1a1424e8ae3129624c235ac2dd05a63164066897886c724cc1b144fb81a23162252c3730efd0e2e62f89d8804b1ad476e8bc1004a0b7416982cd018e316406680d101862dd48128c5b0e162c045518bc307f227647ca89e113c60e2c62c80c318b6278c4f080cd004a0b741698b67141a12944f089e316ce283401282dd05a6199426b44a598c20aec18786e287173b2441c89550716278c4f0846718c20f644bc438b9d1e0e2474b8a67170a119c27b8c5b16023b746308fe707b20e2c14f8bc68717418c27d8fab18be19dc5ba870b068e002c38f8ed51dd23bf4392872b0cd628547db8fcd0c821b6439985372182382462d8c5909c20ecc37980eb1f3a16147f8900b203a0f6c1c5909316f60f7c4b584a50d3e128417e831503860f8c5e24bc78dc605cc14c4bc580b210025e1c02505ba0b4c526844c809700fc2e5804a97632e5c28a8bb10732276462f4aa38056316254ac03d040e075a0edc0ab015a076a4cdc5cb0b862e2a3abc3db20321d5a35ac6b50186316235acaa318c228dc5e18bc1018e316c4a9876f160221e42148c25152a266c5788c5b0ede254c35a4aa385ba009423346b58d6a2c040f68aa2978722fc4608a20978316440158c588097012c5d84bb98cc6135a5dac9f911a525e637187a382f61e8a346c3e306de0cca2bfc023003e05b43b98a10817b172c5cc857e811705b4346406598c2019c045806501791e462e58b990f05032e2068790804b0b6415f8c59019a03242ad802500e2046c513402598b2033406482d1019602e40128a3718c202343258978804b316406680c905a202e401280c318b603442ad83f901e2145c5138bb18b9600fc1e44bab98c2023432586a697472eac5c88b8a96632cd46828b3092b70f8c4ad48418dee13dc075412d908204b24adc35d07a1235660f895b175e23522c8cbb30b212abe04981de818b317c1cd8aae804b031401282d088ff3184221847e816b)) (q (ReplayFast.packedGroup 6 0x6c41148b0a894b10c425244fb917e2304510421b8e92085610d8215042e132a228c83308a113be3bb877c88a3255422840858026021226dc80b09dd0ffe046864b07b1045e08b83ff0d4e0b421ecc23912fd01b6036830302da0bbc20e84fa825304a43ca8c5a825304a453f8c60825314ac09443bb8e06295a17fcbbf077504a609489d918bd04a63ca8531014a199409480c705fe31642f98a4d09b60bfc3cd83d913c1136e63084db0cca08bc32585351242141c52744db8046136a17fc88f073a031c094879b18b214c42f980a50cca217411888b717ae2f7c23288ad0a6217cc05286650866186c6308865149e0db442c89cb096227544c284cf098e13342df85bb0a722d3417f48ad895e034c592833d0a6a0a4c4088bb3169d217642e8c6114822fd45f6488f976620e45c581290f3228844f08acf119215f45938bec90cb14c433282a10f4204c428c805300de0fc242ec767013e21742ab87f090bb1a5423341298252316242cc36d01b612c219bcc5b014a0c7453e8336825330644ec8128889b29042264855829a04dc388483b98b6030c18e885885ff177417f47e387d21f8a403c29109511e361ae85c30749161e7f48c610e0628ea2c2c5850b0e09ea094c79518b6317c29880a1014a1e643328a21061e1e3402981288ff31a544a246fd84f625cc33386fc8fd711d4510430d8a3a0c3450c46378c6e3182353cb110d4d0f161e183c50ee91f7662d824f0fba0bf23e9cc5b0f1e1da4340416398b62c040b147b78c9605aa3acc5570ff115e618185788e2327d462d46df970e317a36dd0111552404a26dc01d06da136a35ac2230991071e0e381d28c7305b45b846378a2a2eaa09ac139009a04d227cc95d09f113ee01c810689f31c6c3db423384661b6a25fc13715b112e625f80db0092318224ecc5f13b111ae00e89ec887b3a3c350861487fb21142b043f585e61d6216ec63b19d618e216cca590e950b4e45f8b3c821f00640108a74812f110c58182ee8057025c16982dd07ea00ac62c80cd05b220e45d986bf0dc5025e16982dd07ea00ac31b864d021e316407580c318b62bec58380c9019a0b64063882d173217ec63082b7123e25545d9869b15922ae411f835f01de0c3c51087850e9a24542a184f9155a11ac40887f88057043c0758c590186316c1fa82dd018e00ac04b8466857f2364379409798c22fd415b891f12aa2ecc410869b18c229045fa89e11572278c41d84650dbe10f4176402b98b200ac08780c318b60fd416c82bf05ba12745fa8a41073a0ff44e7899914f620042e1803f02de02a42dc840b012e12e41af8315047e2bb42a0449d98c20ff64e7810f18b2030c62d80c907ea0b6416982bf05ba25641ce8515133220042e1803f062a0f2435a816f09720d7c1ff83fc821f316401580eb0186316c5828afb160e129c16c82d3057e0b340638955144e1cdc5d989e317322e545c8803f04f2279456489e112ca1f4c232849d11461994570855f06e6277427d8b13021e016438847d3944e0b6415f811b019a0fd416982dd02d21b8a27dc839176613ea1fac02b01d6031c3e98c59018603340648c5b0ab625545838afb144e2ecc41c83f513c2278c27dc80f176a13ec3cb43f5804a199416c82d3057e0b3406680c907e91f4e3e98c5b018631623e9c0eb18b22c143e987eb094e0b6415f8a270e6e279408d8b4900e2277405d855e8cd74044809884f120e2644001866a8fd715542ab855f18b11f4e3e985550aae157c62c47d39732289a087c09d021e0a523e1c66508662e7a394cb730e6e27941074597873a0c221facbb30b2d00ae0158c588767005c008855107e90cc67058c5b18b204fc1d941b1931e06c456042f985f219fc2e4833082fb154c0be47278e4e1ca43338fb68f1b0b441f88ae68eff2efc52e47678a6202941b98a70875b2dd41d646c586be1b1204dc137013604d239bcbb31072276a105c20b111d1a4e57a8af88c2b3a5c11e460998b61e3430a82ec8b27318408589ac89a3316401f8515135226e220bc693082d11f663084f515da2c3a062cc5f0042008c06240bf848202fa06fc7cb01bd07b66368b6308b107360e681ed093111b6188831f18d911566308a3709e90ea67748efc84ab1984219863e82d710cc4d9404b972e012a0b1cc5b12ba1822075c163212605ac86080eb004a3ff483182d9018e0afc62c80cd01a2030c064802b204a38248398807139e14b45d989d9144e278c3858f9508c2317c7d585cb023600fc4f28255068e39f44c7867702de25940058ed70e2e37e422a828300e21034209855f1046241c05c826d00962ec4769851718c23f9c2718add0232290c23a857d1d9222fc1d4445582c6316415f82d9144e046c0b482d305ba05ac62c80cd0dc50e2e1c5854c82c7058c2aa85570abe31620b9cea11d46228c4548c6e82c705ac16e82d3082e316416e847d18c220e44e780c713b2317c40082d302d618dc3268b7b0d3e278c4f280eb05b20afc06680c30192316c4aa84b9062a13a422a846d02de1fac51081190f0a1d7c268849907e207cc0b185b302e60d7c1f1862f0c0218d2236c9d918be278c5bd8bb30b6e2cb45a28b3f16b62d741af846d0d1203bc39b862889af2ecc5aa4455933229ec2e1816f0152115459644b992aa2ecc41c869b14f6170c40c85710b72) (ReplayFast.packedGroup 6 0x129201ac00d006919464bd86508db709ac385423d9c3e0e9a0c7c18f04790f9e5d9883917150d2e1ad804a8653137c39941b7939e06da133cc5b16022b5a0dbc1b70f321faa0dbc1b701aa1b6c63082670b0611d45104267836e1b6c630803f13b2317c06a8c5b0652015c23a8bb30e6e118451088b506960bdc053877514560f9c28b82670c651b6e01f80d50a2a0bdc0ce802513ca2ecc4d4873708c21f02291c02310c906de34a81b70342272a0dbcc5f13b104b643f80ea81ab0c6c291812d19d606dc06a86db18be2c14075865c8db70c6c0db802b0cb9035609681b70a4633ac2aa855701aa316a291c523025a2a2a291c12d0d290c0610283010ec10ac637a82b089471adc1e543a980160ea209ec5230279127e603869f0f0e1cea0edc35b01dd04b60968bb308c104b6523819d025a318450c419b9ffa1b6a096c19d04820c6c523812d0cca31644e589d903361124225862511fe1de40bd80b51376139c1f1849f09462a3c4f2419b84820c6c0968665148e066c62c82f70ee21d6c4e7819d148e00ac3ca81db094e27944f184750e6e046423782fb8a2e2b720edca47025a31640ce89cb0d160c6c015824105f6199439b82f7033a0c6c5a48a9503b61ff2450c2070ff904b63ad812c8ffb133425a475b948e23ec62c46db8eb61b6c804425f9766097a36dc7a312421ff22cfc59f0db62282524c2f7023522860ab88a0948f317c4ec46519f52317c2f686508987027426189ae9477128c5474a1998b2273c28a82f71431013e1f1804f05dd03161b680c48c13254c304495f9dca1c2c4ed8ba686e30dc43b045859f3e3ecc2c2477b98c200fc3bd44c992be13242664a258312108c12b49f5948227d456e4363916e0d8a50cc73713ca00ac23742a59de60a9477844238046008421146bd82e2060c35e41898312062c35e4a158032006c21149f597f62614605842a8ca30304328878c93db10cc22189ae93cf2e4c62c49db95de1382440c87711022e2a4e5c31b05ee00ac12082ea86f70dec26e46fd8dfa3fc243ece9710f9196e76e865a935b22dc5064841974e210213dc27b0ff925ee2f6897a8f1b3e743c6465b974e196a4a2cba706f5136626c896890673b44419478d8f1a2512479cba111e526ae1d185b8892308bc24849919e0e00aa4c7c24101f126165208bec92ff05b455746ff9dba13dc37f497b8cee030244dc4f71135196e77284dd89ee2c8a1ddc3bb09b9194e32d865318d925e633989739ffa401239cc08d0e71256e190895105291ad67508ea302fe1ad44b4404f840e013c03947659f3a1d9241bc059106d12de2588ce5096d06b617681ad15651ade1f182af11e918165d78c1f0d6d0bee33f82fa8b0f3e7c30243bb8776161a4accbaf14c11ba633086e88d7b1af433b8c5e929723244658a20887b09ac21e8e7c8e2b3a3c38a494581821b64490c6671f6524567f38a6f1fd123fe01a82d086cb316c029836491e7135442b48e583560bcc175465991ea0f32157c09d0cb20abc14a48d992aa208434d48cf837e00c2456cc5f081e148420446ef9566288236bcc610232150a135c6ef047a1b5c54883ac84c7098c13580fc878f0d7c1e348ab85fa1e1c523488f886a25a45d0487d90a208f23abc85117410e6e62f839b0ead219628a895a90bb2ecc2f08b8a815329ec0548998899b1dcc26384cd14f120de02b88828df32a6c0ab86f8836b20dc0da485980560baa38fc71f04b90aae155845890833b7427b88339dca096a19dc33b047a1b5c54881008e2b0cc474b86d7087a39f408045458e162e9c3508e7c87a71c541e945078de21c7c38b825d0a0d02de008835f0a8a02dc29f864d136518d631a8c5e85072e5c1414445949211120c7c331031d1b667e786d88ffb3f3c3fe46419f9e19023d1cfcd0ff91c9e51287268f1b28947dc477d942a1c9a3b2ca151f710dfe1bf8ed48eb30dfc76b400b86fe002a1a3c3471da91c7e1a38ed68de30d1c005426d84da1bc2379c26d0de51c2e1368ed28ddf2dd4377470396ea1c2a19dc33b0ddd17060ac816102ba2ecc2de4097812e318215ac2b5108116964798c5e89df0054277457d82c215f2087c1a70eb1007e00f810e85b31e3c16c45138a12170201ac39f0069091e332824708960b7217cc51305f10a463b488c10ec90a361468290845708ac3d1452b915e16921fec137139e3e521e9c71707f9011e4b680470f1a0f4a283c56106710ff61fe8338891304dc7ca89ce866f14c419b43a99dba13dc38f4137826e2762198c33b0e1506c676e84f7075104de62f8331036224fc1a38137036224fc1a38489036224fc1a3800b0a0e3b2476a87170e4a21145ba887c89133b7429584f70e4a3bf47748ed716ea21f209bce09067621f42448ed70e4a211412e8ec90056316c4768c61057221b2044c1370112041a283c13f18be0cc401581b1127e0d1c5ba887d09123b5c39284e31da637e4476826d18c2382c15c886c866306c449f83471e0e0ebc2448b7510f906c673e8b750e160d1c0058507066206c462f82b6866310f476b87170e4a097442284e31d923b4c4558e7d126e234c3ca83308a573b7400584f70e3d12260058ed70e2d06c62838c5f1cfa2dd43858347001606c476b87170e4a211412e8ec9091223ea283cb750e160d1c0058e7d1e0e0ebc38b8ed7087a))))) (q (q (q (ReplayFast.packedGroup 6 0x9d640482d284e30acc138816d04e916c62a585b08bff152c46f442d9d423a8c0bf842c8bc7256c06f45498a921b0a0c7c18f017516c61ce88de81b3036462d459f8b3e193c4a6888a8b271b9c45841ed9ffa131440d419992a2316c3e981ec82ef05dc0cc458586f200b22bbc65b10ad0f5e41a83d6864b0c942d8456b8eee2ee22b2c4c5054d06660b681988a47182462d44fd85e600ac3d440eb81d61ea2273cbbd0ac9132673e86db1d92059225dc01900421e846578a0e89570c6c11487b4894727dc11c44838cd21e82228c2f3033a0772227cc5f0d1a0bba21ec3790cc215da1f9ca1f18bd0d968028a1504f9036606c836487c320fc41c844e8733229c5b6437b864220da1bbc18d15a90dc658c82ff86da14ea158c0590b790abe764884f11d60a94447428380ca1152103c1190449080627b825a83db114417f41b78b0a3fc20cdc22907e505ee834873a82cb13741bd88d7047105065cc8825171504ce296873881771c0c21e40b5807e04ca055c75904b9020e60a86d280f3316c705813f047101de1af87f517ee242a027c9e5009e268c73e81b70a1e382419d88510eb63c1c60389d902ca3324345867f0636080403b865b049239f401f82f7033a2d244f783710b9605bc4c58b3316c206446fc83a680ef06dc4d1819d139e276462f86771f563e5409b872b1e0e39f42878e0906761fac100871f0ac22dac3d98083006a0bdc18d844701921ddc296907302ca1a5484986270c3a3324070902520c6279403b81b7134606744e789d918be19dc7d58f95026e1cac7838e7d0a1e382419d87eb04021c7c2b08b6b0f66020c01a82f70636111c06487770a5a41cc06381650d2a424c31286270c26187433f868b1992038401f804f180e418c4f2875b017202ec03c82050412080c103821501561adc0cd8141055e0a0c0bd82ef099a2cc408981ec80f314b462f906313de0dc405a866b02f6151c209819a80ef23fc03b807100f2139c4f78773081a148c1b68a8f1fce12ac1bb424998be081410181f103de1adc2014201809e1d6c15c886c83371f5c2a3417ba04a317c33b8f9510623e743d187330a6e1cfc37c832f086e17fc845846907b60a9c0cd8ff1146e3f9c5358adc82cb06dc17b80be81d315542ab82488107013c0db89a305ee06743ad808319921a2c33f89e5139e27644f089e318be00fc01a8c070636199422382b107322bb4074820504060594101820513b2317c4e789e5061e1de451081cf0572128a0b2c3f10abe05942e58b7914920f2c0b786b7057229943774165840e080c1048205180e0dcc51a80e306be1bd404e84fd09760ae429082af14f103a602781b71346020c345867f13ca278c4e789d918be301c0ce82f70636111c158839915da00d401f81d706e2172c1af816500be0f44301840d07c203a4100817b07e10ac6332803f05ee067451b8a4502320c3c2af8a3506d20d7c1b882050412080c10382b10ee50e660db80830d2e268c0ce82f70636111c063866513ca276462f8035007e19fc3458cc9009e1d6c56e84a71602120c2e58a4912ca052413c839907e20c3c0378a2105721adc51d828e89070c6c4f28083139e276462f804f180e00d401f867f0d1633240ce875b02ca0814101839907e20c3c3bc8a2102de073c15c8b2d0d6e15aa1ccc2070406082410284c882cb199418d89a313ca020c4ec8c5f009e301c01a803f19920bdc0ce875b03ba0dc41af805f061214e407483f1061e05940378771144103a64d181b701061a5401f89d918be013c603819d05ee0dc41af81dd0636111c33289e119921d6c51a8bb30abe14940b2806f0ee102ae01f88f50cb20f442e38ab4810706dc17b80be809f06dc4d182f7033a318421989e50732120c345867f0c26273c4ec8c5f007e14543bd80cb1506172c2e3877303ba05bc03880830596157c05c80e90b2602ac027408398c2145421987db0216020c2f18962890706dc17b80be8733318421981b713ca268c17b819d1176273c4ec8c5f007e14541cc80cb0c7e2fdc30b877b1506172c3b9848303ba1d842af816506be03a4027463f98c2192c63084330cca18fa45dc1b705ee02fa242c5550aae177a145c46921260a2a055c0ab068109262af824889073184219819d05ee1dec2e3803f05f21f6c28683250b26042c1af84850ec1020e63085150216020c241848106be22ea1bbcffd06ed268e0db8241161624824bdc78f159525865808a8691cf2c0451b88e692432e644d148cf89563ff243fc531014a04d2432c961160e2562323c67f0c8e18ea3fec9e509e10d3e1a782fc8fd70cc42878e088f83424c2ff43779f2a1e341bb477185de0ae4273475b98b606dc287437790620dda3a3c8510c291d0621b832e86ef3fc438590050a6e1c5c1bb46bda00a1af413e418f90a2063a1bbc73f07b60dda145c6f921160a2c2ff84368e6b419c39a43c187821d0239dc3c120f91ce64db87408e6b26dc83e4717a016407a385d0090e691c26804901e8de31bc438b400b80161c5a37cd0c10e8d15f68608708886f430421b4487811e1aca08bc64d17ea045a05bc015016d003e007848680cb2a5c37c405b80b6018c03244ef8e723182252c44909dd05660a3815914410ede0ae857c818b031462f426d876e233a11cc6db04d9043e11c810e85b322f416c43998732) (q (ReplayFast.packedGroup 6 0x3e5412e85070ac21c9c3c6832913b2317c7d5867710ae09f415383db0bde106463089d918be2c044e7803f146e301c1ca8241176624844f0875120e6055c580803f05ee28dc120883f106a06343c980e506161f843b5851713ca2de431180cd0eee0a6c46d868504fd055e4f2899b02ae031c56e8517079619c41fa8413059616aa0abc419009e1f945ca8ba31766266c4908c6113c2317c01f82f7146e09040ba8bb318c228dc603880b1426140446e8549152e2a6c542868902ae146a0bac0e50a2e0f2c4b682630aa605d41f1455384821bdc008855110dd121663083510ce60e547f384191e0e013c7478e0b06621c542b3825d0a0e15844ec87271f56194483189d918be20ec33b8fab18b60c74120852d139e27947ca885704fa121483986630476204c2988a7d0ae601342d241758aa605d237bca2101ca0c2c28b89e90e0a0b42311c2e901fe0c8418e885b0f8e21e424f444d818614aa125c2df034a092a1a8d063204a3ff47f38f07009e10641ca82951c120cc438a85071d1e159c12e85610e4e27647d5865109be14dc62f8677089a248473e8edd18c214b44e78f9510ae09f4802871707b61cec49489832022404c42788eb0e022aac4b482570d9a37e41a843f584820ecc1fa80c90abe27a4570444d872a316c14ac0c3052a317c4ec42958cca090418e80a514fa14c43758295026a112c226452b863a21fa281cc5b0cca090406c83f1066d0e566308395057221b21cacc5b0186318437b8a370832013c3048c07007e0bdc5d983950fca266c5d18b9510da1d3c29589e5158615241308a9d152e2a6c311894d0a051c2e4ef84d7163e11f237bcc610dee0ae4436454f89ba153c11c43f587ea15b6225856c8e0b25b401b46f798b602844ec8c5f0dd7030c18e8767044d1af64ec8c5e8d6b131c35a439198be1dfc1c84485a04a0ca415384848b773ff47f38730890b14dc3a043659ffa3f9c630881b0e120d945ce444d81a6240a20cc4190aaa155c34a85af046e1c7220cc41908661a544b544198d7a0e7434a8c6108321a5424281bf037a0fc44b54419807e170c0d589130b7205bc1208665089a106402f835f165a2dea242cc610d7a0e7424286951732301c3fa8b2d06be16ec12082df063e0c4434a8241090a1f544848ab487470e8c4dc46bd98be2762242c6bd18c206ac21984848d7b26346038919007e170c489816f172e2cb2308c89911150ebe0b78afc866f316c061833718b504c60988c5a855b3f9c3c688571fce318440d87090d7a210a0c4ce8f02021c542b384e30ac21d943ac83af0efa1c2c51287651d1e1e3438587470846062429b8b410e7e1bdc34682ad0e0916865798aef085a14843e14545957e25da271c54509c62bbc41784e08a9f0e1c1a444858d2a1bac11b848488771c844178ae886f7215c3ab418b98b62c1430841878316061c0c1895d0a9d03ce62d80d901860c744fd87670876245c07987ee826304c41bd896e872b20fc1ca45879ffa13142d042ad84fa0ab42c34789854e25e438b42bf8f5e0afa390ce090676257c62d42bf9c12316c5d089db057d183e17981ab10b2183a2c7c2f303561c82171c91d05c50dc6052853106e113ae60984ea807b00f411081d889fb317c02687ec840f27e410382ec833327540cc412d8636183c2c784fd02591dee4128bb3162a1a6a3bcc2b906ee285a005c6dd00151d663ac800a8dbb1bd43ac45678dba1d6226ec94509b90e4662f88350acd0dde5d9837686872bfc1a142af9f563ff47ca84f71dba2c8c1c882ae8ee3206c38490112026213c8028ab1069223cc13e42af9ffa24a44c182af1259036618e80d88eaf418c2628ffd0cb214dc13d87568ec3401423489290db51d5e0f687568eb7278c2c9473b8e721cd439d428ba0e60a2a3a0c73f07b61d023abc3db0ea3418c29687390e8311a439dc68d0da61bf621b832e8db7418c29686da826705ec831852d02661bf20a0cbb30281136626f867b0f1a4044809884f09b2196a37ec6d30d6e1d02147c46d051d161e2c386fc8aef15dc13e469d8c7e2bdc32045d5933e28242de41b79f5206da105c20b11050ad62ea8cf50d390a2e831852d05150ab621181890559063e2f2873a81ab0e9c76e818f0cb60ad478380d51d1d1d0e4aa8b670f111cee18f8b5882eb06940ba46db9096422436d473395362a5c4e98b8e8db71d0c36d873a8e1709ec13e87330aca1c2a3a3c4c50c7d1d0633490890d2e0cba39dc6970cd20cba2a7c54f05fa200c47e4607a112181a399c4c506510a2e39f828a840308e4100470b8a6e0f6c38547058aca1c12398c4df0a6e1cc2382c3db0e0a0cba0b2cec902c91cc6802871707b6039c385c4690e7215f436987408e0b11a436984368df306140c588e6801f005c0d2800e8deb1c0c3a380ba8dbb1c54198887c8db742343e04607a11a181a2bed08b0af91b4e84587c08d6f419c3a84697a1262e6a346d0930df119a684987048c83190438544df89be1c2a32cc7b30e61193e3d987328c7f190439944e38db6138a2a2cba709c509260f582488407080c45041658a8a059205bc35b016d1526466854881d333ac07441ad93f206b22d8c6950b61189641c8ac68c3b258462d42bf8eae0afa041cb0d0105129600884a48a8b063c2a244cb891a171c2654609976e1b72169c5cb0799) (ReplayFast.packedGroup 6 0xac4e789e5012a26a439b872901a902d624e839d001600ac34a803705ee0be40d582410daa0bac3218311063e273c05a40d5891e0e9204fc0530755024651b80f080cb2e6460387f507ba04ac49b89e314422d9c36581970f92029c20d895a806f013c005883918c22ecc04880d5004a28dc1a18037013e03c42c18d15126624e428b8b8b14420c1c4f285cb10162cf401f808f0a02238c0328548806f002c23a8c5b063a002c63080d513b2317c41d8025006e198c12089e514421b2c3aa80a7025e263c368813907e503560278bb3006e002c41c8c6101aa1e544f1810b02ea15444cd89e1180e11d45b3811914420c2c3a589e902d505d6027800b01aa2ecc4f1810b0f2a20e46308c0708ea266c08c8a21116a1d2c0b581a5026905ae01f82f712aa2ecc41c81d504f205bc2b8840b05fa20641ac410b8f2a1d0c4f040d58122002c037cc5b13b201bc62f4091806e1a544ec89e50bfe317a01bc04f001620e46308bb305ee00fc4cd816b13b200dc4f189e513c2317c62d8b6700561e544aa893101aa28dc0788b010576145c1c48243076e024421488e30a91035600589e318c2035423a811881ab002c027883902d600dc62d8955176627844f18b671bf2318408589d91f560ff462f86770e561e54015868f1f2a38244f2899b007e0bdc73e9073180e11d43bc80d5144105ae027800b02162ecc01f82f718c21f442ca8c5b0ae211d40ab8a431441055e3ca8b7b13c62784510849f16ce1d2a06ac6cb032e1d2c2a481570e2a3a3c2b3825d20c63ff40808fe718c240944208b6b0182137c2dd853704fa1d4442b83db01aa206c7108e1f2022054c1c9415781ea0d24130851712d904d612082db127900de005804f18c2276462f802b007e0bdc5d98839006e28dc09a8955013e03c42c183f91a2a145c5c58a2112da288c4f285cb10162cf4338888b02de15741774135801631844ec8c5f006e0d0c51b831d005600fc17b8bb31072090433280a5022a264c4a4891b180e289c5d18a310e16303c3144037863a002c0278c6113b2317c015803f176620e412086650a62029409a899300de25540da8501106e220c04d87ad13ca278401b86cb13fe2d9c3778b8b05de266c0b7855c80df199418e82f7176620e4120811512a225d4281807500de046c513410b8216248208ac665014a204c4c988368217002c49b87d118b61e5448888b3116a288204fc7951222160c45989e313d501c640c888706c2214a01bc31d0a62029453e8993026a20dc5d24031909615f430386fc80171064490803f05ee2ecc08a81570a2a273c04f8c5b160211e40388195022a055c04f8c5b1602278c01f82f70a2a20d40ba80c713d61c444f381570a2a1064490803f001611e44e7817513ca032c03882cb107e1a2c17c82f7048207140ab85150832013c490803f022a002c04f8c5b08f2273c4f18835160205d406389e5019627ac3888b7913b23eac7ca8f071c121c547478e7d02023b746fc843b0d26215c41f80710d16418c296902506be2cc45b08b5f0f9a011423b84731fd20624839866305f20bdc28a807b02d609541bc80cd073e00c42b18569088e00dc17788ad0622171c236810b0555071630183d112e20bbc2078187136106563f2899b13ca012c4df835b032a00fc17b82d7034a06a41f6419592ca09e41f18195018e157c1878a2113ce1c420cac2f709a1061e049807f13dd05d6476815680e310640ab84791766273c17c803f05ee090428a8071009e10640ab81150016027c62d89d91f563a3c4908e7d1c12040438a8b011766273c7ca89e320c614b41208edd1e0e409441f88350fbe0b7c4e880c9018e033419089eb0ad618143b5871120e61abc43088711bf23a8c356865b16ba2d6c1468857031218a47f440718fca266c4f2804b137e0d6c208840f049611b432186570c7a18ec2208095023601c42ef409f85ee0904061831d013e0ba404a86bc82b3180c4f2411582ae01ec08a88ed019a1eda08ac1570866002c3328115098619dc783804f1d1e106449082951c12159c38a825d0ac239f449f850702020904323851502b21a2c4e78f950efa27647d58b6b054e196c5798aef0b4225a4221864306ba07120acc15708661ef208acc5f13b1025628a89e906962232005c04f08321b9c0ab826312ba04541a880c71766203c005876f02b2187461289d113d622bc3a58187168d002e027841904c6055c0ba811506a20dec33b80cd018e03247838df91cfa1edc74786dd01760eb470484e30ac2002c19c89cf1f2a1df44f19063098a3ff48129073012a3eac5b586590a6e1d441ed81ed01823fa415c886c83172c8c251827e812b0dec4078bb312ba1c6c3e98095031617544428195033d0dee4ae8c5f0fa60e421a8c8ed02ad0a9e8129073139e3e541bd427f8a9e2c8a08ac03f05ee1454061811507d6089c223835b107e13e462f804b0fc9098e0ab86b918b505d620c892082af013c6308175072a055c4ec8c5f146e273c6fc80bb180e3b747838e8f05ee00fc13184191241098e73e83ad0d26196c21d8ea11d462bbc417884701862aec33783e308522eec3a9847d06ce07241e34175809e0e540ab82951c121c547838e8f02ea39f40808edd0d2637e421d4175883224820abcc6106a219cc1ca8fe71e0e40940278e8f090a273c38180bb0dba))) (q (q (ReplayFast.packedGroup 6 0x1e478382911db90afe4f1811905b227844f28c5f15ba1e4c62d8531057d0b664f284a715720afa16bc06900c609dc326854c859700fc04685150632032c4eb806912d10afe350853f04c20d7c5a0805f0a710aee29f826106be0d545a042b5802e00441fb83f106ae1ba44b442b180660b42123c75f0e9a068a0f6c9e9007e016443088690d7e271a0d1c1c30d622ae43dc412393c6036c08c8a2113c227944ec8c5f0d4220bc4238aef15e62b0c063812b0f26068c4768c5b0a862aec214896907e60dbc267805f0a6212dc1ab89ff0246089a0abc15718be27620abc229048e0ac406d80e10d2a1a8417981ab04d60e740ab882f108e00fc0f682fd16820db4206875d06fa017c1af835d047d091e3e88c5a82af1a5435082f303563a8c75088a91146036c158800b056a0e74326830d03b6170c5fa860f02fe088c5778af3063e11ec1238aa1117219941f8815707c6261c3978511156a03745688458856b038434a81ab05e60ad413582b90d490ad662d8a8105690ae657d8b0715890ad6050855b07bd0ac606d8695148228dc4f986651256183c16e86491d463a84111817f04fe2bbc579831f096a1ad423642ab93160fbc59740db98b2036a153cbbd09d5036e1538c6100160bcc11b851501b50a9e6308515001608a421882f315e600fc15589cf054e276462f42ab8abe14ca153c03f02d2279451f80cb0a69036e630864b011a13bc24080db00ce25a2152c0db09dd04f66368ab5083e04f2147c0c70f2a111a146cc610c9610cc240427f8a420caa12ccb4f10160962135c0c70f2a0b82131cfe718c20a943b840eb85ea03ac40b417d82fa0e5a12ec749026509564ec8c5e8497230c5f642439c120afa120c965059214f2094c5cb0251072e24380fc81c331640708c5f13b105ce7478e7d02021c5476484f702e5034662c800b01a21c8c17a8a530a0a02340e580fc844300fc0f6c69f0816171419f418b89ee3b747648331068e06c40c541db8b862b820e3c00b18b107160568518836b172c5cb8129973200fc09441a99f2a19dc09b872a832b030c25f418b867620ca03bc15b00ed06260618aba830f0c0c2e5803f0ee9060e13587f71d92002a07acaa5154e03d20b9ce7d031505666368a790b8e07620abc2f514f602a44cc803f02d2170c1d1412987960f8c0b68965038e09da085c6950dc103fe0648456816b11a405a40f38ca2199c06040f18d0e17741c640b58afa212c30380b48063418c296803081ab07b403d40b5886e0cba04ac17316822b942ed407b90ae3ff40784077828e1732039cb890cee09f2037cbb3060a0ac443d400b80de03840054071862e0f8c1e883cb06be172c3f3406f98be2762032c22100e5013e4088500808f0bc44934037848210e2005c00b0eb6002c0388839116e00dc6308a41124a265c0948c0b1826011c037836316ae2e8c4878afb13e9011e038800b006e318452089970cda08a40278bb307ae019417b803f0fa2165462d857102ad00de03880b50056011c348873713ca00dc03880471766125201bc03f00f6025401b40478a2a01c405a802b008e02d428a800b00e21f3c4e7807718b6056418e89ad0cca08dc1b8404785ee00fc2e181ab0152011a05acc5f13b101f64b387670c5617f2038c04f1766002c7838489204a3a3c5fb83d7021619dc05a8e7d007e03cc7fe89e5139e27644f189e1045e28847ca8fab0b2611742a2830b0e5619946058c130dd6316c704879305b21c5408080ab0ac22dac03881830e9e25ec05381870b962e545c88b7920c601f401f82f7012a083c0c4407d9fce152406080d509be0f6c29b8195034a06a44f483f10df626bc2898add0c522aac1e58a63129e104c3c0807d01fe0e820cad0630b9600fc17b8bb31492259413c816f081603d440c865b0a02215c40284e504fa227c3b04187809e002c1eb8a2113c6164c05a810b01e60c2c3758c5b030625ec0538bb317ee0b6403889d91f56273c7ca8f071d1e382438a80ab0ac22dac73e810113c2199433b84890e56151411789e51ffa00fc17b9025111a418c34f87f3093e03d4001865b10ae09ec320853703123f9c156827d07b640140c382f716862d2c2db8b3502de0d7c0ee8245094a0e642af85f6830f41cc23486db125240448098707120e134c4b281870b8e1724147418985f210cc4f689af12ca061c25e84c10b8e0a3a0c1c04f00162ecc5fb810b016a03cc1eb8a210616278c2c986eb18b60b6403889d91f56273c7ca8f071d1e382438a80ab0ac22dac73e810113c2199433b84890e5615144f28ffd007e40946308fe90a2a10cc04a84d90182035483180cb098614dc1ed89690cb6215c13e85870e6a1b6c4a384ef06be2e0c2a68a4880e308bc4f2803f05ee1a542e181ab0b2a244c5bd8b810c620b7c0b785b906421e2c038417596fa01c2079c00b07ae283445e8a20816b042c027800b07ae2fdc5d9882512421fd45cc86951442278c4f0822f0616296445e8545127619b407982b505b205d434a804f016a26243bd417598c225ec45580a7112a108450185008217317c4ec404587e21b24363804481ff1f141a740f1855a060c1b240d59ffa206c384884f11d640144b48576816b06fc0de81db1239011e0eb839d008e03fa01bc2f712ca13444e0400b816a002c01b851512420bdc01f807b093a) (ReplayFast.packedGroup 6 0x8dc08b812311c9045e34a82f5015208dc17081aa82171a5423340a98d2a119c06182370d2a09540158b0b01520b7c0d54109819215b2077c00b18b102a607780a918b503be4ec8c5e81530b1405482f50642170c01f882517661084058855f015203340648b9918c22fd415380c71482005c48080ef06be269c439823f16b62d743af8ab915d61f1442d40b1821e270c408861081530bd402d83210d2a08dc085858f035618c42e1803f019a032462d81db14f602a44d5833f04aa157c1d88bb3089200cc08b8a410442017c1af835b165a04240ba405b98b2049462f839d0246318432582bd059a08dc00585bf0c1a14540468319016210cc146847f00b629cc20981070052100c08f8b8c824b095462c800b0246318404682bd0c1a192c4e2843316e611fa091c2bd05920b34190869518b20c7462d87a9024623244658a2082472fd43ca8a41024626642e1816f02d6109c3c28a20824720e43ca8b990842136c2228a2082270bd417140f58a6a0c0c31c88b881b7317c2eb8584815f2fd460d824a812b317c2f0859680f32e640c3406b85063182022c45704a900ce63083e90c6d002662c8009001a004c00a80810fdd00be324864504fd00260ab804513b23eac62f80e1139e06a47ca89e113ca418c27f86770d4200fc81282371522002c764837f108e20bc06d884305e639f46fc82cb0dea0eb47f38845001229045228a371ffa19ec29b802f01c240944ec8fab18be06a44288847105e036c4218a371ffa19ec29b8a4100163b24548837f0dea21143508e7d075a05747ca867702ae2bbc7518315070e13dc4b483e301ea316c704823904b62dac060881b07b61cec494900504fa215c2648f071766202c4aa873714be18bc1ab81ec805f0d2401781891c1100be4fb8ffd1bf23b2473e820116d6030440d83db0e721cec3468929065e401421b827d0da6215c23484c920e626441bc8661118d002635082f3001608dc4ec8c5f13ca055c07089cf0596011441a830f007e036c7518ea1114622a4035808f00120c540f38969015e0d7c1ab89e903da0b442af802f006611f462d8aed0572316c56e81c106420a3a004c06b011e0bcc005823713b2317c4f289cf0596036c7518ea1114622a4417884706920bf403c811301b6262c010823700160bcc575899500c6052c16b86490c8a2dbc21680090129044e155816f126903d662f8a3706da29144de40af95de317c18a83e30c5e172c3f2406b85e6002c11b89d918be27944e782cb01b63a8c75088a3115220bc42380af05e6002c11b89d918be27944e782cb008a20d401f80db02fe3a8c75088a3044622a4577831512d20f8c07a864d18062ff4035854306ce10ac3388bb7133503d657789d918be0c541f189690d420bcc005823713ca273c16580db1d4203d457789d918be0c541f189690d420bcc005823713ca273c1658045106a0c3c01f80db105e211c5798ea315da2b0c33880e307a2172c4cd860103da0b441af8b3510ce209c0198b4d08be068a07ac53f05760d7c288851d00be18bc1b68b51085a073c32281130a3102be1a482fd010e262c03c82610d86265414082d680f3021c070823700160bcc3268adb00c6030c063899518b60ae456e406b906a00fc34c8009176e266c338862f0a22147455a80dd0caa2b4410f404593b23eac62f815701c2273c0d48f9513c6279483186770d4200fc81282371522002c764837f108e20bc06d884305e639f47518ea1114622a45778af31442046403c89e301b628844e789e5007e276462f8aef15e6048c07a812515da038c04389d918be0dd400b8011007e08dc00582f302fe3a8c750822315de2bcc071863313ae316c031805d029601ac3248653015e2154022412593b2317c21f80e101b60464417884715ba129c15a842916021b5c62d874d01862aec1a440f5801603d4046851507fe0ac207ac9d918be03d4092849b0eee0a6c168412593b2317c01586a1024627947518c5b12aa07b462d89e301b60464510803f046e002c179882f108e091c1a482fd15b62804544898b0c9a0534576853f032e1ac207ac6a1024627644f28ea301ea0afc4f48c5f046e2bbc57980c309362aec113877705a20f8c092812702ce101a15fc1ed057e03342af877705350afe4f180db0232288401f823700160bcc0bf8ea31d42088c30582270d160c84123834915b62a243228ab481eb276462f89e915de2bcc62d80c309362aec3bb82d107e615cc4744079a0e62ecc6fc86f5108a0b2c7f382e90042103433784f70e9a03d403c8b6b0182193c29b82bf000a2ecc4e789e5007e40944218bf51a42300c5fe875107b6206c7fe84290a3e10bc1b3842b0ce2181442f899a857f0b6415f8aed15ca2bac561867101c60f442e58737133607b41af8b3510be2d3422f84a903462564214829481eb038451080db1d463a84010866f0e9a276462f82f3001608dc4f289cf05962ecc4f18119007e228c11188a901ea3a8c75086a1004219bc179800b046e276462f89e5139e0b2c01f80db15de2bcc5768ac30c6619c40718c5b133607b442f824681eb150c15f80f50c9a2b141378a050012073c33885110a3a2b42174c00b01c208dc06d82f31d463a8445188a912d22d04043898b16be0b5c50089950186031c56e8c5b15f62c1c562854d126901e612d85610fee)) (q (ReplayFast.packedGroup 6 0x9f4802800918b200fc20688eb01ce24a439c81250e6a1d2436987010cd21b3419786ff0d2e04048448e8f109611440f787fd20e5022e0598e8f02021bfc03a86cd0e0203b44f781d3107e172c3f240298052006410688cb144100a64ec906301c240947fe8f9500b6316409b8e7d01de007c118807d1c12062c3be800d1fce19dc7d58b6b0182137c29b8ec91dba0cec3fb800909ee00640b78c6114823c1c06c808b16463a3c03d810107b61bfc03a86cd0e0203e462c810913d200040d2804501b23a3c01f8e7d01de223401489e30b9641cc279862f07962bb405b40f998b200fc18181d503ba1b3c2e4831f042a097204cc67f013103b6831873500b61b6c070902520e6063c10d813281671dcc228407d8cca3164084830301860c74052852b05fe01f2057c01f046231641818c5b01860c74057800d18c219cc059867701de3b2400f8edd1cfa382c19d87f71f2a016c62c813703161df462d813f01c2409400484f7001a3f9c63090631bf21eec37984d50f1a0ca429b89d913c627847d5846510ae3c1c287827d00ea3a3c3c4804307b604ca059cc5f13b102be08480a50cca095407c812f00fa0db420e401f801a31845fa801e80cf0bd404080c901f900660068c6100322fd400f405d8056276462f4019803220e402e401980ce172c62c800d18c22fd40f1803f00ba03bc17a822f003229044ec8c5f13ca278c4f0802b0ce20f2c2328413081e10440858acd0a6a1924322846d0a760a5c0538811167a207449781ca80cf017402d8067001a31845208bf50b6e1c3c02e89e3167229da033c83917150176057805d00cd02be12a89e501de00346308bf503c6022c62c803f003202cc62c803f07a225c41e4840f0216172405740b387960d7c059408b98b2103c208810b0c2e1924045405d98b2030c62d80cd01921ddc12a80c70cc60384077822f003200346308bf503c6290401f829b0abe115c224874506ea0dac1af8b2d0b960f2c209840f0822042c324864508da14f429d83e30fae0174043899515b9019e077805b001a31845fa81e31fce41cc0338c5901b2016c62c80ef05ea00640068c6117ea078c0648255028215fc01f819d017e185c3138aa1021608ac2af804501c60f3c3c8868480cf3a3c0a08e7d13b200a67ca8f071d920dfc0d8856109ee3b74004893f0c2a1fdc591878d0eca316409b877d01c240948318c5f1f5619dc42b869d04fa14dc3c483db08d21b6c1d680748033016c0068c6117ea007c0778fe703c600644ec80291c12021462f86771f563e547838ec906620d1c0d8856116d6030462d84f71dba31640d489e505ea0024284902514822bb4155851d190614448318141054e39f419d87f71646215c34e827d0a6e1e241ed80670cc608dc0ce8181063602fc0cd82970d160a8c0ac40679d1e040403a813301da22345ca80ff18b238841c3825703ea103403340ff9bf2010a076c05b18b203bc764800d18c23f9c5fa81e31f2a1424812800900323c1c4ec8fab18be19dc00f8edd09ee38241988347036215845b580c106761fdc591885704fa1e241ed906303521a7429b810100ea04cc07f8df901da387c02140ff98b6279417a823714822bb41558c8305c2185c085806716c206446fc804281b30c6c28640af8c2e022e322846d08a5021662f86771f563e547838ec906620d1c0d8856116d6030427b8edd18b206a40048509204a418c83981411cfa0cec3fb8b2310ae1a7413e85370f120f6c23486db00ea0404747819d06361b3c6fc80ed047901d662f86771f563e5427b8b2310ae09f476486ff055e1b343398674805300346308bf5003e278400c8c590a122bb452080290a1e0a540728b0115ba1e9c3d285c08053316400c8bbb111a276462f800d18c22fd40f1849b0b96279400c80ef046e31646418aed148200a4517889280530a541728bbb1076185c30f862b034a042c11680670c5e0b445b0838506ae10a40018a4e803f306c51789848033278c4f0846500321e54491879918b62074408801e803300346308a41015e2fd44f189e108ca2b344ec8c5f005629dc62c82f5046e01d40068c6114822bb402d8bf518b2142456e8afb13c627842328029133a29dc14380af159a08dc1558c0b010a316400c80210976027429d82c902821cdc0b5408581160c5c25582fd0e1a24441f38bb30109022e0068c6114822bb402d8bf518b214244f189e108ca00a44ce830b15ba129c53b89d918be279464183e300ce2ce43c3849500060bbc29c89ff00be322c1ab83c30ae227a40ec407598b6306419b85030ece08ec06c862b00ea08d2042cb1304a2243a033c1e3165e16dc1af82d28053109c510401f801a318452080af046e08ea006cc59001a2fd40778a5302de078c28a89d918be08dc181808d0c96007c0148c5901de276462f864b011a0f6407f845701460212014c08b02521a12006c00d18be2762006cc590a2a03bc62c82f5011a296c32582370866120408f806705de0f6401c86a70abe041c0148127001a028c119412788ae27a44e341258e7205ec35b86d3211219a434b832e82470b04406411f854a120208bc9ff0a7201645d985cf0bc60a741518ad1098e04f2085c22f0826103407a405b80b63162054c3e30805016e34a80a90aaa155c2af8109123a044c02d8a288153042c63086950152) (ReplayFast.packedGroup 6 0x317c4e7840d0b1a18bc06785bf0bba168c2d38c61056e2dfc5c089e113c60014117840700b2060c525895511b216f40c082468307316c35541818cca045e0528116811708bc1cd859d011505fe5b5867b018214dc40d83db016d04b628a808d0c9604b2071c45701c60b420bec17d18b620e45d98535045e199400f8115063905f662f89d88153317c1ce80a882f70c0c0b489b481f7207c07d417598be27620b5cc5f13b103b65b5872710ae03b2048caed0a1202420b3c55b004d048e14482c3024504b6011846a806708a409640118022005c019415b82b6051c1bb41658d1617ac192406780ce3162085c2f50016183207cc10b01f1055e2148529096102c60d380b080eb044403a4127807e049a0a6c24318b104ae095820682970bd40ca40eb845203aa023c229008d04fe00687e2827b00343db4041846e0102078c32d01e104ee00685fa826f08bc00689088267002c505412f886600343de407380e606da094c6a918b104960058a52823f1c8c62c411b9d1e1ebc0b2410b82160cba005c00b18b104460058c588217003421b4103801a05f205ac00d016900c6006803081ff00341454037801a00da07cc00d0d1903d6006873a81db00343ab40b7801a1d42059c00d092102be00682dc8117003420b4085801a0eca041c00d092d01f600689b280f700341264071801a17c202dc00d04c9014600687be808700340884041801a28b2014c00d0f7d009e00686e2803f25544d0895a8033316c580876b0b321abc19086ce801b016c0a089e513b200640068c6114822fd400f8bed183608bc4ec8c5f140e01f200cc00d18c2290402d8bf5003e2fb44e78f9518b204dc73e80ef183638240c5877d004e017c1af8bb3060600640b7822f11de19b401f8fe718be3eac33b8b6b0182010c8398a071826302c7fe84df005200346308bf5003e016c0218c5f1c12316c520802700be0d7c5d98bed139e31640778303003205bc60d822f11de00fc7f38aed0a3a0f0c1e283bd047e23c419f81d30cde09bc13b80850082040c322829d16260dcc13f8284805301c402280790eea17ac2e9885d0b9200a441f826f03ba0c0430d802f040501167f38e7d01de38240c58f951f562dac0608ec91dba0cec3fb8c5b09ee31641818c6120c63a3c080800901c22e84131902509aa0ed41ed885708d209f436d900500ea24a478388430e6e15c40e9404398be00346308a41004e017c1af80ef17ea08bc62c8303003205bc2f285d10132010c57685110275010e62d801f18be009c2f3800d18c2290402f835f17662fd45f689cf18b203bc181801902de08bc477803f16862d2c59a85cb0236074c41f89b90aba1402020c9e90211009e02d8c5913b2317c0068c6114822fd400f8bed139e3eac0d4867713ca3e540778c1b1d9239f449f834703623b7401f8303003205bc7f39063140e3ff4020805b0032009c594883f0fc901060ea81dd0b92171c0208e8f0e6e3c1c0708295001215848128e090c2a2dac08087f70182098c37f807509be0ed41ed86cd0e0203b2020cc5f060605bc11788ef0ee60814206836d0a722d44456802f0699009e02d89d918be27940068c6114822fd400f8bed139e31640778303003205bc11788ef0cda281c013800d18c2290402d8bf5003e2fb46058c13140e27944e78c5901de0c0c00c816f183608bc477803f11e2145c01485cb03a61a0c28b800d18c22fd400f89d918be27945208bed139e31640778303003205bc60d822f11de19b401f85cb03a619c41e580f5081e104402886490c8a2a7c236402784de09dc2bc861b0c321924322829d07c6100c0138c5f18b200fc1b4853904fe171c19f8987113a27a2013c5351656009c2e5883f0fc900a64ec8c5f13ca3164478851700e22b0c5728aeb169a023c4f1830302de2cd434f8b3916b62e2c41f81f903ba28841c186b30ff61ffc22f81d10bea17e4351802918be105451940298d820104372401f939e022c4ec894b1e0e020c07090250cee00347f380ef003e13dc7648e7d127e0d1c0d8800900b6316476e8c61015e00a46fc818304b63e547d58b6b01822c8c42b827d0f120f6c83181370efa19cc194853700f6042458089e301320c0c00c816f046223bc1068bdd007e2fd452085cb039202cc8398245031e278434f80450f2629dc2898bbb00e238240c883a700ea04cc02182491d1d02ce03d81c900b6172c07090250cee00347f380ef003e13dc7648e7d127e0d1c0d8800918b23b7463080af005237e40c1825b1f2a3eac5b580c11646215c13e878907b6418c09b877d0ce60ca429b8b0113c60c0c00c816f046223bc1068bdd007e2fd4520846913c21b6c34f879314ee01d428989e5177601c47048191074d020e03d801f0cca016c62c8109015e00a458080e113c603bc181801902de08c4477820d007e00346308bf514820cfc38c883f13d2011400080830f260bb407284f30a2606e4575854900e226e4399842914fa253c43c408b98be276203dc05b18b200fc181801902de27bc0e9883f0b961f92014c67700b63164077809901c240940048303003205bc118801f11de13dc76e8f95026e00fc73e800d18c23f9c8318ec91ffa01f4704818b06761df43fb802913b226445b48fab1646030403d84df076a0f6c04586771f563e5476e8e7d06761fdc27b8b2310ae)))) (q (q (ReplayFast.packedGroup 6 0x41cc0338ffd0cf614dc05b83db103603045b585611e0e1e5427d88d304a21e5c1548afb0246290c0d6816f0b360112044cbb3149601643f28c591242172c38c808880170164035880f1766257450e8c5f18b21f94025888b12421e742e58719007e08dc40a805907e227941e58671011202e4038800b004d028e38c823705ea316c050853101862384168813106e601f40b680c503a6222c4448217015a0c8455e80590a321a2c22d834480fb0f8c20383cd009a0d5c177406b873e2342005c40f0822026417a868b056631b410e89c10a160b1c0b680f6800f002c0088921046e1f944078bb312ba287440a805918b2266c38c89e510ca20ac4458b9518be022400a88d107e2026401f82f51602019c3bb83f7010a04f403e807106be1a2c326806b0a2e2b0c1e588f50566001c39980a280d728dc03584f5120a10a2044cc5918be042409340678022316451b84630d5a277c18a8b1f163a2d340da85170a2a1152031c9cf01ae20e47838e7d127e3b241a380090c2a21142b083d3106a004441e8fe701a204648128c59021602341818f95007e145433b89d91f56018c4f289e10196039406e907301da13740808e09018602242ba40639fce316428a803f024a05bc11b83ff011a192c1818011122a29ac4ca806700c6115c0da8b2c81af31641818fe7011a192c1178273007e0ffc4f287e500d3316428a808d009606d41ad80690abe035a06ecc5907fe10fc2af88ec81af023428a8106805700ac12a40d380a605f2067c5170c6502be62f89d8811f08bc36c827b1fce108c50a84ac81033b7444d405f8b8e07a2008cc59002231840888c5907fe157c476404581de08bc029853502fa017c332830313e219344aa803f176620e44ec8c5f13ca266c0578045010202840528767011e2ecc41c8a4b101e23dc2808911109a07b2047c53b0639020602280ef045e014c29a817d00be199418189f10c9a255401f8bb31072276462f89e5133602bc0408a4b101e23dc02c8501122200ac08488d1109a1c640f683f106e601044638a27018a0bba040c0ef045e014c29a817d00be199418189f10c9a255401f8bb31072266c040816f02da102c17785a9062a1e7c34d88110a0220640eb82c8810320e45d980ef0606014c29a822f1336279401f89f10c9a0c64332805f02fa23bc13b82ef011e02040698219012615c458982970e26033c5468965059103160b6855c808b03bc11780530a6a05f402f8665060627c43268955139e00fc5d9883913b2317c4f2899b015e3ff418c824f008a05c418a82ef02da15e40478081018a02942988a7d14aa0cf4257815713e61522062c1c3039a1c4c062876315e227e44f040c5819e034a022c0ef045e0c0c18c80c5008a02944c085e310221c3433c4045818a093c01f8c5f0cee3eac0d48fe720e61f740c2891f0816210c0b7833f035619ec02240d383a6077c23081a7035e16d40b340cf8432024c28082931016029c08c849903e61522062c80f16c902be4e78bb3107203bc18c8b0111aa02441e4835f0146277c5428a99153a204440789810fb9028e51b8b4d0b66115413b863309d22bac1c5408b82da01e42db8b6302ed017e02980ef0a6a08bc63083030631014e00289d880932544448882902560bf2010c8390c5900160118c5f081a27940968c61000a19941b6808b004220e402489cf007e317c1b68665004610344f2812d18c2129c293853118b6014c62f83fb176603bc764808b1cfa24fc1a385311c120cec42280211d1e040462d8527204a20e44e7803f004610347d581a91f2a27940968c6111d63f9c21184f720c6039c004810911a2251412d8b6b01820ca429b805f007e02444cd83ca80bf3ff440d83db0e7203e4369846920e615a414d805f034a003409a405f938e0fc41b54053866a255c02985cb144d014e20689870796145c0488add148a26ba024c409080e2ecc02c80491072273c2068a3700be0d5c0518c5b0142014c16881b30e310126024836d0cca02944b380af096d012662d89550422031405389570d62053c5648ab905fa01240f981e10d89031625b80d3015f27cc25c40a3907200fc04881b30795015626a8009174100860458e7d18be0db43328023139e10347d581a91f2a27844f189e5025a31844758fe7084603bc11788fb0a8e2a3c06290630a4214c429790251c12028c62f85310a5e23ec1b686650042016402a8957015e27e42918953061e22941f888f9118a026459e84cd02de2842057c22f03fe07f2051c33309e22ecc2e99073014602bc29889f912a6067406785cb04d2290c3b48291044a2b7443c8a6d14d228e2067c52f0a4200fc20689870c5e0f2c0a480dd0a3a05640178458815f1f2c0c588cf02fd028e01f82a3053a2b4455a85c90795022e0118b99105a2ecc5c5402398be273c20689e113c627940968c61045e2dfc5bd80231486291451b866506da259c0578c5b0c9a022c15b887306be2554317858d066a16f2045c5c3007e261c31784b306be0d5c0518b2d13d20cfa011c9cf16f6317c20689e5025a318411780d713ca04b404580cf0a7204b44f2808b019e317c15b8b7f000a008401184a7015214c402c8c5b162625540c040d781c2170c3ae862f15ba0d7c06b859d0b46169c3d883df1675060631a886a819f317c630840d019e129c3ae8adc819f) (q (ReplayFast.packedGroup 6 0x4bc7f384f7000a003c70487151dba3b243fb8e8f124239f408080550156096c7d586510bda0ea41dc87270a5a418c1178bb300223164783800901c21bfc8128b8900e61a743c4853707b600bc07f879d010a20fc2ef8169048900be0088f0700120384017404b800a3a3c000800f1c121c5405583a909ee3b7476487f704b60ee402a872700223eac32885ed1f2a215c34e9063076a14b45d9899b0e6e20fc783811f001200ba021c0051d1e00040078e090e2a02ac1d484f71dba3b243fb825b0772050473e810100aa1c9c0088c5b00c63eac32885ed1766273c7ca88570d3a418c33b827d0f120ed462c803f0a5a2bcc20983cb13361cdc41f8f070073047c017d02507b601d407a400f80020c7411b800f1072276462f8bb318b21994052844d0a76014c3ca891b0229003e4ec8c5f000208dc0528665063a3164226853b06da29f44fe853102120bd40618447107e273c3f285cb007e279403e8226800b02bc0e3800502524094000831b18b20bd4783822f1d922ecc00890630282273c73e8f9501b202fc287857f01922764063868b1c1227947d5818b067606a45b5808110ae023c34e8537005e172c4cd89e11102149443a826701aa00e400783db07c623fc05b86df20e61eac310402f805e3162002c00513b100e611786650975001662c88fb0002004462c83e713ca01e40b7808b0f2a08bc62c8665097600143c881f70611001600282ee806b14d414c85a900fe024c0e94007907225444454001800e00040b08a208003316401a80c9000224840ce803f000e2ecc0c6899b13820cfc0f5850d13c606b201ac0011242067462c803f000e27645d989e513c2288429285cb13820cfc0f5827507ca1a2c017c03f033a27040f781f10412052404c857f18be015c201802f05660f8c04381328003001c00088351441001e4e7804b18b2276462f830b000e24848318677007200440778ec91cfa24fc1a380e1204a08dc0048ffd1f563e540d4804318b206a47ca9063007e026433b8ec91cfa24fc1a380e1204a08dc17a8011006a04842bf810302ca0674704866b067621142b08b6b0cb214dc07f83db103603047f3864b0a2a0ffc09f827113ca094c1e740439d1e000430a883f0c4a1f7c4228e09019a15840808b6b09ba215c13d869d01aa14dc1ed80ff0eee0f54021404b807224844ec8c5f18b23c1c4c888390e6e00045a4819d03d628a201cc92101c2316417a801114860c2c4ec8c5f176619fc4e7803f13ca00e462d878f20c6012c783899110721cdc16d80010d7e11bc0a4806505f5012e4e78f9513b23eac00880ef1d92248473e893f068e00e4704833b108a15845b58c5b0f1e1da44ae8c5f0cee31640d4868b0cfe14b407090250012001c7fe830b009605140a1842500be317c4f28c59007e1a2c33f82f5006a0c4c0ce800f040a052416885cb11021ac435781550dbe0acc1a0405f9d1e018c08080c109ba137c06a88570a6e0f6c13e80f505aa1b346fc811c809700e462d878f0ed225744ec8c5f061624844f2867f01c208dc62c82f5002203bc5218bb300be00d400783f105a2019456e86af0a2e21dc440804b133602e45a4805700e2082413f405f939e3e544ec8fab01de3b244908e7d127e0d1c01c8e09067621142b08b6b18b6316401f8c5f0cee06a4345867f0a5a038481282f50012001c7fe8e8f0002018c080883f0182137426f80d510ae14dc1ed827d01ea4014494901120261c1c26584d300be2592032cc5f006a0b442bf84a700ca1b7c086805680cb317c1f882d106e61b7c20784130caa1f5a007c68b0cfe08dc62f8ba903ca07c40f7800f0806184c4e4405798be00d438c8b4905a20dcc4ee403993b2316406183e118be14c462c80c312420bd45d9800113362794191857f00ae067454a89ff01360bba003c76d002228f40af815d13b2316407082f5007220e44608799004a001c243810501a600fc06780e48073316407089d900ce273c00880ef18b20bd411b80e10c121db418589d918be00fc032864b011a049418c851507fe05bc22b80cb00d216dc01c80c3029601b2032c92118b200fc4ec8c5f0cee3eac0d48f951e0e004451e80ef20c63b2473e893f068e038481280090a5a1db4339815f061605747f3806500d6316406183e080d7316c704878f16021be4072833b02c6126428b8df9108a016443b81730ac201ac74785ed10ae03cc3bb827d0c7e1e2429b83db01ea0b54366811d1c3e27dc0c88153062e0a6c0714067800e143c000400798be0c2c5d9879d18b224843f285cb0e32115c01f82f5002218243b68a3d02be05744078c5b00722574003878f16020394356819d017a1e0c45285e70932145c2278671010e03ea032cc59101e309407086090eda135c01c80c307c100e60088a3d02be057462d878f1602039424c8aeb15ca201a00ac03902720192005c66d1399000612a89e513b22ecc3ce8c590fca00fc2e58921101e03bc0518a4b00163eac5d98c590a2a3f9c28880091d1e248473e893f0c2a02643f285cb0e3200fc070823705ea203c525850100b201ac1f88089002a000403386610eee0fdc042807106d20ef4201867d043a270428582c702da01ec07b4067a0c6004440787e5172a2ecc5d188650b3e2574280815b18b21e740d486771d1e03bc764837f108a40947ca85cb1242) (ReplayFast.packedGroup 6 0x640078c59000e02840008695046e002c001800509da20844a8809f002a156c1ef8a21173220ac0a3812b09250066630808d0276027c2ec401598b2028434a8237013e156c5cc83df07b9003e0058003000a13b44078951001e20844248bb31115003e00787991441003e0018951000a13b4410893111822882003c003000a316c0058951001e31843ca880f173200545d9800713c201dc4248bb4802b13b4410880f12a22ecc4f080770b6e2d7c024400f81660002005c001056d00160b58c59139e00fc00085c301de0e740078001073a31640bd803f0b8620e45d983030006203c4a880191056001c00280a10a622a043f8855b07e20dcc1b4800b000206aa005c965007a0bbc18a800b00c1001662c800102f600142d781af0b6a0fc4014400598b2000400189cf18b620e43ca801500322ecc20281190332139c0108059101e001c4a8882b007e170c18181d712ca22a4451821d003617742d1800480370e7407080a9062a067c4e685ad0035003e630864b0866083c4be822f06ba003c04b401b982218a200cc00118b200fc2e1883917660c0c001880f12a217840d0890d03ae0cfc0f7820b0032000462c87d88033316c4ec870d01520c543c38b7b0b6d00562e1880f117e0ebc35d401187e20102001c0af18b2000c3ca80c718b614c42f9800101e21d9c05087990f36199411785bf073a0c0c00c8381156e0c3c2ab872d02f60bb4177882113aa045a001c001015e0adc057800118b2000c05087670ff1000e0778ec91d1e273c0578003107200041ce80b318c213dc76e8c5918b638244aa82f5005a1fdc04080551322040434a85b10356042432e8047063e170c01f8e7d08422ecc05889e1000a16e42aa855b138e09b40378059008a290c4438863048e2c1c57d8897158a2a32002c39d0b7e173c2ce813711ea2ad41e5400390723ff44e780af0cee038400080ef01663f9c7ca89d91f56215c13e900518b206a46308665045e13dc76e90631d92409401a801f1766008c04a8e8f06fe06c40018413002a17a44c0400398b6382401687f704b61d943c6800501aa14dc1ed80030826007c000839d06f2175c008833512ae037a001ce8f003a006c4118af30006418c07080ef204a41cc296873f016a24a41dd88430d9a197c73e8df90dd9008e5d980e101de08bc3328035003e3ff44e780af0cee00040598fe71f2a27647d5885704fa401462c81a9073a318427b8edd20c63b248128023014a14c401789810bc614b405d8e8f102201643fb80ab11160d4c12d819320e61d943c68b9d000a0354494853707b61cd41e0803080472ecc07080ef045e199401a8ffd139e02bc33b800101663f9c7ca89d91f56215c13e900518b206a41ce8c6109ee3b748318ec9204a316c70482f5066200b438f87f704b61d943c6800501aa14dc1ed852d0e72008c62d801f00022e7438680df014e053c15b4023925202d48398379004616ac01c8001056d00e601c85d7115a00042a58c59015e16fc0bc843d0af616042364039803e316417788b9062a23bc241809d0c9a05bc40885e30816222c386821316f500d65d9829f015e273c15083e3053a0a8c4ec8001073a31642df803500b202a42e785dd156a09fc56889ff080205441938535091600ec2a085890b16014201ac29f053a0a8c15089d9015e273c0008c59007200ec01a85cf0bba163455a8540806b03840778ec913b200044e78c5900720254747837f036200ec14f80af05420f8c14e82a31ffa19dc0598fe71f2a3eac42b827d200a06a41ce85bf18c213dc76e9063204a13f462d8e0912aa00b410887f7113e096c33d8929055a14dc29685c107b61ce405a9073006a290c51040398002008c29a4035873a0de42eb80db115a0df42978aed0e7900560268014805f1d9c0008c5903420efc2b7402d8e2a0ada00ccc590ece286a00bc7890aca3182009c01700260c0c2e1803f0702270c2ac8899009d00462538c5f06f200b2007c30302da07140e940098f1a0ca2002c27b0d390006077825513ca418c0028e8f0002003c704871501560ea427b8edd1d921fdc12d83b9002219dc00489d9000a3a3c0078c5b0282018c00084f71c121c5476e8ec90fee39f408080550156096c7d5865118b200fc33b8011139e3e5442b827d0f12012c00c85090ce2010c0a089cf000a3a3c000800f1c121c5405584f71dba3b243fb825b1cfa040402a801118b6018c7d586511f2a215c33b827d0f123164181803f0cca08bc4f8864d0c8a192401780051d1e00040078e090e2a02ac1d484f71dba3b243fb825b0772015439380111f5619442f68f9510ae1a7483183b50a5a2ecc2e5899b0e6e1a7c41f8f07168200e2017c3cb006a103c208846c80330004002800f1c121c5476e8ec90fee418c2968e8f028239f408089cf002213dc02a80ab04b63eac3288f9510ae09f43c483a907721c9c2f6869d076a00bc0258c59060600fc332822f18b640941ed80f5016e41cc16780990d160b6c120894304f212344dc8929012225ca004c12f12423f9c73e810100aa1c9c4ec8fab0bda194400489cf1f2a215c13e869d0f120ed462c89e1001e316c3ca873712aa2484181803f000219942969063045e0014070805d0212026438c902507b603d407f80850482063c4f4812705a2123402c806f125200644b940098002))) (q (q (ReplayFast.packedGroup 4 0xcc41a3800f0e2a211478385610de21c943be80b31fce002429b90730a5a1cfc3c681090cca13dc17a869504aa19dc7478a3718b62c047d5885704fa164456e80171bf22b9457583db016a0eec366843500223b740a685c3035600fc003897f09c10046001800d18b62c04407876f184a182426b88070931003e00082b718be2762006cc5900021f42005c0010016316c3e88c588017000400580c70f2a1a541c7400b8016316417a803f001a000434a838f00062c044e780eb012205d40dd85b100890036630808d0a2a03f2005c00d0016000c51b8c6101660002005c00b01923162006c003001a1fa462c80c2801b000c006800101de3b240408695006602ea006cf070049002e62f800b18b2030a005cc5900021a54066800b1c120004066855b0d2a000c4c889cf073a038458080ef1d9200342d88000801b200456e871515da37e40408b1b0236309412f82568017318400080c90ab604ea002c665000a0b7a003c38f021e03340084005821206f40df80108007000c000869518b206ac1c780cd01d20014001800108e21a540d582e718b20e3c06683f1021e07ec0748c5b046e2ecc00388250025001e00180010d2a06ac62c838f019a0fc40b482f513310016006896a8007000c00082550b61000e12a800118b208dc0158695000e) (ReplayFast.packedGroup 2 0x9541ce80030b7e0014188831f000e042417a80010d2a08dc0068c5b018e09ac08981bd037e15540134007800e152c2eb8379006e016c25088f508122762003c0010d2a08dc00283210006003462d80070e361a045df89a504ce2a4c12c40078002418c07090250016000c33989cf1f2a03bc764800d1c12)) (q (ReplayFast.packedGroup 1 0x1a540008003045e09542eb854b073a020c042844b1281000e002800f04aa31644e78003001a316c5808795000202440dd8044800b31640008695046e) (ReplayFast.packedGroup 0 0x1000602cc63040038002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008a4080008000000800010000000000800100080200008a0200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008a4080008000000800010000000000800100080200008a0200000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008a4080008000000800010000000000800100080200008a0200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 55, 59, 77, 87, 100, 115, 156, 175, 203, 219, 226, 229, 231, 235, 250] 0x40008a4080008000000800010000000000800100080200008a0200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 101 ≠ false
    have hv : Q7.OrbitH7.ext p d 101 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j8.mp hpred)
