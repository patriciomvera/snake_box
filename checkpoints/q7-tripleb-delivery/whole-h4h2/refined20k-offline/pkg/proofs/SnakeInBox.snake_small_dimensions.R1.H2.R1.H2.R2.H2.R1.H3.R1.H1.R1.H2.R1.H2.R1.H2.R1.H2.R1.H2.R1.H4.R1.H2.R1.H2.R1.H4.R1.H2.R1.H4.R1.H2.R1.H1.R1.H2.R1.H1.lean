import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xfa1742a81d) (leaf 0xc758723e))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1de3b4758e3)) (.fork (leaf 0x1a224447889) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1da3344684d)) (.fork (leaf 0xde1ac3382f) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x18620c21803)) (.fork (leaf 0x16e2bc548a7) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1ce1dc33863) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1be35c69857)) (.fork (leaf 0xf61ac2d83b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1de2fc588af) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xe619431843) (leaf 0xd55a3344))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1da3345686d)) (.fork (leaf 0x16e27c4b817) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1a233c64851)) (.fork (leaf 0xf21dc39857) (leaf 0x106605408))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x20230440841)) (.fork (leaf 0x1762bc5588b) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1d61ec3686b) (leaf 0xeddd43a6))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1c22844f89d) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1922a444809) (leaf 0x11de34270))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xb6d66234)) (leaf 0x1e22c4568a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 24 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 17 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1822e45a899)) (.fork (leaf 0xfe17c2b81f) (leaf 0xced96242))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1aa2744a893) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1de37c6784f)) (.fork (leaf 0x1e61d439853) (leaf 0x1308b0))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1422741081d)) (.fork (leaf 0x1d22a452889) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1c631461883)) (.fork (leaf 0xf21a433865) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1be2fc4f89b) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1b235c64859)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x1ee3cc6b8d3)) (leaf 0x3b85f0b015e2a85302e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x17a2d44e83d)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x2023c4688b1)) (.fork (leaf 0x17627c4d893) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1e635c69893)) (.fork (leaf 0x1021e43a859) (leaf 0x133836))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xea1cc32863)) (.fork (leaf 0x1da2c45682d) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x19e3346588b)) (.fork (leaf 0xfa1b435865) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x87)) (.fork (leaf 0x15629451883) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1e63ac71863)) (.fork (leaf 0x15a2744680d) (leaf 0x125643484))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xbfd782ee)) (leaf 0x3d05e0b816a2c84a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 4 4 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1722dc5a839)) (.fork (leaf 0xfe17c2d857) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1de3ac7186b)) (.fork (leaf 0x13625c49883) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1a233c6388f)) (.fork (leaf 0xfe1bc2782f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x10d1a7) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x2023045f8a1)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x128820))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x14227c4b88f) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1021f43683d) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x17e2bc5382f) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x17a2ec5689d)) (.fork (leaf 0x10c163) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1722844c889) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1c234466891)) (.fork (leaf 0xee1cc2b837) (leaf 0x10960b264))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1a233c2884f)) (.fork (leaf 0x15a2ac5288d) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1d232463889)) (.fork (leaf 0x1d61ec35863) (leaf 0xf15db256))) (.fork (.fork (leaf 0xd214424809) (leaf 0x110a1f)) (.fork (leaf 0x1822844e899) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x13a2444688b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xbbd702de)) (leaf 0x1ea2f45c8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(bitC h 48 0 5 (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(prev h 3 3 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x17e2ec5589b)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xd259d338))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1ae2644b893) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xf21d439865) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x7a0ec1682b)) (.fork (leaf 0x15e2b45582b) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1aa334628c3)) (.fork (leaf 0xe21a432829) (leaf 0xeadce252))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1c23746a8cd)) (.fork (leaf 0x14624c41803) (leaf 0x1378be))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xb2d5e2ba)) (leaf 0x1822c4578a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1822fc5789f)) (.fork (leaf 0x1ce1bc34867) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x17a2744d81d) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1ba3544a855)) (.fork (leaf 0xfe1ec3985b) (leaf 0x10e615266))) (.fork (.fork (leaf 0xba15422815) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ba344668c5)) (.fork (leaf 0xda1942682d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x610a212422843084)) (.fork (leaf 0x16a2a452825) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e23a4738c9)) (.fork (leaf 0x19e27c4788b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xc357f2fc)) (leaf 0x1ee2e45b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [84, 90, 18] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 5 4 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1822e45b8b5)) (.fork (leaf 0xc217c2b84f) (leaf 0x120810))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1a228448889) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xfe1bc3384f) (leaf 0x12f82e))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x19222424809)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1ce1dc37867) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1021f43d875) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1622bc568ab)) (.fork (leaf 0x15e2ac5388f) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xe61ac31843) (leaf 0x124818))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1e23bc678af)) (.fork (leaf 0x1b22644b889) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e234467851)) (.fork (leaf 0xfe1dc39857) (leaf 0x10760740c))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xee19c2b847)) (.fork (leaf 0x1d62ec558a3) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ce33c63847)) (.fork (leaf 0x1d61bc35863) (leaf 0x12b826))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x14227c4c821) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x15623c45883) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xb8d6a236)) (leaf 0x1e22c456891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1f22e45a899)) (.fork (leaf 0x1021842e821) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1aa2d44c895) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1e61ec39833) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xe214427849) (leaf 0x7e0dc17827)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1c634c61883)) (.fork (leaf 0xe21a433849) (leaf 0x1298a2))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1be27c4b81f) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1c23646a8c9)) (.fork (leaf 0x2022043c871) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xb0d5a2b2)) (leaf 0x1822c4578ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1822fc5d8af)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12681c))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ee3d479873)) (.fork (leaf 0x17a2744d895) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ba35469855)) (.fork (leaf 0xfa1ec3983b) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x2023fc4087f)) (.fork (leaf 0x17a2b44682d) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1d633c658c3)) (.fork (leaf 0xe21b43284d) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x5a034)) (.fork (leaf 0x15a2a4528a3) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1de39c53867)) (.fork (leaf 0x15e27c4888f) (leaf 0x126645488))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x11e80c)) (leaf 0x17e2e45b8a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 33 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1722dc54839)) (.fork (leaf 0xfe17c2d81f) (leaf 0x121892))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1f63ac7186b)) (.fork (leaf 0x13a2644a893) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1de33c6588f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x13a2540e815)) (.fork (leaf 0x1722a453889) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x202304588a1)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1021fc3d85f) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x1a233c668cb)) (leaf 0x3b85f0af1542984702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1822f45689d)) (.fork (leaf 0xda1a432845) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x10213d) (leaf 0x1de39c678af)) (.fork (leaf 0x13e2744d88b) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1e6354698c3)) (.fork (leaf 0xee19c2b837) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xf61cc2d853)) (.fork (leaf 0x15a2ac4682d) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1d236464889)) (.fork (leaf 0x1d61ac2582b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023fc60881)) (.fork (leaf 0x14227448821) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1e639c718c3)) (.fork (leaf 0x15a2744888d) (leaf 0x13a844))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xbdd742e6)) (leaf 0x1ea2d452895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(prev h 3 7 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xce19431823) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1da3ac668ad)) (.fork (leaf 0x16e27c4b893) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1a233c66891)) (.fork (leaf 0xea1cc32855) (leaf 0x105603262))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1622bc1882f)) (.fork (leaf 0x1d62ec568ab) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x19e324638c3)) (.fork (leaf 0x1d21a432849) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ee3cc5b877)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ba3546685d)) (.fork (leaf 0x15224444809) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xb4d62234)) (leaf 0x1e22c457891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x17e2ec5789f)) (.fork (leaf 0xee1bc33863) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1ba2844e895) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1b235c69857)) (.fork (leaf 0xf61cc3585b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1ea3545a895)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ba3446684d)) (.fork (leaf 0xe21bc3382f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x10f1a5) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1f23a4738a9)) (.fork (leaf 0x19e2bc4780f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x11f80e)) (leaf 0x1ee2dc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 123 [121, 91, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xc217c2d857) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1de3b47586b)) (.fork (leaf 0x16224446889) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xfe1bc3582f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1322240c809)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x17e2dc5783f)) (.fork (leaf 0x1ce19c31827) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1f63cc69873)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ee35c69857)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1622bc4782f) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1822f45d8b5)) (.fork (leaf 0xe61ac33863) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1422644b889) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1c234467851)) (.fork (leaf 0xf21dc33837) (leaf 0x106e0640a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xbe15c27847)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1d61b43584b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1822844f899) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x13623445883) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xb7d68236)) (leaf 0x1822c456891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x10aa13) (leaf 0x122814))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x16a2744c895) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1e61dc39833) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xda19416825)) (.fork (leaf 0x1d22c454889) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1c631c61883)) (.fork (leaf 0xd219c32829) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1f23dc798e7)) (.fork (leaf 0x13e25c4781f) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1f23646b859)) (.fork (leaf 0x2022043f841) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x1ee3cc738e3)) (leaf 0x3b85f0b015e2a85308e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x17a2b44e83d)) (.fork (leaf 0x390360680ca18822024) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1422744d81d) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1b235469855)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x2023e440879)) (.fork (leaf 0x15a2944682d) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1d6334658c3)) (.fork (leaf 0xda1ac3282d) (leaf 0x12d82a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x5602c)) (.fork (leaf 0x15629c51883) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1d239c638a7)) (.fork (leaf 0x19a2b44680d) (leaf 0x125e44486))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xc0d7a2f2)) (leaf 0x2f05c0b51642904a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(conC h 4 (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 4 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1822e45b899)) (.fork (leaf 0x1be17c2d857) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1a626c49883) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1de3446788f)) (.fork (leaf 0x1021c437869) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xde13c1780f)) (.fork (leaf 0x15229c52889) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x2023045e8b1)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f23d4798d5)) (.fork (leaf 0x14227c4b81f) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1b235c6a899)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x114621440))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x1be35c678c7)) (.fork (leaf 0x17e2bc4782f) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1822f45a8ad)) (.fork (leaf 0xea19431825) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1de3ac6786f)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfe1dc33837) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xba16c2a853)) (.fork (leaf 0x17a2b45588d) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1b232462889)) (.fork (leaf 0x1d61ac3182b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1422744c821) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1d639c718c3)) (.fork (leaf 0x19a2744688b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0xbcd722e2)) (leaf 0x1ea2e45a8a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 47 [45, 43, 111] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(prev h 3 5 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1f62fc5d89b)) (.fork (leaf 0xe619c32863) (leaf 0x123816))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1c2344678cd)) (.fork (leaf 0xfa1d439865) (leaf 0x131832))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xde1ac1782b)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1aa334648c5)) (.fork (leaf 0xf21a432829) (leaf 0x12a824))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x18628c41803) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x11a804)) (leaf 0x1622bc54831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1ce1a433847) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1422744a88d) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfe1ec3583b) (leaf 0x134838))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x1de33c5788f)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1a23346288d)) (.fork (leaf 0xe21bc3582f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xa213425845) (leaf 0x640a813024043084)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x2642c8390360680cc11012) (leaf 0x1e23a473869)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xc4581300)) (leaf 0x1ee2e45b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [26, 27, 17, 9, 57, 89] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 5 6 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1722dc5a899)) (.fork (leaf 0xc217c2781f) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1da3ac5586b)) (.fork (leaf 0x340580a012223846010) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xde19c2782f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x13a2340e80d)) (.fork (leaf 0x16e2bc53827) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x1ce1dc33827) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ee35c63857)) (.fork (leaf 0x1021f43a83d) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x1da3ac568ab)) (.fork (leaf 0x17e2bc5582f) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x2c43883906a0c818c21022) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1de3ac738af)) (.fork (leaf 0x1722644a889) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c2344668c9)) (.fork (leaf 0xee1cc33837) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xbe16c2784b)) (.fork (leaf 0x1622b4558a5) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1a232463889)) (.fork (leaf 0x1d61bc3584b) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1c22844f891) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1be33c4f85f)) (.fork (leaf 0x19626c45883) (leaf 0x1398c2))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xb9d6c236)) (leaf 0x1e22c456831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(low h 49 [50, 53, 57, 33, 17, 113] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1f22e45a839)) (.fork (leaf 0x1021842c821) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x16a2744a815) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1e61cc29833) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xe214427811) (leaf 0xee19c1b827)) (.fork (leaf 0x1762bc568ab) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x19a324628c3)) (.fork (leaf 0xf21a433849) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1b235464859)) (.fork (leaf 0x14622c41803) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xb1d5c2b6)) (leaf 0x1e22c4578ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1822fc5b8af)) (.fork (leaf 0xee1bc34867) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f63d4798d3)) (.fork (leaf 0x13a26c4a81d) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1aa34c62855)) (.fork (leaf 0xfa1ec3583b) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1d633c6584b)) (.fork (leaf 0xfa1b43284d) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x72064)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ce31c53867)) (.fork (leaf 0x19e2bc4888f) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xc2d7e23c)) (leaf 0x1ee2e45b8a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 5 3 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1722dc4c839)) (.fork (leaf 0xfe17c2b84f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1d638c5586b)) (.fork (leaf 0x1aa2644a893) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1be33c6388f)) (.fork (leaf 0x1e61ec3a873) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x13e25c0f817)) (.fork (leaf 0x1622a452889) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x18e31461883)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x13e26c4b81f) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1c23646b859)) (.fork (leaf 0x1021fc3b86f) (leaf 0x115623444))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x1de3ac678cb)) (leaf 0x3b85f0b015e2a84702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xea19422825) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1de33c5786f)) (.fork (leaf 0x1762744d893) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e635469853)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x20238440861)) (.fork (leaf 0x1622b45282d) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x19e334658c3)) (.fork (leaf 0xe21b435865) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xb613425843) (leaf 0x85)) (.fork (leaf 0x1c22844e821) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1e63ac718c3)) (.fork (leaf 0x19a2b44888d) (leaf 0x124e42274))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x11d88a)) (leaf 0x3d05e0b51642904a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1762ac4d83b)) (.fork (leaf 0xd619431843) (leaf 0xd4da2342))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1c2344678c9)) (.fork (leaf 0xfa1d432855) (leaf 0x105e04406))) (.fork (.fork (leaf 0xae15429813) (leaf 0xf61cc1d833)) (.fork (leaf 0x1762bc558a3) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1d61bc3686b) (leaf 0xed5d33a4))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x14227c4e891) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ba3344e85d)) (.fork (leaf 0x15226444809) (leaf 0x138840))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xb5d64234)) (leaf 0x1e22c457831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1ce1bc33863) (leaf 0x12781e))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x13a2544681d) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1ee3646b857)) (.fork (leaf 0xf61cc2d83b) (leaf 0x110619430))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1de2c4578a7) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1da3446684d)) (.fork (leaf 0xfe1bc35867) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x12620c09803)) (.fork (leaf 0x16e2a4538a3) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1d239c64869)) (.fork (leaf 0x14224447889) (leaf 0x13c848))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xc658523e)) (leaf 0x3d85f0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 17 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 6 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1ba1742a81d) (leaf 0xc758730c))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1f63bc768eb)) (.fork (leaf 0x14224446889) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1de1bc35867) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x12222408809)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1ce19c31847) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1f63cc71873)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ae34c63857)) (.fork (leaf 0x1f61ec3583b) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x17a2d4568a5)) (.fork (leaf 0x17e2c45782f) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xe619431823) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1e23bc758e7)) (.fork (leaf 0x13225c4a889) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1c234467891)) (.fork (leaf 0xf21dc33857) (leaf 0x106e06262))) (.fork (.fork (leaf 0xb615429813) (leaf 0xea1942a845)) (.fork (leaf 0x1d62ec578ab) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ce33c638c3)) (.fork (leaf 0xda1ac2582b) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x14227c4e821) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1c237c6789f)) (.fork (leaf 0x11e23445883) (leaf 0x11e635270))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x11b806)) (leaf 0x1622b454831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1822e45a839)) (.fork (leaf 0x1be17c2b81f) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1aa2d44a893) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1de33c4784f)) (.fork (leaf 0x1e61d439833) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x14227c1081f)) (.fork (leaf 0x1722c454889) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1a631c61883)) (.fork (leaf 0xd219c32849) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x17e27c4d81f) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1f23646b899)) (.fork (leaf 0x2022043f879) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x1de3ac738e3)) (leaf 0x2f8580af1542984702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1fa2f45689d)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x17627c4d88b) (leaf 0x13e6754e8)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1e635c69853)) (.fork (leaf 0x1021e43a839) (leaf 0x10c611266))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x2023c440871)) (.fork (leaf 0x17a2b45282d) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x19e3346584b)) (.fork (leaf 0xda1ac3284d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x4f01e)) (.fork (leaf 0x1c629451883) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x19a2744680d) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xc05792f0)) (leaf 0x3d05e0b816a2c852034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 4 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1822e45b8a9)) (.fork (leaf 0xbe16c2b81f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1f63bc758ab)) (.fork (leaf 0x1a625c49883) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1de37c688cf)) (.fork (leaf 0x1021c43786d) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1101a7) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x2023045e8b9)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1288a0))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1be2844f897) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1021f42e83d) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x1ba354668c5)) (.fork (leaf 0x15e29c4782f) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xda19431845) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1de3ac678af)) (.fork (leaf 0x1b22844c889) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1e234466891)) (.fork (leaf 0xfe1dc33857) (leaf 0x10960b414))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xb215c2a853)) (.fork (leaf 0x15a2ac5282d) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1a232462889)) (.fork (leaf 0x1d61ac3184b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023f4768bd)) (.fork (leaf 0x1c22844e899) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1e63ac738e3)) (.fork (leaf 0x15a2744688b) (leaf 0x12263d272))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xbc5712e0)) (leaf 0x1722d452895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(prev h 3 4 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x17e2ec5583b)) (.fork (leaf 0xd619c32863) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1e23b4758ad)) (.fork (leaf 0x16e27c4c897) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1a233c668c9)) (.fork (leaf 0xf21d439855) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xc214426811) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1762b4558a3) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x19a31461845)) (.fork (leaf 0x1d21c434865) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1c23746689d)) (.fork (leaf 0x18624c41803) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xb355f2bc)) (leaf 0x1e22c4578a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1ce1dc34867) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1ba2744d81d) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1aa3144a855)) (.fork (leaf 0xfe1ec3585b) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1da344668c5)) (.fork (leaf 0xe21bc35867) (leaf 0x12e82c))) (.fork (.fork (leaf 0x10914b) (leaf 0x2402803004003004)) (.fork (leaf 0x16a2b452825) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1e23a4738a9)) (.fork (leaf 0x19e2bc4788b) (leaf 0x128649276))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xc3d802fe)) (leaf 0x1722dc4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(bitC h 36 0 4 (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 5 5 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xc217c2b81f) (leaf 0x120890))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1f63b47586b)) (.fork (leaf 0x1a22c448889) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xfe1bc3382f) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1ce1bc33847) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x10210418821) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1be35c4b857)) (.fork (leaf 0x1021f43d86d) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x17a2ec568ab)) (.fork (leaf 0x17e2bc5588f) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xe61ac31823) (leaf 0x124898))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1422644a889) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1a233c48851)) (.fork (leaf 0xee1cc33857) (leaf 0x132834))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xba16c2684b)) (.fork (leaf 0x1d62ec5588b) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x19231c62889)) (.fork (leaf 0x1d61ec3786b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1822844f891) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1fe37c6789f)) (.fork (leaf 0x15626c45883) (leaf 0x139842))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xb956b236)) (leaf 0x1622b448831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1722d44c839)) (.fork (leaf 0x1021842c851) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1aa2d44e895) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1e61cc31833) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xc214427811) (leaf 0xde19c17827)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1d21c434867) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x17e27c4781f) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1c23646a899)) (.fork (leaf 0x12622c41803) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xb155b2b4)) (leaf 0x1622bc56891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1822fc5d89f)) (.fork (leaf 0xde1a433863) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1ba2744d895) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1aa34c62895)) (.fork (leaf 0xfa1ec3585b) (leaf 0x10d613424))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1da2f45682d) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1d633c6588b)) (.fork (leaf 0xe21b43282d) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x6d05a)) (.fork (leaf 0x16a2a4528a3) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ee39c638a7)) (.fork (leaf 0x19e27c4888f) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x11e88c)) (leaf 0x1ee2fc5c8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1f22e45b899)) (.fork (leaf 0x1be17c2d81f) (leaf 0xcd593242))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1d638c658ab)) (.fork (leaf 0x16a2644a893) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x19e32c4784f)) (.fork (leaf 0x1e61dc3a873) (leaf 0x1005f925e))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xbe15c0f817)) (.fork (leaf 0x1d22a453889) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1be27c4d897) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1c23646b899)) (.fork (leaf 0x1021fc3d83f) (leaf 0x11562326a))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x1da3ac668cb)) (leaf 0x3b85f0b015e2984702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x17a2d45689d)) (.fork (leaf 0xea1a432825) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1fe3bc678af)) (.fork (leaf 0x17627c4e89b) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1e635469893)) (.fork (leaf 0x1ee1dc33857) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1b23542c855)) (.fork (leaf 0x1622b45288d) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x5)) (.fork (leaf 0x1822844e821) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1e639c718a3)) (.fork (leaf 0x19a2744888d) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x11d80a)) (leaf 0x3d05e0b816a2904a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1f62ec5589b)) (.fork (leaf 0xe61ac32863) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1ae27c4b893) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1a233c66851)) (.fork (leaf 0xf21d432855) (leaf 0x105e04262))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1d62b45588b) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ce324638c3)) (.fork (leaf 0x1d21a432829) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x14227c4e899) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1fa3746689d)) (.fork (leaf 0x19224444809) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xb5563234)) (leaf 0x1622bc48831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xde19c31847) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f63dc79873)) (.fork (leaf 0x17a2844e81d) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1b235c63857)) (.fork (leaf 0xf61cc3583b) (leaf 0x110619268))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1622bc558a7) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1da3446688d)) (.fork (leaf 0xe21bc2782f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x11620c05803)) (.fork (leaf 0x15e2a4538a3) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1f23a473869)) (.fork (leaf 0x12223c46889) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x11f88e)) (leaf 0x1ee2dc4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 93 [85, 77, 125] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xc217c2d81f) (leaf 0xc8589310))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1a224446889) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xde1ac2782f) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x15222414809)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xee1bc33827) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1e638c69873)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ae34c4b857)) (.fork (leaf 0x102a03) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1de2c45782f) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1822f45d89d)) (.fork (leaf 0xd619c31843) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1e23bc758af)) (.fork (leaf 0x1722644b889) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e234467891)) (.fork (leaf 0xfe1dc39867) (leaf 0x107607262))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xde19c27847)) (.fork (leaf 0x1d62bc5582b) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1d61b43582b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1c22844f899) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1be35c6789f)) (.fork (leaf 0x13623c45883) (leaf 0x11f637270))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xb8569236)) (leaf 0x1822c456831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1722d454839)) (.fork (leaf 0x1021842e859) (leaf 0x122894))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1aa2744c895) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1e61ec39853) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xc214427849) (leaf 0x15a29416825)) (.fork (leaf 0x1d22e454889) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1a632c61883)) (.fork (leaf 0x1d21a433865) (leaf 0x129822))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1f23dc798d7)) (.fork (leaf 0x17e27c4b81f) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1b235c4c859)) (.fork (leaf 0x2022043e841) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1f63cc758e3)) (leaf 0x1622bc568a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x13a26c4a88d) (leaf 0x13ee764ea)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ba35469895)) (.fork (leaf 0xfa1ec3985b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xb215422815) (leaf 0x2023f44087d)) (.fork (leaf 0x1da2b45282d) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1d63346588b)) (.fork (leaf 0xfa1b43582d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x5702e)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1d239c53867)) (.fork (leaf 0x19e2444788b) (leaf 0x126645274))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xc157b2f4)) (leaf 0x3d05e0b816a2c852094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 4 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xbe16c2781f) (leaf 0x121812))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1de3ac5586b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1de3446784f)) (.fork (leaf 0x1021c437831) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xba1540e815)) (.fork (leaf 0x1622a453889) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x2023045c8b1)) (.fork (leaf 0x398370680ce18823026) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1f23d4798b5)) (.fork (leaf 0x17e2844f81f) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021fc3d86f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x1de39c678c7)) (leaf 0x1de2bc4782f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x1822f45a89d)) (.fork (leaf 0xca18c22825) (leaf 0x12581a))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x13e2744d893) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ae35469893)) (.fork (leaf 0xfe1dc2b837) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xbe16c2b853)) (.fork (leaf 0x17a2b45582d) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1b234464889)) (.fork (leaf 0x1d61ec3584b) (leaf 0x12c828))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1c22844e891) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1d639c718a3)) (.fork (leaf 0x19a2b44688b) (leaf 0x12363f272))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xbd5732e4)) (leaf 0x1ea2e45a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(prev h 3 6 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xce19431843) (leaf 0x123896))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e2344678cd)) (.fork (leaf 0xfa1d439855) (leaf 0x1318b2))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1622b41882d)) (.fork (leaf 0x1762b45588b) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1aa33462845)) (.fork (leaf 0x1d21e434865) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ba3546689d)) (.fork (leaf 0x13224444809) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xb4561234)) (leaf 0x1822c457831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1ce1a433827) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f63dc798e3)) (.fork (leaf 0x17a2844e895) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1b235c69897)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x17a2d44e895)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1da374688cd)) (.fork (leaf 0xe21bc3384f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x10e1a5) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x10b133) (leaf 0x1f23a4738c9)) (.fork (leaf 0x19e27c4780f) (leaf 0x12964b276))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xc4d82302)) (leaf 0x1ee2dc53897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 5 (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 5 7 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xbe16c2b84f) (leaf 0xca58d240))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1de3ac718ab)) (.fork (leaf 0x12e25449883) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1de1bc3382f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xda1341680d)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x2023045f8b1)) (.fork (leaf 0x1ce19c23827) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x9611421803) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1021f43685d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x1de3ac578ab)) (.fork (leaf 0x15e2ac4782f) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x10a163) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1b22644a889) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e2344668c9)) (.fork (leaf 0x1ee1dc39867) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xf61ac2d84b)) (.fork (leaf 0x17a2b4558a5) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1b232463889)) (.fork (leaf 0x1d61bc3582b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xb214424809) (leaf 0x10ea1b)) (.fork (leaf 0x14227c48821) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x2023846e8d9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xba56d236)) (leaf 0x17a2e45a8a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 2 7 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x17a2ec4d83b)) (.fork (leaf 0x10218428821) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x13e2644b893) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xc214426849) (leaf 0x620bc1682b)) (.fork (leaf 0x1d62bc568ab) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1aa324628c3)) (.fork (leaf 0x1d21e434867) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1b23544c859)) (.fork (leaf 0x18622c41803) (leaf 0x13783e))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xb255d2b8)) (leaf 0x1622bc56831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1822fc5b89f)) (.fork (leaf 0xde1a433847) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1f63d479873)) (.fork (leaf 0x13a26c4681d) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1aa34c4a855)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x1da3345688d)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x19a32c4684d)) (.fork (leaf 0xfa1b43282d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x2102202402803004)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x15e27c4788b) (leaf 0x13b846))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xc357f23c)) (leaf 0x1722dc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 5 4 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1822e45a8a9)) (.fork (leaf 0xbe15c2781f) (leaf 0xce595242))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1f63ac6586b)) (.fork (leaf 0x16a2744a893) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1de33c6388f)) (.fork (leaf 0x1e61d439863) (leaf 0x130830))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xee15c1b817)) (.fork (leaf 0x1722a452889) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1a631461883)) (.fork (leaf 0xe21a433865) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x17e27c4d88f) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1021fc3783f) (leaf 0x13683c))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x1ea3cc6a8d3)) (leaf 0x3b8580af1542984702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x2023c4778d1)) (.fork (leaf 0x1762744d88b) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1e635c698c3)) (.fork (leaf 0x1021e43a869) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xd219c32863)) (.fork (leaf 0x17a2c45688d) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1d633c668cb)) (.fork (leaf 0xe21b43582d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x7)) (.fork (leaf 0x14e29451883) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1e63ac718a3)) (.fork (leaf 0x19a2b44e88d) (leaf 0x125643274))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xbf57723a)) (leaf 0x3d05c0b51642904a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 4 3 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1f62ec5583b)) (.fork (leaf 0xd619431823) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e2344678c9)) (.fork (leaf 0x1ea1d432855) (leaf 0x106605262))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1722dc1c837)) (.fork (leaf 0x1d62bc558a3) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1d61b435863) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1822844f89d) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x19226444809) (leaf 0x1388c0))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xb6565234)) (leaf 0x1822c4568a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xee19c31827) (leaf 0x12789e))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ee3cc71873)) (.fork (leaf 0x17a2744a81d) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1be35c69897)) (.fork (leaf 0x1f61ec3985b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x14227c4e89b)) (.fork (leaf 0x1622bc5382f) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1da3746684d)) (.fork (leaf 0xde1ac3384f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x14620c11803)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1d239c54869)) (.fork (leaf 0x16224447889) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xc6d8623e)) (leaf 0x3d85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 6 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2be2183c68516fe1a0a180c3e315d50bfe5538aaf15f10bf62328b4308cd0bee57589bd06820f8217cc9271732249217bc9bd066e0f9a17ac49716921262172cab50ff90b8e46f8a2685b706bc2b242d795ca214439c82d085a72374458890485a32b942ef8a390edd0b3e0ca82a3117a24b2166caed08c211a403884a303250b2e55b87fc8593068437686e6858f1c1c3cc42c583421bb439a86e68587068438486e685830eec1db819285672ba449a89370fba1f9454d8a9715f22084158c81f05450abe4948b9712590aae54e8a9f07010a8e49c893303290a862ee893912110a6e21a852e8527264c149429786a60d540bf4293932a0652148c54d0a9e2002147c0e501ce064a146c351069e05fa145c343067e05fa043caeb05be082a015c19f15c6020c0438193005600f407042899f0a3e520fcc1f91bad0a1e0fc8dd4850b07e46e9428383f23742140c1f91b9d06d60da8ce284ff06d4670426f836a337a130c1b519b9094e0da8cda839b073466a4243839a334a11bc1cd19a108d60e68cce8467073466641cf839e32ca118c1cf196108be0e78cae845b073c6564229839e32aa113c00b1945075e0eb8c52844b075c628422183ae313a10fc1d7189903060608c2c83a3074460e421983a2306a0e9c1d3181d06ee0e98c0c836f2ffc0db81bb17e1085e0db8bec80c72b7c0314215953a18ac3f3421395c60294108c41f01ad083e4ae8aeb08260f7a105c3f107c108063d18b750f4107fe1a5817e83fb1e9c377877480db01b40bf40db81b62b8a0fccdcb000237320f1ccb50de632da0efc80910162034407819512a2254c57c402795c6035c01380dc83b727744ef819083b3309461381d58c5a2ba20e7cca7034232a20e6ccc919961c320e4ccb5164e32da0dccce519ce05660ac8ae50e6106d666b81a519b106ce6498c91164231a2005cc570016072c0eb8c8d0366310c6298c630016075c0608c8d0366323c63a8c7718d2317c62881d9187d06ce63f8c7d186a2c7461b400b83b6077c0eb8c550396311c0ea8c3303a2308c0e781b5037207240e681b300163e4c7c88bb28017002c5e041b383662f3a0e6c1cd17b107260e48be6837306e45fb41b5836a301a0e7c1cf1829077e62b8c6683b7075c0e580c118f231ec6348c5718c6314c62281d9985a309458c8c26836f06dc5ed819b17b906de0db8bde83af31240d18c4a839703040ea8c308183075c0ec81cb037606dc6008c0317f62fbc5f88beb17be03045ee41d983a630420ebc1d1183d07560ea81d3039e304a0eac1d11841074e60480031815074660b819f1831073e0da81cb180906d60dc81b517e906e60e481b917c907260e681c917ad07360e681cf1f223e3c5d841cf80162efa0e6c1b31799072e0da81bb17e506d60dc81b517c506e60e481b917a907260e481cb1f1e3e345d741cb80162ef20e4c1b3179506ee0da81b717c106d60dc81b517a506e60dc81bb1f1a3e2c5d641bb80162eea0dcc1b3179106de0da8bd1036e06e47c48f87175106e60058bb6836f06cc5e241b5836a06dc7c58f89175506de0058bb8836b2f1c0d9cadf1785002e56d8bb4801300245b4800a836300245b3800a835f00245b2800a835300245b1800a834f00245ae800a800f00245a0800a800b00145848006834b001458380068347001458280068007001458180068003000458080028343000457f8002833f000457e80028337000457d8002832b2b8456e8af483272b7c56d8af283232b745708af082ff2b6c56f8aee82f72b4c0054179957e002a0bbca61001505c646c800682df235c003416b91aa001a0afc8d3000d05464678006828b233400341439196001a0a0c8a7000504fe4528002827b228c001413b9142000a09cc89f000504de44e8002826b225c00541338e4e001a092c725000d048e391800682431c8400341198e3e001a08bc71d000d044e38d800682231c64003410f8e2e001a086c715000d042e372800282131b8c00141078dbe000a082c653000d040e32880068203193c00340ff8c9a001a07ec64b000d03ee324800681ef191c00340f18c8a001a077c643000d03b630a800281c7184c00140d98c16001a06ac609000d033e3038006819b180c00340cb8c02001a064c5fb000d031e2e68002818b172400140c38b8e000a060c5c3000502fe00385c1000902f600385bf000902ee00385bd000902e600385bb000902de00385b9000902d600385b7000902ce00185b5000102c600185b3000102be00185b1000102b600185af000102ae00185ad000102a600185ab0001025e2cf8008812b164c00440918b1e0022047c563001102162158008810310a4004407f85a6001203ec2c5000901ee149800080ef0a3c0004075850e0022039c27f001101c60a0800480df044c000406d82220002035c10f000101a6086800080cf042c00040618212000202ec0b90009015e0588004809b02bc002404981020002021c07f0001010603e8000807b01dc002403b80ea0012018c071000900b60378004805701b4002402980d60012013c069000900960338004804700b400040218056000200fc029000100760028023000d006e0028021000d0066002801f000d005e002801d000d0056002801b000d004e0028019000d004600080150005003e000801300050036000800d0005) (q (ReplayFast.packedGroup 6 0x164e0d8859487d30fa457543e787ce2baa1f2c3e515d516460d18654852b000414a458f800618322c6c1a713a111862308aec8b17068408a4589834a1ca228cc19f010500be0cd802e85ab001416a446988d22bb2232c46515d9118e2318aec835306a428c418b83162b920c2c18515c901e60018078830306045724187830e2b920c4c18915c916160d086e68b071dcc57245818ede2b922bfc1b115a915f63ee8ae881af035c571457b833e185a2bcc6ad15c515de3578ae2845f1ac4571422180121682023c0470bca2b920e9c22f0442326c0d98c91192632743618c7f190631b462b81d2844308842bb822118ae074c6378c59043e13440ec8219037613ec10b8be9161a2faa2bbcc6918da315c0e9457584ce09121fbce9507ee3a5a2b9cae90c562a7437987dc8307060c5724571909618ac344456f95c609d402c80d68adb347c3d78d20887f10fc0bf456b8012168206ec0dd15c515a6526856794562e6c51144fb89f62ff21a7c34f1eb115961a78f568443088464441d983b230a2268c4d11871158e57486290ac32ba440687e08abf35d44088d768a9f2ba440586ef0fc915063dd81e5032a14ee00281928a6f36c41398dae8a67360c6ba8b3f1aed14a6720893b1c85149e160833707e20e2228fcae9151e1fac3f044c1854613040ca451d95362a5c57c4517866e0f9228acaed153e0a9c23043df87ca2d2c1ef4513864a2be454b8a8e8a2318fc165450991ce175c48245078e6a1cec0c8427384e622245714505849608ea22fc1f303e205fa1dac70b0f310c6e3a4874b03210c56286845e844f066c2e741cf8e8a1cfc0c841cd95d60c6c18a83de839701bc03d817e83931c0c40587fe836b2b8c06d8b1b01c103061dc83b515ed002e0e48505036a07340e88cc7039e002c62b80c118be089c0d98c708017089c0d981cb18ea322c0058ca48a0b06e467841c99a0e34142828cf3039233d2282c1d11986090c13f8231837233ba0e8c2310a0a088464581d1039631da282cca10442321c63e8c7f193e324c5918c90844307446398c5703a706dc62d41d1836e030463041b78442141428381d103a613ec0db450783b230aa282c4d1187513ee5fc85f917f513de6de80071b7d13d66fe80051bfd139e70588e31c19137e26f8ae31d96108c76444df9d92273476544dd9e5628ec796434f869e2bb2112cf7503623dda0ebcf7d00123dfa0e5c0c118ca075c26881cb1885030611284dd03b2030226ec4d1187d135e6f882bf1bdd134661a80a7186d132e6488c930db21b540ca44c39c76393c7288e411c8638d45a88e2c898322d448644bf901a202c151429d80020b7414e44bb928e2be225cc925125e17ac2598195127e2be2259c93d09650a7614e8294896f28ac5ce8a24896b1f8c57444b392860652258c6590ba6173a256c6570cb20642255cae30c661abc0818800858f0b1c0c844a995d22a743ef44a39e1e12ac788410d95d2044408687de893b1e7408780d90329041657180fb020a1aba247c48510420c22243c7db15d1043e3cc810f0f3912164128829054511fe44087050f3111e657188810f320c9c3808633032911de6ba8d77105a2ba2235ca89173e2a420ffc34703fd119e55989d3151101f61d3807d0759117e15e849088bb1dc45724457821a045c3cd44538d7a0652224c8e911d60642220c4a3094a064a218c44b089205fa217c4df09ce2bda216cae30d6203c4356442b8a7210ec29744298a7e0aa42314427823a0bf220ecaed094a0474232441b95da129408e8466882b09ac0a5823c881b1d840c38b310301102e15a84a30813126c595849488071b6c36e8af887fb0a8c0ca88ad12150fde4d389a103290f8e47289dd14490f864f889f715f10f7607f880501de03c434143db86222a221ebc9d713aa06421eac2a3120d0e466928d3a8067007c01983c2826f18cc40040df81be2b8a01bc8c714b20be201ac13902822412019c03315ca00d401b801f03360e441ea8a3907ae28e444089cd0bea2bac207841316ae0e1c1bf8639066a064409b8a5305f10f664408639065d0f5e57287a70e561ba43b9439180662b9401a8037003e0f5c4408aeb08262d5c1c3837f0c6628e41c843d795c6104c575432595520c9207fc10301fe1a0a1eacae308262baa1e5c94d07950f4e79f81a91e810f3e59d823a863b099418e43cd9d2a0ef474b43cb8d8227421e4c0e115c50f1e21a8aec878b2aa4558830887872bac1f18b5507bd0f063978a28814f029c3208ae2877f39a473e43a58e5e294c46f837887473b540d38ed687333d7c1cc439f95d60d241ef439b92c60c2a199c3331ed10e661998f66872b0e54574439785522bb21cac80b10090e4615188df120d0e2e5728771022e1dba1c3c9cd0bea0c9a1c2c6570c2d0dfe4de837d87c22baa196cabd06590dee1c28b43070d0de65148ba7144d0d663d487ad15f10d460d4835086af3c3c2538f1086a3137424f84f30a310d3e7a9853f1ea90cd64828b9912050cce7b181af1ec90cc6440832e864f0c9c571432f956a0cb638587fc86232584188432b958e2b5a194c937147a241a193c6ad16fe1aba192cab115f10c8e5ab83e085ef0bdc575432181da064218ec1ed04710c5e3978a2e8623257c0c8430f820604640ca430d8f322e243cd430b87be2baa184c935126e) (ReplayFast.packedGroup 6 0x24ba37bc5c709be0ccc2e48231073209fa37ac4970de3127c57b439583da1a8c5be83948dcf20340ca46e5901a1642371c26715c51b8617582e708bd1b7e57583e5169a0df2369c6bf172a1b2a367c5dd0d911b3651c89068d9717b4529892a8d9328e4360c9071726242235fc5ed14a624a235bc6230af51ad651c8ae4806f17d401b46b3901a2002358c49f09f21262357c80d0c6e2002356c61f0af51aae57583f507c91aa611c8b31047d03662ee890701b21172351c7010d3f202c401469b8bb61af4345463b8c7615ea34cc9b70bbe18ac42d86848d2f1cbc3a3850515c90e5638083948cf7214433d469195c6099c06b468f90062004380863305451a062a5855b151119fe55a864d097e0a8c33ec7031005189e0f686268cf71cb4421443f8a7210fa0c5cae5030a2c940c54679854a0edc1c446778a0613fc492467382ce05a40ff46718baa089a335c7410e7a0642334c9251252051424e4665887210dc0bf46558e86294c5114653832a0a8c45f892e8ca32124327c73910851936319880d0a4f20145c3880080e32bb4153846108d201c4293443f8a7e2a2a21ec43d087d192e321864101160dea324c11d0311191e43a88428c8b0a7c14a4643837e070c160412b8256162a320c1bf0386064a318c739147212da316c5390a5d189e132824b0296091229fc53f15d91876330857a8c330bb4177817e8b9f0f3475145c58ab204bc24845c39de23c122e0cef11e010a0e7728ec1050516fe74d8eac8b0f39c474545419ce23a1229bce471cb913ee70e8e3089ef387471b44e789ee139a27acd7b1b1d13761c28d6489af35446b244d19aa235aa129c2531a7506e60dc8d14884b33e468a43d38372343a140ccf91a1d08d610c85371c91086610c84f51c6508661e98219046a0a046f043d389ae387a10cc3d3043217146d343d387a6170c6c843d3879617046be43cb870a16fc6b34385870a13ec6a9438584a6137469e42538466094c6934233837208cc68841b9845206e467d41a79366069c1e54083833e02240f5808285e71ed40ee854084fb258430f819f0c760e120d8c85d036226d451f8aa315a907de13e81f68513109417942598b0e09620dbc1b70b9d07660db8c8303b2134464c4229836e08a41448c84869f0f4c1a745cb87a6172a2e3c5c70b95185e7858f1c8c2b3c3478d46139e163c6a308ceeb1df9183e7758efa8c1b3ae4143460b9d263aa2304ce911d51181e7498ea68c0b3a4475346039cd239fa300ce3d1ca517fe71f8e528bfb38fc72a45fb84de38a20fccd9b03f117de6ce81f88bd335cc6c345e79ae2361a2f2cd731b1117866a38d5c8ba735246af400b801634ca2e8c00b1a61173e6418228836f173c0db8c5c8b9f316463741d79eda075a13fcf6b03ad090e7b68f7084633dac7b841d183a2346210bc1d11a2d002e0e8800b1a39074e10b8cfc83a3173c118827f0486074c0e88cc48b9f085c68145cd842e33fa0ebcf6f03ad0cce7b08332869f3d441a745cb9e9e0d3a2b2cf4d0ac917267a5856487a73ca41e945c79e4e0f4a25dcf250975137e79184ba89733c8425c42879d8e0a1a142cec505090e8e76183a309be3b3a1d1c3a31db514de71784f589ae386a137cdeb04dd09866f38260846f378c11b44e79bbe08d226bc28109ce13d46ee84d71be513d627a8e0089cf139c70741f99b5a07e2116cdab0459087e6d4821e89ef369410c42818b8a0a0427b8da30a6e36ca27bc4f71b8117166c685c39af217066b185bf9a9e13ee69c84dd9a46094e6868233837233da114cc9703b106e626881b904a608cc65c8c95045106e60dc8ce889a33204144cc5918d506ee5f581ba844b2fa40dd41d78512075c1128f7a83af075c7c14289851213441128f7889a3075c7c043d387a63cf426e8f3287a70f4c7a344bb89763cec26e8f3089770f4c7a244b989723ce426e8f2e89730f4c7a14287850e137c769428787463b7a142c28509be3b42142c3a31db90a0e14184df1d990a0e1d18ed884df09bc14184d71bf50a0e27a8e0884df139c70b426184c209bc26b8df884df13d4703426189ce385211bc23704c2135c6fb426189ea381211bc4e71c2508d611a823709ae37d211bc4f51c0508d62738e1083f307e411a85371b7508d627b8dc8845b0a1c11685371b7108b627b8dc6843f0a1410f85371b6d087e27b8dc484330a0c10c85371b69086627b8dc2842f085c13781d3197e08da10bc1b919d907660ec8261046a08b465d41d9837233aa0ddc21f09a2076410c81bb042e13ea211c9cd08462b8a259c809101a203c40584b9117e06542f58929096612ea258c507089206442f884b08b7b055c28245bb95d60d3420983de8b7306c45618ad48b6f2bac1f8851685c728e41714115834210e408d81148b6b07a41338167048916ce0cd84b08b63067c0518082884f2bb425284268657067c044833d01050026004832a8b5f27341cf45ad833e0e121c3c38715c50e560f6839483fb07f457245ab99261b0c64840e1875a2d241d7402995c600ec01480e08b530ec458d83aa8b4f08ec599823e8b4b2ba43f28b790fc5051e0d284a5024e06fc08e81468b47222c0048a5b13962b5a17ec2fd15d916863f08ae88b3f1f7c574459d8fca2ba22cdc007113516663bb8ae48b2f000445541af835e2b022cac00511b5))) (q (ReplayFast.packedGroup 6 0x294a077c69714a6104c202841101de2b8a07bc0f7020615da046caaf0f1101c63d3819480c32bac3ed83e508262b8c2088041003e092c5728ae90492093c1288aed08461b7c1be82a105c20b74154853f153a0a9c1558389011a02241c780c10a9e05fc274851500e2018400187210d610aa600f8aeb0fb60f9436f838115d90a86574838105422ad433e867e85432ba454e8a970a7e2a6c1258ae51472104c5718411080a0924127825108461bc41c6837b0712023404482a90a9e0a842148633101a167440085bd1562166a214c24b15ca28e4124824f08520a8c0ca85431692156c49788b90eaa13e437a870d025a1ff430c86390a0e1cda1c6c38f071a10221c0c41315c61044202824b15ca2ba4124824f04a2108c38f867f0de21f141c084288083007c1258ae515d61f6c1be804103d207ac30c83a480832bac3ed83e508262b8c2088405003e092c5728249049e2bb436f842309da294c00f824b15ca28e400f804104962b943258a6514ce0c5a325c7db0dbe0f943bd44ed94a61cbc07744ab86ae3c5a214c2a3125224bc2f586530fc5106e17082dd0edd03be2fa89250cd20ed43cc84ab0e1a156c0774041803e09441258ae515d61f6c1f28249049e2bb436f871f08262b8c208840515d2108c33f86f1008224bc09b82a30ab60e063148561081207541c6837a80831bc43c882bf0e621494204401f95d61f6c1f2801f0dbe169c34b8040836f1c342ae89eb01df0afc3e6406b81fa03bc2bb404194a6108c209872315c602d42fa874d0cd1007e57587db0dbe0f94211837d08262b8c00f8b3b03d207ac11e861900821d6c0b18ae51472294c1bc404194a61c8c2fa874712721d34334401f95d61f6c36f83e508262b8c02085f514a61c8c00f8aed084624dc49a806b153a2ba2035c08b0a7e19e403581a50e02043c0c9879b0e8e1cbc3da87df15c901ae15184ab0c662ac42bb86c50a3a2ba2020c01f15d61f6c1f2841115da0df40db82e105ba2ba429f8a9d054e13b43b58381071213a402080c102fe0974035823c836f294c00f8aeb0fb60f94576837d0e7a08f412e81b715d61f6c36f801f0e7a08f412e83e515da0df420d8a390ed21dea20dc1a50e7a192c57441b7836e28e43b48726836f2bac39e823d04ba0f941be8ae915ca1cf42098ae30a7e192c0db84a5023a106c0c584291476011c3b487848fe33c0c78947ef824e129417a472795d61f6c36f83e515d21c9a3c2c13712111dee5758ae90e4d1da6208840514ca299c55a8a2d0a02131417682ef0ab62ba429f8a9d0b261bc43b4464b8a7e2a7404586790fc106de29f8a9d0cf2192a00fcaeb0fb60f942098aed0dbe0df40db8a530e462b8c2fa8a53126e24d43f78701021e1dec3cd87470e5e1cfc3a286390f6a1ec4091819103b6062c4018001003e0c9422f87848fdf0a8c31983868fd7065c0c544ed89da1fa2314cae9101a18a40ec47e98a7a164a3b4c40909320e34034876906f51f8e15f86f1081106de0db8a528e9f39d4171ce891d3d0766574859f170616820dbcae915d61f6c1f286df0e4e2ba457587db07ca104c36f874f0cfe2b8c211855b05c608f43f14137854612fc09b41b3836e06cc0ec474f8d461d3c52982e304791d3e57587db07ca104c57186df08461a8c52985f5035a06ac55a8925057e156c248474d817a11e233fc41315c6108c390867f0ded1c9e52987268b371d343a7875112120a8c18486c5102a166a3f1c5f5035a06ac3f189248f87347c3e18d208fcf2b940a587e0842b216c10a47e59442287454547e3857e1242045c08b07760dea0e3cd1f038e34823f0cae5032619043efc03f03151f7637884688da724e436947db87ea2baa38dc1db0e351f6624a8b4709311f3637884948f972b8c37fc0a501ad160e37f85828f9308c413f47c79a3e1eec69047c58ab6152c39847c19a9a35523dfc7010f42048c40247a394fe29ec51147378e6e289a35ac7011006048c3d045bd94ca299c5118a2f0b7a1ad2367c9390d9d1e4655a86f1057e156c204407d8826037c03e828e8dd3141c374478f93ba1dda3c6c80102221ff23c4ca4f00111e1e51c8a248f0b2b0c545477b8e022014091879a8eef22c42cb477584be09c437846f58dea12862a184a109291dce128824b15ca28e40fe477185d60b9c0bf476f83d207ac0bf476d84be08f23b5c515153a14fc03383810ed301040bf476392522e54495475f8bd624a23adc24b029608f238fcae910161c7a1d2ca3907491d6668f87b51a411d5e6ec83971bb51bc625086f085c705840a5816315ca0b8c51c8a7714511d56127824915ed1ba637485848ea72adc31f85110222200239ec1610296058c57282e314721cde5358a288e632a3c5d38a8c8def108c20982af0bd62b8a305c60b0b9e183475a860f050a1bda065c80901951cb60ca84c1116a1ca65b7890a8e4f104c3918ae30e4b12fc34747238846104c49485f515c519f6405867c8e43292c32686528e3f2ba4128824b096a1bbc572471d85761022090c1210969127624e8ae28e3706443758584893b09ac06b40cb901e2be205cce8d1d4502d605c80b50196127238cc41715c51c5e135871582c208e2389c2a3032a22f4497471187ea0df2387c50714491c1e38687fc8dff2e0c22e46f78c263ba437b8ef71e0e3c5a37cc8c71496) (q (ReplayFast.packedGroup 6 0x183a10fc21f046d074e0e98d2c8eaf0744697461190561842137c82b1df10986130875704de38aa44fc2611c4d21861308e24850b3adc142481b90c22ba219fc65b10350a7e173833f053d19263248ae48eef23743bb4429909610a23c7c8e50f1d1c8e20787228def103c37b46978e861a5a30ec6230c39209621b82bb0c891bee4738824895f02cc37d403980b200e2251cf0f1e22128c257489d83d60d2c2d8408d938a023214ec437068e0aec14e442583c6109244dc27310ea08f244cc33907651c4619b8710912f09cc13387fc82bf28e40af489588460f92449cab7151d22462ed890a911f1bb42be488d9d6a0a12444c5f50f31127e57684eb093e11a2442c8730cd121fe4aa8a9d0d8921de4aa8876904b17bc41247dd95da164c3ee487d84e61aa243bc1db10ed16062318469023e28ec2c0487b83da03ba43bca9d07111bee05780ab0df5173657180dd1622037a0a6c5cd0c1d00e60a6803890e308cc1298391038e3422416ce9f074720b475883a280e31eac038486b90ea210a079cc93192203cc3618ae28b7f39045a88e42850716fc14148698bea24a2433c8df147628b23ffc801170a1ffa356c63d0d592196571826701b9218e0a9815502fd21760e78a2290af35842af8d691afd1f6e57285df0fb52156280849716921262429cae910160762299cd850a6635846b444af895e2bda40fcd75103e35da379cae50496061208fc11f0de62b92427c0a10a3121364158ef6908f140424844998a0212621c1c2a507050e2655b8a9287070e2458b8382908b0a940c9483f90ea1ff241dc84b0c561a1241cca9d0af920d651c8a2e807709cc401402d807600b40c3432195ca047c0c3404d81b6013406b411f823e2bb20a0c0c702820c82419c5291c9515762a6855d152120c655a8a8881cb2b8c072809b01b91e464de833707d10fae19b840f07d5077668f8d2103ba07940c94769814a0e9a229c6bb08a50aae15582a715d903ae386870b092903a607480eb15ed01fe03f81928eab2bac14586c68c1b26cc4dd8af88bf70e5c3c88596844b292449b876283fb08943aa87691ca2399472581fc8b9b1d5430642838ed21d5414144b9844a12e21d1c7550745078e0f185cc89cf1d5c27342378eae08da130c75704c1085e3ab85fa83a7078c10b41bb83c6074a0dcc1bb03c606e20e8c1e303a108660f187570376086226ec1e3037613721e5c1e303760f2a11ac1bb03c61d5c11a8e5c87a706ec0f183d284a7078c0dd82528467078c0dd82328453078c0dd82288367078c0dd81b2870b078c0dd83851ad5178600585e08ba7002c2e945c7844a171a1a7c225069d172e11285ca8977089425d44df844a137a308c7690c21183e3b4860e850b1d5414242878eaa3aec143482d8ed23b9a415c7691dd115fe32e865f032115564dd857e84f3155427e841904f20882414c65d0cbe076a413c17f03fe0aec1d3481b9096206a018c18300620622412c6590e8a19c2410c16702d205fa40fc82b104e065240ec40f0615206e43c874310851dde4618776903325644ad8190902f17d452c892485bb0b74170817e902b2adc544451795d60fd428b481382a614123fdcab50e16200a32acacb0ca91f8e1fa837a87bf0f7c57546c399261b0c648474f9cda0f343a747df84ca09023edc85b0b011f360dd81e304660e442b6479191ba23840c8470f94721c3a3c4c80d0c661ffa3c2c8df14511dee57582df07f20c8e19183008e9b103c19b83a68ba3108c1e1400b83c617443bd8d090ed61d34005477b842e002a3b5c1c719e51da677089e11dc5078e5768cb5196e1da40f18ae88ed3047c57242259e6e294a0ddc1bb0bc608923aacebf137a3af23a6c1d303a11cf6135875a8e6f1cbc572472d8922125404b86f08e53055c393c4ff09b51c862b68cf48e3b0af427f84908af303b40718578809f013c019802e8a1f143c2808a268c9306fc32446cb92721b2a33cc08b0cf2064a38dc0a70c7e0eaa38ac2b5076e16a21f5c3f507d51c4615e840f07611bee0c883d70e120b1237ac05b007300e401746c78e222baa362cab70e611ace55b855b07611ac65bb86868d3f18cc359467f94a617d40e786688c97103c21182a30dee194a305c50109b516f6485890d0bc628ec0c1409195da118c23080910de116b631c85ac8b73216c2ef83068b372ac43c44599881e294c391457794422874544454f918e27ba28ac85710be0c22281ca350b710a7e14f82b889db294c2fa892482bf241c0af890480c32b94397806089d306440e786fb0e3510a6430885b047a052c57241198afa04642d042b985720a52086cae9021a1a7a067c0d5019e1a0a1cecae30c7e0c9a088c1110f350e06298852e86571b1c3628af88553092c0ab823c85431e9c380820084a30a8c39641fd9cc239ec746860a836f2ad433e41598e522432081c503125103be2a6852e80c32b943d386ef03fa2dbc2cc404184ca1c5200fcaeb0fb60f941be86df08462bb400f82510496093c1248ae915ca01040308413080a104457180ef08221014132823902b6058401181590206274c5258a391451040e2ac81310de2125438e839d065605fa077c69714a61c8c2fa89250cd21e643ce81b700d61ea43c480f70b422a6c54b830880c3010400f8249049e2bb457587db0dbe0f9421180ef00c2) (ReplayFast.packedGroup 6 0xc2c211837d137a083c574862b153a132425e8a5d11de046428185f50e460a8c07b888b091d00ce5748a9d0066133452e873111be04d45588aa90a2a048a09ac81d0df6121c2fa88df136e2ba454e80330e621f94315851f099212f42678a5d11de15f428181790e4e092c2dc83070bc60c84344865703b62a2c09a8ac70d42012c4944689936e2ba431583070bb60464344868d02a322d44a0815112e9207626484bd099a133c3054727847a09cc3f6879889e7140433f8633070d121e26484bd099a133c39341358bea237c3f2873115161e740bc8ac7026a1ef40258af9138624a222bc337010d044622b8111090d048e39183c28223048c08843818d0e207212dcab50e61060e2f18182806700cc5754103917e0652019c4cd04b607b4081823515c500be019802e84b7147c26786a9047601cc126834909fa13cc26484cd0a960e0457b840506150906123825b0481275608f8188928324ac5b9892e820713fc46f850115d218ac26484bd099a133c52e85af0bea22042768103057e12fc477868f1036216c2ad8a690b3e047c22b80310546068c319844101d6201212ec24704ba0902338c5f10ce106163da8184919b25040ca4871848e1db612e823c8c8f091c3b645c986660e643e445358b920e62298c5310a6a2bda28fc4bd0992231432384cd0a3e196c571820f10522b2c5458235846a2baa323c53f08c1147e574851f10962b2c3a18843099a083c43c8ae28a3f212c565862b153a1d0c4218aeb099a147c1cf86471341018e2fc80628fa734dc62b887083fb23343e981fc8f9b34dc62b87cc8a6f233429b4603919a180a1dfc8cd077d06e662b81b889bb315c69b84dc8797315c69b83ca87a7315c1e9425398ae34dc129423398ae08ca0d9cc5703650e4669b8390870b34dc62b83848bc334dc2f0400b9a6e002c6a38d5e86671f4c19943998fa60e624e8c8cd1cc1273e69b8d42939b34dc69f49c9919a399245fc8bf0ca62dcc49549bb85461d8a158c9c70be22492025c48f05620c22017c04b005d229e43c85ef114d26e620b830a8dcf202c373458b8236162a477c5a10b4a14fc47749b5823e15f24d8c9c709d908d6209839e843334dc4668c57043214dc2df8234908f156442349af8bea26ae21686688ad3274c2b4479d8bea294c3ce49a995ca0114572811b134f13c40c1464995ca092c51d8aed0c921f9a2dfc5bf1c591f4e7ad855b1eb9174e69b8d430ba514ce6b785328e332b8c220804d080e1064378468d95d224cc49c82a30c4a1a264d2830e8ae32b2c4e98a90861f1a245b6868c82672bac32d8719078504860998120819b1f4c2b88685019a0c3a4d2c57d061e1682095c11b025525f605585f312f926862098ae2933b213478343c194720f024cdc4f509cd020e051833d0105265e2a08282932b22fc4954993875e2c7c1d8498d84ce1aa24c4c26702ae092c122497d88921d8a4b8cc5715c631f436182328453315c114496590c238e24b1caeb07ea0f924aec8e511ce0642114c22903661b0c63f47498e9216124a9ca9d0f892116023804512150b365768193054a0b323b4c5590ed10b5642282c105aa064a4a8c3bb0136038216ac44105a9252e10f8d7f1b252526296823a87530ea41d34947884e251a1d4cb5307511d3e3a783a2928f0b0438a83ad0136064a4a2c70b13dd00f601e80de91531584454475782361182097c12f0229087e3ab821e89cf1d5c273422d8eae08b22fbc7570bed07e63ab81f884331d5c10c42358eae08d24a1caed0a7210d4234493f95da2b9449e817f023600b249ecaed02fe046c493caed0cca248e22082fc92431d0c43c879c820713fc08142ad855a0a5248fc9d3149628b248dc3ad0756108c15f892e911f2ba4315888e9233099411c491780b200ba48ac0a510c92176529885c80af0ec402b83a69227152c2ad8a909223177c572490f953a2554546490395c6017c24e4901816602bc2fa88a68f83360c299855f0f8100ee11e83cf0075177615184c10bba1b0247fca3b13c2118247ec7bf16fa1ad247cc5f510f2043a47bce411296390a478c4711dfd23be230811f823e2ba2476cae90c4615f2423c131108d236e38682c48f4f28c45238a2e8b131bbc40587a70b112366384858491af297425e8a2a91ab1a1c54448d38a7e14e454848d1814a104c1d346d78dae176c34147579b42206c6cf41d18eae07444678d1283a3074469648cf9a3e348459c8d08919b39643438e5691973c3c2538f109193197c33848c595d22a74315811f109615f2331c3410d8d198632d8ae28a3714fc28d8a90838b19843318190838307140e08af6917b18842bd48bb95f2203c55085a0916f108c18548b3945a2e3451148af95d22a740ec449395c6104c0134315862a143415e8b5f0925223e5748a9d10b6223a2f4caeb066e103c2f448ad99ea10945728d291a56071c68482809157092c1e7c3cf047917a657582d90bd122a608c8194914f073c3cc48a58bea0ed2325c80d1016192a327cacb10ea196c32748a395960c6c43a88a18cb6210a18bca53062d1a1e1a68aea8b6702b42d945e987e20fa21dac88107690e7657189c7073916ce28385b28bcb17a42f28d751aee35b459f8d6081fb1a1c07e86849057198433181da8c2331f462b81b28c1f2bac1a3881c850f0a1c3084237850e)))) (q (q (ReplayFast.packedGroup 6 0x92c0a989a881f7157c6bf4097843e15645728a5d15d6025c0f581e901f61d1c0a5815510c607fc15d88d113ea07fc4c9836507c903ee10f8ae902a218ac54e83cf1036155204bcae9043e2bac4db862b0ab22a745728a5d131a2b8c04b874702a605540ff80fb0846103c46f872306f213b447982bf12ea2d6c1d580a7070e09cc35440fb95ca087c04b815315d605540ff855907ca0d941d880e10576028c431409795d22bac4c68ae3136e18ac2ac8a9d14ba22ac12086a9079e2464139809710360934183847b11be17d41c38723022223d407d82a288f70cdc57683e506ee0fb41b286f1076211ec23140fb81f625d22aac7310fea1682273caeb066e0fc41f3421f95d60cdc3e48cf5037607442e989cf1a9635642f28d8b03f22ba42af8d611ada360c6cb822d04c2054445d8eff1e923a0478f8aed1dde0d5c2738e1910c2087c575840f06260c2a10fce2d11be14a471c85ff1c9e27243018eab03fa38d4710821f1b26215c6aa89cd115a08a40d98c690fba31fa27acac3146a217c2aa44e782a21f2457683571dde2ba45758cf5037607442e989cf1a9635642f28d8b03f2157c6b08d6d1b06365c116826111763bfc7a48e811e3e139c20783de89cf38b446f85290c023aac45f8ae30c2222b44e68d5510ae364c10f889f1c72393c4e4860303fa38d471184e709ea135c50d87dd9102007a28fc6390a3d1f26575833715d205444f08a9d15162b0c23d873115622aa44a98a5d0c56237c0258aeb0e460ec41b283e48e371844114873d18d1169e19987c888e3029c1c3415195ca2bac1a48a4902a22b8c20984710a46169c23784628b4f152c2d4836507c911c62a5852f06ee0f920a8caeb15ca2914524815108e211bc291846288e32b9452e8ae90a962bac1a48a4508e229240a885a70296142c59584f910e2148c57684a10e36101457b84ef049a0fcc3ee471b87ca0d941d845a78c5616b44db8a0d0bea1bec0c888b10b4e0afc3c745a7910218ac520871a82a32ba431585ad136e237c1a4854b14ba14bc54e8a55029614142d3881b060e16842ed84bf02a21b9a52ac8810bea1bec50681910f1e0db415f871a941b22045064a49886a2bb2523cae311020e1a38dc5a907621c6c2118326948b29141a4854b146e18b457645318a62118a522c43515d9159664980f919210e661a784b906661594121839903ad11c6238847d15ca2bb429c846395da11a45928462919b047c4664303808a13c41fc82dd0605290e31c861c94832a745ad8974947f2b2c180404b95d2012c28a85a0946f103c370839e94672dec0e448bb953a096a40ec52910391fae574862b0db61b7445d8ae884372b940a5821b0fd500ee01d881b0b4128b60c58aec9457218c11d4a1b98d233d45728ae318fa1b0c3e9412b829204aa50cc41307c927461378f0691ef091c12244b38196270c25948bf917e2baa379c0450eb6065c37948cd903615f2461ce411c8623dc46648179186205a1d4c2bf0751269e572824b134d20ce41989d0942738d44f44621936e18844ba8b5b0e21283e46f86711401070632081c1080a015a506c7051201278e20989e2940f0cdc06080e0934f2b9402289a694071c043cd46f58c2208a437a8c689403123c0ed49fd83b611b60e7856680ff11bc23684a500fd27d62078ae30bea108c44089f5070e18cc33449fb9b2e08b24fac5f508fe123c22449f19a5227324f5c153025d0bce1798d2093d3392c4e845a595c61f8414785a493cb0a041c849e381420e9a09ac9b70269276e1c88d5691ff159c47f8a2693af28b451d846093ab21e444449b58722135a477c413114a2b8a45fc41307bd1f263e484b9117b15941cc42c7839e0b1a445c33707cd20d626b899a9047347c69081dd034605e240ece811ada1f046cb822d10c235a46bf85ff1c72364c727821f139238843018e3503f9001600284ca8f77364c10f407f8762015c03f42b7814a15ba14ac2b705291ed605080d6826b0a8c09a47ab85261c4c0ca82a3172a22d42ca432386462baa337ce771d120f3474f45a5813617322b9c1c5032217c4113453793a62b2c0f745038b42167c40d89d483df1ce435f412b83de04aa242c485009513ee37785a48993071421644bd89f614da1aec8c312810326064819486032a7454542d39aea20446bb4073847201cc11d4033897a00cc5728ae90c56223c1ae84cd095a2bac16983010b7112f657184cd15d6104c1e142d3899a0d74575830100662b9451c866f05a50c062818b5706010d760198ae506ba216c574435d95d600cc57284c9097a15cc230835d15d10b4e3bd82d28e4f099c11c435d95ca13341ae46ff8d1a064235fc8df10691a360cd84b086bb0d74346837c8d431c142c2438b95ca177c51c838a8d1b0fd434c468988d2119429f89b48caf208c57c45d9814e1ada2e4cae50f56176422e44c19a12130228fc42315c6073c2fa8881070e11fc31984490cfd00ce0198aec816b02d435f4503937a0df2279c63d117913061e984c0860326f418044cf869e15942e444c187221c843e9448f8c4216b2243c70d114d05e63da87bb032900ce57584cd00662b8c20983c2826b1b042ed84c08247104c37f40f7953a2ba2019c51f099a133c24380330d0e256c4ac820f0616108c46f80f7103608f413984f281ef237c26680330d0e) (q (ReplayFast.packedGroup 6 0x358470c881c852b0b9c14a44718eb21f1c39143e39c5a14a425e43c795d60fbc20383e4853f25fc331416f95d6186411a403382de256c01989590cd6297414f84ff1596237c4fe85f311910e561f786f0853f05bc4ad803312b219ac52e8acb11be0a7c4fe85f311910a7e52e84cd12b21a1c4ad8873041e0c2c57184230bea2834264867e80670a7c0b78a5d00660d521c0c2730d510d564ad8959150e2a1423643139aaa215a14fcaed02de2bac14f831307010a7e0198f1f02de256c4ac8aeb0d0e2974716852906aa2b8c20983e502de255434388bf1c320d5c7408f49053e122c24483650b510d5637d82b9941a064214fcd8b1ac233d40dd81d100162ba42af85e7066618046a58d591ada360c4fd88611c72393c2aa8eef1d562bac6848d131dfe07f471a8e210f76215c6aa8503050206cc1148c7d18d2104c355416f94ba11c401982b914760d543a18acb053e0f8c4ef84f302dd0d5657282b906aa2bb42788a3b08e200cc52e83c7156e2ba454e862b0b3e237c1bc83950e8e2e143c5803b097e1d8a1e3cae915ca1aa41398aed09e22adc51d86af086204d646f8134872b2ba41ca86af02690d56238887f15d10ae623882b9078e21fc574431983fe213a15cc47115ca1eac575803301ef2ba446f87b115d218ac07b8a5d0b660ae4189831906160d54290886308c223344a445b391be2ba431586d30b651ec63a18acb0caa212c41480cc8b672ba457689430a72129c230811f0b651eae238887f15d10ae617382b88bdf104c1f24471806600fa1d8cd610bdd0eae19b836d076216a423883aa8487028407041d78486075a35bc1b70d6d1e3e176878e8caf0a8c32b479190e610c23c7c45f0a0900de4e380368e5b17cc46447238546040a37cc84f0c311ade32686858546194c2f582ae8ce3227c71c46578bda24aa218c7011016195a146c44b08620a34427466385461c4c2f687628cb32df4402435b9926100c648427f86b60d941d64231846209fa32bc80516fa1a8a327c8570f7519263d887b315f117564db85d5107518860d982808c3b38e4308ce4f0a1d180e1f8837c86a70d4c1aa8a2a8b833bd47818f1909be0d3c11885c104fd17ee0a587de8bef117c122439d95c617d4440839c8bdf2ba46a5855f1069170645e84b91e263c541ab8eed0b81176670c85a488f711ec57645d39182089a2e6ce8f1d4516ce254880d10161eaa2d6c0a50b99078668f81e11a41169627b852913d10e66789839889e7197427942f385e6347a0bccd1f02f234821cfcaeb081e0e7a15cc3530571167e5758a368b032144327457d8f222baa2b9c8e10cb219c2130c5f704c107e60fc8260842f17dc10b433383f2085a121c333048508c619982308aab27243014537939239ea287c9c91cf1074e0e989ce83a307444e7422d9b3208b2281cd2b1399133e231858089430764281418183022baa073c0e715d5023e0478aea890f198c575447794322baa237c7b515c5115e22b8aea88cb292c29b444d83da2622221c0a912f910de3318aea877702a42d9409d8776156419b840f013a0af41d9441d816202cc2fd440d8866053c272860a85e3238c17842579036095a1c8c9e108990dbe2aa8aea8257110c09542e38c3e16b214fca3b11ad0a1621b829e844f25643c7420b867220920f2c42d054507064fc830883030d044b1416f8636257451340e98e120392073c34107ea1b7a072c63f107d03463b186f90bf2108c06b40cd90e6210a04bcaeb06922862047c341041502166ba8d7708ee195a03fc39109a101e613381ed0d51015e789804789be12e4267403f95d60cdc04b808515da2ba451f89d313be27744f08a9d0f8a2b2c0668aeb15ca297402384f90a16102c46f803f057e11bc23180790a1a237c5748a5d1282290c02b407995c6104c5718aed15ca092c0a5826b0b4a039420e81470c9213bc0478a2701d20c6c41e85d90b99015e46f831b0ae623ec287403f808e02145748097147e274c4f08aed153a1f1420580cd15d62b94204803f15d228fc4ee805715d2290c18d40579056283a01fcae300f2104c27783fb04aa015c03f85930c8200fc22d8180808f025c0428ae9147e27845658a5d0e86237c5138a3b008e11bc4628464808f025c0428ae9147e27845728a5d0e862b2c06688df144e28ec20e8aed153a1f14575804715c616a412583f505820dbc01f80e701a1011e46f874315d228fc52e882b10f207045748a3f10562b944ee8a3b0e862a7439889d313c21f1452e840f00ae0e9c053861d03b6229c2f7816f044e2484220804703ca103408f87ed0c56167a0e0c5f50a2e108c20989aa83130b8c1424085812e2974576853915961d0c46f88c511fd01e6205850b165613e457184130b52128424a81c101d201fc01f805100f206d404282630e59061e0c48b0b030d087e45689cc82df297428684870fb10336575809715d22974315884b136e033457583490a962ba404b8aed043e26dc425862b15ca29742e98ae308262a74308853908c5033651f8a9d0f8a20a42be85a10d0a03342ea8337116a076c4ba86b70c422d6c0b780a711be246a308c46f00fe16a400188a9116a26b44ba45d3936e2ba4425862b060e290c2ea8539159623144518a0111ca275a2aac349117d14c60ed8a3e88f71bc4298421f93c210d451f415195ca) (ReplayFast.packedGroup 6 0x126c596849688870bbc3b744378c3210da106cae50a0e28e410643c99272163a1b5c3f307da1bc2152c2a508c50d9e0d18922859f158457442cb86ce0dac234402593060092162c143028a2422158cae5041b1bb43ed420195d60832085cae3082e017c026410795da10cc37882fc81933c7c26286c6804b009408382b1062225840ed895f039e1a845758f1f01920ba420783c2819309cc382895f12c2073c46f8a5312020804571811704ce0a7c165402585620c444b081db0e0a3c7c012815715ca0b145744025804a068c00982b1062225840ed895f039e1a8408f870515d63c7c57484e9058a2bb4572843309ca0bf41678f1f05620c44576895f0e0a25840ed82c515ca139421981cf0d42047c5d08687159621cc42588d3019a11840858133054e25dc4bf88df01910b3e1678a1f064226c41ce823d0c8e09341e48164859f0ac41888ae912c2076c4af81cf0d42047c78f8aed08661c141628ae509ca0bf427481a300262bac5d0868711a608f4126824708860ac41888ae912c2076c4af81cf0d42047c78f8aed08661c141628ae509ca0bf427481a300262bac31f897f0e32237c2fc867709b60ba436582ce8887042c4408ae30e32237c2fc820d02c90f262fc8718864310cc17486f6841b0ba43ef416594a626ea012c68715d60094158831112c2076c4af81cf0d42047c1be83f307da2ba43828f1f058a2bb4572843302ae139426d82fd09fa1104378824700610096158831112c2076c4af81cf0d42047c38281a115d63c7c47182e909b21314269861913622b8c5298ae909d20b1457682fd053e110401680250086027c3e48238804b0f2401480250641032678f8acb0e92047c3758aed05fa0a8c46984a7125e24b42308a05072e24242ca80c8820f2bac78f810705d20ac418881a10c320bbc17688e302c225840ed895f1742073c38289b114a61a845718ae9058a1bac572829f02ca21cc3ca87e10ec612fc3ff416584d60b2c403813102ca1dbc04f88110faa2b2c2ae820c853f18dc14f410b8596201c43d87d51521041e4b082b10622257c1e1844304e609ac1328ae30a22042c08386fd1e3e103457646fd95ca0b4442d8ae888873c7c0b0844308262baa221cae308861604572840d15d91ba637e86e88fe32db448444439e3e08f4574881b15da103457285070dda0b42158c68705621fc422185f28fe31f7c1e1842305f1158631285608127024c28c47e991ce0c6c46444439e3e2bac15882e909b20bb4473819b12c22e844af8a53039e110c396892512fe1f843ff84bf15d11f86133839b8ede08e217cc5f314a60be2158caeb1e3e2b8c15888e305d226c2158c39b15c63c7c1588a170ae50ac657182b1081e2baa158c8eb05611e1e39c87868fbf26e4575464182ae1404320826b025a01440de44bd9a122b94679856d13c903ee07d87ba862f076c51c8316897322f42e184bd0971191615f8644824f064c22081268fbb20e457447d9826209d410647c990e60b2a3e2caed09ca1d5e3ab8aec8de7100427741df8de625340ef47c19aaa35bc3e047b58032004c04d82c107591ece47183c286730ce415d85a8870b15641d940fb8452078c68989f11aae0e1407d8ae8888f0aec22388468f570aec3b4475390ea1d4a3c7c93911211e2e19b8476830f061c572477782fe186448b43e39c320f8a0eec1dd15ca15b2353c0a70d4e035a394c76f123113be27787e88e470d0446a471b91be28ec272891e84c72ad4319880682cb099c3b786a881eb14740b240db95c61104378805104c603d406d413395d60ba409946f789ca1ca2379c0cb129e077a344c9b70bbe1a0a0f7c1db03dd18762ef845c8bef029c16545d584d617da2d9c8751085132643a84c8852b0d1c14a44c990a2228224cc1310931130e0b084da897b0d5c789448b9dfe0d5c3f84165835e2be20aec16502b9049e093849882bb05740bf448992721bda23ec9d90eed08b66bf822c87df101437843b193c2288a074cabd01d10eae430861c86ab20f44208a2285cf197c2ea41fd845212f20d6c63f10010676565887681ef0fbc01fc40507c900ce52e803f01ee140401940f795d2237c3d8403f806614041aa803f0b6600cc286850101ee237c7558d4b15ca071c67a871b084a27c46aa8ae90abe35840dd81d11ab235b46c1800b0bce362c4fd82611e3e0d547a4887f06f228ec5768eef035a0d5c1738eff11e211f431584290d1103de07b8033007e14041aa85b281ef00fc34380330a022ba443f88bf15c63a0454e8f491d562bac6c5855f1ac233d40dd81d11a9635646b68d8313f62b940e3871b084a27c46aa88570f76227c00585e704c214347168e390bfa3c7c0a58aed1dde0d5c278819d1102132450d862b07621284711880d1016130c71a88c30aaa07f477f88f108fa122c24483ab08c500fe1aa80330a022ba401f887f15da2b9457588df086a0de451d80f68cff2a1c5428a228b672a1c542856688f7005423d44f985de1e3a23dc013002e1f8220ace4f0aa90d5601985b3082a14041aa441595ca00cc2d9850b09f22bac0a58aed086a19fc20a8871049a11ec203834915d60fb41f2467f8066140401f839c8cd7266c2af8ae88b6716cc4ac895b039d16ce574887f153a1f9401f452195d213742af899a89932b940a586f2897b10944f842e79c5a))) (q (ReplayFast.packedGroup 6 0x5446f841313021b2c44240159082004440a8007800e07b42a68aeb068210ac5764007800e004441b80c7018604cc5748ab70f221abc0b24007888a2bb429c800309ca021c0d180150022020441b883d0cb604cc5718aeb0682294c46f88fd0cc60a8c21185d1172a22543b182ed05de195c1f983ed0bf2117c026827104be041c08f811b0d4218641888006802b197c32e81da802303745758aed0cb62b8c209833705de0bb400184e508662544213893d001f0b04121400382ae196c5718aeb00060bbc017400380062bb4575800f05da0372007c4e502ae0204529865d0cbe196c41b883d108205fc08d8317006200b410e8223087a1c343cc85f90369000e06e88e30266196c571865f000620bc41b884101de003c55b80110a7e224c548831102121c145298ae9059e12d44058713053e108c3fe889704f1004600788e315d60d0c00881330cb62b8c0018081105e20dc41e801509ca2bb200acab715da10cc5298ae9002a196c5768aeb06862b8c1f983ed07a2005c32d80a115c5005e013877508c608ac0ac4015912a0f9420c840703061dbc04f8ae304ce00a45768ae90866005c00a81570a3207542ba802b049a091c1a881070de22bdc08f82cb0a8a06fc2ce4279813e009a0dfc81105b5060e35a815d8d5e1c4a007caeb0686003c32d8ae30c5e104c050802701c208ac1b1831881df004422f844515d60d0c007865b15c618bc2a5831906ea14ba003caed15d604cc0408a53088a0d0c55b8837107a210429c862d01de2ba404688290a8e1ad435784f315261e9c38989bf112a147406583f307da001c14886f1014e118c0acc3710a3104e617782ed02721862043c427054902065768087081a238c21980810a0220dc42087ef0cb6197c32e813315c62bac135841303b606fc0ac8ae308260cdc0d18951009a26144c08987130617e43c6818282b305742ad851b054a005c0ac41bf8cbe2bb4043865d081a2bac0ed865b15c6104c19b82ef05da2104340815d0f6a205422f842a83070a8c496415d8866102c571841304d6049c0acc64100a211bc30c4139825a10f201cc2ef007104ae16f84c281bb2bac1e184130cc1020604081e903d62bac30c840d15d9020657680870cb62b8c575827902ae09941228247049a037409881150866103430c809f01021bc442a40dd8262055c5768115081a2bac177828a810f021c06e81ed15d604e4177812b052e2bb42a8842a81032bac571840707ca02044324141880e0fb41f2412b82562bb209cc0870cb608d457140dd8cb6021c57180dd03e607c40b740ed92720aba06ec65f0cba0f5c06e8837157a2b8c1358ae90d5e19f4575865f0cba2bb420682e90546238c07687090ffa029c52580d081db037455e8087118e10ec27288410322234c1a0852f06221074239846881bb021c06e853915d90376043865b15c62bac11a82ed02ae0bbc2ea824708be0cec31780dd05de0fb419d83b906c60d7c37c828d0a5e1524217875681bb2bac209833b01ba112c2a5852e81bb05bc050854b0759021e4e980870cb62b8a043c08704ca2bac0ab80dd048a16d40f5861908260f0a06ec65b0446021c5748aeb105e210420980a512060adc2b086910bf203b4043865b15d6104c13284931082007419b80dc81db15fc0d081ff0c5e0c2c47186f903aa0d8c09c86e90b5a0aac54d8a97130225e44c382af124a24dc52b8403090a0acc2c880ec8273068420982b703fe099424980dc81db1bac15140dd95da13942ac8433128d021e5768aeb105e20dc41e884102ae2ad44188a9111aa03b432d8ae304d60804043824b04462ba432f81b7037e05040c88001027a18bc209830b05de04e44de8ae30e1a10f40508a4b15c6104c06b80dd0bf224ac15186250daa1c64517413985ca200c05384bf01ae17e4525892a810f2ba441e8837108220c455a8a9111aa196c5718aed04d6197c0438aeb07ea11da043c157010e03b42728aeb105e06dc0df814103220c4409c862f082626f40c1878f0826000440684bf07fa16f40ac85e30236062c0ae8643014203820c1c527014e03742c582a30c4a1b542ce8683023e1d940c1458b8cce16f221ec17f087a162a38cc8fb0d05199e485811f0cce16720dfc70911b21f54401411d837e04740c6443792721d7a1ffc43715d50aae5598a888093022402483ff05551bf61d183cd1d3d1bde3b780408de72bb421a82a595da064c22082a48ddb1fc448646e9857e231c4c9462f8cb626841f2461b882208820c3cae5023a06fc0c3430190320c022bdc61b0c5e15ea305c14f0c1512f611484bc8dc71f343e98ae48d9717e42fa86e301ad1a9e40d884b0475074e0e98d1f03a206ec67a8cf3166e348218bc8df062d07be56581ee8b7b05642de4253815e1ba20aec15d0eed03ee12980fa81b303645724657816e195a18cc00d06310836059820c815302a43f4467789ca2bb207bc0f715d519663a0872c8b5b2a445d08a8a84ab095437945958cb2200a27ac2730d4d11f64ac847c89e72a6c27a43db92ae13ca00ec0ad01662acc1ed4013802e004c0ee4019803a00640ee42b7856e2b8a2b0c5ad15c506a649d81a88abb2b8c13a849289831564205406d94721cbc1bc402380f6008c036449395c6029424944bd898212f224dca530d7d069e4cc89c1034d0cfe565833e892f) (q (ReplayFast.packedGroup 6 0x3f41ea440788562b8c575854b080e07c40f986190b5e1342203caeb0692101a268c8e9102d10ae5758001046a0d242a582ef08be10ac5764497845226d407982f288b32b8c63e85ab0a05107e740866e8737257c40a42d9882a04cc26842b183660ac467a429585b22baa11ccd090a31084e308850f026716fc71a405b95c6016c10941318266208204ec6730615013e1398879047100f615e84ff0a9a10cc24b809d088200f457585590e3a1c34098854914a6093c4ea8273083e131c22c8295009e0e6a20fc4ff0866153426d854d15d6103c339830a807b2b8c20f8053014a00f2027c169009d15361748aea8a931cbc1908ae48a07276c39081e2813b027457541b3836627c428188cf0501151e13582388a8b2ba42af894a8a87108c1f2453b95c631f436183d28a6f27c43b580ae85570c44155452f91c60f9a273c3f50a5d0b6620782d909cd14be4de85b88a4f0cdc33c449789fe125a28dc48d037906be0d789a3133e0652108c05f042108b66b4822c815f02bc4f88503119e188228cc3bb1a26140c1588cf50c4107f65728cf30ada07f2288c1e313b633d42b641258bc204920fcc00b0842179414c81f883730eec0dc450f9ca2143a26bce510a6d13467288554899f393c29b4425913e38ea16dc86105b5074e0e98d5a83a307446ac442183a2356a005c1d100150f5e37184d084531b8c26b41e38dc6355a0d9c229084902ce11481e2815f06cc21240ab815602cc0578a4d058d01c605d8070863f264c18f414f866e0f5a09cc14f027104be431812e84f7108413d42c98e560b221f5c2e907d50d1e1a38aea843b0cec10e425388260e1a0a4c0b304a504b60a4812c8897238c22544c38696213a247c95b091d02a605680a8841b02bc10644bd91c21962038c0710dde1de225ccacb105621aa258c9610d5904962f2812488ff237c32a434384960d0a0fcc9fb03f1049609281f8862b23ac18a43bb8366078a18ac5f1077504c60988314853335842af8298823b13c408e41b1950a25644ad81b115c62bac11a88e3150e217417682ef08be1a1c576854b085510ee0c782f4836306c45438a8512b6256446f885c83632bac34381b105de0bb422f821d15d906c623f81b10cee10ec30544a5946600ba23fc4a512b625642fa81cf14a611fa21dc43b15d904b60968114894b206437d436f95d218ac3ee41b195ca223c4ad844912b22b942838819150e2a145cf8ae90362256c4ac881903362b941b784b115c506c62eb8a390d7e06c43608a4f090a076424ac96712d614221e5c3cb0cd5112e52e84cd06f110f61a4887a885f118c48884ce84f709ec2a48220885b03cc2b2853b09950ede5768eef1de612ac26f834f0972075a1c1c3b70705107657584130a2d102e36c86d504a1027e1fa809e880f10ac57640dd8692037207ec5df01f9100e4ae86cc87fb156c2a58a8c87f722043828510843f2b9437a821e87af186404485b087a326dc3c743b985460abc52c85ed0ca5082e176820a825304a42528494825f1dbc097817e875f1ac434542c98e0a0b221d6c88f09610e562a18af686eb26dc0af435193ba0d421b8c39712090d460ed89df0d1906b655b81ac868f104c1a3830a8687055c1e7431f875e16a4053855b0ff90ac6684856d056104963e089fa82270494089879e863326f436f431384be23da172c4bd09ad00f601e831e85b717f42ff85bf1c710606574818118fa06cc10f802b067e2b8a166ca5911490a061148280856718fc4e386b883030b341148c6905660602166c2cd043e00ac57581f103e62ba41a4830b11be18643d842cd88262baa165c8df0cc50ade46f87128567104c575402b9b1600ac3dd42b19a2627c2156c1ed0bf50a962f78aea853f0fec1ca41e783ce1ebc572429b95c6104c48a415f8bbe057a14ccd6d1b050a4651c861c851b1c042c442799c5a14a4509424f94a622220c1c2e90305070e526894481db17ac076405580aa070c0de422f90ea18fc3c6422b8c3e2572111c625061d087629c80dc800b03cc3e1800503b906fe4ef81db062218ea0d1ceef1099060e207857c82b32b9439982b082670a64156411b8a7219e206ac42d045e03540ca4109849e0912081c559104d03be21183e481bb152c14d40c795c617d4082409f8f162baa04cc3410c59024e09682f4809b1a6442d862b16fe1a22018c8db10a900be326867d026e040a016c45f0a5d00ae0f68ae91a960c4a014c24f0b25009e0aa88aa802f2b9439780710b0500565748a9d0c561682008c27310e608f2001c65f0005001e57585750b6a07ac30c87548007004455b800310822bb42728433084e009c040801500222bac5768321073a196c41b883d14a623f40038ab71082068c01488df0cc60a8c21185d10ec617e4026822b04e2097c0158aed09ca0fcc1f6837116aa041c08d80168057225441488d48053068c040801500222bac5768321073a196c41b883d14a623f421984e500520fcc1f68b5511be198c15184230ba21d8c2fc804d045609c412f8775020e118c08d8375002d00a657681a3106e0204008883d002a2bac1908a5311fa001c42080290d0e0df444a88e30cc500a64148814804f0b3441488d2802f024c30c40158cba076c00880031082001c575865b15c62bb421984e5010204cc529883d0b5a14fc04381a30132) (ReplayFast.packedGroup 6 0x1414003846715ca052c258811b03e207cc1ff44b18a56141208dc00708ce2b9412584b10676052c575801f150a2a1c08d8aec89632b94139875a8937185c2e0449181da12943424399933a3c5c26f8607105a0534779826f1e060e62243c0391295119e233821d15d911de78f84de88cf07cc0f883ff0749040640d871f020111962ad849088c3237c3674101832a0404454443f857e13b221ac80b09f5107e29484ce883314a420a44019472005a1ebcae315d60d041fa8476872f05341cb43c7902216821d7c6070b9a0d3e11b834e8753181c2e68346873702bc3b581b8866b185c19a431b9de609bc14884ab03c60c6a18bc99d062d0e5e05c834e87270d5c15243839c5a14a4300434f8c2622340f1899d03ae0c5e78b8316868f053444683458c26267419ac1e31e2e0c6e118831789be0682137c26f0c290b5e1378f08854b213430a4291909a3c2213bce8d0c11002e00585e684eb002c2f241e39e92171a0dfcf490b9506867a48534824726f41f2405180a22ba205fc763075101c605f8070823b155c13b40e989fa15aa072c14b0239031627b8aea800b02bc00240a98a722baa04bc72f0935022e1a28ae280b30c5c571403987ae003e0d981e2800f0cfc04b800f000e274c5658aeb07ea2acc46a8ae3054900761488ae4800f2b8c00e8aeb00b2052c125808b0072001a045c8df0f6101665768acb003a237c57280a915d610cc02c401d812e2b2c0078ab705ae21d431f8801011615c44e98467003a03a43e88961063609d2045c00f15d6025c16b8ab70c7e21d4400808b156e2b2c0918723018a224c415874b0fa221aa045c3f501161b7a062cab71596048c391889310561f5c0df408b801e025c16b89c7156e18fc43a880115d621fc1fa8acb15da237c062808b1422285c2d688d507361b1c1f287d104ea068430c808907261f8a045c00f012e0b5c55b80e511be271c43a80c514ba18fc40088110e1a2bac43f83f515962bb419a8ae5028e052c125847b066e022c1c1844113c20bd219acacb10921ce425c8630825710cc280812a85af2bac57183f5066e11da159ca4b0f090abe78b827989be3bcc1a7848b0b4d04ee55e841e824f139430c860a8213134423040c5886e031204bc1090c4e003c0938aeb07ea025c571410995ca237c565873915da10d4575834107ea121c1f282d70992047c57183c7083209ac05482ef05da136426285d508be042417e82490de102a60078787015204ea0dcc1b913e109d60e285b2845b386413c420b886e1c4a0b5c2af0f2e24ba0acc8c11261049e4e3865b04fa212c3a98ab70c7e21d445186af024e257c4ee88c111d206544c8816b0b2d04ee41484b103b5049e2f586bd0565030e6b0855f045902a642580a90f2a030a06dc0f30aca1bca007c00f0ac210cc57640818bbe0bec483405d95d60bb41a340598ab213042238ae30aba0a6c13a80a5024e016402e876f0fb1014654e847d11da064201ac4e10a7a1004014400f801e196c007883d0ac202044208aed15d6162c280812b14720cdc4248ae304d613dc20989bd07e60fb42b589510bbe05642bf833501b600d409d8397087e10ba007c56115da119428087ef0b16003c43a854a801f1584575820b066e1404571826b083a13dc20989bd07e60fb41e1856b12a2177c06d82ef075e024c0bf8051001d15ae2a9856a88cb11942c54211814208422c5c56115ca02044258acb0af9138e22f821c8257138c09545898de2024a2b7c56d0add09de13b861a84c71b9c13143ab9c3238b429483aa84f3388413c45498a922baa2c1ce810b9e04cc74644d79d020f343024133899e04cc26b456f846614da2aacae3014a104c2b740f9854626540ca405195c6014407c855489ef104c1f244399c5a19c427b43a9855e24ac21183a8812710e4049457d8e8603321c1c8d315ca092c0a5847b0de61f9c46a83828ac3237c3d8411b88f60fd419b811b086a061c2b087ee869b0d241a68a8a8aeb388c71a8832823b092c022811c842b1fb410a456194ba219a27bc5290c2113d670c85d909ee135a20fc51509ea07221d1c41f074508be73683cd132d05764cd83e2818b08bc0ae40c3818a030c421455595c609ac0da454d953a25544ba454b959619422a4c2df087914e62078538805f2ad4017453985d20f0a29bc07f0a8909d6571841304e9060e0c18aea8a33344c29b4515957a19f2287c0cb0b29140e51e845c89ff06843b8427595c609d43e5404395c6105c021877089a30e5c15386ec81af26cc49a89068087010c06b43d385be0f4a109ce21042500164ed800503c5084e21282128347068c783443d95d60cdc301442b88262baa1e9c8e31496288a1d9cd0904720f4c281434584720c5a18ec46b03622a4a18bcd0918fa31a436183d308b1048e1a28aea81bb0b0419b83b2815b0a646a687c0805b2b9451c85c8800314e42a58349088a000405682ef005902b606e80ad11ba2ba4529823515c617d444085af10d212fc3478ab114d22aa457484bf15c60c9c28a87f70c6612d43cd8117054503c634180f10ffd0376222843c8163048c57140ad8a960d2446e8445000202b40588a5308560c5c0f78a7b02c22ba418e853901ba00b40f981f105de05bc1858ae30b322204392442b95ca103417784450a960d24000853900590f5630c840c81fb))))) (q (q (q (ReplayFast.packedGroup 6 0x1bec0ed406f9d020f340eb4031956e0c44544402995d600a426988e313c201bc0738a9d001a2a2c4ac895b10b900a65768035006201bc4718029098a001c54e875b04da09cc0a5887104960cdc12a801f01ee1bc44b7896d12d221540c7818b094212fc42240299e3e0d5c0038035006238b46c5873d18fa0eec67a80af08420a644fd80291c32259475580e700de21fc0fc83831dfe0034777811b03ee193a014c007006a00c43ad814b10e214141708aed07f20114136824b029613c40a880ed0436062c01481ff031e0f941f782f480df00d40188eab00de01ec26981f480f700c467a806f15da00d40a58d4b034501be1fa8007006a00c43ad826d029621c4282824b0a2e2bb423d80e5134e01bc22a8526806300340738a3901122a74049808900f600344718aed000e00d43ad8273029621c419b8517003e10144ad80c912b2076c018870e8127238c4f084d3144a0cd454540898112134c1d2408995da001c28b8405006a1d6c136814b10e2095418b86f101120e942668093024d01ee00688e305be01ec4f088b314a501ee00380350e7a01ec3ad827315c60b844718337003e256c4ac83ac80f7001c01a875b04da052c43885050496145c576806f880a01142788255062e1bc404482dd00ce024c0cb818c801b001c01a873d15c61d6c139800d0c9a292c55a88e307fe1242006c007006a039c0a585050332043403d84d300de00340738035000e3aac0cc8149021a134c0fa887f1e3e14a42af8d610e7a31f41dd800b1b1638641998e2d0c0233d40578421053227ec4b284151dfe0d5c0fb864f1dde0582006c00d072107de39e8c7d19ea02bc14441f5800e1cf463e8cf5015e07d2086caed11c6001c01a8aeb0eb609cc17888e303320524003803501ce1d6c139873d15c629e434f835703ee14a42af8d6118fa0eec0058d8b1c320ccc716860119ea02bc210829913f6259420a8eff12da25a44b78eef10fe2a747558d4b021a3554151864f121a05845058f1e85e30cdc00f42899a9635520fbcd4b006a2bac67a814b03462bb20a4c14909a60e920a4c199000e00d43ad82730e7a2b8c4718149063907d6294855f1ac2001c39e8c7d0776002c6c58e19066638b43008421053227ec4b284151cda0eac1e686071e3e039c6a58d550c9e08b473a85cd111a0a1c159400d889e114414481f705e200340fa42b39dfe0aca0a4ca3915d62e9c19b801f14f225a4064869f0bba052440c431d800e00d439e8aeb0eb609b4139814b10e22b8c47183370a2e007c5368a7915da0c5c0ea8853026e166218bc405066e09543f186f10719066601a8317008a001c01a824b0eb6052c5168198862f1dec1d242b395da3bbc1ab83448417271c105429f953a2ad418e42498d8e0cdc57541d98ce210620b0ce2d1c32259411682ac806b00d4576843315ca0e9201acaed006a2baa08ecf1f023504067798f17091606fc028c4bb034208c201ac035081e145a01ac1010676001c0b08ae5006a047418b8919079e07ac40d80510c320fd4191411d806a001c0b08ae50ab20e9412484470dee140424c82ef023a0a7c191405188fa274c46f8a9d1472247c1598ac715861cec39a850700a2188c3a881d9090a1b0219ac73b0e6a20620ddcf1f066900d6080833b15ca237c0738a9d147200d412d84af1032175c36084bf037622ba01ac007006a237c19b841d0a2e2b8c2cc8881097e007c53e868e837728e424a40c9947225a44b68508806b039c19d88df02022a74572800702c20dec003816101ce092475583571dfe0cec2948e2d1c32362c67981bb1ac2157c00583330c02040443f8ae51dde28e419b841d0a2e31f42028411015e108414c89fb12ca10541a7864f045a0ab478f80c9006a2884083811f0fb50dee545834d12b6256438780f7049200c651c851712d225b401a84110a121bc40188818869f352c6aa41b183622b92080c10107d62b941d241b190b600720b5c60713d205340d84101820205ac4e98337000e0d3c02086c7088e110a1a7cae5074905ae08089d3067605846798d4b0345040600381610202020c1fa8ae506460c5c30c83a48203039c46f800702c20dec55a8a4b083a145c57184230912192c248802f017a1e24139886f110e27b44f3823d02d624dc49a851d152204041a7437b9a960cec679816103450d3e56180f4834739b42948e2d1c32001c6c581bb1ac2157c00583330c020efc1e681d1053227ec1d586071dfe3aac46f83f501ce0c8c124841d0a2e2b8c63e8423080a10440578d550c9e08b473a85cd111a0a1c1a781a308120afc27641a386ae1bc401a8f1f03450d3e20884051dfe0d5c19b83f5079a039c1d0838f1d020dec7448089105a274419a8f1f0c3200d428085888363184c73a81e30b9a06c216ac2b505a90cee3bd8ae50749068e0d18334849309243b6431783d22462156ce2109ae160c1a341d78c0a0e5a0b0cae502c20e920d8c1d7111a0c5a08dce191d0208b4710841f05b2160c13b834e81cf001c2338ae501ce052c295850481cf237c003846715ca092c073814b07ae06c457583491136007a076cae5008a092c0a589a70316086c22d843a81cf0cec07388e30d8d039e073800708ce2b9412582ad0236052c1eb889b07fe03b4525802e87ff108c28b411b8676046c47186c68237001c2338ae50296) (q (ReplayFast.packedGroup 6 0x24c210827506660a644fd82db0abe35847778eab18fa01643278e21084a0b641568d4b03c1028657186df0fbe1dc442780a106c60382060c85b0bbe0dec1ba80f1019d01ce10e8aed15d60c8478f83571b16386463480b3025a024c210827506660a644fd82db0702157c6b0840f1d023bbc75581f5043a05d477f83d915da2bac190812d0662029c37d8f1f057a103c35380731a96030434e8695061e0754261874d02fa0e5a0facc7f1a9635543278e21084a0b6426b814d03c2160c156888d1dfe0a9419781e3014e08c40d084df1e2e0a44779874f153a096c34380e106ca0f920f0c5d913360e9412a41a99b16386463480b30126108413a8333053227ec16d80590c9e388421282d918fa0d5c2af8d611a123a0475580c103ea07844cd82190b4a13d473b85831d1222341e680c882fb123408a40c19d563bbc6c58c690166024c210829913f635543278e1904ea0ccc16d8e21084a0b6426b814d0abe35840fa899b0b4a03020bacaed15d60c8478f8381025a34242078c690d5208ec0398257049a0a041248cf501a609c42ef872f147205f40ba82c9096e113c16e841f024e281c201844b06d606a212bcaed06ae362c70c8c690166024c210827506660a644fd82db0abe35847778eab15d60874354823b00e609346a58d550c9e388421282d9055a17644cd81f5136a034c1388d1f1a42079c503412d82962464575814b0a8e2b8c576832104ae3bfc0968cf505920ac2096caed15d6087412b8eff0296151c5718331014e0c8478f812d067a362c70c8c6901661b0c63e839b084209d4199829913f60b6c15e855f1ac21bec12e840f1dde3aac119800f0c9e388421282d909ae053406085d91336352c0c640c18e160d5c7408eef1d562bac2c1888d054a078c11881a109be3c5c1488ef30e9e2a7412d868712b2206407083a7039e161424084730aa6047c17e83db09d6030212bcaed15d60c8412b83a519e9095e576821d15d60c8478f814b0a8e2b8c1ab8d8b1c3231a405986c318fa0e6c210827506660a644fd82db0abe35847778eab0466003c3278e21084a0b6415685d91336352c0c6406580ca096412b406f9dfe0d5c03741639dfe0d5c309810082b72b9442d8aeb066e237c2a383350632058c0ad838b0ee2036410840a395d60cdc20782bd072e028c36f413982721032227c63905c60cf453c870702290cf6575819f072d090e19e824282d718440b5407f838e01fa223c6250d761b921dec6250d7618cc406869f0b220ef435943ef87d6193a1c2ca21071503665728a3910b6036418340a3913a028c1b18384852718ac14983ee8237189408d43078bbe216c0af830687b70fcc12684ee85a714dc2b682d319ea121a0cec2e707b60672221ce75064d10ee13e88df0df626c446084e883472b8c4e385f502ca1b4c05e81a2883f26f409344198c6e20343ff421d95da0872111c9330546114c1114327875a223474083cd064d06de55a8a33036d02de05b88df156a292c252441195ca083437f440b9096000c2be407f9a9601fa204c9b718d20b9412a8c9319221bbc205440184d61aa20c4ce81079a06221fccc691aaa022c38b809287df22d42a643eb98d2024c1d989db07bb324c64880f30daa0bca131c70b1102098a1c4cae50bbe057c20040f18c4a203407843118df601ec188838915da1f543e883210e6e0b421ebc8df123d033e0678194860f0654312830687932204279827d00f61bec1fd81ad12ba159c188880f10121e9c52883890c1a032c3e887d7034e1b5c37343c18b0e1bf21d6c3cd0b990e861e6860681172b8c3618c7d18d235541cd808a83af388c2ba81d687330d5c0644397881e1dc41e140c99dde0324576427b8a1609ea072c87301c90e464db83d112e61a6a1c7c6bd071d00fe1f6803e871f17ac1e4438d99e631a4361803915ca252c2c08d8a86f7177c364434f98fe08a21a2c2e907850cee1f8888a866b2bac19b87de864f3a241cc431d8ee2183a108cae304d6084218dc1d104e903b66498c9109961b6c076431784aa266a17acaeb05d20b72178c77d07b90b7620b83c285ab0d642818af8856329341ec895d00d90aa61528289933a0aba00ec72f10b21ea400e41f598d207d212acd0918d22b9467a828103190926634853a844f1cbc036895d0d421c143ae87a084372bac20783c311c60f020fbc6fb044e06420ebc41f03ad06364da8721031907d65718c7d0d860b920f7ce2d0ce2107c2a4822c83af3a042c18277068d068e57181950c6a21f419340e9882203a20cccae304ce124a0cbc29d025d063e16683d9039d04065768eef06ae04020c6cc69136a1d641148497017a132a0c5cab10b45061e5718a530a3e291a0a4c9af15c5049e57583370189046e35d830e80a306fc789805080af09bc02b410d910621b418440f78e1629642fa8881061903b636e83e081cf3aac1a340e5897a294c56581ef0cba19ea064c607105a053418d40af879a0ea2049c0b3056100d616a8192801b2adc4874007800e003413280350eb500a678f806e801b003457583f5066e1b7a006c24915d600d40738029001a274c55a8aed0e362a4429f829f11aa092c0a583f50126001c073800d0052274c5258ab511aa238c01a88b30e7a0aa43558ae304e6108c35b409388f6061c33c408999ea02bc63f807b84fa) (ReplayFast.packedGroup 6 0x2c1998601077e342478f83a5015e33d473a828107de08b201fc7fb038620241f0401b80122bac10e8073003600fc020801b15ca1cbc0d887ad09e6177c00488df1472035c04b8ac715d602142948e2d1b16386463480b303fa108413a83330c02216c03083cd005a08346798e8114a63bbc7558aed0d8617d402680d91cda26f419b841f077e31f4302800f029a14cc4fd83ab0172223402c80f9023612b4077881680b33bbc755821d1dfe26740b1874f045a352c1c6404195c61c9c20984d9013900fe5728097158e177c46f8a3901ae007439781b10f5a147442d84f3064a032c54687ff0d0e038c01f8ae510b6018452988df0bea10444408137027a24aa01fcae30826048c0788388803701cc740800911be14a47168eef1d562bac5768d8b043a386463480b302ae1394069801b131a31f4361807315da13940ab8e81001214a47168eef1d56362c10e8e1918d202cc1ab8433008234240498059049210842998275042e27ec3008965082a00fc1e68605029a08ec02786a71a960b4c710822d0b06223415280eb0bea294c3158a9d022202aa075ce6d0e9e3bcc16b84ab037e08c40d084bb1e26170c141854107c6004c1e580f719e900fe00485291c5a386463480b315da2bac039801b0082024c2108275131a016429982170c02362c4fd8965082a3424124815718fa090436184e51d023bbc755821d1dfe0f6c1e683370c0a0534354823b04d2352c1698e21045a160c446899d02c61d3c1d1804d07c633d41e58d1f02da00fc08340d395c631fc4c68717082608ec6b086a90d4e024c126855f0702352c21081f907f21f04300864f13f6388411681ef12ca0b642c18277111a08dc0518ef305ae058c19780a7066e0504093843301c21dd41b0835f08d1028e6a58e810e9e0e8c1b783e30812266a009ca5311be347c009847102da0d9a00dc07302ae3a0400485291c5a3bbc7558aeb15da362c10e8e1918d202cc6b080a30abe0e0400584330666180407d809308420a644fd8965082a0f6c1e68605029a006c575833708260c4c09386a901a609c40708a0706c20d7c24f401b80b2006c3278cf51c4208b402685830e9e223477982d702c5006e77785291c5a362c70c8d6118d202cc2af800b066618040498421053227ec4b284151d020f34302814d14a6283468484331dfe1bec3618c7d00b2193c710822d0b0622344ce81630e9e0e8c54e848f10320f8c0fb81910fca0ff429082bf1172093c009882301d6006c22040fb95da10cc0ab8aeb04ba04e41a586a9047606ac136824d10aa1bc420283ed07c901ce00485291c5a3bbc7558aed1b16087470c8c6901663c7c1d28ae519ea06cc2108275066618040398ae318fe263414c86a9070227ec13589651a12105414083eb0c9e388411684d70b06053444682b3065e029c57584131d023aac1ab82a503c608c40d084df1e2e0a44779874f153a096c34380c506ca0382051c381003101ce37d86c3001214a47168d8b1c3231a4059821d074a33d40d9842104ea0ccc3008ae51e3e3a047558aed06ae01cc4c68c7d001e14cc4fd8965082a0f340518eff02aa342407d8e21045a160c099888d01923a2473a8e6d08fa02ac24784e881470024634821d074a33d43618ae500e6263463e897115da0d5c77780a281f733d452988df01f61f1c23880bd04c502ae0aa85f50df6294c05582730d5102ae23e88df01560b1c40c84ad0af60e4407c415582962462051c5291c5a362c70c80b3074a33d40d9842104ea0ccc300800f0a6627ec4b284151e3e3aac0b08d4b05a501ce5768357001214a47168d8b1c3231a4059821d074a33d40d9842104ea0ccc3008ae51e3e3bbc7558299070227ec4b2841500323bfc0b0864f1a96355200cc5f514a6237c27980b7065e1fec32683b901f212fc4e586930bb6163c3dc84b280130024572885b00e60834397806100320bd4571827d12ba060c06c401980120e94572400995da00244f580a2801301cc00c8aeb15da0c84004401995ca0b242ef8ab708322bac279872f147206c400b87ad001a0bd45718881035a069c1888ac701950036572872f03621eb42798ab70832003455b841915ca177c51c80170e5e0074279885b110206b41e481a7101e2b1c16a400d95c6105c3d9838900da26cc52887810efa143a004c21d057a01cc00683cd15d6103c78f84f3156e0e043518aed07b6362c70c8d6118d202cc2af800b066639b47778eab06ae05545718c7f024e10043548d4b07da3424049825f04e207446aa87c10c9e27ec710821305b607841df8e75015e0eb477f888d065a293438580c9014e262c4c7821b0b0e00244f78cf501da086468f8d21002600640f3839501b9055610e84f304fa1bec1fd81ad12ba06440188ac703be054e52985f5138e0562039c073025b2bac19b8ae50592216c207872f00c2054c174818304020fa4571812d09cd054e1d28ae4825b08ac06c40cf8f020bc2039caeb066e01cc20782bd0d52081c10483a6814327ac051407395d6103c039815502a607fc050807302a61d1c576821d15d60c8478f82bd070204b420786c30df60cf40678eff066229341da80a7044e1a9467a8d4b0351033e039815315d605540ff840f0d520c2c1f28771019e034c427836301c1033e5758aed043a0c8478f83571b16386463480b3025a))) (q (ReplayFast.packedGroup 6 0x38646b08c6901662ba42af800b06662bb40548f1f1cda0e9467a81b312e2003c21080ad0c9e030c710821305b6013c1df888d119603247448e750b4a266c6a5818c809f3a041e680b8807b31a45718c7d0d8608a2016ce81045d00160028ae9109600b4565857d105211fa016c00515960014574840b15ca0394002c00515d1005e6348093002d00a63d5812e803731a404640179a963552004c2930329001600489df13ba00a40028017000a0024016807b15c6263200bcae5074a006c572885b00c228e42ef88df14a612b408d822300e6005a00dcae304ce1c9c38b801b047d00b65768005001227ac46f89dd13be2bac0168cf510b6177c3978a39074a01c44c68ae3095a0d4407e8223033e26f42cc83370c320f9a016c005131a00a42948e2d1b16386463480b30366108413a83330c022bb4002821d0012274c4f588df14a63bfc77789dd13be2e9c7558aeb15c625c422c86fb095a17d429981db13f6067c4b2802d06ae3aac5758d8b00fe04e42a2811c805b00b478f8a1d02ae18641e186a7009e108c08d8668805b14a47168e1918d202cc0d9842104ea0ccc300897108b214cc4fd8965082a2b8c247806e800b00a446f8a530a5238b4576821d0012274c1ab8eff1dde2e9c2798eab1b16386463480b31ac2157c00583330c0200f45718c7f000a0024014803d15c6237c03a8ab7083200b442d85df0e5e28e403882a3083e241a016c0290a5238b46c58e191ac231a4059855f00160ccc300821d00ea21fc73683bf001200f45718c7f15da274c77f8eef1d5633d40448421053227ec1d583a1029a00b40a58546805b342414083eb0c9e08b473a83ad111a26740b18d4b078209540ae400595ca33cc0fe801d10b6177c3978a39074a1084030802d08ba035c38b82990f5a34244fd83250502259400284150c9e388471a808510fe0fdc20c8e6d02d61c4c01289c50a2502161168e191c4214a47168d8b1ac231a4059855f00160ccc3008965082a216c46f8eff1dde135c2c1814d111a2674051816280eb08740048029007a2b8c63f85291c5a362c70c8d6118d202cc2af800b0666180446f89d31dfe3bbc7558aed1d0201d467a885b074a1c5c0498d4b08420fe43e0864f13f6388411681ef12ca0b642c180a304ee223411b808480eb08740048029007a2b8c63f85291c5a362c70c8d6118d202cc2af800b0666180446f8aed13a60d5c77f8eef1d5606cc210829913f6259403a84151a120a041f5864f1c4208b40b084d70b063c7c0a6888d02ae267435380a302c502164e88162807b237c5298ba709e61bec0c5888103b6025417186390e0229f44008137128221a44e180cb14621bb40a186e70bb61ee41c7402995da2bac00489e113a600a403d80850079023616983dd0a6d02165718417057a15640cc80a50252037201ecaeb001200a403d8ae3082e0d1401e8aeb001200a403d8ae3082e0d141d2821d005221fc7368d8b1c32358463480b30abe002c19980090112108414c89fb05b60efc67a8aeb00f62b8c20b83451e3e274c5768c7f06ae3bfc7778ba71d560f340468d0905020fac3278e2104260ebc73a8d4b03c100f61d28ae4805300244e98aed005200f405083a515c900a6575840f15da087400489d306ae3bfc7778ba71d56362c70c8c69016635842af800b066602145728cf303fa216c2ef856d0e5e28e4210806108ba0a644fd82db00522b9442d872f1472177c22e80090f061dfc04a8ae302b500a6684828113b6193c710842505b2025c571809d1cda0d14109802880df39b4308806e813b26dc3158aeb057a103c19b81270f660d9435980c0812f2bac20786fb110202540ed877d0c3e0cdc273852f07ce0ba403640958df6076c171863914fa1ff2042caed15d60c8404283a519e902165758d8b1c32358463480b30abe002c1998aed001208744e98085011a024c210829913f60b6c6848c7f06423c7c1ab8eff1dde3aac14083eb0c9e388421282d9055a352c0f0408d95c6052c2a3408595d6087400489d315da0c8478f8d8b1c32358463480b30abe002c199840f1dde2e9c75586fb1102076c0cf861f091e0b8c31c8e6d14fa1ff4142870d10c604543b8817f05ee16e410f8421053227ec16d83bf00de084c3278d4b1aa901d613586a880e70b144a0401991020062032c5690e7e1d141554031956e18fc44080310b5a1cfc38286a10faa201a031cab71512257c4b08a5308d9006e0b48aeb15c6099c14d8199082619cc058807507ca018c04a8064801300245758aed043a13cc46f8a5300361b4c039801b0012237c042898d15c610ec0d140858012237c00d86d314a6087427985291c5a3bbc7558aeb15da362c70c8c69016635842af8ab710fe0e041ce800b08621064736808d06ae1aa4199866304160a8c0ca826b04be09c430089bf0ba22e5463f8093077e108414c89fb075600fc77f804102ae10cc17786a71a960fe4327822d1cea02bc0128731151215dc29f8a0b09a21f14217828b06d60312039cae5003a216c2ef83a50e5e28e404b806103620b4406b8ac70f5a0d6408f82ff0a3a01640398ae30e4e13540b384c709b205a414582fd116e0dfc16580ff094e06ba039c8df04fa26c4460841080b3294c06586c508321ffc4bf82ca808331a4059809308420a644fd83ab0a5238b470c8d610abe) (q (ReplayFast.packedGroup 6 0x25dc07a404394a6237c0b282cb041617e43c98795084617dc24e4013873a003e009800d066e104c1e68e811cda14a47168d8b1c3231a4059805119ea06cc2108275066618041df860515ca010c6a587c113f60eac05c8eef046e003c00281eb03d2104c30c83c2801f3c7c7558127111a0acc052876901c211d42418361001d010e1e68e811cda00342948e2d1b16386463480b300a233d40d9842104ea0ccc30083bf15d202b44fd83ab0172010c78f8eab00b63a2473a822d0c9e352c6aa405b911a0e645764043879a3a04736800d0a5238b46c58e1918d202cc0288cf50366108413a83330c020efc30280ad13f60eac05c8eef046e2ba42af8d610026104c19b8eab0786017444682ef09a6352c6aa864f00be08b463f874f1dde3bcc16b8aed09562b94272815719ea362c4a88357084e010c2e1802d07c6266c1148c910aca24fc160824280270f347408e6d001a14a47168d8b1c3231a4059805119ea06cc2108275066618041df860515c61b0c63e89710a2214cc4fd83ab01723bbc11b8aed15ca2ba46a5801b045a39d40c48eab0e9e3bcc16b84ab072606fc11881a108ee00346c58ae900a22b9473685291c5a386463480b319ea06cc2108275066618041df8ae30d8631f44b885110a6627ec1d5805f000a352c00d822d1d023aac3a783cd017239d40c48eef1de60b5c57684ab0c0a08dc0f581e911be294c2fa83370c32058c02d8aed09ca055c7778d8b0b8600b41ea843307c634241e58013079d016e0218f0f1e2227fc101820500b60a8c05f405f879a3a0430280b91dde08dc5768e6d1b16193c00c822d1dfe39d40c4899d02c63aac3a7405b95c62204319838706150146002805103d207ac02d8413074a18641e1405b800a01440f581e9066e2b8c1d2861900ab2ba442d85df14721cbc038837f11be28e42ef8ae9120e24e41834053801a177c51c88df120e24e457480b7060d0146574885b0bbe28e4279872f11be01c4028841f120e0a8c31280f10d061b441e24051879a3a04736800d0a5238b46c58e191ac231a40598ae90abe002c1998601077e18147558eef029a2bb42b68ae318fa1b0c00c81b91dfe108405689fb075602e4446899d02c61d3c116864f1a963552021c26f00a100360218ae9001a2b940268053000a07ac0f48b3b00b61dbc18e8aea80a7010c0068ae915ca0134571885b0bbe28e439780710139010e006805315d206740214053801a2ba402182e7000a167c575833f15c62b2c54e884b0afa19744148913057a14c4180834d13c613fc1074043800a010c575840f03d607a43b883c28087010c574800d10fe001457586e1073d010e021859f0009010e575840f001a2ba454e82bd000a2bb4029825b008625644ad81cf0d0e274c57486fb0662220440c80a70ff61a841d380e10f9e1204239836d06d210ba021c04315c5014e002800d15da014c0218ae280a73bfc0298eff02962ba4006840f1dde22045768321057a18ac031826b00be0cd419b86df047a10a417587dd023e0d944a88243063e1c3402a40639b1638646b08c6901662ba42af800b066600340268cf50366108405689fb05b63aac78f8aed06ae31f403489710c9e388421282d9055a16944cd8d4b0319014e002800d15da010c574800d15da3bbc6c58e191ac231a4059855f00160ccc0268cf50366108405689fb05b63aac1908f1f06ae31f4034864f1c42109416c82ad1a960782021c40f050a0b7409382eb06ca0dcc1f6837704861c4443183970396154c3238067012100d64e98064801b02a40068acb15d21d0c42580cd105211fa018caed010e110451d837108c5003e1af8462801b00342cf8004801b2bac002800d03d607a43b8840f07850036574855f1b1602a40078aeb00da2bb416e80051a9635840188c7f001a010c7558c690166074414c89fb1c3239b40498d550c9e084c71081e11cea0eb44468f1f00160ccc16d83bf07420a1c20b841f0566274c526821b00c62b1c67a870b1a120cdc1e68ab7083213cc1ab80c90b0e01bc0d2875902760864029830501e600d2037cc7f1b163864634854f039a0a8c07682191a3e34840bc82f30f7a1edc4fb817101362be406f89bf0dba1632018cae9001e2bac03684170f6613cc37d827d00f60fec4408031032206b456381df02a501b61ce800f95d202a40368aeb079a3a046c58e191ac231a40598ae90abe002c1998aed01523c7c7368005001e3aac16e8d4b03a20a644fd82db077e01cc1e68e811cda362c70c8d6118d202cc574855f00160ccc0078d4b03a20a644fd82db077e181419b80c51d5602a42078f1f110201bc0078d4b1d56362c0a5826b079a3a047368e191ac231a40598ae90abe002c19981d1053227ec16d83bf0c0a3bbc0a6805f1102103c19b80a91e3e0af428683a519ea06cc6aa864f0426013c44682b30e160cc418f80a70c86146c1d3406f812635543278213009e223414382b30e160cc415e80a7063e0e9c1b0835f090201ba039cc7f0086024c6aa864f1c42084c0f0804f1cea2234744839880db2b942ef885b0e5e06c40368ae915ca1cbc0d88097025901b6571841f11be0e24067806c80d331a40d9897108b1010e175814b04d6017c108810b047a010c033806900ab14340de805502e6249a037c47308c5003e7558ae30d8631f41e68e811b16) (ReplayFast.packedGroup 6 0x386463480b31a960c6c199860115d207b40e8829913f6259420a8e6d07563aac78f83a503022bb4777822d06ae110a007c005001607c40f9800f02de2b8a007c005001607cc0f8800d15d618642968055046a2b94576800107aa061c1e1400b80162ba443f800e80172ba40078a9d0c5626dc46f8025000a2ba40078aeb00262b8c209801d16761f2c576800b03d6104c54e825b0d0e083c0108028801700342948e2d1b16386463480b300160e9467a81b3084209d41998601000a00746a587c113f6259420a8ae915d6004c7778aed1aaa07ac0f48c7f1e3e3bfc1ab80171a120a0400d8eab02c10096572885b0d12057c23089a4803b2ba4007801315c631fc00685291c5a362c70c8c690166002c1d28cf50366108413a83330c023c7c52988df09e63a0454e8d61015a157c4fd8965082a009423e89d304b60a7c755895b158e073c5148a311a9635543278e21045a160c099801d1a9633d45748c6904aa08a41358c93192210a43f54025801a14a47168d8b1c3231a4059800b074a33d40d9842104ea0ccc30080ad13f6259420a8ae91e3e3bfc5768eef06ae352c6aa864f1d560582009c00d00160e9467a8f1f15d2003c575801315da3bbc01289d308fa1bec2fa8a5311be13cc54e862b1102123c3858ab5053e0b1c0e78ac7029628a401d8a310965009600685291c5a362c70c8c69016606cc2108275066618046a587c113f6259420a8eab0d862ba40078eff0ab20d5c0b08025014a104c13f8126804b31a40d98d5518fa25c4169401d93360f8c73b8e89079a016a009c00d1d5614a47168d8b1c3231a4059800b074a33d40d9842104ea0ccc3008f1f15d202b400c89fb1dfe259420a8aed1dde0d5c0b0864f1a963552005c00515d2003c575800b167603a43158157079e206c3ee811f048e09340f481eb0c320c8c57684e507da041a005c00d0a5238b46c58e1918d202cc0058093084209d4199860102ae2ba40078a9d0c56358405689fb12ca10540098a5311be2bac54e85f50df62834440848f066e20640c881f70e621f9445888b9057e1e6408783d1032a1fdc12983bc802731fc6a58d550c9e388411684d70b06004c4e9870b156a0a7c01d8a0b101a202c09a40139dfe352c574855f001a237c6c58eab111a0a1c5768eef06ae267415281010746028c1f1885b062d002e575800b000a07a40f583d515d9002e0068a5311be2ba4279800f153a18ac6c585291c5a386463480b31ac2004c2af800b11be2ba4315885b06ea1184454400b80163bfc7558cf5066614045768eef036618042198357084202b46a587ef13f635544b2864f082a388411684d70b0605344468613133a04041d183e3133600f413584290ac604642d082a3026a10b44048a0b14622824114846b18fe0c944e18868802f2b8c2aa8413014a040a009ca9d0c56274c12d829f141628840098ab5016e15cc09a88190e121e22009cae304d610a408c85630269003e575801715ca0e9400b8ae50bbe003446f8a3901ae2ba4279885b0026003c002801d00c21cbc0d887ad004a07a40f5861908260f0a012c2ff11be1b4c5298419056e271428e8058802f0034002801703d62cec009800f004a00dc4e98ab3118e2bb42ac8413024e029405881c307860084253876f0cca01dc15d889906c2118a012cc690166001400b8d4b03a207ac0f48e6d1b1600345768025075627ec3e081b3012633d41ea83a4804b3bfc57683571dde39b400685291c5a362c70c8c690166005c6a5831b066618041df8013001e2ba40128005002e07ac0f480130c32104c1e140259e3e0e9467a81b31aaa00fc634800d074a33d40d98d551e3e39b42948e2d1c3202cc18d83330c020efc1ab8ae9000a071c7558025015e017c73a8c7f045a14dc0fd8203040a08cc0a38034807f34241408eab015e009473a805f045a31fc00d403581e615940c982b508260372012cc69001a237c36985291c5a3864059831b066618041df8ae9017602f41fb84cb103e0ea473a822d129600e463f8637136225ec22340179dde2bb4736800d0a5238b46c58e191ac231a40598ae90abe002c1998601077e003c55b801309e63aac20c835700a234240498421015a27ec1d583a1029a00d457684e515d200340078eab1dde39b42948e2d1b1638646b08c690166157c00583330c020efc00980510126108405689fb07560e840a68a5311be13cc55b8433084e00fc218843b101609cc43688830ffe005c053864f045a39d41d6888d004a274c46381c303820342012cae9001a003c46f84f3056600943628a970612262c4c7892e807f2ba4006800f1d563bbc73685291c5a362c70c8d6118d202cc2af800b066618041df801300a2024c21080ad13f60eac1d0814d11be1b4c55b841914a613cc57681650596082c0ca842d123a27144df8c7f0766193c1168d4b1cea0b941d6899b111a0f8c1e08ef305ae058c4e9803f00ba070a01acf1f074a33d4140805f18fe01041f58eff0c9e00d44e988c7038608b45638e75075a223415281e30462068426f8f1705223bcc1e083e31336018c3ac89f913e60d6c26e406393a62adc46381c311be1b4c52982cb032a26fc02e803e80bf294c46f843b0415017643683e080a32adc20c8a5311be13cc1358429008610c4405886d11061e543ff82250ec624d428e86c50242)))) (q (q (ReplayFast.packedGroup 6 0x31f436183b30a6609d46c589fb04c2002c1c183bf0c0a2bb41ab8eef1a12092477f800d0002115a006cf1f01ce02e421c8d4b05a5002e14a8000800b362c57186c318fa0f347368e811dfe000463480b3073610845768eef15d20d5c5758eab0bd204ac6a58f1f1aaa1f0409289fb000a0e0c1df8605068e02e421c864f02aa2b94679856e801338b40ec4005879a39b41ab8d8b1d023bfc5758eab0bd204ac1f8833707063c7c1df8605068e013c21c864f08360df2000c001000a2b94072400580022ba446f8acb109615f400187b080032ba4004801b001e00340048005001607b455b8ae909e6237c00089d3036e1c0c52585150392153c13980a713f203440864001800a2ba4006800b001e00240008f1f03da2adc291880b034a14a47168d8b1c3231a40598d4b06360ccc30081d1053227ec4b284150abe35841d2839d0876294c38086a30ffe3aac67a818118fe09cc31e8e21045a04cc009862b002a174c2548429039e13a408b801680372b9442d8060802f17cc3cf401395da0d5c7778e6d01b639d4114815d1dfe39b41d083ad0782053444682a8800307b45768ab715d614ac296880b03e207cc30c8001116e1ffc31e84e903360be4322845e801300245728013000a002c0f6800f15d22adc20c40138546237c002800b15d60d0451c85df120e26f40f881f3074a2bac30c837c80130034007801315d2005c46f86d3136e002200bcaeb00160d0400685291c5a362c70c8c69016600146a5831b0666180457481ed03a20a644fd8965082a39b41d583a100263bbc46f8aed001e157c6b081f103e614ac2798eab029a005c78f83a50da6294c02f818106ae0adc63f8043045a271412a8e7500c6266c1d68eff07c6223430983c10511005e46f84e502ae186426d88b714ba198a009c00515d2002c0f6800f156e1062007c005001607b40068ae90a5a003c5378a85002613cc46f8ac70042006c575800b000a14ac29685250a4607b40f9801d018a0e940128413002d00960068d8b15d2001400581ed18d202cc6a581d1053227ec73683ab009e3a042948e2d1c320c6c199860112ca10541e68605001e006c755888d050e14b4575801d082614943da80c5137a237c78f801314de14ac291855f1ac20e9400c8cf5030231fc116874f15da3bbc1ab8ef305ae12ac02b85c3005a0f8c4cd822904aa324c2b280db04d600c40a384290cea0f1a010cae50bbe216c51c80d7059e008452588df036e0b8c151835d0821008657180c5137a0ca448380cb05461bbc25a401d8026002c006800515d207b457180188037004c00e8005001607c40f98aeb02de186400d8ae2803b002c0068013080e003c0028ae9150a2a0c53d852b0a4607b40f881f311be282c510816f15c606dc171857303220b0c384811f0f122bb415184e50211004e005800f14de0014740800d0a5238b46c58e1918d202cc6a5831b0666180457481ed03a20a644fd8965082a3bfc0098ae519e6216c0d982cf0056388411684d70b06007457480050016004c0078a6f15ca216c16781f103e62b9442d88df14160e1457582a30c32020200ecf1f14723aac446828715da3bbc1ab899d0c263c5c023848b1de61d3c21a81348027002c002852b0a5a149429181ed03e6004c575801d018a104c01083a5002d00860098aeb003a104c00580050a5a0314755800d1e3e3bfc2928e810a5238b46c58e1918d202cc6a5831b0666180457481ed03a20a644fd8965082a157c6b08e6d079a1c541f683f30f6a0eac30283a503ba013c67a8181111a08b4143874f13a2126c30b802d07c6266c4da82811a12052c13d887109463c5c5768eef04f100760098eab1e3e3bfc005800d0a5238b46c58e1918d202cc0028d4b06360ccc3008ae903da074414c89fb12ca10542af8d6115c6022c010804d0c9e33d4710822d09ae00f42c1899b111a0f8c14383a313a2185c00e4021801a362c5748005001607b463480b31a96074414c89fb1cda0eac0278e810a5238b470c831b066618044b28415079a181444682871e3e157c6b0808b0c9e08b43a789d1093600b41f1899b007a0e9467a401d95da3bbc1ab82ae8027002c0078a85000a07c40f9800d15d228545108aeb02de186457182e30ae62bb4000840d0571003e5748005001607b42af8d8b001a3aac007801313a60a7c1eb8a39030208b4740874f1c3238b463480b31a96074414c89fb12ca38842c18e6d1cea06247778ef305ae3c7c294831b0666180420a84d7046e2bb41c983b7005a0f8c4cd8ae519ea007451d852b0a463584213801901b60d3a00ecae9000a002c0f6800d15c60062009c00b000a07c40f9816f000a002c009800f03e207cc5718aeb0c32006e002800b03da2b9417d805280270034002800b03da07cc0f8816f001e2b8c5758407031e0f54576400f95d2237c00989b7153a006c0028ae90016003c0098aed06ae3bbc7558aeb0c5626dc78f8eff0a5614b4292852303da07cc00e80c508560e9400b401d801a14a47168d8b1c3231a405980050016352c18d83330c022ba40f681d1053227ec4b284150abe3584571808b0b72193c67a8e21045a00f4099899b07c639dc193401b95ca216c2308629086a094200bcaed07b60fb41b983650066118c19c877510c60884323836a8027003c77f800b000a00342948e2d1b16) (q (ReplayFast.packedGroup 5 0x27845458ac3001a0a8c3248a02801314a40038a5311be2b8c00a8aeb000a092c3a383cf079a38b463e83bb1b1608e40fc86011a12002414c89fb15da1cbc34b800b15d6001c57185f51102237c5298005049601142788151054e0ffc2cd8869126612fc49d80130d1e0c0c554804909e619b4025400b9c32259444083ff10d212fc0d68e81001617d42768019086e00bc19b8e6d0756013c755801f111a10cc1438016802b2b8c00388df14a60ffc43489330029006609e8579039d005657185f51102294c05a847880232b8c43c81488007000c00a4005800e2b9400c872f0ee628e414681a514a6001415088df022609cc00885f915da2b8c5298aeb06f2135426c8413036a11bc3398131051d006600c8aeb081e145a00ccae50032001c5298aeb0e5e23bc28b401995ca0e94575801907ea049a00cc00715ca006400d84cd09a6238c3978ae31102093c38683ff14a613b443482bf08ca04da00dcaeb07ea0c8a00ccaeb00320bb4177876f099a134c471809f0a2e053c5718423087e171200ccaeb07ea0c8a00bceff15da3bbc1ab899d0375005657185f507fe0794434400d95c617d4440880d018e01ac319869f0b222ac4006401395c6220406a8701061a06143cd400d95520caa002c88105410006000800515d60b7c21e4009801a074a002cae900262bac19f8ae3082600144e9874300022b2c1e980088027000457583f1024e0e945768ae500022bac19b83f1002a001414a8ae30032004c0a5829d0e51004e0028aeb15c6000414a8a4b066e0fc41668a0d0e8a065c0cf85430025005657582e106f9004e0c88449102d003e13988790d51003611c83bb0a31002e20a860480130cec575400595d600140008aed053a138c170808e800b0014575800107e2049a002c39d15d60014572800b07490016000800515d20024565874310960cfc0668ae30cba197c29885ba8013002420980010b6d002600580131d562e9c63480b318fa2b8c361800f084209d44408d8b15d2157c0028a9d15da0d5c7778f1f1dfe006c716801d19ea01a429989fb04c20e0c6a580391296002433881d7133608a46b0800d0e8e1d1439f83cf1032005a006c00d00021a1c4ac83df148e061c3f9826508520052006c7310ff21fd4127800d002900762fa8a53091e220454e872f062a0b2440c84490e620de43b08767042a1e9200dc5e90001005e40d87310fea0052009cae3000a123c574800b00261bec0ed401394a6123c54e8a8b12b211b2007c39b0125003613284288017000422b40058002001457583f1024d00165718005067e2ba2002cae915c60f347408e6d18d202cc00280930842) (ReplayFast.packedGroup 3 0x3434b852b003e2a0435181370b32145a006c00d000e002c57185f51102002452988df0f461a7c1ff8668801f14b41a9400d800e002c57185f511020024529800504962bac2228157129213e446f85af124a003400c801e801b2b8c2fa8a53124a24a40a288810f3a02d433481770dce01ac082800d0d3e18cc2c88ac3153629fc4d2817b145d002e5758009000a07b44098027052e237c03c8ae3001e1a5c455834314a619fc00f808300461b1a004c0090e862bac1fa81270029002620e800714a6237c571801515d600141258747079e17d444083ff066e166c43484ed097e24dc49a80190d1e2aa40048a9d003e))) (q (ReplayFast.packedGroup 2 0x1d0c529800c80071074005887311be294c0018004801f001c005874314a6003c47c841d15c5003e004855103da2bac46f800b0e86294c007800903da237c0058a53000a092c0ab844d048a09cc001400f95960ec404c8aec801b004427681c5027e0d52005c41d15d60024002824b001e237c0058ae31102) (q (ReplayFast.packedGroup 1 0x241a4800700161d0c5298aeb001e21cc00181a511f21e4408786a30f7e2b8c2fc855b014e01f2001c41d0006001c00588df14a62b8c50683ff15c6) (ReplayFast.packedGroup 0 0x2ba40008aeb0006103c28b400395d6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x808100400a00000848000200000000400008000a000000810000004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x808100400a00000848000200000000400008000a000000810000004000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x808100400a00000848000200000000400008000a000000810000004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 52, 59, 85, 87, 103, 122, 157, 175, 178, 183, 205, 207, 218, 228, 235, 243] 0x808100400a00000848000200000000400008000a000000810000004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j16.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 89 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j2.mp hpred)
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
    exact (j14.mp hpred)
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
