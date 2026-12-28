import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x15787e)) (leaf 0x1e22c457831)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1be35c6789f)) (.fork (leaf 0x2022043e871) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1ba3344684d)) (.fork (leaf 0xd618c2582b) (leaf 0x12781e))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x11f80e))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1a62cc49883) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x11620c05803)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1762cc5583b)) (.fork (leaf 0xd619c32863) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1da39462865)) (.fork (leaf 0x19a2b44888d) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1c234467891)) (.fork (leaf 0x1de1bc35867) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x16629c51883) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c0700d812) (leaf 0x19e31c61847)) (.fork (leaf 0x1d21a433865) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1e23bc738af)) (.fork (leaf 0x1422644a889) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1b23544c859)) (.fork (leaf 0x1021e43a839) (leaf 0x10960b264))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x620bc1682b)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 62 0 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 64 [62, 56, 128] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 29, 45, 77] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1141b3)) (.fork (leaf 0xc217c2b84f) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x2602c03803105c0b014010) (leaf 0x1e6394718c3)) (.fork (leaf 0x15226444809) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1de37c6784f)) (.fork (leaf 0xfa1b43584d) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1c22844f891) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1aa334628c3)) (.fork (leaf 0x1ce1dc37867) (leaf 0x121892))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1e23a472869)) (.fork (leaf 0x115195) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ee35c63857)) (.fork (leaf 0xf21dc33857) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17a2c4568a5) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xe61ac31843) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1d239c53867)) (.fork (leaf 0x19e2bc4780f) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xf61d439853) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x7)) (.fork (leaf 0x15e2a4538a3) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x2d03a03c0690cc19024028) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x1ba2744681d) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1021f43d875) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xee1cc2b853)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(bitC h 24 1 3 (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(low h 24 [23, 22, 20, 8, 56, 88] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 52 [51, 50, 60, 36, 20, 116] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2b9)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0xf21642b819) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x2023846e8a1)) (.fork (leaf 0x14622c41803) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1de33c658c7)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x14227c4e891) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x19631461883)) (.fork (leaf 0x1ce1bc34867) (leaf 0x120810))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1d239c728a9)) (.fork (leaf 0x1aa2744c895) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1ea1d439865) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1762bc558a3) (leaf 0x1646c1298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1822f45d8b5)) (.fork (leaf 0xe619431843) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x19e2444788b) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ae35469853)) (.fork (leaf 0x1021c43786d) (leaf 0xf15db256))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2023e478881)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1b232463889)) (.fork (leaf 0x1d21a433829) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x114a27)) (.fork (leaf 0x1422744a81d) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xfe1ec3986b) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x20230440841)) (.fork (leaf 0x1de2fc578a7) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(start h 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 103 [101, 99, 119] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x10aa13) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1da39471865)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1da1b42682d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xce12423843) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1c22844e891) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ca35462845)) (.fork (leaf 0x398370680ce18823026) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x10d197) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1b235c6a859)) (.fork (leaf 0xfe1dc33857) (leaf 0x105603262))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x14227c1081f)) (.fork (leaf 0x1da2b45288d) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1fa2f45689d)) (.fork (leaf 0xea1a432845) (leaf 0x11e80c))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ee3bc73867)) (.fork (leaf 0x16228448889) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1aa34c62895)) (.fork (leaf 0x1e61dc39863) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x7506a)) (.fork (leaf 0x15229c52889) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1b633c6584b)) (.fork (leaf 0xf61b43584b) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1e634c59873)) (.fork (leaf 0x14227c4b88f) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1c237c6789f)) (.fork (leaf 0x1021fc3785f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x2023e440879)) (.fork (leaf 0x1622bc56831) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x18ff1862e)) (leaf 0x1e22c456891)) (.fork (leaf 0xc21642b819) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x116a2b)) (.fork (leaf 0x20220438861) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1a233c6588f)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x2023045e8b1)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xc758723e))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x16a2744a893) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf21d439835) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x12222408809)) (.fork (leaf 0x15e2b45582b) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xe61ac32863) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1de1bc3584f) (leaf 0x12b826))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023fc78881)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0xf21a433849) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1de39c678af)) (.fork (leaf 0x1b22844c889) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1622b41882d)) (.fork (leaf 0x17e2c45782f) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(prev h 63 7 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x16a2cc4a835)) (.fork (leaf 0xbe15c2781f) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1e639c718a3)) (.fork (leaf 0x19623445883) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfa1b43284d) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x103145) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1822844e899) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1aa334648c5)) (.fork (leaf 0x1ce19c23827) (leaf 0xced96242))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1d239454869)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfe1dc39837) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x4207c0e81b)) (.fork (leaf 0x1da2c45688d) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1822f45a8ad)) (.fork (leaf 0xea19431845) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ce38c63867)) (.fork (leaf 0x1a224447889) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1e636c698c3)) (.fork (leaf 0x1e61d439853) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x5602c)) (.fork (leaf 0x1ce2bc53827) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1b6334658c3)) (.fork (leaf 0xde1b43584b) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ee3cc69873)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1021f43a83d) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xda1ac32863)) (.fork (leaf 0x1622bc568a9) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 90 [89, 74, 26] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x63e)) (leaf 0x1e62ec59893)) (.fork (leaf 0x104159) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1e639c728e3)) (.fork (leaf 0x18628c41803) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x19e32c4784f)) (.fork (leaf 0xfa1b435865) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1822844f899) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1c632c61883)) (.fork (leaf 0x1ce1bc33863) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1aa2744a815) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1b235c4b857)) (.fork (leaf 0x1ea1d432835) (leaf 0x130830))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1da2f4568ab) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xd619c31823) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x15e27c4788b) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1b635469853)) (.fork (leaf 0x1021c434831) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2023c460881)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1d232462889)) (.fork (leaf 0xf21a432829) (leaf 0x12589a))) (.fork (.fork (leaf 0x17a1f41e835) (leaf 0x2023c4748d1)) (.fork (leaf 0x17a2844e81d) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0x10d613266))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0xee19c2b847)) (.fork (leaf 0x1de2fc5782f) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(finish h)⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(bitC h 43 0 1 (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 62, 94] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x17e2f45d83b)) (.fork (leaf 0x1021842e821) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1da3a4728c5)) (.fork (leaf 0x19a2744688b) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1a233c66891)) (.fork (leaf 0xe21bc3384f) (leaf 0x12a824))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x110a1f)) (.fork (leaf 0x1141a1) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ce33c648c7)) (.fork (leaf 0xe21a433865) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x13225c4a889) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1ee1dc33857) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xea1941a825)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1822fc5789f)) (.fork (leaf 0x1ca1b432825) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ee39c53867)) (.fork (leaf 0x12e25449883) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ea3646a895)) (.fork (leaf 0x1e61cc31853) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x2402803004003004)) (.fork (leaf 0x1622a452889) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1da3446684d)) (.fork (leaf 0xf61bc3584b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x13e25c4781f) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x2022043f879) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1da3345688d)) (.fork (leaf 0x1822c457891) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(conC h 7 (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x18bf102ae)) (leaf 0x1622b454831)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fe37c6789f)) (.fork (leaf 0x2022043c871) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1a233c658c7)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x118a2f)) (.fork (leaf 0x390360680ca18822024) (leaf 0xc658523e))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x16a2644a893) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x14620c11803)) (.fork (leaf 0x1762bc568ab) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xce19431843) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x15a2744680d) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1e234467851)) (.fork (leaf 0xfe1bc3582f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x101147) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1662ac51883) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1ce35c678c7)) (.fork (leaf 0xe21a433829) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1b22644a889) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x1101d9)) (.fork (leaf 0x1021e434839) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xde1ac1782b)) (.fork (leaf 0x17e2c45788f) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 62 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 103 [104, 101, 99] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(conC h 11 (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1722d459835)) (.fork (leaf 0xc217c2781f) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x104131) (leaf 0x1e639471863)) (.fork (leaf 0x1922a444809) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xda1ac2682d) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1822844f821) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ca354628c3)) (.fork (leaf 0x1ce1bc33847) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1f23a472869)) (.fork (leaf 0x1ae2644b893) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ee35c4b857)) (.fork (leaf 0xfe1dc39867) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x13e25c0f817)) (.fork (leaf 0x1da2f4588ad) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1c61cc35863) (leaf 0x11d88a))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ee39c71867)) (.fork (leaf 0x14224447889) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1e635c698c3)) (.fork (leaf 0xea1cc31853) (leaf 0x12d82a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x4e01c)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1b633c668cb)) (.fork (leaf 0xde1b435863) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ee3cc71873)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ba3546689d)) (.fork (leaf 0x1021f43d83d) (leaf 0x134838))) (.fork (.fork (leaf 0x101153) (leaf 0x20238440861)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 90 [89, 92, 26] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(bitC h 23 0 1 (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x2bd)) (leaf 0x1e62d459893)) (.fork (leaf 0x1b21642b819) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x820c416811) (leaf 0x2023846c8a1)) (.fork (leaf 0x14624c41803) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x19e32c6384f)) (.fork (leaf 0xe21b43584d) (leaf 0x128820))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1c22844f89d) (leaf 0x14b68f28a))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x19631c61883)) (.fork (leaf 0x1ce1a433827) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1aa2644a815) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ee3646b897)) (.fork (leaf 0xf21d432835) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x13a2340e80d)) (.fork (leaf 0x1762bc5582b) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1822f45d89d)) (.fork (leaf 0xe61ac33863) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1de3a4738c7)) (.fork (leaf 0x19e27c4888f) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1021c437851) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xd212422809) (leaf 0x2023e460881)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1a232462889)) (.fork (leaf 0x1d21c434865) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x2023c4768e9)) (.fork (leaf 0x1422744681d) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfe1ec3583b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xbe15c27847)) (.fork (leaf 0x15e29c4782f) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(start h 6 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 21] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 74 [76, 106, 10] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1722d44c839)) (.fork (leaf 0x1021842f851) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1ca38c628a5)) (.fork (leaf 0x19a2444688b) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1c2344678cd)) (.fork (leaf 0xe21bc3584f) (leaf 0xeadce252))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x340380600a113826048020) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ce324638c3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1da3946686d)) (.fork (leaf 0x114197) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1c23646a899)) (.fork (leaf 0xfe1dc2b837) (leaf 0x105e04406))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xda19416825)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1ca1a432825) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1a22c448889) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1e61ec39863) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xda14426845) (leaf 0x2102202402803004)) (.fork (leaf 0x1722a453889) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x19a32c4684d)) (.fork (leaf 0xf61bc35863) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x17e2844f81f) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x2023fc4087f)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x2b5)) (leaf 0x1762d4598a3)) (.fork (leaf 0xf21642b849) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x2023846f8d9)) (.fork (leaf 0x20220430841) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1be344678c7)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1ea3cc72875)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x202304588a1)) (.fork (leaf 0xee1bc34867) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfa1d439835) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x15222414809)) (.fork (leaf 0x1762b45588b) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xd619431823) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x13e2444788b) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xde19c2782f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023fc60881)) (.fork (leaf 0x16a2b4528a3) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x19231c62889)) (.fork (leaf 0x1d21e434867) (leaf 0x124898))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1fe3bc678af)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xfa1ec3983b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1722d41c835)) (.fork (leaf 0x15e2ac5388f) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(start h 2 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x17a2d452835)) (.fork (leaf 0x1be17c2b81f) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1d239471865)) (.fork (leaf 0x19623c45883) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xda1942682d) (leaf 0x1298a2))) (.fork (.fork (leaf 0x10c145) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x1422744c821) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ca354648c5)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x122814))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1e23b4728ad)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f23646b8d5)) (.fork (leaf 0xee1cc33837) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1da2c45682d) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xea1b434865) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x16224446889) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1b2354698c5)) (.fork (leaf 0x1e61ec3b873) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xba13425845) (leaf 0x72064)) (.fork (leaf 0x1131a7) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1b633c658c3)) (.fork (leaf 0xda1ac3184b) (leaf 0x12689c))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1e638c69873)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1021fc3d86f) (leaf 0x110619430))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0xf61cc35863)) (.fork (leaf 0x1622bc56891) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 90 [94, 82, 26] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(filled h 49 (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3642e85b0b416628849032)) (.fork (leaf 0xc21742681d) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ce394718a3)) (.fork (leaf 0x15224444809) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1be33c6384f)) (.fork (leaf 0xda1ac3282d) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1f23dc798e7)) (.fork (leaf 0x14227c4c821) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1aa324628c3)) (.fork (leaf 0x1ce19c31827) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1d239c64869)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ee37c6b857)) (.fork (leaf 0xf21dc39857) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x7a0d40e815)) (.fork (leaf 0x1da2b45588d) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xe619c31843) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ee3a473867)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1e635469893)) (.fork (leaf 0xf61dc3a873) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x5)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1d234464889)) (.fork (leaf 0x1d21a432849) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1ee3d479873)) (.fork (leaf 0x13a2544681d) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x104a07) (leaf 0x10de14266))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xde1ac2784b)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 89 [90, 91, 93, 81, 73, 25] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x17e2ec5983b)) (.fork (leaf 0x1021842c821) (leaf 0x11a804))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1d239462865)) (.fork (leaf 0x19a2b44688b) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1c2344678c9)) (.fork (leaf 0xde1ac3384f) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16629451883) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x1ae33c638c3)) (.fork (leaf 0xd219c32849) (leaf 0x123896))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1131ed)) (.fork (leaf 0x1722644b889) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f23646a899)) (.fork (leaf 0x106a0b) (leaf 0x1328b4))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xde19c17827)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1ca19422825) (leaf 0xc4581300))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x16625c49883) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ba35462895)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1722c454889) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1ba3346284d)) (.fork (leaf 0xde1ac2582b) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1be27c4b81f) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x2022043f861) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1de33c5788f)) (.fork (leaf 0x1e22c457891) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1578fe)) (leaf 0x1822c4568a9)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x2022043e841) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xf61ac2582b) (leaf 0x12789e))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1f23d4798d5)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x12620c09803)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1616bb574)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xe619c32863) (leaf 0xb5563234))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1ca31452865)) (.fork (leaf 0x19a2b44e88d) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1c234467851)) (.fork (leaf 0xfe1bc3584f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x2023fc778bf)) (.fork (leaf 0x1c629c51883) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x1ce35c638c3)) (.fork (leaf 0xe21a433849) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1e23bc678af)) (.fork (leaf 0x1722644a889) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x1021e434859) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xda1ac1682b)) (.fork (leaf 0x1622bc558a7) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 62 1 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1161b3)) (.fork (leaf 0xc217c2b81f) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x2602c0380400620b816028) (leaf 0x1e6394718a3)) (.fork (leaf 0x19226444809) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1be33c4784f)) (.fork (leaf 0xfa1b43582d) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x14227c48821) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ca334628c3)) (.fork (leaf 0xde19c23827) (leaf 0xcd593242))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1f23a4728c9)) (.fork (leaf 0x13e2644b893) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ae31c4b857)) (.fork (leaf 0xf21dc2b837) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xbe15c0f817)) (.fork (leaf 0x17a2c45688d) (leaf 0x1686c9590)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x17a2ec5683d)) (.fork (leaf 0xe61ac31823) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1de39c71867)) (.fork (leaf 0x12223c46889) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1b635c69893)) (.fork (leaf 0x1e61ec3a873) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xd613425843) (leaf 0x87)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x19e334658c3)) (.fork (leaf 0x104169) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1021f43d85d) (leaf 0x10e615428))) (.fork (.fork (leaf 0x2a43483905a0a814c21012) (leaf 0x1b235c2c857)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(bitC h 24 1 4 (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(low h 24 [23, 22, 20, 32, 56, 88] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 41 [42, 45, 33, 57, 9, 105] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x2bb)) (leaf 0x1e62d4598a3)) (.fork (leaf 0x1b21e42c857) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x2023846c8d1)) (.fork (leaf 0x18622c41803) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x19e32c6388f)) (.fork (leaf 0xe21b435865) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1822844f89d) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1a631461883)) (.fork (leaf 0x1ce1a433847) (leaf 0x120890))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1d239c72869)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1b235c63857)) (.fork (leaf 0x1ea1d439835) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xba1340e80d)) (.fork (leaf 0x1762bc5588b) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1822f45d8ad)) (.fork (leaf 0xe619431823) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x15e27c4888f) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1b6354698c3)) (.fork (leaf 0x1021c437869) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023e470881)) (.fork (leaf 0x16a2b4548a5) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1d232463889)) (.fork (leaf 0xe21a432849) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x2023c4778d1)) (.fork (leaf 0x1ba2844e88d) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xfe1ec3983b) (leaf 0x10c611266))) (.fork (.fork (leaf 0xe214426811) (leaf 0xda19426845)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(start h 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1722d454839)) (.fork (leaf 0x1021842f859) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1ea39471865)) (.fork (leaf 0x15a2444688b) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1a233c668c9)) (.fork (leaf 0xe21bc35867) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x2023e4748d9)) (.fork (leaf 0x14227448821) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x19e324638c3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xd159b244))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1da394668ad)) (.fork (leaf 0x110197) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1c23646a8c9)) (.fork (leaf 0xfe1dc33837) (leaf 0x105e04262))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x7a0d416825)) (.fork (leaf 0x1da2f45682d) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x17a2b44e83d)) (.fork (leaf 0xd219422825) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1de39c53867)) (.fork (leaf 0x1a228448889) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1e61dc39853) (leaf 0x12e82c))) (.fork (.fork (leaf 0xba14426845) (leaf 0x79072)) (.fork (leaf 0x1622a453889) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1da3346584d)) (.fork (leaf 0xf61b43582b) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x17e2844f897) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1021fc3783f) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x2023f44087d)) (.fork (leaf 0x1822c4578a9) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2b3)) (leaf 0x1622b448831)) (.fork (leaf 0x1b21842c857) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x2023846f8dd)) (.fork (leaf 0x20220438841) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1a233c6584f)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x2023045e8a1)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xc758730c))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1aa2744a893) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfa1d439865) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1322240c809)) (.fork (leaf 0x1762b4558a3) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xd619431843) (leaf 0x11b806))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x11318d) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x106121) (leaf 0x1ae354698c3)) (.fork (leaf 0xfe1bc3384f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xa212423809) (leaf 0x2023fc70881)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1151c7)) (.fork (leaf 0xf21a433829) (leaf 0x124818))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1de39c6786f)) (.fork (leaf 0x1b22e44c889) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xfa1ec3986b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1622bc1882f)) (.fork (leaf 0x17e2bc558a7) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(start h 1 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 2 (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x17a2e45a835)) (.fork (leaf 0xfe17c2b81f) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1d2394718c5)) (.fork (leaf 0x15623c45883) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfa1b43282d) (leaf 0x129822))) (.fork (.fork (leaf 0x107145) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1c22844e899) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ca334648c5)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1e23b4728cd)) (.fork (leaf 0x32c3585b09e12e24843016) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xee1cc33857) (leaf 0x103e00260))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1622b44682d) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x17a2d45689d)) (.fork (leaf 0x1ca19431845) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ce38c53867)) (.fork (leaf 0x14224446889) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1e636c69893)) (.fork (leaf 0xf61dc39853) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x5d03a)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1b63346588b)) (.fork (leaf 0xde1b43582b) (leaf 0x12681c))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ee3cc59873)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x110619268))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xde1ac33863)) (.fork (leaf 0x1822c4578ad) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 90 [92, 94, 26] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 75 [73, 79, 67, 91, 107, 11] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3643c85b0b416628849032)) (.fork (leaf 0x105159) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ce394718c3)) (.fork (leaf 0x13224444809) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1be33c6388f)) (.fork (leaf 0xda1ac3284d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ea3545a875)) (.fork (leaf 0x1c22844f899) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1ce1dc33863) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1f23a473869)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ee35c69897)) (.fork (leaf 0xf21dc39867) (leaf 0x1308b0))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xbe13c0f80f)) (.fork (leaf 0x17a2b45582d) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1c61ac33863) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x19e27c4788b) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1e6354698c3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xd216424809) (leaf 0x20238460881)) (.fork (leaf 0x1ca2b452825) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1b234464889)) (.fork (leaf 0x1d21e434865) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ba2844e81d) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x102a03) (leaf 0x10d613424))) (.fork (.fork (leaf 0x104151) (leaf 0xda1ac2684b)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩,⟨(bitC h 43 0 2 (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x17a2ec5583b)) (.fork (leaf 0x1021842c851) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1da3a472865)) (.fork (leaf 0x13a2344580d) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1a233c66851)) (.fork (leaf 0xfe1bc35867) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023f46e8bd)) (.fork (leaf 0x14e29451883) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ce35c648c7)) (.fork (leaf 0xf21a433865) (leaf 0x123816))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3d83f0780ed1d43906606c)) (.fork (leaf 0x1422644b889) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1b235464859)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x107607262))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x7e0dc17827)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1ca1d432845) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ce31c53867)) (.fork (leaf 0x16625449883) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x640a813024043084)) (.fork (leaf 0x1d22a452889) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1a23344684d)) (.fork (leaf 0xf61bc3582b) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x17e27c4b81f) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1be36c6789f)) (.fork (leaf 0x2022043f871) (leaf 0x13583a))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1822c457831) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 118 [117, 120, 114, 126, 102, 54] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x18c7112ae)) (leaf 0x1822c456891)) (.fork (leaf 0xc21642b849) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1be33c4f85f)) (.fork (leaf 0x2022043c861) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x1de344678cb)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x2023045f8bd)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1aa2644a893) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xf21d439865) (leaf 0x12f82e))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x18620c21803)) (.fork (leaf 0x15e2b45588b) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xce19431823) (leaf 0xb6565234))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x19a2744680d) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1a233c48851)) (.fork (leaf 0xde1ac2782f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x109147) (leaf 0x2023fc7e881)) (.fork (leaf 0x1c62cc51883) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x10b11b) (leaf 0x1ce33c63847)) (.fork (leaf 0x1d21c434867) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1722844c889) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x1be3746d8cb)) (.fork (leaf 0x1021e42c839) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1de2fc588af) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 62 7 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 5 (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x16a2cc52895)) (.fork (leaf 0xfe17c2b84f) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1e639c718c3)) (.fork (leaf 0x11e23445883) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1da1b43584d) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x102145) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1c22844f821) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ca31461845)) (.fork (leaf 0x1ce1bc33827) (leaf 0xce595242))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1d239464869)) (.fork (leaf 0x1ae27c4c897) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfe1dc39857) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xee15c1b817)) (.fork (leaf 0x17a2c45682d) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x17a2ec4e83d)) (.fork (leaf 0xd219431845) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ce38c638a7)) (.fork (leaf 0x16224447889) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1e635c69893)) (.fork (leaf 0x1e61d439863) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x4f01e)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x15ceb2294))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x19e3346588b)) (.fork (leaf 0xf61bc3686b) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1021f43a86d) (leaf 0x1348b8))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xd219c32863)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 90 [89, 82, 74] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 94 [93, 78, 30] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x2bf)) (leaf 0x1e62ec598a3)) (.fork (leaf 0x2b03603c0600b215024018) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x202384688a1)) (.fork (leaf 0x18624c41803) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1de33c6584f)) (.fork (leaf 0xe21b43582d) (leaf 0x1288a0))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x14227c4e821) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1a631c61883)) (.fork (leaf 0xee1bc33863) (leaf 0xca58d240))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1e23a473869)) (.fork (leaf 0x1aa2d44e895) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ee3646b857)) (.fork (leaf 0xfa1d432835) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xde14427847) (leaf 0xda1341680d)) (.fork (leaf 0x17a2b4558a5) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xd619c31843) (leaf 0xba56d236))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1de3a473867)) (.fork (leaf 0x19e2bc4888f) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b635469893)) (.fork (leaf 0x1021c436851) (leaf 0x12c828))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2023c470881)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1b232462889)) (.fork (leaf 0xf21a432849) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x2023c4768b1)) (.fork (leaf 0x1ba2f45089d) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1c23746d8d5)) (.fork (leaf 0xf61cc3583b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xde19c27847)) (.fork (leaf 0x17e2bc4782f) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(start h 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x17e2f45d8b3)) (.fork (leaf 0x1021842e859) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1ca38c62865)) (.fork (leaf 0x15a2744688b) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1e2344678cd)) (.fork (leaf 0xe21bc3582f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x10ea1b)) (.fork (leaf 0x10e1a1) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xd259d338))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1da3945686d)) (.fork (leaf 0x117197) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1c23646a859)) (.fork (leaf 0xee19c2b837) (leaf 0x106605262))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x15a29416825)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1ca1d436865) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ee39c63867)) (.fork (leaf 0x340580a012223846010) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ba3646a895)) (.fork (leaf 0x1e61ec39853) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x610a212422843084)) (.fork (leaf 0x1d22a453889) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1da3446688d)) (.fork (leaf 0xde1ac3182b) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1be27c4b88f) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1be36c6b89f)) (.fork (leaf 0x2022043f87d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1622bc54831) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 93 [94, 95, 89] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(conC h 6 (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2b7)) (leaf 0x1762d459893)) (.fork (leaf 0x1b21642b849) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x820c416829) (leaf 0x2023846e8d1)) (.fork (leaf 0x12622c41803) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1be3446788f)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x14227c4e899) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xde1a433827) (leaf 0xc8589310))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1d239c728c9)) (.fork (leaf 0x1aa25449815) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1be3646b857)) (.fork (leaf 0xea1cc32835) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x19222424809)) (.fork (leaf 0x1762b45582b) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1c61ac32863) (leaf 0xb8569236))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x15e2444788b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ae35469893)) (.fork (leaf 0x108a0f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023f460881)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1a232463889)) (.fork (leaf 0x1d21a433849) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1de33c5786f)) (.fork (leaf 0x1422744a88d) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xfa1ec3583b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xc214426811) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x15e2ac4782f) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(start h 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xfe17c2781f) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1da394718c5)) (.fork (leaf 0x1962ac45883) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfa1b42682d) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1181f7)) (.fork (leaf 0x1822844e891) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ca354668c5)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x122894))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1b235c6a899)) (.fork (leaf 0xee1cc2b837) (leaf 0x131832))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1422741081d)) (.fork (leaf 0x17a2b45282d) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xda1a432825) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1a224446889) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ea3646a8d3)) (.fork (leaf 0xee1cc31853) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x73066)) (.fork (leaf 0x1161a7) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b633c6588b)) (.fork (leaf 0xda1ac3182b) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1e638c59873)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1021fc3b86f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x2023c440871)) (.fork (leaf 0x1e22c4578ad) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(filled h 50 (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x10f1b3)) (.fork (leaf 0xfa1742681d) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1ce39471863)) (.fork (leaf 0x19224444809) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x19e31c4784f)) (.fork (leaf 0x1da1b435865) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1822844f891) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ca324628c3)) (.fork (leaf 0xee1bc33847) (leaf 0x121812))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1d239c54869)) (.fork (leaf 0x114195) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1be35c4b857)) (.fork (leaf 0xf21dc39837) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x13a2540e815)) (.fork (leaf 0x1da2b45582d) (leaf 0x14d8ea)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x17a2ec5689d)) (.fork (leaf 0xe619c31823) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1d239c638a7)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1b635c698c3)) (.fork (leaf 0x1e61dc3a873) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x85)) (.fork (leaf 0x1131a5) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1d236464889)) (.fork (leaf 0x1d21a432829) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ea3cc71873)) (.fork (leaf 0x17a2744a81d) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x10a17b) (leaf 0x10de14426))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1a233c2884f)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(bitC h 24 1 1 (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(forced h 1 1 (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x17e2ec5583b)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xb4561234))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1ea3b472865)) (.fork (leaf 0x15a2744888d) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1a233c64851)) (.fork (leaf 0xde1ac3382f) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x2023fc7b8df)) (.fork (leaf 0x15629c51883) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03806c0900a) (leaf 0x1ce33c638c3)) (.fork (leaf 0xd219c32829) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1b22644b889) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1f23646a859)) (.fork (leaf 0x1021e43a859) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xee19c1b827)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x17e2ec5783f)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1a625c49883) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ea3746a895)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xda17426845) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1d22c454889) (leaf 0x160eba572))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1da3746684d)) (.fork (leaf 0xf61ac3182b) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x2022043f841) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x17a2d44e895)) (.fork (leaf 0x1622bc48831) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 9, 5, 29, 45, 77] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14fc10043a596de0d4c15143a189622f64259438792c227cc4e9437f92d208221bec2290b9105c60b8875b16d90dee220850a86c30d841ae820486eb2db42408489014e12f4106434b86ca0d2a1b9c81306e32c3c57a435b82ee099a1accb65058601f40774357960e2ae459e435580122b145918b4486a7289c514820886a31ba45b2434f93d627d45bf434d93b6275c5bf434b86c608121a4c5ad011e09721a3c76714521d221a2c7e518121f7a1a1c11f02420832195cbcd105d0c964a5894f04110c8e1ef83dd04090c661338bbf04c50a5e4a48296862f25244e7431587760f041064313a0124062141c2831c910c461418e46861f0a0c722430d8506390a185c2831c8108de11b8d62860f08dc6b04305846e357a181c2371ab90c0611b8d5a84b7096c6aa42ff84b6354a17cc25b1aa10bbe12d8d4e85d3096c6a6426984d234da172c2691a690b8e1348d3285c309a469842df84d234ba16ec00b1a4d09f613e8cd485b709f466942d184fa3342166c27d199d06560ca8cb484eb09d465242b784ea328a13cc279192d090e13c8c948473321c11c824318f10ac611c8c7485532d7419242a7864622c45b642a5939630844e742a396de2c9c4628a7c853b2d9c04a842902210a6e1af850e8533258414bc9f313910a563f28bfd0fc50a4e3b287e28513085434689570d050a1e08a8b66850b396c4638e5c850738f40008e3e805b2d9c088802d022d09fe1c58055072509ee6568699195d09a669582191a59096e6a48d4b030b1da40c28b6e84a734e45db8d3a847735946b381b383661e245b442379aae08846ac42319a2e34546758baf19d9002e0058d111a05002e13f828304fa335c12b8cc904f632e413a8cab04d208dc11d825304b608c40059017202a30ea005c00b189108c61188c5684b7096c630425384a631ba11dc23b18fd08de11b8c8e84d309a464e428399b233a213fc27d04ae065467e8cff19d633b466c8ce519aa331c65a8cad173e32ba11cc23918c6084463242398472319a13ecccb043e333212bc19504f632da0cac27d04fe095c12182391912322c6418c7718f231cc633819518c909fe13c8c9884fb09d4653427b84f609e41348c9a84f709d465442799922000c6494275993e08546504269846e095c6464237847608dc63e423b84a608ec636425384b6094c62f425b84b609a480a9013187109a60058c4684b708c462a4257846e090c63d4237847608dc635423b84a608ec62e425384a6095c8099011186d095e0058c4484a708c46294243846e08e46344237847608dc62d423b8476090c808900f1869090e0058c42847708c46284239846e316411c823b201a402c618423b801630fa11cc231189908de11b8239201e403461942398016310211bcc4f04632d84625400b96ba30f2004c00917ea002a117c00917e6002a114c00917e2002a112c00917de002a111c00917ca002a003c00917a2002a002c005171e001a110c005171a001a10fc0051716001a001c0051712001a000c001170e000a10cc001170a000a10ac0011706000a108c0011702000a107cb6316be2dea106cb6116ba2de2104cb5f16c62dda102cb5d16c22dd2101c00b16b200220ffc00b16ae00220fec00b16aa00220fdc00b16a600220fcc00b16a200220fac00b169a00220f9c00b169600220f8c00b169200220f7c00b168e00220f6cb43001507ae5a0800a83d32cec00541e79666002a0f2cb310015075656c800a83a72b5400541d1941a002a0e7ca0b0015073644c80028397224c00141c79122000a0d5c8890015069e443800a834b1dfc00341a38ef6001a0d0c777000d067e3628006833b1afc003419b8c5e000a0ccc62d0005065e3148002832b189c0014193800e18940024191800e188c002418f800e1884002418d800e1874002418b800e186c00241898006186400041878006185c000417f8006185400041798006184c00041758006184400041558006183c00041538012183400541518012182c005414f8012180c005414d801217fc005414b8be600220a4c5f10011051e2f78008828b179400441438bc6002209fc5e1001104f62e380088277170c00441398b7e0022098c557001104be2a98008825310ec004411d88720022087c43500110436219800882170d6c002410986b20012081c357000904061aa800481f70d4c00240e786a20012072c34f0009038e1a6800481b70d2c00240d78692001206ac315000103461878000819f0c3400040c986160002060c19f000902ae0ce80048153066c00240a783320012052c1970009028e0ca80048143064c002409f8322001204ec18f0009026e0c680048133054c0004087829e0002042c14d000101e6055800480eb02a40024073814e0012038c0a5000901be051800480d702840024069813e0012033c09d0009019604c800480c701d4000406180e2000202fc06f00010176035800480b701a4002405980ce001202ac0650009013e03180048093017c002402f80ba0012016c05b000900ae0178000805300ac0004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x3a45b240f381e62d92075c0eb16c903b60768b6481e303c45b2462b842200c2244c48916d911fe23f8b6c890b12145b6448389062db2243c48716d912b62568b6e896b12d45b744b389662dba258c4b116dd07860f08b688c53076c5b4406d800601b20ebc1d716d1189e0ee8b6883bf077c5b445078a0e2dc2285c50b16e114262848b708c4b08643a44309800e0c22287c50f16e1188e5258b6c8c4329345b6461f8f7a2da230ec7b716d1186e5278b6c8c3308bc59e461790962daa30aca4516d9044e0898b66822304445b342b5856a2daa2fac2150d0513264238b6a8987210c5b542e3801217d2168c4c309922df213cc2e305a2347c1188d211a06341c6788cd904f10b4616886150c2e0b4466c827919e6336c16685a704760adc12185c7056231c45ca8c728c2f0b446768cf119b209e230acceb19e2336413c461385da0aea308cb6b108a303c42441d983b22da21b5c9dd05490da61b4836b0409183e4e48c1f139d18365b885e10a15182e6cc87f11b35182628d8b708c0f11341024201801217542fa404980ba01241004117822e2d9a302c21111ce197431842938fd20a4a301c9b5137a2dfa300c05b0419171e2e38c84886f10dc7ee45ff886e3f6a168c2d11a1908ee11d8cb08b4f169c65f45fd807e01741c645fb84de09b410683210aaa0e4a2fcc09505ee09722fbc24d177209421e1cead07863aba2f9cefd13623bfa2f8c9cb038e260a073c38b01ce0e32002c7ff0436083c002820c8bdf388c1438e208bdb37d46e88dd88bd33ab449d8eae8bcf26dc5bf45e596ca03ac5d480e88bc7215c42245e191e227222a0cacb0a822dba2e9c33f096914361c98b93071d14162868bdb0a0917361a689ce8b9326b44d48b7e8abb1a5c34d84af96ca03cc5c980ee85e3025416ec5b704b90a1e43f82f116d509a60b7848c84b72db4224851b0901095e2578b6e84a715342ae4171842218c20b7c16f02e22da211bc95712a6082208dcb67050e2e8c08d4195939a308c4e4400b84a6172411b825b04ea351c134800b19b2065467082dd046233d2005c2dd0462095c67c8d0f001634a22e4c1b71ae1094e6c28d830b9235cc1298d748b9309d46a182ff060e0b960db8d6e84eb0b942e482d11a1e09d412b8cfa8b9334941688d0b1a050b4613a8cf719b209e611c8cdc84eb08e40ca8ce284730b442e485cd04ea09e42e382388b9b08ec65945c98b4e33022e3cc810cc2320a2e2ce2f000e38c22e1ce69000a39aa298ce7711e239e2245cb671e7210b479b42db89160b6c5b68fad156e3eba245cb691f5a14c47d742db9f5a122c7d7427d9ff208bc7fd427ba00200248014257832a339c13e85a704ae33120cac2db04f608ec0ca427b8b4e330a11dccad04f62d940408cae836f35940db8d6504762dac3c78d66836f2da46b381b716e10a1672e828516de0d0472d45c184de09342dfc07f13ba2d922dec37f041223b44e445a79976025c65e45a59d4e3aec75e8ead1d5e3a845ef8e988b3b083c2cdc21f0419164e4aa85508b231d943f045899f1a131c7c74583930230944c4458196da292c60b8a4c843b08745be457f87ae0f34106457d8a6209fa2b8c5b70ae215ee252808d041915c60bd84a68adf3bf44df8efe8ad72bcc6128afa8acb01e4038824a85372dc429e829a8ac32c345b6455f87f2038c1ff455d867e12aa2adcb69036214940ed45598f722da20d9c1b30f1e2daa2abc84716d51556135826d04e208341e484ed16f915261c9827f16da122424081090a91154e1a1803d01d915465848a1915f91526053820c8a8f218c1698b688a732c245b6453781b60832294c5150a422df2291c85910ae21745b28b69008203b228fcb7d05ce09ac131451796e214940d685068a231bac5b2450184da059c12840f581de03d442f804116d113d61a1820d007a03d2277c18104b913b628a83cb072513a65b6851d08961202272c4bd097e083205bc0b5016e0812231c46308c20812271c8af13b22554584898289c3261c60b898889a70c541c642b385660aec5e7884e8953291c5b644a784da0992252c25d04c6027c250c26f0419126e16182d710891266397873116fd125e5488a8d15162a3c10787290e562dfa249cf8d15263e3a248c9bb1382083a246c24b173a093a245c51f16e111e65b8850d17ba141a0b4cb6d097e05a4243447793da27e45bf446f866e103c1fd446d8b5e1612235c96b139111a6404880716fd119e04e820c86ff25ac1bf446596d61e2c40b88448887175c5b5885f0f0a21fc423443d91d2082221cc969087110ee7ef85bb1fc110e647489ca886f3f5c5888fd8884b14f4212443596de22e41e38a9515322dfa219cd9f1b65109e6f282731bcd109619f83b8823304645b3442196e2115429e83f288372a0460c8a8487ef1e2c3a7874887eb2dc42828be90a110fce2828b7087e33f041128fc287db3e347c78a9d153e083a1f5c11b16cd04565b38ba102290fa67688ee487cf3d141118f4687c33f8c1f043b387663fb21f0c3b31fd50f6e5468a8b16fd0f665918b1d16fd0f1e5b78a7f185e2a0a1e2c78510ea1fac3f143b78fd61fbc5bf43b59f1a13047c743b39fce08a47f443b19032205c10443af92ce0eba1c3c8e5070d0ebe4b2820887571f6c60587dc875324d449b8b7e874f231c5b742018306)) (q (ReplayFast.packedGroup 6 0x1c0e3c6878b04111c061a287ef0fd60f6237fc38d17a60e4237ec26f011a09822bec27f0afa1bee55b8b688df3228433946f794361bb237aca8f1522083a379c44f088211545b68b0b15e91bc634c8b648ddf09945d382668ddb229433946eb8a0e2f1428746078896181a22fc33d0c71117622f845d04091ba65b4852d02da075c5e081d8894f024c03e84a68dcf2da4167815f03b11b9601b81bd0c551b7e5108a2304111b6e51086b7917a199a355c9df13b227745b2852500820e3234ecf0d1de23b5476e45a196d61e1442b861689772dac3c984c28537146c5b8844105350d5e5b784bb0b4212d2117c9e1045e21b41ab469b96de16dc0c084aa8b4f3e442d346919ed23e0a347cf691ef90c367ac8f2d06191a267818f168d0b0c2c77946839db23bca340ced91dd919fe7598ec88cfb0a1474e467b9d123a722e2ce891d4514c62e285308cf337ac70046779bd6381a322c3011ba917be6e08dd48bc737046ed42e985d236ca0dbc1b71b2117766bc8d908bb706dc6c545c39af2362a2cec48b0d3a3dfa245c48b0b3a1a6c7ad448b89163daa2cec59d061a1a44797459d8a9e1a3c78c454f886e1a24782443786161a14777430b86161a0c76d430b85de1a0476542ef856e17bc75a42b7850a170c74f4285850a0adc177830b1ca50a161428e8a856f10c415b867f1c3110c620c867d1c0510661fb867b1bd90fde18086791bad0c0618086771b850c0617486451b690ba616f83011b410b7e0db82e91b1906de16f81b71af506fe0dd8b6b035206fc2f18b688063003c006821100a60d8401843d787ae24fc4a383cd0b3900163fb821300090fc610c8a23102e0fda17ec8850d6d031e17e80c6818b10c406241c98a9e0722193c5dd08310c4e2ed8326847308e435542438472341c12183f11a390b7e11c82df0626342216dc2db086d1a8e35184368d4f0b6c35346d98d461a9a36bcf8b1f391b567c48f9c8da73e2c7cd46d19f123e6a367cf611eed1b367b08f748d973c8c18846c99df63c42363cef91e211b1677d8f0e8d873be478746c19da23b9a35fcea91d7d1af67558ebe8d773aac76046b9860a3a52141ce0d05051ad670782828d6737846fb46b19bc637e2357cdbb1b99002e0058dac8d5b002c6d546ab9a0e0b7a11cc6ab0472337a355ccdb19e509ee7f8827a860f3fbc13d42ff9fe23fd2172cfef1fe909d613a8d94856309d46c9400b84ea002c6cb4279856235f213ac6ab05ca0c1c17f827904ea3512355c2b11b011aa61588d7e84f73fcc13d43b39fca0eca21bcfd5086d1a9e7e984368bff3f442ff46a59f9e17fa16dcfab05b51a8e7d482da8b8f3e9c2e346a19f4a171a2d3cfa30b4d1a7e7d085a68d3b3d9c245c69b1ead0c4679a8310861f3ccc18743e79e620f9c2458f3e87cf0f9c7a6469b8d221a6c795848b1e751a6e1f38f488d233c54347cf010d133bac342ced70d073b1c340ceb10bdf3a6c2e1c2851d0d0c1672c83048607395c18142f99caa0be2298ce5105dd0a1618585310b86393c1428e5e8b87170c73645318a6239ea141ce1f05050b8670e82e0859b386c16645c59c2e0ada185c67f0616171470a85ef1c4917162e28e328cff37fc33ecde90cf7374c33ccdbf0cef36c4322cd9d06033624174c1b71aed0b7e68d8242836f0fc40db830105d234f468c82de836f06dc6b443f19a0a0c4e66d8cee847731cc11d427d98e208ea13dc31304f609f47ff427b84f6401a189c31307e209f47fe43f184f6401216dc3f11f7e0b6c7da43f187e23f222e3c5c71f7a0b6c7d945c787e23f1a2d3c5a71f760b6c7d845a787e23f12188c31109163d0a188c3e71ea10c3e187848b1e810c3e1f38f4e861b0c342458f3c861b0f9c7a54305860a0c341428e66861b170c73a43058a623a0a181c303060a0a1473243058b8639ca181c5311d010be617c8303050a398a181c5c31ce10be62988e7e85df0bbc17c82851cc10be62e18e6e85df14c473e428385060bbc2f78e2c85df171471d42e186220b842f78e2a85c3171471c42cd861e0b342f78e28859b171471b42b7861a0adc2f78e26856f171471a42b185620c1413c8d4105f10ac60db8d6c8487090c18182ef05c234fa121c1b71ad508ee16685a704760adc12182b10b8d116e322804316c9113e22d8b6f089e287c5b646759f6e15047dc45559e52277c793442d885a2d9a29bc26f0aa90c6e000839304fe14dc18d4077842a023c03b4157843206e40be81568bcf3bf477f856f0bcd19ce00088ed117e226a338c2150d1e1a0a2c8c7e90b2119be10a807d00ed17ae10a80af011e01da16cc22f05b217aa29cc2a7063e14e44c244a7842a01da24cc177094d125e5458a8d0932125a222c001063e111418d400980122d121b3c36705310ae65b582c305710d1e10c83468a0b14145b8466d901e0a220eec40317460ff20edcb6903b62ecc0ee4115822a0462335c84716d502b610f80ac895712ac5b746698f7e2da2333c001113519961128ada8cc729245b6465f94fe2dba32dca8716dd19665408b6e8cab08a459a465394fa2dba327ca8516dd193611785ea81df03bc5b2464b8dca2d92324c6e716c9191e4248b6a8c7f21145b5435593f20d5231cc001063518d604b8b630d5918c60018676890312045b6462f8432055a21fc223087d18b610a807681d3) (q (ReplayFast.packedGroup 6 0x9942218b648c37198c603861a911b20fc5b4488b93821bd4444c003081e0832443c8a502f2061c36f895504322724333842d030e21a44608b67012a0fe2442c04103b1220e2eb8b6b0ac615d42b68b6d110622145778a2716de05945b387c9013206b4413864716d1221647689550ada15dc4e48667085a061c10c886911822d9c04a83f891072db40b2888089a70d7c2694881854e096a43fc15b04da123243dc04d023121e601e878890ef2db44c482a702ca1202438c1650491123e317848f090d21be07d81030a1921b6113884a90d72c2c57f4869853227cc431c8ef0b79215623585bc909b0a1c12e484b84ca2e84130484982be211e1678248908b05942404843904e2d9a41fcb6b1022215c308483b85ae092241cc03d0719209e143882690670a1c4138b669063218c42f80e9007a2d92098c12902622df2417cac905451e365b58af106fe1e3431f482d81e220ae01e820c90532dac40888570c21209e04a825c904b12ec1044821964e2082411ca19164e2bfa40fcb690a8e207a410c7c916dd207e0af804e903b05bc313481b90ae21743144813902600b42af820c875f2c9c1d78afe902b3a6475b8eb90bd23a1433d481396ce047c0458116843703ac03580ec842736646cd821304360832404c429100f02541fc40a383b2028c31446fb8a4a1bea402c249014a0932401c123024a2df23f3cb690a362db43ac8ab70c3906be2eb8af480732da40b68039035e07623f2c28704c91df61c48bdb07211d8e08a87890e53277c21689d284430884107427d8ec62612121c72904fa090a394cb6d04fa3e1c36b87ad0e511cf613e873c8d4709f4394459d84fa1a8a2aac5550efa08ec39886750b39122e2aa877d0cea08ec398848b1ef91b2e2aa86ca861b1df42aa830c8b4f09f42d3469f84fa1a7a3ebc6750efa155411d873109163e0a1f3c55507cd1aa633a86a88a631cc429842858cea1cc411d82851d450be639882f8883319d411d84191c0d0c0e39883028d731cc435c42b18cea0ac213cc67504f106de11d8675036d09d633a8274861708ec398867506163bb215bc6750e6208ec15b467d847619d4398867c8c8b19d411d864487ef19d411d83f6886f08ec3988675086d0bbe11d86750e620bbc76445db847619d42ed44318cea08ec21847d5847619d420c8e0085d319d411d82e885bf19d411d82de846319d411d8230860319d411d83011bb51abe00586ae8d0b19d4398823b0d091b6613e86d885b709f416d46a784fa1a9a2e3c27d0b8d1a8613e86a08d9f1df436746cd8efa1b32187c555061d0c462aa8f2506211f463be8f5c8f9f1df47af47cb96ca048401d80f28f93060431742b996d60bb415c47c7867a0fe2027c1d9009e077a3e2c44116dd1f060e081c304091efe2858bc70a1d1ef62138df2874f2da416381b103b10d061a083a68e8722fc3a147bb930a304c4c347b992b6257410447b781f608322accb690cd2301c2ac46e996d2010416786e887af3ab41eb8eae8ecb27743b247b5850e0c62208c40908222df23d8c6df0d5a08223d6cf971f32124c7bd8f808f572da431b886b0c391ea67c6876d1f1d0ad65b582ed01660ad23d2c23b0cea0b7c30584328f4327744e5479f8a4a06c4284c50717d614223cec38d077b0ef41df8b7c8f3727cc4ea4699854e1a644c147998102260a3cbc8eb0f1f27644e5478996ca03b45ce80f084a301fc13782508f0705b4020852d03c508e613e8f8704721b5c35386a10f030ecc35283e10ef51de654984d116dd1ab65b68b09114a12a2005c6750d5a1e046c3877f0ef2002a3c0c2b100151dfe1058d728efb2dc47a9844f1ea919d669c816f1a7509f633a8b7084771df411d845b04f91df65b4827d008a08ea3bdcff704f51de613c82748eef182c6ba477596de0cfc3b9c53d095500d65b480350a3a1dc60b681d88edf2bb4574865284a7094c5b7476d95522a9c107476b9a2e049c68a476980a600d431547658d2e260a3b1cc0113150cee19d86388c6300e4315446988d218c21d0c4e507411d862c385848a27144c5be475f8fd2083a121cf870dae1ca411ccf971f320ed47bc8f80846308e411882428ebb3a34750475b9b3220146cd420b9b32082c6cd47539dfa105477f47518b6e0cfc1fc8be308091d3e5b7825717ae12ca3a6cf6d1f011d2e04a81108807231c20147498b1e16123a3c1190abe0d0a248cefd09223bfa3a2c16d090d067e4c5819f13051d0e45086668e830224056473f9b321fdc6cd473d96de3dec1da86d11f0a3e5c39442bf85920afc5be473b868603b239cc74b0c491cde31282088e6b3bd478547339e163c7a398ce4b054e3932397c53d0a1d1cae7c28f968e531b6435083b30d4a0b941f083068e4f0bb45b347259b8a3762375c6eb16e1190e34685f4834712a40d1861a88f32dc428e84788b332d944f2864316ca1a5c435864a8ac316642b047238b6e060c2fc4721928a250c5bf471f914e19ca38ec52500820e2a38dc2611776098a38cc2090e1e05c238bc8570f0a213a38ac44f0e191c4e3ca81b10985191e2618c0d0c8d1c465b4852502da1c440da81d88e232da4292816d063e1c2c0ec470f8f261e44104470d8f2a141a385c1ad0409188e5b68b7f07b62ab43114709913e22cc333470795861fbc3ef441b88362dba382c2eb0575) (ReplayFast.packedGroup 6 0x15d45718add09522c3c5848b6d02ca12340278b6b04320dfc5878b0916da05942468b030c8e21f443a848f11e2140c4e5862f0f920d340c2840316dd123e22182a4809f2da40d6851d059e18bc243804f013e123a254c56316122db40b2825a891f0404106444384d609c44ef89d9069a089428d8b7d0bf60f3c11344039582193a196c8c30805088e1118b7e852b02942b6857712aa086408641a182f205540d08b6a84cb277c4e541d38c362db209ec341067e04c65b7865b18121962086c15510d223bc4e4842d16ce02f604a83fe814b08642eb8b6b0ac615d42b6857712aa110c05e810d10322bbc4088aeb15c60ec4052895506d502965b282a510d223bc4ef89c9085a2d9c04a83f9068204c4042815f014a2da2098c9db16d6055c246832704e61c0c32e813d0302209c264870710a604c423b413d96de2b2432d4131937e1952094c16502de2db43318621054e1bec286410d92aa123c4aa810d13b20a92086c955021a277c152410d83a6175c2b685750ac6099414a80bd0b9617442bb8129054e04342eb8b6b0ada0a543238099104e2d9a086c83f12aa0a543178173041a00f43e48b6f082e146c246813d030a09641358b6f15920f1c46288c707f210b408689c916fa23c41e9838c8253074c2eb85750ac6099414a85cb0ba204a4279862f105205cc246820d027a00f4098877c825304a4281827f107e21fc10641298c5e05cc106803d107e1df4246826b02520f4c196448f86d62d9223ecb6b035a2da442f861088eb013408a441796da2c2450c861a865b04f45be413184d604c20e9c5d716d615b42b18265052a191c14389550ba215dc0e98829091a04f4135832c83a721bc0e988f106ce2724414842d091a09642af432d880e14a214acb69035a010429286e684cb175c2b6826516d6191c042883284cb057c5b441d384ba069604a8b668277217c0af8b68817b255415285d7088602f4577856d0aea158c56f813b02ca2db40d280bd0bae2dac2218aef0ada15d42b18adf02760214323882716cd06965b48525034a03ec5b589d913ba2d944ef808514320994323815b041a00f40e984f9071a016c30882950fc909960af8b68834b27642b685750ac6175c22180bd15be2bbc09d8265065a02f450c856d0aea158c2eb844315be2bbc09d808516d6191c20b84f9034a12aa196c15f16d109960b28b6c83a712ac0d2c3ef109904ee5b5813b0c8e069404c882716cd069609d895516d618bc3e48b6f18562db428d8481090e03ec15380a1153e2a741068003041e27044c2827d0d2602043438b6504921c0c24d413b96d62da40d6862f02760b4c308413b827606945b48525065207645b2804503a504ee4aa8249049e020404f832d1456260c4ee813a83a7216434b864a834b27741948b6482770ca45b240bd88ea110c4aa85d70ac615d42b68577017a13c447885031392272c21681cf13be27744ed8b6506ce27e45b3813b010a029209dc62f0f9220fc2468b6f030a25545b5813b15d60ec412c81a482772dac323813b10ea0f641ed81d2817b175c5b585cb0ba2158c2ba80bd010a02643e48b6f08fa277c4ee89d913b6275c5b28265010a061422189550bae2dac2b1856d0aee204457583b1091a09640d242658c8e05cc41f848d04ca04f40818129041a0f4c1358b7c84cb21f443a83db04ca2db223ec955054911d64aa83270549020604086f0865b2da45b6851d009e1edc240432996d21494442432796d206b44ee8b650082149437342a38eda000c10640a596d6212c04a80a50abe1e14413820d0686132414ac22d1061099628d82278dfe00f42fd41d3952e121a0d2cb6f15920a8c47786531392231c21683f8817b06942eb8575017a18bc41f84f30b9617442b189df13ba27645b2848d10de04f4132826b041a00f41c6812907a62df20d2c955054904ee5b58aff0c8e2c24581887d10ea121c54b8b7e817b02f422185d716d615b409d8aeb0c8e0a1c12e809516cd04ee4aa8b6b02ca057c0ad8b6d16122bfc40c83b10e0625543cb8b6d151a2a2c0b78b6b034a255409d82a4834b083407d8103054a277c4ee839307222d9437d80430c3a20dc42983550699068642b87030c7d04ee4ef89dd16ca00f45b3884b045a089c2f240c790222c3c57f40bd8ac615d42b68b6f091e2dbc4aa85d70ac615d42b680bd054e22bc20b862f09e613ec25584b301c61344106827f13be0a9205ec9550aae0a940ad816f010e2c245b78b6b017a27044dd89bf02ca103c254820d0df6074c001850b041e150429f81a503420f143c2834d10fa0a5205ec9d913ba2d944ef8b0912aa005c0078013130a020405e816f021604ec23a820d095200f437d857d071a0aa40948327065102f6259825709ce038c106803d04fe0e3423e82a900b60cb43c480e9018e21b405e455796122dbc4aa8b6b0c5e13ec0d984ab096620fc07184d115422a9410680030eda270413e898b130a2d9434a883b0992220c5b5887d0aad220e43a834c891f2db426084b309f6139c0b2848e882f25542eb85cb0ba215d42b6815b082e12ac25980e302762a84552820d054a2dac4ef89dd13b609fc5b2803d0efa04c4003834d08ee2b3443e800915d6191a20bc4e7054a0dac4ef8b6504fe21bc1064327864e105a221c56d0aee220c476888684cb158c2b6826d10fe)))) (q (q (ReplayFast.packedGroup 6 0xf4675783d11d5913467568bdf1d5d133e344830c899b1d6c1eb44c196e2149426044c789920a1c131443d91d610f2260c7950a1507864ee89d483bf2da40f08b9703bd12ae093872d16c912a65b382ed022d0c961928642894325641b5410382060832103cdd91bdd00ee01d820703c5125e5878764891f0d0c3a0447d84da1282221cb6500820b3c07440e589560394259443f8a360c841b28403806e0e2a1d7cb6b0762130a168c123024a0b441a1437d8a32144a1a7c9d912aa1e5c21c8208865b2c9c2a8427f85da09c42d1809504c509664aa878e84af19743c3863702e100b6216802c844f13345be41ed8f0e18120f5c95503a727744e541d18b6e13ba0a0c863139104ee209837c821f146c269410d8a36089a02ac05500b603a2052c0910c59013e05780b1040900262ba85630ba2172c2eb80a5009e04ec004895516da146c5b5810d1022100c0f5816504b6121c246832109aa136c135820d16fa00f420e83cf028210fc1c6842d0bc104364aa8b6d0a362dac086816516d9043612d84870642130426f820d16de000c54e8a97153e2a6c1078611064e20ec0408b9d052a191c430885310fa180c1a68876801308642eb856d001202140868af104fe0dfa086c5770ada175c052804f001207440868aef03a6057c5b4410d8aee15b42eb80a5009e00240e8810f16d60a9410c810d02de021451c8a3d0d5a25f43d883b10bea025c12e82870c8e057c5b4410f84ae08640868b67050e2dac08783b103d9095e5b7808505e22d9a0e6c0e7039907b6323815f16d10746615895504322dac08682a503a21bb41d841d198562c2457f8a531646296c5468a8b010a0d340e8815f16d107465b583c50bf22d9a0e6c5fd0419056e3e78f70801304ec0f6804f014a175c2e585d10aee158c2ba856d039a2bbc5758af103a22dac408848d04d609c42018009013213cc28184fb04ae09645b5821902b509665b784b3098e01645be820d083a0f3c41c41d196d20b3c14a41cd96d61844193883b0a8e02044aa82950c8e214c430887d039a2d9c04c8826839b1f245b78a8b151a0f6c2e6834d03a21382004cb6b0f0a20442468819043218bc3e4825916de2a2c5468009099221d443e85cd085a21a41ff4009906e214c43081cd0b9a2b1c00441cd885a0732193c85710ba0a565b481ad065107b64aa81ec84ff210c25d41ed93b20a920f5caf113b210e44e588eb076104ee2ba8563009e2d942bb856d0bae029409d8af106d5056e38f810d076104ee09d8b6d02ca04ec5b58b6508fa18443178b6d10b2219c42f824f16d2027c28e8487103e1374106413b96ca27743088b6502762dac23e862f030a086442c886710ca217c124808103d606041528b6f12c20dfc13f849703da056c5b3427f96d22d94288863b0a4a07620f5c21909760dfc152415b82b61dba0e6c34f07fd04ee09d8b6483372dbc29f84aa82772dac09d836b04321e340af8b6880b3133c5498b6e809f175c5b585630aea013c577805916ca066c09d861083372d945778aed15be08640f58b6b04b60a9c3b289dd0d32272c4c18249039a1a2c2a38209033618fa0f5c47d14321f245b7416382222ea4089415982de185202cc04f15de2bb456f80a50432175c5b585750ada15dc0b18087010a184409d816516da288450c816f03a62da40ac852500820b4c314805909f20a944ef827f00ba17f41ca82a703d509fe10680e711fa07ae47f861480b312cc255850b0c1a03944788367085a08344e583ff00b2277c04b80e916ce020441385f51049074e5b7808516d6191c14382f116cd058e02785d70ada058c04c81ad16d22bbc5b38b6b104e191a0b1c04f014a15d42b6857702c618bc0c287c906ce2dbc50c8b6d0a36142c2a088c5078d058e31781850f922dbc56483c716ce056e1a081dc821f23b433388bd11820772027c04f16ca086414a837f06d5013e02781eb021e02942b6857713e60ffc04a8b66825305840b18662809f043c0278219052a0dfc05285d716d6172c2e885630aea15b42bb812902b602140278219052a0dfc2eb8b6b0ada05945b681d3114a0ec41048647050e097404b85f512fa0a920adc15f16d104a6094883f091a056c12b862f0f9206145b7825907fe20841d78659065a0ec212bc0990a06110c4ef82a482b708641bf89d9054904a610c837f064e0a92087c04f04320a541bf80a50bae2dac2e585d10ac615d42b68577085a183c4e489cf11e2277c0f5871d16d2056c094871d16d220fc246827104d6095c01e827f0efa043c294425784d609c410684ed16fa108c5b34129810a1c745b4821902de0594094862116da074c2be81c712fa08341d882090bea036c0848aff012e0ff45938256888718bc279839304fe14da0adc5d716d6158c2ba840302e621fc42b815b0c7e06cc31741eb8bae013c2b18575054e07ac43f8173091e18bc0d6888c83d7175c5b58219052a0dfc30782a7139e277c4e488f1009e12a40f588190b7907ae2eb8219052a0dfc0278aff0c1e0a9c4e789df139223c42b181d30a360c84106803d071a0f4c1e7816509a2175c5b589cf0c8e272447885cb0ba209ac5be822903d62dac43a844289a320fc24644a996d206b4020852501ce08342fe8627103a0584331448f82b205740e98b688807204443f404f852a175c2e585d10ac6) (q (ReplayFast.packedGroup 6 0x33646d7864487ef33646d783f6886f1cdc6d78cd90e6610da2edccd90bb510c666c8daf08611f5666c8daf0fa90ba666c8daf05d10b7e66c82de8463336411844339b5e10ca180cdaf19b20c02357cdaf0d5d002e6d7800b1b76373a342c7371b5e33643998684876710ec1d943e188760f82467c7371d9923366d78db8919736bc6db48c98e6e3b3a463c5610b1e2bd2315c0470c55230e0b0862e82e705cc31742ef9b5e1cdc66c82b70cfe17b4177478188761a9c3c041df96d2059c0ef88c18152093a45ec181104d22ee01e80e8917316dc0cd48b781662d9a33bc677059922d60c287da8c6f2c2c31b4391841a0c5418e839091672da40b088b18a5a0762456c10b01820832081c07500b6040a436c8af10d922ae29683889153255432145ed89a23a62148cddf0bd90a36148828d0419229e5b885250dd51ef66e88ddd0f79225e44b8b6689130c7c242c48917721212450c1850ddd227e0998112913b11f42fb489b82b63e1244cc8ed11de082244bc8270f5a132244ac34d13151c2e0da870a88b719e4298410f841a00f4087404588b601145b4489391de095a448c681099d223e17681b1058e02cc2eb82ba911b05b416782508cc705bc331488799b22d9c681876b05bd055e0b28156910b11f4133487399b221ca441cdc71bb21f9a3d6c0950f59220637d8ea48e8b2db428e874490ff2034407820890ef2604611898490e708c4681486d93b2262a433c85f09911c160dd870490cb02044c242fd85fa2cba110c40f13760882431c5b7100d217619f85b7101121365b588590c21210e5b588110c2120e618f833d071603541fc457f9d5a15fc7574833859a37bc70245899d5a1624757482993be0a92412c073041920865b2878901e6277c3cc43e78e660f9c33a87310476153c78e42cd8e660b32298c7330a610b8639982e08d6b1ccc35a42838e660a0a15bc733056d19f6399867c85df1ccc177473b96ca028c39d42218442083240fc51b16e1049e5b380b3024e045a40ec32f0c7112a65b380950951202e5b884410a3a142a1b8c95506e11ff64b08af2874f2da402083a681230f7c048866e897f2db40b584bf090d1dee76e8ef70d92178436886d907661dec1f086a50d423e5c7c2815b0c323c2c34e87798be63ba202cc0590ef20832227c44f16e11fe64ef89551395185632b86148b03149c28d85808fdb36644058d9a8fd33ab44a38eae8fcf109c6f747e59ec63db23cfcb710f0a1e7c38642a38ef20a8a2c6c58d0c991f7e477865d1249197e5b786531856197a3e8c9d911ca274a2becb09104510865b8857d178610823e7c85310c22dfa3e2c6570fda1f7a134c78d04d11efe4ef89d90e391ede0ba815510d10a8e02c82a289e313c42ba477385da098c04f825c81c32dbc3b9853d014212d206fc0df01c20e2a3d8c3b11045123e03f848e8f5b0bb412e47738ee62dba3cfc52516d11e5e0c283f089df0224277478f823e01fc074419b96de060c0cd478d84e209ac5be478781120faa30bc7b505a6185a3c1c26d02f6212a3b7cb6505861db65b2811f0ae91da606680cb07211cce70982d31c2109d639982750eca363a13ac2751b4d1d966cc8d9b1796361a39bcec512b23b0a397c6df0e6d116622c87c886630cc431c46e58a360c7c1c5457d88aa1cba2a6c1b50dc912b627885110afa02b2129cb6f04a6153419f8be70959082e6ba85dd16d2368c6d2820b1b0e170a3afcf7914f23dea3abc9df130d074e4ac81d28eab151c3a1cf071e1217cc77486808e832da43f487550c3d1ac63588dd11bb91b3e4ec895513a91b3616182ba85670acc31f46cb8d961b3a188c3110d9d0be618886cc859b0b3417c42b18562369a399c2751b511b3e3e786ce8e5b1f3c7b9430587ce3c0c78e430386061cc41828e968e3f0c0c74946fb86063a421f3c3e70fa10c3e790830e85af12443fe87f90bcd0b4e1698b6905ae21cc5b2452f831a14ba19dc01506750c960bf83248df316dc046831900f20ff232cc42d0cb11bde45288808de314943f346ed859e1e0a372c0b10ed11b6e5b88acf15921f1428746ad91c61d0a34cc79f16e11a564b286da8d272c2450c8af48d17254c37c463d86ca1b922c4c93f0afe251c11041ed8c7a07b2113cf8d1f1e162411346898f7e2dc2323c64716d5196e4a986f685370a6c5b842a9854e0aa22eec6a90bb919664ee89ce8cab2d9c04481168c972c9c57e4643961e2be231dc45708b2081231bc81115e90af629a85430579091e123862782da2da2310cb710696186e28d85068c333c7c187452f8c322db222ec52f0c990af616282bd16f90cee22e833a81e3116c31b80f08c331bd43ab86628c2b1fb43f0460585da0c6218bc45108a6081205dc9dd062d02e605c80bb0409178636586cc87ab124c5b743d187a20f545be45a385be0ba4219820b1b0d0fae5b3811717360faa2bec06500ce09322bacb6500fe12ba2abcf070a8f1f4478d83e68a6f008400c84c9050e022425245198042006423e80890e35144e5508f8e8a2301c403c824c89e301ac039824c89df008400c82ed094913b63f6875e891f008400f801908fa123a273c037040904b668b8d15025a2d9a270cb6d1ec63db47c386d70db20ecc3bd83e10d4a1eb435044db92b2276415244d5962a1862269c733061d0f5675683d51d5d) (ReplayFast.packedGroup 6 0x2d9c02b82f70c7924de7cf86a08a27144c7c6438396ca0e0c28a893681e701fc07944ad80fe12b21f2c2d310be03aa189c31307c9266e2d6818304b921fe42b887f0c7d081e6e2820712110b5629082d4932f25544cb8b6705ee015c31e499786d62d923c3cb67023e1e1a34ec26d132d017e5b2804f040a19bc02f8805068612ba31ecb670852040a1f0cee90c7a1a742a3830f07c106e60dc8204932f05ac24649938892143a4c6c81110ae18fa4c4ca270d59260657c8c2f15e919565b3811f0ca925e642c863e85c337bc17045418a822dc2443cb6519da221a4bbcebb0d81240e76a86808bd317a474248af915e240a4b8cb69059e0ca23b8c18b09211a6647886988e6f2c2439b42ff859e1dc213dc2ff04f5022e045811892df16bc1918584859b374416645078e16141a4b6cf07061d252e21680bc860f0c1c4ec82a48feb1c7c752441d883a1e323bdc3230149001e0038b7e8d6f06b43bd40bd8b5e02f2183cb710fea13f45b483070082149437386b68f631edc3d846b7869602445b3446b93e61edc23586df0d6e08223facb6916e21fd4183cb65129627744e542e585ca0c1a4b3cb6b10222164308494b96e22da447887f506d62d923fac8290e391fce3f987f516fd24f633087e091ff08c42e148cd9d7622e23aac6830ea90eb61d683f8919327cc3e8406d809a01b236bcdbd1b8a178c49e46b99dee3c2a2ffc6830d023c1c182830f0bfd085e6cc82171b350fde6de83f7084e116a1e4c78d079e0f2235ac02101121292151cf8d05463e3a270c72d09c23e141da8f970dae23fa181c6b506050a0e141830287671ad435c42ff87660bfa172c3b305c91b0646486c09197232477148b991923b82158c2b1119909d613a88cc85c3382c17048ad9b4a232a3d8c9610f6103d616980f48fff286c3ff46b792961ada33cc8b916dd14be0c7852e864b05541924031816200c2048c0af012114c603c88ac89b319e429844d789ae13641a1479b93b21e6a23acb67024211d24b2c2870221258e03e85ea8d4b1a947c7408385a60b1c31f407b810601ea3eac7d50a61051e0a3825c924f249c7c649018bc23c2c480495f850e0bb426149539bde19da269cef709a5220e6e8888292a3061441343c9879211f220cc3b10af90b3620c82cc8d471b4435149478866178a467c9f30fbd19e632284270cf10f860ad8f6d1f0a3e047cb8f930d420f823f4c0470419082e10588ca8caf3ae446745ff9eda1cb411c4139827e04e45be42438c32151c18882428267345c0998d1487c30b6c34f83b30bfe0bfc1f0827a8b37195c3f0413793ae27b44e94135826a04da26fc7e90a6113767c68f8f07da137c26e859a928710b4081416382c62d9a081c10316cd058e04a82f702c5250630c815b047124fe3968f848fd3245433c464f87b6193a33acead1d5e1fa433a4815919e134440a452b96da05b42958597090124f62138dee92773bf477f84138816104c5be48b196d20104458493790061e2249ace0905c101667c680591f1d1f1e2d5820506461f1a1b0cda311950cee1b0833a9267022c20a83fa86770c8c19d820492633adc467492f93b20a92132c26507150f261e4878c925b170c21942b996d602cc15c492982fa17e2493c8fd1f1d092e1258bb3049924962198dc6923f025c38d4915886617ba110cefd1dfe1d4c11049138bfe0f8218bc5af062d19fe33d85890cfd24467478ea08443270411048b5916a0982487cef112173adc4678edc8fcb36646cd8213043e1f9201ccb69058200e2484ce05059918b62198dc71bb101ee03d862c807f00fc1e0838e920f02543b949018c321b440ad8f851f2e23fe3508780826f04dc5be472b867218e218bc3170e9110c621885308d471cac35148fd89ba137c10648fb812a1e34173825e91f322bc584819e8c7b3b7c7788ed50e85014602880b10c7923de40183ea806300dc0184103812a058a06dcb67085a27cc08b83430206036c1fd48f586461d2216ac2d5083e1632479c0b30586184a422cb6d0b1e2112475c67d078619fa473c67b0cfd1cde39b8b6c91c7058c5b340cb819a032c1c542819bca0a046f348e1847610dc77485f3099d237e044820c91bb2c7457e448b89160f842d385fe8c5f059431748db876e1f82390cead0e423aba242c48516d9234e6c388d291b3157c25248d38bb6234a46bc65d02e11ade45286b691ab1d4c106840f9dfa103c77f457d929a15f2469c4330eee0f9a468c47713a9222677e8eff0ea6222424847ff914a22fc33347f78b7616bc2a847e58fee1ffc107477b82be116234ac8a50d291d862dd85ad15f90a366f2828d1bcd1cf610f820e8e6f05b42a747338b3e1d82315c0330c551cc633e867e8d4b2a5c54d8b7e8ceb24fc10745a39daa08ea2c5c6a507c1161e2c3858b16f9153e2b08b09090110ee21d877a848710ec39682430e7a1f921f3cdaf19b2168a186c7371b5e33641f3423b8e6e33646d78733061a1cc411d86750a9e3c5a270c43b09c108e621d82388f4b36bc66c87a48d4710ec35145559b5e336439b87330aa9122e39b8cd91b5e1ccc24547d78e6e36bc66c87330fad19fe39b867e850b36bc66c87330509106666c8daf08311b0639b86c087d31cdc1f441b799b206da185c73719b236bc399830a856f33646d782b68cfb33646d7867c8c8b))) (q (ReplayFast.packedGroup 6 0x1a633c890880932fb42eb856d0ac615dc4aa806916d6077c5b28051017a029404085eb040a038c17b84990a320004152897f08ae1ec40ee80c9065e0d0c02440bd85ee15b4004817d02b1029603485d716d62fb44aa85770ac615b405280cb01c62c2427185d7014a0d8c000806916d62fb44aa85770ada174417b82a513be02f42fa80970a3209c424c899b0e362dbc13587b103ba0ffc06484230a520c6a05ec955000e2da42eb8b6b014a191c0348577033605d43db8141085a02f20cdc00104121f4c1f840e396da0c7c28d836307960a944ef85190a91032e40c881710d2252c0a040a5814a15b428c40a58012077c5b2805101220812034c1df16ca0144034807100120294034807101022fb40038b6912aa15b406582a7063e032429c8b6d02ee066c44584168197255406589df0549032e0348bed03be2d945ce857706c618e4071807112aa15b417b83cb07a62fb40ef8b650aee0d8c31c856d0b96174406587690a2a0f241f7871a87a712642a9820c814b01f410240698bae2fb40038b6903be2d944aa85770ac615b417b80a500d20d8c1e983e11752119c0008b6b054a277c17b82a701f60c7c0648b6d0886146424c819b041a105420b80030e06222c37a86870a71119e31c80e30a32126402443e1854a277c17b81df08ce03ec5b2851907c1119e1b181df16ca0a944ef82f70c72038c28c83e080d3077c5b280510ada0814004807900d21c6a024cbed0aee0d8c31c834112aa001c5b485d716d60a944ef83cb05ee077c5b2820d063600f441884f30a361df43c2861116da19ac57587d30fb2012432f441596d618fc125883104190f8624c834310590f4e0008b6b1022215c0d08b0f08ca0824346866d07c205bc3ac83d287c3025c195871a87a72db418f825a814b02bc05243cf9e12151a1e5c9d905490dde04a871a86132044435424f93be0a92125c53705a61442003c1df000d017e02e846680b709b413783c907960f4c106400796ce001c5b2805f00b6158c004807f1091017e02f8b6501220d2a02fc05f01221c2a02fcb6516ce001c0278b650082149402d8563059e230402d824b12aa2d94020852500be0b3c2b184f1041a039c4ef82a480bf016c5b282cf16ce001c2bb856300320074004805f009e06d41b2862a8497239412c405b8a4a092c4ef85d712ce2d945b588110c222d9c003856d13b2010402d8b670bae259c5b588110c220b4c5b280410bca20fc120832884972554152405b8e16140c3ca80af01ce016c1a18522846b3e7c1f041e786a608241bf867283bf25541b541598112097209dc3690a99033e3a38b6681172d9c08f808a80b7130c1438827012a027c13140559616258441140078aee158c2b685d70b9617443df80c9019e0c7418f8235000e25541524007854e2dac4ee89df13b2276c4eb86ab16ca0ddc167824b08862d94167805500fe083402d852507a60f3c0e6895516da2c2443280070c221e34127813b16d61c4c1438b67012a098a09dc6290c8e1ecc143815906122a8409d8b7c800f2d9402a807f10ca0204167852516d608340e683cf07a6001c5b58877082a0b3c2928b6b0c8e1c4c0ed81df0bfa12b2003c78d049e001c3088b6b0c8e214c3d9887d03ce0562003c1db0e2621f45b3800703b9110e4aa8819102e21a40a08b67085a201a125c16704da093a0f3c1e716fd01565b282cf100a092c22180551049105643a887d0b910ff60c287e08513172444a42358f7e0a9c2eb831f019e03242bb856d17da0ff44ef89d912aa125c5b2804116d6204400082890982020c261828716ce179404a823504c50ff64aa82a485132db4584852512aa125c5b2804109f6255424b8b6b102218444f1881b039a278438782890d1a025c43b841513320ff24f1cb6b1022184441f82d3014527865b284c301060a1c5b3808d0bca01bc13147bf802e00541a5895506d62d943df82a489d32db40b684e889ab2ac426a49d192aa276415246cf91ca1b3a4dfc5af10110196038806507fd1a5e0c2825c86a32d9434b89dd06a1220e3e78b688cf321cc3548d8f06c2220a22bcb6f067a115c33c4781867a218a350cf970d421e02209c95515e9001e4db8413137e001a3eacdd10fa91a963528f8c939b01f442349a796ce340c3b585da8cd3181c4d3425f96d21e141db86688427084c3058b68848f0b4c42f824681430304050825e82ef05dc2fc47fd964e1ff217fc2ff16d100d65b482cf0069106e56e8adf08350ad65b582c305690ade6de8dd1084e0ada1fbcced16ca2d9c681876b07ed23060b388c103c513867bd84e116dd13564ed84d4938f1f0447945598c8215624e0cb0913812716472879a85bb060c16e49c38d3a12b2423c16d108d270636f8af493530d4c4d449bd82ca123203dc07b040923264a488c880f7013c03d4625945218924ddc85f0c7d26e650c8b6e936b0ec457a49b387d21b0a1dfc515077e143216ac5cb05a909c62cf827104c515362a682048c3f215c3ac861e8cd31f3c33449b1866a08321b8c81106e126b640889ab961e2602256c47d095a08324d4cb270ad5269e0ab82049347217c31f49a184da09bc08746439022190a4cfc547121e3c1a196c94d065920ee14383ea870b226414b41b9837a06e21c0c85710750a3e1c083850f110a2e147828b0419266e17b899a80af) (q (ReplayFast.packedGroup 6 0x3a144728258850724d414146ff8dfe0a0a0cdc19b04ea1aa41188d028767374421386b283371f9c1d983ff1b96066a3efc2310d51066e43986a903361f7c67686f487ff374421383fe84a7060c12947e9864214323f3cdd10016109c35947df96ce340c3b581b6866b2dbc22083348fb315842c78afc8c37186c2db89b88dd71bac28747d38ece20ba23cc7850f2a11e45b443f18ece0fc2229c45310890306060848c8aab15547ca47c98d061d0a278c70b09e103ee19980fb07f51efe5b3809505da241c409440387be0c8c1a584028197032c48947b98b1e22945b6410182021202023cb67041a0d0c02381148f5b0bb404a82628f4b001c4d6479b80420064161847d00fe17da3c3cb6701660bb43c3479996ce02cc23a461d8086010430e467b902a24c22c2c00708aa16122a5c5d7138d10be49886570bda19ea171c42f0a960b8a280c2cf0a011e2e30384788ed30dc461788a88c772dbc31d87748957345c68a812d095616223adcefd136e3bfa2d9c2ed0a7a10bc2d982008eaf2534321442196e20d7c21045fd82b617f23a3c2fb05c51cf60b3848c8b07160c4c382a70e6d1cae02d85f68e4f361c30586868dff1ef449a466396da028c0ec888b0cc51bd64aa836a8dd714cc29d8b7c85830b0430946e791e207aa36bc42d11c51af60ef8b6501662d9a067c0cf0bdd1aee4ec88f88d4316ec3d644bd918a2b243ef430994320c2219acb6f066a12f419743398d761af42f68ea4802f10a404a8339002d170e43985c28d371f9c48441e192920782343cd8f06c10eae45083aa8c730d8c31c427d9316277c13e4679961616dc5b78a190c35158e07680e70ac519de38d88b489c70204271465f964e253457f46518f0a1e544058b6887ff37746f9406780ce01e41ff464d9b32366c3fd880116fd15f63f6857c8c8b276c4eb83b68c6f277c4aa89ce8c670f645bf8b0115fd18ae2d787ac8c3716ec2d78afa89c3205c3fe444b8c8a109c33b41e384da0d6a04ec09d03c50ab65b4816d116102de1568b710896113405b8b6503bd0ab615688f116ce02cc5b281ea899715842c78980855f2d9c025889e855b0ab415781738c362dc20aec15d02e513161af879e85e705943e442d186221382164c2d1098a132c4014281812a2d9a002cd9b1b3237946f38281106a001215dc2f3037602cc16482ba8c4b05ec25946018ffa2dba2fecf850da61a821bdc51b06f517d64aa869289d32db418f84e889732dbc29984b9065d1746143829c8b970c7c39543f987f22da22e4c237125d16e65b8851b1325169e50c86368b4b15842c789551301168628d8b708afb1d6c39e82128adb02043dc85f48ac7086c30086fe89af135c4014553859219322a6c2ed020514e61a987fc8a33256c4e044f388560802278c2050c0e230a273c955138112d6292804101cd0e865b78441074109f64c2827d010203aa258c6330ca205c20bac17502aa21a215cc3ab0a82142a15acb6b056a2f1c15c449b867e10a4202429f85a60a7c335449796de0cfc34d40cf90e6033a1f3c7a507ce2da2205c33f081511ae3ab82a70715119e3b58b66882f198439381108173013c05c841716c90ac61588d9904ea09e46ba8d731792366a0e2cb690366071222fcb6f0b722cb21f1c95907c5115e4a7879a85d30ba433c406985d201a2222c9a316d5026e40b809a848f21641234443931a2daa1dfc35f077d10ce4dd8b6a884725244e2441792f22daa125c24b16d50c6e3c8831a82af11340ab441592b62622209c01d0032084a205c5b707f50fe602086e687e7010c07543ef8b7616bc45443e1866e05ec1a143d396e20fcc5e1850e8797146c34443c9854e1e621c1c743061d033e46980ce86eb23c440f86ea868f2dac381887e867b0c7440e432f96de12d45df84b0856f010c3c4426b897a042c7b18efd1201092e2648c11098508d619e844484172c242094017802e004419185af07f1066e1b0860b041504c60d8879516d5033e6c38b691ae6182c49640a596ce04942118116800f001c5b3409b8f161892024c9df0179002623e820d091a026c42540078bae001c5b4883f12aa0a944ef8b6b0f0a15dc2b1856d0b9617440ef89d913ae2d94048804915de2bac40c881708860e140a08341085a27e404a83ff049600241a580cf012a02443c1833d0f8e013c05240cf96de04c456480cf16de2dac3c28331151a2a2c0c287cf112d033e3298b6d030a212c02d810c8093175c5b581df16ca001c5b48049107e02446fd8d7304f209d43058d871b1e0d846e58dbd0f7a24d44aa82a513b23a1437d8ced10e6170c21986d712123a342d2800b0d620c0c75386bb0d821dac4ed89d713be1e142bb85630ada3c4c2e585d117da191c308849b050e21d443e88271a060fdc6e882b7030a171421385c1012a195c177800904c609c44658edf0696016c77b810d0d922db47b183f10bc208d45b2834b00b604345b68b0904da09ac19782a7019e05f4064834308fa00f4418838d10ca14a41a3819b133219c21a3c40b03b9033e1a58b65009e08141c180ce846b2dbc7bc857d0d4a1b4411a433196de2b2432f432f86961df422f84e68637205c1a3419b913211aa0bec31d066105665b6820d06420dd2071cb6b10221682067c0370719032e34785a6817b2d9401e812101d902962af87e9019d) (ReplayFast.packedGroup 6 0x8ae4f9822b0c6e0e32115c4570a7107c65b68321090a04241ca41ad812a04420a2cb6d0a7612fc2cb85950289003e5b88013001e06b42a641d5850e098a023cb670162011a0d2c42d13e606942af41d38042007c00c82d310ae217c2568b64825b04b410941cb91e210b44e441c991e2277c4e541c79d1a1aa201dc2cf02da14740d4803a838b2d945b3876b19da340c6fd8b690c1635cc6e884d883670fec5f084008333170c48a845b1d32239c25582ee82333a3c2e2408582f2061c0c481e7054e0dfc0428007054a277c2d7865b16da112420a851b0e92055c250840316c902160bc8187031202140f387b9030e06240bc837f054a277c0f382a70232128426d8b650cb61bdc5b681650c12100a08cc455000e11b2042c1c503322d9c45f8a27159204640d982a7000e18ac2d781850ca61d2432d8007000215a41ef825b0f82188404286a0838b05e40c3818903cd06660e581c70ffe2db208cc1b30232001c5b28179030e06240f388ed0f72074c236411996ce05e40c3818903ce0a9c000865b16da168408c8453009d04660e288bf144e2d9c216818702f206240f3868b0332276c476865b16da16843fc8095054e27b44fc81b3159207240c388bf144e05e40c481e70d1623b432d8b6d0b421fe404a82a71592198404588e3102a046409081d505f616bc5b68007030a1f3433582d3109616340488845069617ea0eac3c711fa12120e4c92b03aa06142d78b6d04ba212c04882d5108a0bec0e441d58ca60f1c5758b1d03aa18445bf81a703561f720e4c34b021907160bc818911da21520d9c4490cb62db20ccc18902f20dfc152414596e214a437541438b6a0bd209fc8df110904c60d9813116d104e67c68aa51f1d02fe4bb80bf0cf904d62cf87271ae904ae30588ff1229047604a849a82272d9416780410a5a158a082cd870fd903662be89148187233438f80bf8bda3a8201cc0bf0072007400d801912aa1bd45b2810f13be0a9201cc0390dea2d9201cc06b0072175c4aa89ad017e0d7c28d82ab05422f1c35e80c5055a030c23e889d132e15842d2808100fa20f442086ef030a03644ef89d713b60414330829c820b146c1af82b90e02113c40e40d9939617c41d882110332181c15c40bf92aa276415240458a3602fa01cc0d910221af401c8045002611340e0847907de041442b82b316ce08ac3d641058a9a2da2022c81100d604143b4403981b2070c01c811316ca1664022403996d2147401c4113802200344e38b66820b11242d788f481b303644ec8955054903660ef8b6505861af41af851b16ce10a404a82ed0f320fac09180c30b2a165c06284a5113a16d406e80d90f3903161dd87e881871e6c161869d095a0c543f4404596ce1af40618b6904fe217c28d89550cb20bb404a811107d6277437388f30c260fd416285430a6a0e7c15e8135023a1924022838c818706c416040bf877602ee190838e815b3de435140798d063c343a1824280d70d7c035842916cd01ae5b38b6f067e14f422087fb00d6139402683c1077101d602683b880e7239412c4071888214f41af83ca80d70d7c5b7853d16ce01ac17d8019066a15c2035cb6f0b6e2d9c214808d0a7a0cfc2208357097209dc035807100ea102403c841106fa143c3448139028a050c5b5865100e602b41238b6a815b03bc082826280e704540898287053d01ae13b8b67085202345b785b703e214f419f844106ae125c3ba84b90816101428d850f0d12142c5b586510b962d940358b6512b2018c0148205017e0c8c06880c3018a07242ef89dd017607142ec898f133a1cdc295898b146e2bf2035c0ad00d601cc0958b7d027e091a056cb6b12b22d9c214808d022e0a1c12a8867015a2da404085bf0176263c2c14247848e131a2e5c48f16cd09de5b38b6f0b6e09da14fcb6b053e092c2fb444590321112086c05b021916a65b684410909167e2e58361115a1d942e1423d847a0914075443b9daa3dec21d416982d205621dec59f0b520ef240ec51b0f361f6434e83150fd2043a40ac2870205202e22d82131229201e4a38427106520161b0877f0461200648a877f0bdd1f8e5298a5b0fc51fee5b7853d065d1d1e1188d028c530a944ef85c906d62d942928971008218a40b385e500fe073230fc61f16d1180e30184ec85cf18143de427785ce09dc04482628a0f170c48a448388561d1a11bc23706d50f66216886284a72dc4292850683eb121c5e9848283e737442138dd905c107c61298b6e83df07cc0f881ef03ea0f64184423184620d84456876511fd1fb63ef8d8f115a1c9c6ba88fe8fa71774492860b1ae91bfe35786fe8507178c30286b10f7a0a0a319ca190c6506de3ef81b68e3f3af445c46c19d7a232a33ecebd0d81195e33e865686731c7c19c478b8e3e3a9a37dc6fb06711aa637d8ea685630ac46e446258562372a005c2b1001509d613a8dc88c0b09d46e545e384ea002a1f3c3e70bc517be1f385ee8bbb0f9c6e345cb90e61772225c8730d5108c611885dc85d30ba4225456d82aa15b22a6c78b16e102865b780a10c490b3617482cc88af239422b45198f0a21d4429884e89e728a43e94377812a18121aec35d0b950bd617a84f282a7061c28c41518a9a2d9a0a7c5bb06ed05360a88153029e053447d430196ce340c3b583008dff1ac437f47e78336))))) (q (q (q (ReplayFast.packedGroup 6 0x25a406b40f3944225a42e28e8511da035e38480d681bf2884747896911da1c2433d85c51d0a035e35d80d6815b070c6fd8b6b102206f46c381b51ae6340c47f8b690c1609e439389251b7a201c2138dd1122a116c7478e991d4219ec10881b503862dac04583b111da04c403c8a2112d21c240568e850d76035a056c1c31bf62dac40881bd1b0e06d46b981311a0623fc5b4860b04f21c9c4928dbd100e109c6e8891508b63a3c74c8ea10c0a1ef449a878b0d82084404583b111da3e7c1418339017e25a45b38fcb0052009c01280ad11da25a45b5886701be10b44e440df850e2d9c04a8110815b2d9467687630242066408f8edf1dee1b243ff876b16de109c6e885b70f0615fc46a8685015a0c2c34a8ee881af2da4559874109da1564107408b838606d45b48b6b026208441d8896916ce00a401388ed0116277443389d5050e10b43a5408b8422070c5b583b1026200ac0128027005206d45b48d73037a361c03c8dfb04f21c9c30287bd126a0a0c4088d0311fe182c4928dbd100e0ce42138dd1122a116c747878b017e022c74285c5085e1b0407988ed16da146c4b4881710322d9c7e58b6519da1d8c0cc8121023e3b5476f8ef70d92035c090851b04221ca407f80f9087e0e2c2528885054e2efc08a40d781ae289c3398095054e04441c5850d01be0bec06e841f0e55035e5b689271eca3dec7cf80d6822b079c5b740f38ba219aa06bc6830f923c3418782f90bf9022e10881c316d60ec44b4807902622d9c01480270cd60a1c045842d0c1d022e04a811080f3070c5b581b516d206f401480250056084409880790762206440b808b076225a45108b0915fa0b4c452827d03ca20dc40b881910a6218447685bd0cce03cc23b408b8116276421c408b96da25a442f82d30a3623b414087f904ca158c153826d03ce2dbc0bd811480f3070c6fd81b51ae609e45b481bd0e4e18145b588571b7a1ef449a86ff1b8a182c6c3885f19da170c403833916ca0b4c0148027004a08440988b6707ee3a3c3c580bf00f2035c0458ed5028a25844f98b0909ce2be44d286710c6e0f920a2cee916ce1dac6818fcb1bf62554584820b02a61a4c7cf8af9089e2dbc7bd85bb075e0a1c4138dd1023605ec21382850242083446a871f00b23c4c19b86c51dea09ac19741158b6e0982079c91b0e0d02b67868f07060a0c3c168408b838637ec5b581b516d2215c6de81bd1ae609e43938dc50c16361c42f85c3100e18143de893507ee3a3c3c58ed501163a64750867b0e3e06d45b481c316d606f476a885710be37ec6b982790e4e18146de87bd126a1bfc6e2860b1b0e170c403833907ee3a3c3c580bf1dba3bdc36480ad1d0a06d45b481c316d606f45b38ed510ae109c7b2885f16ca1dac6818ced1b7a3f2c3058dfb1b0e35cc78985e11ba20bbc7cf8f6516da1f2434185471e1a3db44a040ad842200a40da8b69038606f4098808b1d323b54079895500f235cc0138f9f015a10b43e840ad96da2dac42f8b65015a2d9c08a8539030e0ebc04a8964822b2dac5b3885f16ca0454090895513022c0c5648dfb10ae36f413c87271b8a182c6c38ced0b86201c30287bd126a0fdc747878b1d421c7c7b28b6d0dfe0ce405f876b1a06214c4308fcb1dd2025477a81110d920a1c1aa87c50e4208844988f0b1ba23b7417c84270e6217fa056cb6f088202b2079c51b16d9035e5b2811f01e502b65b78b6d16ce0454090811f09ca121419780d7068605ec2db84b281173b547b28b6d038637ec0da8d7304f22da40de87270c0a2dac42b8dbd0f7a24d437f8dc50c16361c42f8ced0b86201c19c813107ee3a3c3c580bf16ca2d9c3b58d031f9600a4013802b09a223340a48ee90ba210a40458ef5029602b427f8f9f028a2b2414981150f8a04846e88491048e109c785828512623b747788f07061e056c11c8f6d1e26151a0a2c42916de10945b78b6d078205142728379090902b60a58b6d00f200ac0d68131037a00a401381c316d605242e881b516d200ac5b6814b0db61f146fd88571b7a35cc13c87271b8a182c6c3885f19da170c40386050f7a24d41fb8e8f0f163b5426888cd1dd23bd45b28b670852022c7b286ff067202fc3b58d031f960a4c08a8491024237447858927048e109c14289311dba3bc4783830f02b602b20d6cb6f0882143a056cf9f053602b20a5c51b16d905265b6851b03862dac6fd81b516d2215c6de81bd1ae609e43938dc50c16361c42f85c3100e18143de893502620fdc747878b1daa134446686ff067202fc5b38b65004e009401582111f3e052c29c8187075e025411582870291052e7e5814513b20e1a0a4c39d11c505165b68b6f076a3d9474285c5085e3c4c21d412f889e11043004079838637ec0da8d7304f22da40de87270c0a2dac42b8dbd0f7a24d437f8dc50c16361c42f85c3100e0ce41fb8e8f0f1602fc0148027004a00ac10884f709d613ec7cf812f12aa3b545b5885f16ca2d9c3b58d0319da215c6de8fcb0c1637ec105869314462dbc29e8dd11d32109c14286570d823b7477b86c90b923a140cc8f1300f104be4aa812f13be0a92097cb6d12aa2d9c42f8b650f12049409181f1068605145b784cb05b22db45b3885f16ca05ac243812f09ae05240a581ac848f3ba42e88ef50f8a1b241108f0b05f1090e2f98ee91de1) (ReplayFast.packedGroup 6 0x3dbc3eb42db9f320b6a234cf99126d114e7cc85c685433e5c15044479f2e24da222cf6f1f0110fe7b6869088773a3c3c542ab9f3e0aaa21ccf9f0b390ae64bb82b8886f19f415c43e987d20ae2217c9770d8510ae33e86c2852319f4362420184020a42209c9250521104621786c0881710bc76f440992623b7a202c2d3058618fa1f9c3f316c9100e47581bc8293100c0a4439d873a26821fdc7bb07f5043e1ce810e80272004067400d80260032180c30116ce340c3b58200880706dc3e942a3926a1bfc16c421d93e622644e4419f9f1e0a8c515819e842f36646cd8217043910060ea8676848f2dc4292870b048d04fe00c813e87f711ac4c243f791da1a5203ac33f12660c5403a820c87eb1fac3f78602836f06dc09a43a986560dda1d2c175074906ee1d481ba87df0fbc57943198a8609aa04bc09706560c621f7cc2d15f10a2e0c9828a8267340c5b3841302650f9e46680c3032606443f280ba87cb08046ec43d181761d7208bc287022d0d461a88f62851706b414583d0825b36f46e88427025a116a1eac3b113510f2e2db86fc87730cfc2d584b680532db428d802887673bc40d6890a85af3b5416b439f9ba2109c1b08952824f049c30c439d8a360d7c19083bb07250e560ef8b64871f04242424387960623721b0cd8706c104fe176801f004213bc5df813e86fb125424e8486836b36f43a9840f036a202a1bac78306e9066674c8935110206640da883286f3109c170437589de15fa141c78505050d865b48d730c16141a0f8c1f11db9088e0e0822285832d944ee8955054904ce09987d484733dbc1604149815a05243bb8238837b3a640de82ee86af056c36a84931ef50d461da83d4868f155c1e787530cfe1a0209ac44b02690cd631287bc861f0a7c13d430d96ce340c3b5823886171e242ba882a85eb24ec11285e6837f0bd42cf412d922a04b4400412784421cd2046c127011906860338949037e26b45b88067034225240df87a48343019c4f981a116da25245b8844906ea27220dfc1a116e22dbc5b684410a7e146c408806713e62dc44a481bf0c190c1658f875682d32db4296816885eb1dfc34342f39de2062c48541b784621dfc0db42dd8daa056c1da8f78857b3db415e42d99d321afc2f486fa85af10dc784830c85a31a3c7ca42c58e5a1b4a160c72d1f0d056e0ad86d2857b056c7c342bb9dee3c3215ccef50d8d0ace77a8f0c855f1abc35942ad8bc61ac2005c00b0d610aae7e586d885433f2c353429f9f96162a0e7c9c9039e272a14ec62916d10036006877a853705fc2b641678a76059a097c449025d0a0e4338b6a84ef11145b542738b9e0aea135c5b5090509862298b6c83eb07d45b642478a122dc2038c07116e108e610083e6844f13cc5b74223888e0bca06bc0d703e508062cf85dc836f06dc1b041f787d21b120ddcaab0cc904e628981390446089a0d0c1a116ce1c8c5b741a180aa019e0fb81a116e2019c0dd88f316cd07de5b281de8343019c15581a100ce2dc42eb88110ed106865b7828105b9050e2a2814282cf16c410040e98c6e03a2033c0670e462d9a0a5c00b076502362b7875b0442190449c846880cf023442b806700ae2d9c04a82f716de20445b881a103ee2c2c3ac867902ce02140a5834683ef20440338b67012a0bdc5b78b7116da1da44aa83ef000e11241ba81bf1392141436b81f70bf1059e40881a10cf21d642d3896b12d2059a046cb6f04722dc45b481a900ce2d9c40885f5000e1494046423996da1ba4033422b9d0a1d72103cced134d036606c845a82ef10b43c040df8a2604e423b408d96d202441fc80de80cf019c5b7872316cd019e03388110ed1019e5b2885906a20a042d7884d094220344078899032a10b40d28b6700ce0bdc0bb82af0419019e04680670e3507862b7875b0fe60b5a0accb6d0b1e07840ac41f39d321fd40cc41f19d1e3a8433d41e196da163c25f41bd8bd21cc20dacde704e637920c9c023004215fa0c5c18b031a19d20c8c191032619d20d6c019003615fa0ccc8cd0bd2030a0b3c7030e5e061412e40df96e2014423180de82a73a642bf88e682971a34336832b123d05264a380ac828b10bc76e411b9b1e201205dcdd1017501564088054822b24940f9411193e622640f040ff92621b0206bc7f501ad030e74680c28177249405d40f9924a251a061c78b0185037e1a588a6813b244c7cf869e80f316ec24c857a806b006435a402b96d20814385803480532db427285a8804f059c04e402581be03e45b38287008a2db40148027004a00ac03c895506d501e65b282d50b5e025408d810303aa0484215805b00f211f207cc04516da163c06f81c3036a2da40148025005604c44aa8b6d0a362dac433824b09922d9434e82d30ac6277c15240f39ba2109c26f40df92aa276415240d78786233205fc427040d02ee6ec80ad884e20ca045c7c90a8d01e628d80ba808b070c03c81310c7e06f40da8b690c1635cc13c87271b0e070c5b5813100f2340c47f89251bf618143de8935050637447e58029004e00940158211076220444b48dbd084e2454403845b06723a3c3c580bf011602b406f80f30d82035c47687ff11da3e7c510896916ce2dbc07f8b650ec603e4090811f008a01647b18f13087503fe5b585d110cd03e61a1878316121d8206bc8e91442)) (q (ReplayFast.packedGroup 6 0x2dac42182d3107e1494020881116de25543798b0f12ce0a1c43e819f11321fe425a85230e760d0c27d80a0833f1a3433683fb033a079431a82fd08bd065e0068b6b10222554421885b10a20b4c5878af90a4a01044b389f3060a2c941b386370e3a1794153808105120fec5618991132a233c19289c082f72dbc006895502d205ec1698b6712ce01042db82a513be1794122858482f700344214169801a20fc5b44167922205661e1890a822b3a146c38135066a37440cc846707c9031e04a85af05da204a04bc11f065d023624c8b7080cf2dc428a85330a1d00360068b7107662044140806716da2c2c50c861b12aa126c06381ef054a2c744eb89db011a2db442b87590e2e146431181d512fa0caa046cb69111e2d9a033c3b3001a204424d80b70502019c1ef866e80cf00341d98811093625545b884490f4a019c00683b31022126c5b383630a95019e0b981c303820c8c18b402d84360732006cb7116de25542db800d058e01040d88525005a028c2ad81df16ce02cc176892f054a277c075821b007a07341b28363039602540e8820500c21efa01ec52512c227cc1b3860f039900b60068b71058e2dbc1d988110f0a215c5b380b3111e0bb4587806707662dbc00682c716ce02cc4088b710362077c4aa86f305da223c01680a5007a107c3fc88f10d320dec2ea85330f1a0dda033cb6d0eb2025c47788d70ff212ac1d4403d8082086c0b4402d87662dbc58785b703be0dc44aa8b6705da02cc0068041058e025c5118a3702aa1edc477827d02821fe421680bd012a11bc2b8400d96de00b45b381df001a2dc45b682cd0a3611542eb80b305861dbc04881590f8202f40b9862106da0982006cb6f005a0ecc5b48b670b5a1d645878b710166215c408890706ee0cac040800d058615741a185d701660bb436681c108aa152c1a583dd02f900b65b883b316d22d9c05988570f0a2dbc40889550c861bcc2dd802d00e20d7c29e8b6d0d121d6429385210de2187c30e87f10f0e0bb42d9803d012e05ec3d5819705921fe43c4402d96de059c5b683b51eca0ae4259828116d22d9c1768ee90fce361c6b982790c161a1c3128d0311fe104c0ef8ced022a0b644aa80b30ed63dec78980671daa049c0f98e8507d21f44117819f085a27e4016808d0c31059e15c84b307660a045b48b6705da1f9c6c38d7304f2182c34386251a0623fc20981df19da045416c89550c8616ec1b88b7101661dac3c28f7b16de20447898a23012e24bc03381d102aa08444778e850e2e14643fc88d7039e0a940a0887d0086276c21680df005a0ba41d98b6916ce0bb45b781670166195425480a50f0a146c518832f1072187c2998205076e01f411482bf0bc90ba67b1812685731f9c2598d871ae609e45b4860b0d0e18941d98d0311fe104c0ef8ced022a0b6474c89550c8616ec5b3876b1ef62dbc78988c90f6e3a146e8888105da0ba43ae809716da3d941da83750571025e587885710221d64273866d0d1a025a11ec72901d905a605e823d02d10f46263818d00d90ace774873505661d4c2078ef104260f420bdcb6f0e9e1fec0bd89b0814b025405244ab81021b741f9419f833e2dba15cced5119a0d1c48582b9095617cc26943978a360d7c18f84a7072e14321b9ca2306e5129e1ee831f0c71049e74c88811daa07cc3ae8126811b1cd420b808c833f3dec25c404980b201240cf43b396ce0ad45b8412b96d235cc095422187be129a01ec121007901b67748ed50e6a0acc1d98220807b00f41e0806c8997111c23484931ef61d321f0c34b03990b361b182cc87431904457432f96de139422083a107c20cba093c12703160ae2263ced501861d74179ced50e6a0acc1798490815b23fc05643e5826a361c2ed83e4897f27cc47289d91292274a25ecd03020a361c4d383e489732db47b283b509550f961f287770c5912de5b7853d0ba5049e1a38ee9057212ac0d68126877306041dc41e183c2166c24842b99dd203fc15c84ab0c320acc76a890e89672dc40d082b516cd12ae2f082a0857702cc5b342438d72090c15d44a582ea0d4a1bdc37b16e11276153877c893725544d54499889205ca0aec6070e160572150c89b02b60a8224bcb6503bd10ae74c87f5085506d606183e90bc21b44155827b053e111c0da889a832327744aa82a481b3242c0c98191051a0362187c73f07ae23544cf42a1888e0a841874487927e1b54155848704f51256223829e85cb3b540f88ef105761864365818f127e1b5415582e5090f0a7c1a8c44708d20d443a6418f9daa07c4778818e85a33e4c1a882d0807f00fc11044858c32120e44d844686a30d447b2400b8562002a23cc1bf0c4902b607c80ac851b064c0d6828c831f3b540c741b58c321cd415981b5090511464f984bc88573a64215842f0bd21d7221bce99122211e20a2c11902890d7622883dd06b90f461e8890a868f0a443bc8436831f12140c7834683e33a640f844859daa155c3b883479d320d1a05dc3b51ef21d32033c2df1ba206dc05d82e91bfa019c6c34483823205147784005889606dc30287bd1ba20b7c1f28115000a0b8223cc0ff0bd2104223bc4090bd2102a236c90b0bd20512229cf9308a50de607c8378829336f40a442cd87ba08d2142c2cd0faa3a3c14241bf889606fc09a411b820a1f7c08d446b8476) (q (ReplayFast.packedGroup 6 0x5d420c412596d20494020878e83832d9c681876b036d06c61608b7103622d9c15d85d50b9e182c5b482ed04fe029410b41b18c162da40d888f316cd050e1758b67057609fc1398143014a2df20d7c5410a09031e24b8b6716e2175c05982c3018e2dbc22a89550c5604fc0cf83770c26152c04c81c307ba25bc11981d106c60702063c65b16e22d9c0d782c30166175c31582ed0c26152c14085af0132070c23083dd0ee6098c2778b0912aa25bc11987b1054a031c4ef81cb03830cf427a41af96e20ad45b341a98b5a11541ee817d0b0a11f411988ba82d7030c466828d12a5029e5b680a702d607d20d0c3f302e1067e2d68782833325ac40c8af282ef05dc15a8b66832f1ef4151417782ee2dbc5b382ed03020bc20bbcb09038228645b380b311e60bb404a817712aa173c2ea81af014a164c1c387f7108220f459186a11252098c0c2878d044a2b243ed83c50cc2250c2e6417b92a63de4093417796d214941fc40e981d2125a056c2311b0e182c05641698ac22c3c2b24161926a3a644408199119a133407c415b956624e41d041339dd211dc77882430c320c442438903079d04ae21382e0825336f43ef8275020a1ef46c38b691ae6182c47f8378824b2da40d480a2823f0fe41a5411d8f0a1e544b8410b96d2149402081d681df01fc08f80ee81472da416780410a4a0fe405183e103b5030636a88e71122041a053c0a70181041e222846905a2020a074c00d03422daa070cb69059e010438840bb888e02ec23440dd8a7609aa06ac0d70bda233205ccd870255019600288e504b1018e17d82e2800b03a45b880dd0a4a010406a80050a06019417f4005800a041c030806316ce0374006896701c21f2c2578b67023e0354032800d16d602e4408876901d22dc406e852500820cbc27d82fe820f03a406e8065001a2dac408804112aa2dc430881d105a61c4438e40e1859e037206acb6701d200345b580b906e2113c4b380dd008200144aa881116e220fc30881d105a6179403080e101aa0d2c38588b281d300345b580b9102200144aa81d116e203744b3861105a620fc292804116ce1794030810701d20d2c28183f8820f00345b580b912ce2d9c0028955107e0374020881103a2184416985e500c22dc41b8844f0a4a038406a834b0e160fe2074c71d096a0344154831307c503865b8825301a21c7206ec00d16d62da442b8842817300142bb800d16d62dc406e8b6d089202e400283df07ba1c2c3108161064e210a06ec0050aee02e45b88005001a2dac1ef83dd0e16037458c8959054a276c4eb857903de210c50c883f04a614141698851060e0d2c19483db054e04a206ec0050aee001405c8b6f16e20f7c1ee82470d6e0d2a05cc00d16d62da442b884280ab0aac02a409d93e625244e940838872020a049c4391f26020e04e827a80ab125413d4005800a2dc2007c025006100160028083001e015405c835f001a2dac40889550f4a126c2dc808d0e2616bc1ae870b050e024c06e842d07361aac4e740dd875a18f205cc00d16d62da442b884280ab2d9c0068b6b0106003c5b6835f10222554421867910ae20245b482a507321aaa007cb67001a2dac00289490f4a015404180e1001e146c1af8005001a2dac4088b0f1086126c32f812f05a616e404687150a6a150c1cb870b0e2602e404785eb050e0fac399812502460374401858708b903860068b6b16d2215c4214055800a00345b58b6d00a9020e002800d16d620444aa87a50936020c22485af0e91020e5b38ed5001a2dac3f38e9903420014421885112aa2db41848b1d10b607bc39086bf00aa3ba47428dfb12ce33b409a8d87066a24d444088cd07d23d8c42b8d750b860acc17c8dd11432124c5b4852500820b4c5878ac90ed63c4c15286191a0612f44eb815b0d36193426c88e7031e1a0415e8447087209ec04e8f930e9a10fc3af84cf1dfa3bfc3a989730cc614bc09881e0800b2dc40028b6f010621745b340a182320dac0e2408396ce25245b7800d16d620443798b0f0b6e259c002853d06be0254214833f096e04743a880e102160d0c0508b69008214941e984c107f6001c0408af9133a020c07440a196d61e142214005800a2dc2015ce851d321d746818ed5031e1f54099830e800b2dbc0b4800516da0194050836300562d9a050cb6716de05a40028b6d00ca08d4015406f8eba3ba41e84069809e08641c2402b8d6e258c0154065801a20fa002cb67001a2dac4aa817b03a2068442182d3107e35d40b485250082361c4b38ced08f22dbc2db8f7b1daa3a146fd876b032e3ba404a85e5000a072c7898d030abe0194100821306020664034850304820762034ced51d0a00345b587e71bf6068441f8d751b0e11e410089350df60fa403482e51ba21362002c00d16d620444aa817b06e6210c16981690082259c0e885e5032e025441f8b0f15f214945b785b7000a01bc04a852500822dbc0068b6b161e20442db8955181e21f445e80a1033e02e40bb814080df1c4c40d80a3039a00b4032806f020e098a002c16902f6065c774876b001a2dac0d0896719da361c4088955107e35d42e18525026a2dbc37985b71d323dec76a87e71d0a37ec1e9879f1a06092c00282871ba21bec44084bd07ce1a6c1f488270946077437c8f1310de084c26c82e483a3277c15240a1801a) (ReplayFast.packedGroup 6 0x3c4f9860e801f2db42c7839500be1a740328b6b0022112400383670a36009406284c50686021c216800f01060c54106850d08ea0c7c06680d310e2013a007cb6d089201945b58007004a13141ca800f0a3600441b382d50b1e017c34e810f073a22342478511137a2da416580630ae60ef4029807a810f2db4224806516d6001c01284c5072a003c00883670b1e017c34e8637021e0e7444689bd16d2018c2b985b9072e01ea041c089091e144416980d3022e19aa029c31f0a1900965b6851b00262dbc0328b6b00220d9c1ca82d512c2017c2c78449000e021404a89f302ea0a9431b83b1011a16e43868025080a130c11385c1050e08742a48215063e08144de8099028e0432017cdfb015a340a008c39516ce1dac00885af1dd22db42248f6500262dbc0328b6b1bf63de400384270b1e02443a48f131daa255402f8dbd0d3a020c74c84db09420a947428ced13b6275c681851b035e112c0db82750f7a0a8c04388f10696047c0e5819502ae18bc0b289bd04c227e46c38185023a09bc12a83210c16176c1e284350afe04540818dd100120acc35283e90cc200bc30c82f90da216443f086ed113622241db83f51ae62c0c029408796da001c008808c81072db4003801106be0232008cb67026216bc5b68449072a01945b580070022024c02f80250b1e02444b7870b12aa086404c8087137a2da441388970c8e0e045718819069e020a049c011026216bc5b68449072a004c5b78065000e02142c7809103721c2c0128b6912de02644138897075e23bc03b4083873a096c4ef83c880ef197446b80158f460d12008cb6d000e005400883dd062d01960038b67092e019447989c703860f7418b80c680cf35cc1188dbd1b0e23fc07c89531ba202e2032c0b50441018e5b581d30a6d014e1428ed512163bc42ab84030d02133c2228f9308a60b6c13d80cb09163d944368e8480272d9c0be8b6b002601945b487850b5a014c01a8537050e074c32385691032205c1c2885c80a705f45b5801300ca2da43c2819f0b5a255403b800700c60d7c16a845501060c5404984c3050e019c029804d0c79014e10684290122025421288bd0436014c19d831d009d024e40c88170281020e216835f0a7a16b422a819f062a27cc490892310ba0cfc04a842503661004029804d0a620ee4191407783be2d92032c013000e108202fc065092d016e03e807716cd004e009817d16d5004e117849700ca0b54003805b1daa361c6de82b102fa37ec0ef8ced0f7a0a8c774893512aa02946818b670ed6269c0a481f307d2024406e8137084e3c4c74c85ad00260d2c35b8181117a2da46b981c50c161e140f882430c320c4412c82a5032a19ac74289db13f21e0c429818f1ba205341e5857f05ea168c235808f047211a47bd86a5058a024a009c22f092e019402d828105aa001c22a806712aa02945b380dd00be1154003822f092e019402d8ed51b0e36f4158817d1bf6077c67687bd05463ba449a8955014a340c5b3876b134e05240f983e9084e3744009845b03e2090c78986190622019c3cf82d5012203741408e990b5a02c44e48259054a10b44fc8e850182276c3e3818f0a2e06045b48d731096053444b860b10a60a2c114893b027208ec7b1846b058a08e4234808280bf017c76a8d871b7a0ac40be8dfb03be33b43de82a31dd224d4681876b134e05240f983e9084e041c6e8801308b607c41218f130c320c442d6878315de1e7c09b8259054a06543fc866b1d0a03044ed842d13f2079416988d50eda15fc106808f034a12d419b8f7b0ad22da40d98853080e21bc1ed82690b01020e2aa8082820f1154003879f092e016c4aa80a516ce02440be82810b5a041c05889c9098610b445e87c6820f001c22a80670f3e125c16a817d16ce0374140805f0985030603282d516da03042c78229137903065b6858f02e600944b740a588aa001c24b88f111de23b41d8879f080a1154003849702fa077c4aa88ef11da0ec45b380dd11e2019c3cf82d5050216b40528ba91052130c45e87b50352013a052c3b10502017c261408f9daa3a640c7893f0181017e5b382870f6a02943c6405b96ce0a644728e851d3225843db88ed076211541178007011e089468181df19da125c3b580651bf6361c2ed81490eba10647bd85f31b7a0ac43de893511020a8c47882d5084e3c4c2d68ed503e60a4410b82871ba200d40cf80130afe116c48588e70d721a0c30c8557062224fc36a81070502209c06e80910f6a017c02d860b11c20a943558d72842f0a643db88ed0762023c1128455000e23c43cf84c2811f001c22a88f111ca019c3cf849700ca0b545b6858f0b72085c0b9853b004a08a44de817d040a2d9c03e808f0c2e0932117c72316cd031e0638b6c845310740864225800e125c34c8b69018e085444c82ed056a1e5c1a4421b84e223da0eec1dd16cd05f65b384970166001c04880c716da0b343e0817d0d99085e22a800706c60f7425385b9093e16120bec2ed16cd017e5b486b7000e0d2c2d680410a4a0b3c4b081df00be0f74129405f8b0a085c0be8b67105217941c6807f047e017c085421784a62da2109c3f70761080619083cd0a1907be1a9864a83cb048443c41e18d060e0a0eec12110f5076e23e82cf0e7a12b20ecc45702ea10541ea41d79306277441041cd8cb6)))) (q (q (ReplayFast.packedGroup 6 0xa944ba8eff1eca191c76a8b030ac2275c4ed824f042a3c4c2138dd1017e1d740f983470bc20194028815700e619a4303834b0dca0c7c27480430a1a153c6b9810902de221c04c81f1002a239c75789450106097a032cf1300be36f42258275032e3a643ae87bd126a22040f983470bc2033c041887508b61c844738064808f35cc2cf8dfb00be36f405f4033841a2d9c1a18205009e00cc11e8046815b3d8c30c82f91ef22dbc5b68f63092602b2052cee91d3207cc03783e90149038e30c86cb01bb3d945b68b6f1ef60ed405640d39ae6170a05fcdd1017d032e39280ca819b10b40b140cb9066254c6fd81b11229031e1c88204818b2da46b982790e4e182c6c385c301f20e7a060c0d10f0102e65b482cf02be0a52016c2cf0082179403e852d0d6e005c027834b005902d65818b1f15f102962f080a4815b1b4405640a58da20292056c48300a9029e07f875d132e3a62052c48500a9025e090809680ab015400382aa81370c2c5b2409981d204b2049c1e516c902461418b6a811b28a4270400d801a038a044c15903e1021e0b381f0810b00343cd407b86c61b92039cb6d0a36181c244866880cb07c400a405580aa09ea006c00d092d0016002849680ab0a7c003405388960b9c1ff813504ea03a46de4039903225744c040178e161bb200ac6830eaa090c4b68487057a3de416e83b500a9004e41d84c880232dc4004c95500122764152400983be0024008895516ce02540418ac90a36004c3c282ed016e001c1ca82c3002a206440b883d054a074444c8141017a10b401c8417068a1f6c1d5864508fa0e1c1008a67125500566818013020a06c40038395001a36f46c381df19da269c07c87df04ea1ef409582ad06063a1437d8f130106004428d8b670f36109c0048955016e0b0c2fa85a513023d9434e8b05054a074428c89d7017a044c352820d00ce0c8401485491ef204bc087812680272d9c1768395001a00443cd800912aa02dc161870504e6077c2ea809503c6014428d8007054a07444ec80bd021a08340a785f70642154403e83930c0e0e3a008c007072a2db42fa88171032226415d8b091432255432d89b5107a21043fb8593001209640ca81cf054a10b45b389df13b6054425482ed012a241c330812301b61c040b88143008614541c64009800e0e54478801506be001c1ca800d1b7a340c3ef827516ce1dac0ef8ced036e1ef447889551e2602dc16180171032210440b838504b2072c0e48dd11d0a054407780bd084e1c941b183650336198449382e105b2004c7b280111772014c7b2819b001a36f467681b70e4a1f7c13a87bd084e0b8416c8927000e0024020836f1ae600a42f78f7912a6049a029c7c1040a19a422c80cf02f5004600682c313860c840cd8dbd0ed606dc6e887250fbe09d43de842705c20b64493836506c6001c7b28011005227347bc8d730bde254c0934017800e25544c080170312061c0bc81e712f60a9200bc8f1000e16942fa81df12aa2d9c05b839505860d8c1b2876d002e00341618007043228a41a58af300fa1a84124818502de026a00bc1c9017a0044004821500861c0c46b8208802b2db40f589550bea072c0e48b67108205440598661002723c400383950586286458481770ffe0d2c4da807d0341004628d800d040a181c0b281f5014e04041064007800e2dc2007c2a710c90026161807d016a03aa003c95500262dbc0328b6b0012020c0078085050216bc24b8ac914320a944ef801115d6206440b83b10282226438782110cba2d9c4f6871908021b844ed8007050e21d434b864e800f125c0488463008616bc0098b6f00ca001c33582d30bca08cc116896f1252005414a401180262dbc0328b6b01062d9c0098b6f00ca0a9430881e9001e00440fe81f903f618ca008c01300ca2dbc00784970122005c152861103d2277c14085af15920044101805303fe0a9430881e916de2b2432383b7155a0a1c3328697078e243448289c880a72da40398185104e1bf426180530f8606ea039c01300ca2dbc00784970122005c15286110dc6277c14085af1592286420d80730c220b4c02085e500fe014c0ea826d045a01ec3d987a70f5e1994528894509390046048861105a60a945b589d7069a1f3c0d38b690022130a041c87d06a901ee292804102160a541f0405396d6191c38980a2802f004c0328b6f16d6003c24b82a50c221b8c16989df14322a2c54680171612003a00bcaff16462d9c04889d913ae0d343e781ab034e2da409287e3002312ec38985250f22047c14e40098012077c5b2400980ca2dac00487930f220dfc152806516d60d7c3c28b6900be001c35580110ace1e7a004c06500262dbc5b58009039a003a004c06500be001c2d78b6706322744004806500262dbc5b58b6712aa0d7c0078a190ad226fc00b804d078218f4143866b09862bac09e8a8b151a0a941aa89d70d56220a00bc569137e0d0421480950b5e157c0328013001e236423e82871096130c0c28aeb06610026004806500262dbc5b58b67002e0254214895506be015c007804d03ba0f0431e804f050e086433584c31032196c152814111320ec4355892311ae00545b4400980a6076c004806316d1014e16a8429012a16bc07d8333077e06cc203840d0a3d009635583c90a1900461e083bb03b5003e5b3801112c2) (q (ReplayFast.packedGroup 6 0x88c029868911e20d2c0f58b67012e0d62029c2c116e2146c029853b00ae043427c84fd11e62d9a02bc37716cd014e16085cf0b2e154a025cb690c1636f46fd80d301e500ee0358b70806f05142118e8480473a6425f822a800f2d9c3918b6f0046206400382c11dd203a42138dbd0046374415781df19da014c4aa8819102e070439282e10606015c16c8e991e260bdc3918b6f012a078c7bc8141069e0334742804b1102235401b80111bf602fc3ae842b0076016c1608b7102ae146c0118819102e25540a080cd009619841a781d105ee1c8c5b7809503c6226409687ff0fee01e41d88703064205c4021807b0712013c06d405b9eca016c01089271daa029201dcb6f16da02b409680eb00f2064c07f4037858233b40e080e91aea1ba44438b6d1ec63b5409184930149001e25280070139008e011872316cd008e5b7814705822dbc01180e916da169401b869d058203a46de895516da1ba45b88997089609d45b78b6705ee02547898ee91d3200446fd8f651ef2016c0d6803b0096011c36b87d10f7a065c74289350eba220406c80a70bc201bc30c889b023a1b5402a84471f1a3e3c54f88890aae3bc476a890a80b703a46de8955089609d45b78f131d3237ec7bc88d5041a057476a80470f7a065c49a89b301ae178439a86191136047436a855700aa3bc422384dd0316242c3ae8e8513b223944e5403785822db4374899701f1008e0118b710a7e060c00d81470b6e00da011cb6f1ef20b0400e8021028e2db449386e91eca25540c98023081e016c1608b6d0dd2265c07c405b9daa0b044cb8e99002237ec0748dbd1dd23c4c2258275054a2764742819b0d7e26cc2f086d100aa111c44d861901d6233444083ff126900de072844f0299006e010801d16da0c84014401992aa074400c88e504b1006616082a7063e2dc401880190582255409c8b71011a058c0ba81e703a2085440c839d040a16944de401981de2b2404a839d003215842d2847b0072205c7b281e70036197400985b708010066160895502720c8434e848d068600da009c2c106420d0c76a831f16e203bc153895516de04e46de8f79084e2b2401b8013016e02c40578829009e3c4c1b582a51bf619a4070821913b2059c6c380fb0c163a1449a82b10dfe02fc37d80c300ca00641608ced16de25546e88dfb027236f47bc876b059e35cc0e28d03050a0bbc0a2817303c20c4408e8f1301150066128857f041a043c0018e99002a1d740f3806900da197477481210c321644079831100c1004e160832106862dc407782a712aa2dbc02d801101120b04213895516de04e46de8b7101de0c841a1805b0022374415781671bf624d41818ed5011a28a440b83f10ece1ce477484331eca0f5c4448ced051e023c1608955012a0c841a1831f16e203bc0e88019021e059403f8085009e03d40094019858225545b781391b7a2dc44cb8d8705623b541538e85033603bc7bc81d1021e006410f8753091e02140ae825102d237ec09a8b6905a600e46e883ff017e1c94095846503ce22640618339013205d425880eb05f20fb43688055088e226c7898618811f0b640e08e851d3226cc05f80c30eba01bc48582f91de225b405d8f130aad02260e88089103209dc202809a81130b040f3889911260adc46b40619112023a02dc2c112aa2dc45b480e1059e016c030836b095d00de160831f054e2dc4077816f02da059418d8b69009e0b04008895503a20224108803703ce09dc3c440898582081410a805b00c2079c44c80f111ad007e2f08104801b0bb46fd82f71b0e03ec3128287001a36f437f83ff126a02fc19c87850992218442980910c1623b44aa83551592289c356865b05261f140a78e85052e3d942488721038e3ba4217812101e6046407f807305f2007c7788ed50111007e4b680bb1e26155a00dc2c1102e206444c88111daa007c00d892704da008c742819b012a3ba46e88dbd16e205e4108804516d235cc008870304f21d1c6fd82750f7a02fc49a833900ee0d6c2b88d871ef2034c789815880ef0a1c17b80770991057644682c0808b0b04280807d02ba0812018c2c1008a00c20b9c46d0876035412140d981fe0d1a043cdbd01b2021a0b3c3ff04ea1f7c68140f9800e03e2067c007019d00e60038038816b001c05a4163800e07620afc00703dd04ce003813282b3001c0da4155800e0a820a8c00707dd053e0038386808b001c022414d800e082a046c0070119052600384e6828f001c2fa4143800e192a09ec0070ff904e600389ac826f001c1964131800e2602097c0070b2504b60038550824f001c2b5412591ce102476a8754824736f46e88427019504861038b64823f277c4ec810e823b24fc36a835100a9045e3c287c512a2185208ac91712420652089c91912460652085c08b02130af41ab84cb00a9041e4ec82a4820b186405d4101817e029207dcd870236340a07cc09d002a129204ecb27129a2bf40ba808d0332079c44c897b013903be08e87850c4d02ee7b28b6d057a0b7405d805481d73ba446a8734819f2c2401c4099818607da039cee905e501961f4877903ed01464ef89dd0bc900ee1ca803b16d90056003818702fe05542e48e851d32017c6de823719da112c13a8b6716ca1dac68181b70f7a2dc40048dfb126a220401c8b0916da146c0cb83b112ae) (ReplayFast.packedGroup 6 0x46c0908123029636f415883ff084e374439282e10606138c74286fb16ce025409785bb1dd2124c7898f6304c60bb46fd8158801f0144152400d83be2dbc0008b6d000a1edc109400585822d9c40b8b7110320d3c2db878312aa1adc0208525059e22640a082a5049e10b4028807f00fa0d2c25a8265018200ca000c95500022764152400196ce0b044aa8b71001a0dac02f800f000a01040008b6f059e1474127807b0e16005c01380a90d6e01141a5804f0c6203b407b80fd04cd003e160800d008200045b7895516e20dac127807b00590016160800d00822554167807d16ce014415240018582017c6de80071b0e0ac44aa8b71001a0dac0df87bd059e3c4c005842702ba3b540028dd10e4a0b84181800f0002105432d86731d0a3d945b38121054e010437d8123018601942f0801100fa0144152401185823a1476a8ac902da0b3c28e8f130e16005c458860b002237ec07981450486186405d8755002615843ec81430b763ba408b8ef1031e155c1af803e80270b0428e848108fe1134055813b02a5003e160805f001a00144aa800f118e211c03e81270b7604f47748131160a051c7b280071b0e36f400582b116e20dac0df87bd084e374439282e1060605b476a815d0106147478982a5049e27644eb8e8509d21bec38580a3002214646fd864716ce048435280bf104e05641be8f78801f0b0402f800d02ba001c564895516e20dac1678819102e0ec444c870f125e084446b865d16ce093c02185e500f601f4385801709e2028c3f883fc800b0b0402f800d1daa05742138dbd000e361c158895516e20dac0df87bd059e3c4c50c8a29144e3d9449782a5049e3a14020819b00f6001440c83b11ba20e14108872516ce048402282e10bca048c08f802d0df601f47bc8013002e0294455805d124d00161608b7112aa0034497824f008201ec50c844f00be057428e81310b4a1cdc423874500fa005c07080ab007a2d9c00981d116da00142398471001e0b04137848c801f0b040028dbd1a061f7c13a8f130ed62db476a831f1d0a066c7b28ee90afe13940878e9903221afc676802d012607046b988b7016202bc3de82df061a37ec0238669025605846c383e900de00ac00f400d85820054742819b16e2017c0068b6f00763b5421383b51ef63d940038b690c16340c09480670df600bc160805f000e2da430584271a06019c5b8800d16de00ec00a801b1d0a3b544aa8d87003200d401b804b010a01c474c875d121606b42c489c3005226bc44e8561001d00d616080151d0a066c003805f1a0604a437d8ed516d2182c213806701860194006803b04863c4c071402f80d63c4c052401985820054742819b000e017c68181290df63b545b4860b16ce1dac213806701860194006803b1eca1e146b98dbd1b0e0b4c161840508ca37ec40c8dd10096051412182f901ba0784177811119d900564ec8955054900365b382c1001a2dc400a835f0c7a0e8c00c88e505822dc400a835f001a18f41d1825900330b045b8851b0032143200ac2c1000e014c3b38b690022255401a85b71ef2017c6de8d87056235cc30587bd1bf624d4017804b08761bfc19c8e99122210dc1a3876b084e374468180111bf63c4c00a836b070a00e2029c2c1000e2da40088955006a16dc7bc805f1b7a361c1588d730c161ef46fd8935005e012c21d86ff06723a644888437068e1dac56484271ba2340c789801506d60e9401ccced037a04ca01ac00d16d200d40468297002a226201ac2c100be001c5648b69022e36f43c28d73002200bc6c382b10f7a37ec49a8955009610ec21b8e99122201b401a856100c61a742bf8b03160a025434b83c50072276436788e511a21b5c3f7893c8073017c6de80071b0e0ac46b98b690f7a00446fd8935005e012c21d86ff06723a644888437068e00ec7b282f91d0a015c05d8f13024900365b48785002200344778076801b2da43c2895f001a0ec201ac05f000e2b245b481171b7a361c1588d730f7a00446fd8935005e2554025843b0dfe0ce474c8911086e0d1c04a803b1eca04c401c80530582255409888170072226402f800716d21e140088dbd1b0e0ac46b9860b0f7a37ec49a802f009610ec37f83391d32244421b8347012a1dac56484271ba200ec7b281ed1126114432e80771d0a340c6768ee900de100401a81bd05f209b4205857f1de2015c16b80ba80a70ec40af800d082a01b401a825d04c63a1417c809f0afe015c05d8f13024900ee0038b690f0a255401d8147019e04bc00883f11432053c59185bb0cb62b2444c828107622d9c32e80770d2e0f143ed87e1106e19143f784d511a100ee01d89d912aa0a9201dc0530075015e789861880a73b54742805f084e36f40038d87056235cc13c8b690c161a1c3de8dd10e4a0b845b88f130c3201ac74c88810b86031406a875d0486014c6fd808680473c4c30c824301d60314011890a80773dec0038d8700be36f400582b11ae609e45b4860b0d0e1ef42138dd10e4a0b841818b711daa00ec08e805712aa041c0294057805e012c19c843b01aa0194188824300d607c201dc95500762764152403b80762dbc0298ed500be36f45b480070f0a35cc0178d87009607c47428e991e26063c0458ee911ce1edc0c981ad16ce084c4af857080a70b044aa81d116e2146c5b78441116e))) (q (ReplayFast.packedGroup 5 0xe2c0738e85010201fc004829b054e0d0c10686fb07f6075c001819d132a02cc3d48dfb02010036160895503a21dac0038d8700be36f400582b107fe109c6e8800500022db40a4801119da06fc39282e1060605442dd8215029a051c7bd8b6f16123b540078f6316e22da400683610f0a0ce42028f13125e0a9474289d713b6071c0b580650bc2004c059813f06ea02f4024820d02aa00540118185006218ea00acf1316d21e140a8801d0042064c02c86d100aa111c44d8619004603ac0898115016a2c9446d401380022db44aa892f1d0a3c4c0038b690c1635cc02f8dbd1ec6361c6fd804b01420514681817305de1864085401192aa0daa007c95500022db400281510b76051c5b7878316cd00366de80070189001640c881711320a64160800f1d0a2044002800716d2182c5b3876b084e340c0338d731ba236f46c38011023210c40068cec80230044676800d902e00341bf836a80230b040028b690002001c40c8817113200341bf8811084e361c6de82b107fe37446b982790e4e1c94170860b16ce1dac6818067001e3a140e3814b06060ce42188411068e004477483b116da206436f88171ec63c4c2de85e10c3204240c7891d114a199a008c06d031a01ca006c2c11022109c0038d871b7a0ac41ff8dd1000a2da46b982790e4e1c94170860b16ce1dac6818067001e3a140e3814b06060ce43c28817103200047b18b6d001a3a6444c825709621d746768431086e0d1c00882f90026206440b88990531004e7748f130c32063c0844011853201b2006c2c11022109c0038d871b7a0ac41ff8dd1000a2da46b982790e4e1c94170860b16ce1dac6818067001e3a140e38785102e20641e1889904ae12c46768431023203fc006829900d9003640c881711320a641608811084e001c6c38dbd05620ffc6e8800516d235cc13c87270e4a0b843058b670ed6340c033800f1d0a071c0a5830306720f0c40c88171132095c6768431023203640008f6305f219743c284b116e20d7c5b68ee908523b544aa800d12163bc4009853d0f06004477f840f00e9004e5b78ac900221644248400f800a2da40f6800e80233d8c5b6896d02123c4c2ab400f80022db41d888a310321b7c40b837f087a00145b4870916da2acc58489d90346056c47c820e801b16dc3fb8b6e80130b04292895500fe0c540124005858225540208b67059e3b5400781df0582003440880071b0e052c6de82b107fe109c6e88d0302361c94170830300022db42718e850df604dc774849316e214947898f63024200140918f79002208b40ac8dfb00120e9a008c00116da003409b80051ef220440038d871a06) (q (ReplayFast.packedGroup 3 0x25540e8840516ce00242f284e31d0a066c2138d871b7a0ac41ff8dd1037e1c9417086fb00fa01fc0a885bb028e3dec5b78ed512be08440078f6316e23c4c3db82a5139204844ed842d0502032c06f810304ba02940c08369009a031a005c2c100022db4001879311de235c021895503a200142028b6700121794271807d028e2dbc1088b7116d202e4292834b040a1edc4e4838b019203441ec400992aa23bc3d0400396ce0b040038d8700be36f400582b107fe109c6e8800500022db40a48011037e1c941708303042a051c7bd8b6f12aa05445848ed5001e3d8c5b881d1001a3c4c16786b700821494497834b0bca) (ReplayFast.packedGroup 1 0x5b882c100020ad45b34001858200140018007001614640008b6d00be1e4c47788d70086))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4080400082080000040800044000000000000000490200000a4000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4080400082080000040800044000000000000000490200000a4000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4080400082080000040800044000000000000000490200000a4000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [50, 53, 55, 77, 84, 87, 90, 154, 158, 175, 182, 207, 213, 219, 234, 243, 250] 0x4080400082080000040800044000000000000000490200000a4000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 77 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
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
