import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b235c6a899)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xee0e41b833) (leaf 0x1da394568a5)) (leaf 0x15e2b45582b))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1922a444809) (leaf 0x148689288))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x12789e)) (leaf 0x1161bf)))) (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x1ce38c63867)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xca15422843) (leaf 0xc658523e)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x12f82e)) (leaf 0x1a233c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ce394718c3)) (.fork (leaf 0x1da1b435865) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xb5d64234)) (leaf 0x17e2bc5388f))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3f43f87e0fb1e43a86d07a)) (.fork (leaf 0x16228448889) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xeedd63aa)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1021e43b859) (leaf 0x13be704de))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xd55a3246)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xde1ac1782b)) (.fork (leaf 0x1c62cc51883) (leaf 0x153876))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x10960b414)) (leaf 0x1b235462895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 59] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(pinD h 14 1 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 1 5 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 125 [126, 127, 121, 117, 109, 61] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(prev h 17 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 10 5 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(prev h 25 4 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1b23544c859)) (.fork (leaf 0xda1ac2582b) (leaf 0x1378be))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1b235c6a8d3)) (leaf 0x1da2f45682d))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x19a2744680d) (leaf 0x14685c))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xe7dc8250)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e23a4738c9)) (.fork (leaf 0xf21dc39857) (leaf 0x13766727e))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xcdd94242)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xbe15c0f817)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x102dfe3fa)) (leaf 0x1a233c66851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1d239452865)) (.fork (leaf 0x1de1bc3582f) (leaf 0x12964b276))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x11d88a)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x85)) (.fork (leaf 0x1aa2d44e895) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x12d8aa)) (leaf 0x19a32c6288d)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1ee3d479873)) (.fork (leaf 0x2022043f879) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xdc5b124a)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xda1ac32863)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x10e615428)) (leaf 0x1b235c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 15 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 23 5 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(prev h 26 7 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1b235c4c859)) (.fork (leaf 0x1d21a433829) (leaf 0x1368bc))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1f63cc5d8b3)) (leaf 0x10f1ab))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x15a2744688b) (leaf 0x1458da))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x128820)) (leaf 0x1c632c61883)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xf21d432855) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xae12423843) (leaf 0xc9d8c240)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x15222414809)) (.fork (leaf 0x1ba2744d895) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xffdf83ee)) (leaf 0x3b86f0d019e3284704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1ce38c51863)) (.fork (leaf 0xfe1bc35867) (leaf 0x125643484))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xb9d6c236)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x2023fc778bf)) (.fork (leaf 0x13a2644a893) (leaf 0x14a864))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x12c828)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1de39c678af)) (.fork (leaf 0x1021f43a85d) (leaf 0x142854))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xd8daa248)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xee19c2b847)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15587a))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x10c611266)) (leaf 0x3d06e0d81aa34862094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(bitC h 20 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 7 3 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(prev h 22 6 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 2 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 11 5 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 26 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x11de34270))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xb1d5c2b6)) (leaf 0x17e2c4578a7))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x11518f) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xeb5cf252)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1d239464869)) (.fork (leaf 0xee1cc2b837) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xd212423809) (leaf 0xd1d9c244)) (leaf 0x1f62fc5e8bb))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0xda19416825)) (.fork (leaf 0x1822844e821) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x105e04262)) (leaf 0x1e6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1e61dc39863) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xc2d7e23c)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x6a054)) (.fork (leaf 0x1722644b889) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xfadee25c)) (leaf 0x19a3144684d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ee3cc59873)) (.fork (leaf 0x14624c41803) (leaf 0x145683504))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xdf5b724c)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1722a452889) (leaf 0x2b7))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x11161b268)) (leaf 0x1ae34c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 0 4 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 16 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 9 5 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(inc h 5 3 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 21 3 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(inc h 13 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 27 6 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1f23646b8c9)) (.fork (leaf 0xd219c32829) (leaf 0x114e22442))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x17a2ec568ab)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x15623c45883) (leaf 0x14968b288))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xe35bf24e)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xfa1d439855) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xc7d8830e)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x14620c11803)) (.fork (leaf 0x1422744d895) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x10aa13) (leaf 0xfedf63ea)) (leaf 0x1be33c6584f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1e6394718a3)) (.fork (leaf 0xe21bc35867) (leaf 0x13a844))) (.fork (.fork (leaf 0x10213d) (leaf 0xb7d68236)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x12e25449883) (leaf 0x159eac292))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xf0dda256)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1021e43a839) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x124818)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xee1cc1b833)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x154878))) (.fork (.fork (leaf 0xea1a432845) (leaf 0x10a60d418)) (leaf 0x3d06c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 14 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 22 4 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(inc h 2 2 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 18 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(prev h 25 6 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ba3546689d)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ea3cc728e3)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ea3945a875)) (.fork (leaf 0x19e2bc4788b) (leaf 0x15069928c))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xe95cb252)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1d239c64869)) (.fork (leaf 0xfe1dc39857) (leaf 0x13866927e))) (.fork (.fork (leaf 0x105147) (leaf 0x122814)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xba16c0e81b)) (.fork (leaf 0x1422744c821) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x103e003fe)) (leaf 0x1a233448851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1021c437869) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x10ca17) (leaf 0xc0d7a2f2)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x5702e)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x10615d) (leaf 0xf8dea25a)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1f63dc798e3)) (.fork (leaf 0x20220438841) (leaf 0x144681286))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xdd5b324a)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x2023c440871)) (.fork (leaf 0x1622a453889) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0x110619268)) (leaf 0x1be35c69897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 16 3 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 23 7 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(inc h 20 6 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 12 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(inc h 27 4 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1d21a432849) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1be35c678c7)) (leaf 0x1da2b45582d))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x19a2744888d) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xe65c5388)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1f23a4738e5)) (.fork (leaf 0x2e83d03e0780ea1c82a034) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xcbd9031e)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14f86e))) (.fork (.fork (leaf 0xce19431823) (leaf 0x101dfc260)) (leaf 0x1a233c668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1da3a4728a5)) (.fork (leaf 0xfe1bc3584f) (leaf 0x13b846))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xbcd722e2)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x2023e460881)) (.fork (leaf 0x1aa2d44a893) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xf4de2258)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x2023c4778d1)) (.fork (leaf 0x1021f42e83d) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x12589a)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1a233c2884f)) (.fork (leaf 0x16a2b452825) (leaf 0x185703604))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x10d613424)) (leaf 0x1ee37c6c8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 15 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 58 [57, 60, 62, 42, 26, 122] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 7 7 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 23 3 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 3 5 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 19 5 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 26 5 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1181df)) (.fork (leaf 0xe21b43582d) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x11a804)) (leaf 0x17e2c45782f))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x2023e46c8b9)) (.fork (leaf 0x16224447889) (leaf 0x148860))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xed5d3254)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xee19c2b837) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x123816)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0xee19c1b827)) (.fork (leaf 0x1c629451883) (leaf 0x152874))) (.fork (.fork (leaf 0xd219431845) (leaf 0x107607262)) (leaf 0x1b2354698c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1d239c718a7)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xc4581300)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x2102202402803004)) (.fork (leaf 0x1b22644a889) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xfbdf03de)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1f63cc59873)) (.fork (leaf 0x15224444809) (leaf 0x146685508))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xe05b924c)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ba3544e895)) (.fork (leaf 0x1d22e454889) (leaf 0x2bf))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x13583a)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 17 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 24 7 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 5 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(prev h 21 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 28 0 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1c23646b899)) (.fork (leaf 0xf21a433865) (leaf 0x114621440))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1de39c578a7)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x13623445883) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xe2dbe24e)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ee39c638a7)) (.fork (leaf 0xf21d439855) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xc758723e)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x11620c05803)) (.fork (leaf 0x1762744d88b) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xfe5f525e)) (leaf 0x19e32c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ce39471863)) (.fork (leaf 0xda1ac2682d) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xb6d66234)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x110a1f)) (.fork (leaf 0x1a22c448889) (leaf 0x149862))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x12b8a6)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x3d83f0780ed1d43905606c)) (.fork (leaf 0x1021e43a869) (leaf 0x13d673282))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xd5da4346)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1622bc1882f)) (.fork (leaf 0x15a2a4528a3) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x109e0c416)) (leaf 0x3d06e0d81aa3104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 14 4 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 22 3 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 1 7 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 10 6 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(prev h 25 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1c23746689d)) (.fork (leaf 0xde1ac2582b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1ee3cc6b8d3)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x19e2444788b) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x129822)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1f23a4738c9)) (.fork (leaf 0xf21dc33857) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0xced96242)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x4207c0e81b)) (.fork (leaf 0x1822844e899) (leaf 0x1508f0))) (.fork (.fork (leaf 0xe619431823) (leaf 0x1035ff3fc)) (leaf 0x1a233c48851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ea39462865)) (.fork (leaf 0x1de1bc3382f) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xbfd782ee)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x87)) (.fork (leaf 0x1aa2d44a815) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0xf7de825a)) (leaf 0x1da3346588d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1f63d479873)) (.fork (leaf 0x2022043e841) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xdcdb224a)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xde1ac33863)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0x1348b8)) (leaf 0x1ee3646b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 23 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(prev h 4 4 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(inc h 20 4 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 12 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1c23646a899)) (.fork (leaf 0xf21a432829) (leaf 0x11762726c))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1da394668c5)) (leaf 0x15a2ac5282d))) (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x19a2b44688b) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xe5dc4250)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ea1d432855) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xcad8e240)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ba2844e81d) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x130830)) (leaf 0x378680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1ca38c628a5)) (.fork (leaf 0xde1ac3382f) (leaf 0x126645274))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xbbd702de)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x2023fc60881)) (.fork (leaf 0x16a2744a893) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xf3de0258)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1021f43685d) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xda14426845) (leaf 0xd9dac248)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xda1ac2684b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x10ce12422)) (leaf 0x1ee3646b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩⟩,⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 15 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 7 5 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 3 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 19 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 11 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 26 4 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3bc3f8700df1b43584f05e)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xb2d5e2ba)) (leaf 0x17e2c45788f))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x12223c46889) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x12a8a4)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1e23b4728cd)) (.fork (leaf 0xfe1dc33837) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xd259d338)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x7e0dc17827)) (.fork (leaf 0x14e29451883) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x106605262)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1e61cc31833) (leaf 0x13d84a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xc357f2fc)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x73066)) (.fork (leaf 0x1422644a889) (leaf 0x14c868))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xfb5ef3dc)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f63cc71873)) (.fork (leaf 0x18628c41803) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xdfdb824c)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1de33c5788f)) (.fork (leaf 0x1722c454889) (leaf 0x2bb))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x111e1c268)) (leaf 0x1be35c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 111 [112, 109, 107, 127, 79, 47] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 0 6 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 9 6 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 24 5 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 5 4 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(prev h 21 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 13 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 27 7 (by decide))⟩,(up h 107 [111, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1f23646b899)) (.fork (leaf 0xe21a433829) (leaf 0x115623444))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x17a2ec5a8b3)) (leaf 0x1762bc5582b))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xe3dc037e)) (leaf 0x1c631461883)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ea1d439865) (leaf 0x133e604be))) (.fork (.fork (leaf 0x105145) (leaf 0x120810)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x12222408809)) (.fork (leaf 0x1ba2844e89b) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xff5f73ec)) (leaf 0x3b86f0cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1e639c718c3)) (.fork (leaf 0xe21bc3582f) (leaf 0x124e42274))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xb8d6a236)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1a625449883) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xf1ddc256)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xd7da8248)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xea1942a845)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x10ae0e41a)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 14 6 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(pinD h 7 0 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(prev h 22 5 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 2 4 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 18 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(inc h 11 3 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 25 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1fa3746689d)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x138840))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xb0d5a2b2)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1f23dc798e7)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x14785e))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xea5cd252)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1e23a472869)) (.fork (leaf 0xee1cc33857) (leaf 0x140850))) (.fork (.fork (leaf 0xa212423809) (leaf 0xd0d9a244)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1c22844e891) (leaf 0x151872))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x1318b2)) (leaf 0x1e635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1e61dc3a873) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x11e80c)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x5d03a)) (.fork (leaf 0x13225c4a889) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x10c15d) (leaf 0x12e82c)) (leaf 0x1da374668c5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1f63dc79873)) (.fork (leaf 0x14622c41803) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x12681c)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x2023f44087d)) (.fork (leaf 0x1d22a453889) (leaf 0x2b3))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x110e1a268)) (leaf 0x1ae34c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 0 2 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 16 5 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(bitC h 45 0 5 (by decide)),(pinD h 21 0 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 27 5 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1f23646a899)) (.fork (leaf 0xde1b43584b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1ee39c6b8c7)) (leaf 0x15a2944682d))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x19a2b44e88d) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xe6dc638a)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1d239c728a9)) (.fork (leaf 0x108175) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x121892)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x13a2540e815)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xd619431843) (leaf 0x1025fd3f8)) (leaf 0x1e2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ea3a4728a5)) (.fork (leaf 0xde1ac2782f) (leaf 0x128649276))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xbdd742e6)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x20238460881)) (.fork (leaf 0x1aa2744c895) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xf5de4258)) (leaf 0x1ba334658c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1021fc3783f) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xdbdb024a)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1b235c2c857)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1568fc))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x10de14426)) (leaf 0x1be3646b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 15 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 23 4 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(prev h 3 7 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 19 7 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 12 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(prev h 26 6 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xda1ac3284d) (leaf 0x1398c2))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xb4d62234)) (leaf 0x17e2bc5588f))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x16224446889) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xee5d5254)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1da3946686d)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xd613425843) (leaf 0xd45a1246)) (leaf 0x1f62fc5d8ab))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1c629c51883) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x108e0a264)) (leaf 0x1b235469855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13065927a))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x11f80e)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x2402803004003004)) (.fork (leaf 0x1b22844c889) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xfcdf225c)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e634c59873)) (.fork (leaf 0x15226444809) (leaf 0x1448d8))) (.fork (.fork (leaf 0xba15422815) (leaf 0xe0dba24c)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x17a2ec4e89b)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x11361f26a)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 1 3 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 17 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 10 3 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(inc h 25 3 (by decide))⟩,(up h 106 [105, 108, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 21 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1b235c6a859)) (.fork (leaf 0xe21a433865) (leaf 0x11462126a))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ea3945a8a5)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x11e23445883) (leaf 0x148689510))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xe25bd24e)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1de39c53867)) (.fork (leaf 0xf21d439865) (leaf 0x13e84c))) (.fork (.fork (leaf 0xca15424845) (leaf 0xc6d8623e)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762744d893) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x12f8ae)) (leaf 0x1de3446788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ce394718a3)) (.fork (leaf 0xfa1b43582d) (leaf 0x12263d272))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xb6565234)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x10f1fb)) (.fork (leaf 0x1a228448889) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0x12b826)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1da3345686d)) (.fork (leaf 0x1021e43b839) (leaf 0x141852))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xd5da4246)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1622b41882d)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1538f6))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x109e0c264)) (leaf 0x1ba3544a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 14 3 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 1 6 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 10 6 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 25 5 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1c23746a8cd)) (.fork (leaf 0xde1ac3184b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1ea3cc6a8d3)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x19a2b44680d) (leaf 0x1468dc))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xe7dc838e)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e23a473869)) (.fork (leaf 0xf21dc39837) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xce595242)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xee15c1b817)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x150870))) (.fork (.fork (leaf 0xe619431843) (leaf 0x1035ff260)) (leaf 0x1a233c64851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1da39452865)) (.fork (leaf 0xde19c2782f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xbf57723a)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x7)) (.fork (leaf 0x16a2744a815) (leaf 0x14b866))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xf75e725a)) (leaf 0x1da374668cb)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1f63d4798e3)) (.fork (leaf 0x2022043f841) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xdc5b1360)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xea1cc32863)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x15787e))) (.fork (.fork (leaf 0xd219c23827) (leaf 0x134838)) (leaf 0x1ee3646b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 15 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 23 6 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 4 3 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 20 3 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 12 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1d21c434865) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ba354668c5)) (leaf 0x1da2b4558a5))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x19a2744688b) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x1288a0)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xfa1d432855) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xca58d240)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x19222424809)) (.fork (leaf 0x1422744a81d) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1005f93f0)) (leaf 0x3b8680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610f) (leaf 0x1ea394718c5)) (.fork (leaf 0xde1ac3384f) (leaf 0x125e44274))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xba56d236)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1aa2644a893) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x12c8a8)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1de39c6786f)) (.fork (leaf 0x1021f43a83d) (leaf 0x1428d4))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xd95ab248)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xba16c2684b)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1558fa))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x10ce12266)) (leaf 0x1be3646b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 7 4 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 22 7 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 2 (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 2 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 11 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 26 4 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x11e635270))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xb255d2b8)) (leaf 0x1622bc5388f))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x11718f) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x12a824)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1d239454869)) (.fork (leaf 0xfe1dc33857) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xd216424809) (leaf 0xd1d9c336)) (leaf 0x1f62f45d8ab))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x15a29416825)) (.fork (leaf 0x1c22844e821) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x105e04406)) (leaf 0x1e635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1e61dc39833) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xc357f23c)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x72064)) (.fork (leaf 0x1b22644b889) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xfb5ef25c)) (leaf 0x1da3344684d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1f63cc718d3)) (.fork (leaf 0x18624c41803) (leaf 0x145e84286))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xdf5b736c)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1da3345688d)) (.fork (leaf 0x1d22a452889) (leaf 0x2b9))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x11161b434)) (leaf 0x1ee37c6b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 0 5 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 9 5 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 24 4 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 5 4 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 21 4 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(prev h 13 4 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(prev h 27 6 (by decide))⟩,(up h 107 [111, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b235c64859)) (.fork (leaf 0x1d21a433865) (leaf 0x11562326a))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x17e2ec578ab)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x19623c45883) (leaf 0x14968b514))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xe3dc024e)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xea1cc32855) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x102145) (leaf 0xc8589310)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x18620c21803)) (.fork (leaf 0x1422744d88d) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xff5f725e)) (leaf 0x1de33c6588f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1e639471863)) (.fork (leaf 0xe21bc3584f) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x10813d) (leaf 0xb8569236)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x13625449883) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xf15db256)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1e23bc678af)) (.fork (leaf 0x1021e42c839) (leaf 0x13e675282))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x124898)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x20230440841)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x10ae0e264)) (leaf 0x3d06e0d81aa3484a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 14 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 22 5 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(inc h 2 3 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 18 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 25 7 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ba3546685d)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ee3cc738e3)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ea3545a875)) (.fork (leaf 0x19e2bc4780f) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xe9dcc252)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1d239c54869)) (.fork (leaf 0xfe1dc39837) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x107147) (leaf 0x122894)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1822844e891) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x131832)) (leaf 0x1ae354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xc157b2f4)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x5b036)) (.fork (leaf 0x117197) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x10915d) (leaf 0xf95eb25a)) (leaf 0x1da3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1f63dc798d3)) (.fork (leaf 0x12622c41803) (leaf 0x144e82286))) (.fork (.fork (leaf 0xc214427811) (leaf 0xdd5b3364)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x2023e440879)) (.fork (leaf 0x1722a453889) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x110619430)) (leaf 0x1be35c69857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 16 4 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(filled h 26 (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(bitC h 45 0 4 (by decide)),(inc h 20 7 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 12 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(prev h 27 4 (by decide))⟩,(up h 107 [105, 111, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1b235464859)) (.fork (leaf 0x1d21a432829) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1de39c678c7)) (leaf 0x1da2c4568a5))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x19a2b44888d) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xe6dc6250)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d239c728c9)) (.fork (leaf 0x102175) (leaf 0x13666527e))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x121812)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0xba1540e815)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1025fd260)) (leaf 0x1c2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1da3a472865)) (.fork (leaf 0xfe1bc3582f) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xbd5732e4)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x2023c460881)) (.fork (leaf 0x16a2744c895) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xf55e3258)) (leaf 0x19e3346584b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x2023c4768e9)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xdb5af24a)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1b23542c855)) (.fork (leaf 0x1ca2d452825) (leaf 0x15687c))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x10de14266)) (leaf 0x1be3646b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 15 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 23 4 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(prev h 3 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 19 6 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 12 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 26 6 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x2023846c8a1)) (.fork (leaf 0xfa1b435865) (leaf 0x139842))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xb4561234)) (leaf 0x15e2ac5388f))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x14224446889) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xeddd4254)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1da394668ad)) (.fork (leaf 0x1ee1dc33857) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xb613425843) (leaf 0x123896)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x620bc1682b)) (.fork (leaf 0x15629c51883) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x132834)) (leaf 0x1b235469895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1d239c71867)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xc4d82302)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x610a212422843084)) (.fork (leaf 0x1722844c889) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xfc5f13e0)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e638c69873)) (.fork (leaf 0x19224444809) (leaf 0x144858))) (.fork (.fork (leaf 0xea1742a845) (leaf 0xe05b9370)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ea3545a895)) (.fork (leaf 0x15e2b4558a3) (leaf 0x63e))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x1358ba)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 1 2 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 17 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 5 7 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(prev h 21 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(finish h)⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1c23646b859)) (.fork (leaf 0xd219c32849) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1622bc568ab)) (leaf 0x1762b45582b))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x19623445883) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xe2dbe37a)) (leaf 0x2023045c8a1)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1ee39c63867)) (.fork (leaf 0xfa1d439865) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0xc758730c)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x12620c09803)) (.fork (leaf 0x1762744d81b) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xfedf625e)) (leaf 0x19e32c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1e6394718c3)) (.fork (leaf 0xfa1b43282d) (leaf 0x12363f272))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x11b806)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x2023f47d8ed)) (.fork (leaf 0x340580a012223846010) (leaf 0x1498e2))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xf05d9256)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1181ed)) (.fork (leaf 0x1021e43a859) (leaf 0x13de74282))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xd65a5348)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x7e0ec1b833)) (.fork (leaf 0x16a2a4528a3) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x10a60d264)) (leaf 0x3d06e0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 14 4 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 22 4 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 18 3 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 10 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(inc h 25 6 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xd618c2582b) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1d239c728e3)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x19e2bc4888f) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x1298a2)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1f23a473869)) (.fork (leaf 0xf21dc2b837) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x101147) (leaf 0xcf597242)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1c22844e899) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x103e00260)) (leaf 0x1a233464851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ca31452865)) (.fork (leaf 0x108a0f) (leaf 0x13c848))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xc05792f0)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x5602c)) (.fork (leaf 0x1ae2644b893) (leaf 0x160eba296))) (.fork (.fork (leaf 0x10215d) (leaf 0xf85e925a)) (leaf 0x1a23346288d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1ea3cc71873)) (.fork (leaf 0x2022043c841) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xdcdb2362)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xee1cc33863)) (.fork (leaf 0x15229c52889) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x10fe18268)) (leaf 0x1b235c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 23 7 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(bitC h 45 0 0 (by decide)),(inc h 20 5 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 12 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 27 3 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1c23646a859)) (.fork (leaf 0x1d21e434865) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ea3946a8c5)) (leaf 0x1da2b45588d))) (.fork (.fork (.fork (leaf 0x102121) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x15a2744888d) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xe65c5250)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1e23a4738e5)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x13f84e))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xcb58f240)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1308b0)) (leaf 0x3b86f0d019e3286304e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1de1bc35867) (leaf 0x126e46274))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xbc5712e0)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x2023f460881)) (.fork (leaf 0x1aa2744a893) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xf45e1258)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1de33c5786f)) (.fork (leaf 0x1021f43683d) (leaf 0x14167b284))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x12581a)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xde1ac2784b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x10d613266)) (leaf 0x1b235c69857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 86 [85, 70, 118] (by decide))⟩⟩,⟨⟨⟨(bitC h 15 0 0 (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 15 4 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 7 6 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 3 4 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 19 4 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 26 5 (by decide))⟩,(up h 107 [108, 105, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x116a2b)) (.fork (leaf 0xe21b435865) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xb355f2bc)) (leaf 0x1de2fc588af))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x14224447889) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xecdd2254)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1e23b4668ad)) (.fork (leaf 0xfe1dc2b837) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xd2d9e33a)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0xde19c17827)) (.fork (leaf 0x15629451883) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xea1a432863) (leaf 0x106e06262)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1d239c718c7)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xc3d802fe)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x79072)) (.fork (leaf 0x1722644a889) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xfbdf025c)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f63cc69873)) (.fork (leaf 0x13224444809) (leaf 0x146685286))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xdfdb836e)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x17a2d44e895)) (.fork (leaf 0x1d22c454889) (leaf 0x2bd))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x111e1c436)) (leaf 0x1ee35c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(prev h 0 7 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 17 3 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 9 7 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(prev h 5 5 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 21 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(prev h 13 5 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 27 7 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1f23646b859)) (.fork (leaf 0x1d21a433849) (leaf 0x13683c))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ea3cc5a8b3)) (leaf 0x3543a8570ac1562884502a))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x13a2444688b) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xe45c124e)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1ea1d439855) (leaf 0x13466127c))) (.fork (.fork (leaf 0x107145) (leaf 0x120890)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1322240c809)) (.fork (leaf 0x13a26c4a88d) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xffdf825e)) (leaf 0x3b86f0d019e3184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1e639c718a3)) (.fork (leaf 0xe21bc3382f) (leaf 0x125643274))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xb956b236)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xf25dd256)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1fe3bc738af)) (.fork (leaf 0x102a03) (leaf 0x13f677282))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xd85a9248)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xbe15c27847)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1338b6)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(low h 85 [86, 87, 81, 69, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 14 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(pinD h 7 1 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 22 6 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 2 5 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 18 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 11 4 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ba3344e85d)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x1388c0))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xb155b2b4)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1f23dc798d7)) (.fork (leaf 0x11018f) (leaf 0x1478de))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xeadce252)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1f23a472869)) (.fork (leaf 0xee1cc33837) (leaf 0x1408d0))) (.fork (.fork (leaf 0xb212423809) (leaf 0xd159b244)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1422741081d)) (.fork (leaf 0x14227448821) (leaf 0x1518f2))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x105603262)) (leaf 0x1ae35469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1e61d439833) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x11e88c)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x6704e)) (.fork (leaf 0x1422644b889) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x12e8ac)) (leaf 0x1da3346284d)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ee3cc69873)) (.fork (leaf 0x18622c41803) (leaf 0x145683286))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xdedb624c)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x2023fc4087f)) (.fork (leaf 0x1622a452889) (leaf 0x2b5))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x110e1a432)) (leaf 0x1ee35c69857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 0 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 16 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 24 3 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 13 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(prev h 27 5 (by decide))⟩,(up h 107 [105, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1f23646a859)) (.fork (leaf 0xda1ac3184b) (leaf 0x13783e))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1a233c668cb)) (leaf 0x1da2b45282d))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x15a2744680d) (leaf 0x14d693524))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xe75c738c)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1d239c72869)) (.fork (leaf 0xf21dc39867) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xcd593242)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xd619431823) (leaf 0x102dfe260)) (leaf 0x1a233c66891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1d2394628a5)) (.fork (leaf 0x1de1bc3584f) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x11d80a)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x12d82a)) (leaf 0x1da334658c5)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14267d284))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xdbdb035e)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x20238440861)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xde1a433827) (leaf 0x10e615266)) (leaf 0x1b235c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 15 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 8 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 23 5 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 12 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 26 7 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1e639c728e3)) (.fork (leaf 0xda1ac3282d) (leaf 0x12163b272))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xb5563234)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1a224446889) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xee5d53a8)) (leaf 0x1ce33c63847)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1da3945686d)) (.fork (leaf 0x106a0b) (leaf 0x13be70280))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xd4da2246)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xda1ac1682b)) (.fork (leaf 0x1c62ac51883) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x10960b264)) (leaf 0x1ba3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xca13422843) (leaf 0x11f88e)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x640a813024043084)) (.fork (leaf 0x1b22e44c889) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xfcdf23e2)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x19226444809) (leaf 0x147e88288))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xe0dba372)) (leaf 0x37c3f8600bf16c2b84f03e))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x17a2d4568a5)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x113e2026a)) (leaf 0x1f23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 1 4 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 17 6 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 10 4 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 25 4 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 21 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(prev h 13 7 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 28 4 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8b6116896c89a70fec4e883fc89a31d5c38d8776899b25bc13e84950e621e52034c973079e0f5c034840704f10b0e4b4814b08aa06ea15ec2c30579132e4b3851b0cb618b2264c2910d0a172c2e144c792d2178c32444c586520c9413c44c38f361e7434a869d122624344c186a309831a8424a44b38f22286c3ca44ab909a213c13b44958f3e1e6413e448f92da07ec0c2822c891324d44bb4485872a120223ec3a708d312bc23b44598ffa1162230c25d0f961166400827c857b0af413a444f8bc6213c2e1444b92d2194c502864c885f03f407f8278884b25ac258809304051086495891908f9107e2588476883b1eac3d78276882b25ac10689b9041110461d08972881f1e4c4b7425d8f8e09743e544019bd637ea16fc2df188d0fde16f8c4487d70b7c62143e785be310209dc13b16b90f8e09d8b5a87b304ec5ac43cb82762d5a1e3c13b16a9053e0a78b4e878b053c5a643c1829e2d2a1dfc14f16910ef60a78b4685670acc59843bb85662cba1dcc2b316590ede1598b2a87630acc59443af80162c821d6c30b15a50e461858ad0871f0c2c567438d86162b321c5c13915610c061808aa086e30c0454f4307860e2a4a186c30715210b5e541830d05ae29d21b5c30d14e10d9e4b2852c854b258c152404f92c6013a1b1c9190ac21a7a1a6c975126a1cf4444433f812a0cf61c180f086670ae4219432d86f60d12189c9690ca627d4328431192d2114c22f89750613178432842fd8cae174431542f798b2316c150c73f054225ba16fcc3b000230f216acb330bb22cd20ddc1bb12d10086078802101ed0b2e554856315550ace5928291164d053e5a18b45029b05342f2896b029e25d20a6c969029a25aa158cb3313662cd20bfcb5f16c205ce0b9817f12ce18044b4413b96a20a645a940c38b0e030c4b640ef96262c444d78aec8017002c5808b0e80170c44077830b15aa0b845638309156e0c04553813b05660b2c16a82df0562002c6fc8df7146d002e0058a4485630ac452942df85ee297216ac2df14d50b2e16a8a7a85670acc545413b85fa2a62077c30b05c204e4180830715d22bac56b8ad915a62b0c5628ab915662a8454980ef05ae0b2c5398a7514de298c09d8a6081df2a0c0778a7c86230c2c170813915fa2bfc576830f15ca2b4c5628ab115522674555430f95da2b5c4d58ad8861b0c3452f828514c10c361658a6286172b241498aca85c304e41848ab482730c2c18682e105ae0b2c5428a8714fe29cc53a8a6f14c604e4530430d860e2a52185c30115450c26184830705fa2a5a184c30115490c1e5468003151d0c0654d828715390bf615982e115110ace16a82b314f10b5616f82d514d10b7e17b82df14b50bde17b82fd1bee37d451a42fd8016290a17bc2b114a10b8615982d714ed0ace16a82b314cd0b5616f82d514b10b7e16f82e11bea37cc51942e18016290216fc2b1149d0b5e15982cb14c90ace16a82b314ad0b5616a82d71be637c451842d7801628fa16ac2b114990b2e1598a5505960b546f78ded14590b560058a3a85970ac452442b385660b2c6f88def145d0b2e0058a3c8567292c158c963148d002e4af8a38801300244f7800a855f00244f6800a855b00244f5800a855700244f4800a853700244ef800a800f00244e5800a800b00144c98006853300144c88006852700144c78006800700144c68006800300044c58002852300044c48002850f00044c38002850b00044c2800284fb25944b0897e84f3258c4af897c84ef25844b2897a84eb257c4b1897884e3251c005426f91b6002a136c83b001509ae3a7800684bb1d2c003424b8e22000a112c70d0005088e3858002843f1c1400542198bf2001a10ac5f7000d08462fa8006840b17cc00341db8be2001a0ecc5ef000d07562f6800683a717ac00341c78bd2001a0e0c5c1000506fe2de8002835716ec001419f8b72000a0cec5b7000506662da8002832f15fc00341958afa001a0c9c57b000d06462bc8006831f15dc00341798aea001a0b7c573000d057e2b8800682bb15b4003415b8a8a001a0acc543000d055e2a0800682ab14fc00341538a76001a0a8c537000d051e29a8006827b1424001413b8a0a000a09cc503000504de0038501000904d600384ff000904b600384fd000904a600384fb0009049e00384f90009048e00384f70009048600184f50001047e00184f30001047600184f10001046e00184ef0001046600184ed000103b600184eb0001038600484e90015035600484e7001502f600484e5001502c600484e3001502ae26e8008814f136400440a589a20022051c4cb001102862648008813f1314004409d8982002204dc469001102661c88008810f0e34004408587160022041c2b3000901ee157800480e30ab4002406f84f20002036c275000101ae137800880d3056c002406782a60012032c1230001018e090800080c3046c000405f814e001202ec0a50009016e051800480b302840024057813e0012021c09d000900f604d8004806f0264002402f80e20002016c063000900a60308004804f017c002402580ba0012011c05b0009008602c8004803f015c002401d8052000200dc02300010066002801f000d005e002801d000d0056002801b000d004e0028019000d004600080170005003e000801300050036000800f0005) (ReplayFast.packedGroup 6 0x1b5636a896c8b030a4c2c0427b800209ea2b4c09712ca15a22a3c0030a8d12ce259896e8daf1e5c4b746d38f2a25ba364c79112dd0f3e1e789728d8b0a4409246bb850e01ca015c28500550f5e1eb8972879b0f344b943d387a625ca1e8c3d112e50f561ea897287ff0ffc4ba43fd87fa25d21fdc3fb12e911ae155846a837b06f44b441a98352259a0d1c1a312cd06960d28966834f069c4b345c38522170a103c20712d50826104896a84e7001c139420b841625aa314c62912cd18ae31589668c4b18944b346b7855e2522171c2e312dd0b7616e896e8d5f240c4bb46ab920e25da004c00912a51a9e47f89768d471b6c4b6467b921225da33cc90512ed19de480897688f311e44bb4233846625b211ac23512d9148e143854e89bf1b744b643b98dae25b21c7c6d312d900e600484de8037006c00f8038806b00d42918966860f0ee41c78b1b01de2c745808b0515e20c1c56b80c315b10e3e580838e8ceb095c11b42cf92da1b5450586d8834306844b342c7858e0b3c13a413b92ea12e44ba814b027519ce05f80bb04e90d8637485610b390d261b083488ce3098402280f08cbf2e5432f8b968c970e7c13a46498012137a286c2850eb214a42864647902a20744c146278c4e2a021c7c38f161112362468dbe8c8712346de42cb85962ab2300c601157918f64b5809504c2185231dc64b12d10b9e65682e7195d18e621f8457072610c231bccfb100633f231ac02104f118ce33681eb04fa18c600282788c5f30840bf8c1e8be32fcc5e78bd68b9b32b43d08cae8b13205c4c14469868a26a41a7445f8dce1b5222bc45f12de234c22b8974875f052c1fe438b892a17c413e41c3838625a2187c913121a260a185c34b13a60d12176c43113aa10a2170c7ff0ff6260a159c7ad056311a44bb426792d6025425c861484bf11740b3843482ff05fc13386fd12d105fe12f896c829f07f40fd82748277118c2e64139850a1432037c06500de09d207dc0f5134203ea075ccad05da32ba005c2b10c5e04ec0a7830116820acc1c5817f001604e4170830b16422c8c18780eb15b22c4c2c48aaa81d72ac456283af15ae2c440758ab8875f2b4c5608ad115ce2be45808b0a82ff05fc57083af01de2bd21c5c3af01de0e2c57c8b0d00162c8a317c17716d50ac65bf8b7d0c5e2db41588b6e8c5f0c0459e83c507c60eee0bb8b6886030eec317838f161a0c041c58afa8c5f2c7c1c78b0116110e3e1808af715ea0c3c183c2d715b90c0616b817f15c50b5e1c7862f0c620c04183862705ad18c61658aae8c5f180455f462794fa012c53f4623985a001c617461998ce0014634461798ea185c63a82cd18ed185e4b7875b18ed181e69783871a5915d64b98d8f08823642246c5751b7612346dc45758aea25da1d6cddb055e37721c8cde3001237921c5c17f15ce0eb430082e1158505fe1c8817f05960e2a0bfc601158105de5af817716be05fc4b6860716c105de4b3817716c10bde62d82f712ea0a8c62c4615840625aa034c973072601a2300cab9012e2aea2fdcb11162616bc2d4827c8bf3329c65d8cbd195a32bc65089d9192d00e6290895f007117de14982788beb0a5c163827a8be7178432745f18e421dfa15dc001057609fc13d45ef9152224a209cd75082635da2f4c55f104217a22f6c7b30aae153a2f5c9190d2d056e4b4864d0bb6056c13e45e98f8a288c3e645e78bae1a8c27045e583da26022edc9690b1a071c32645d78d4e1aac24a45d599f633f440f45d392ee23fc5118906841b08344b5433388a60cca246c48d12e511ee23d89768b9f0c5403d831a8b9b0a7c1fa45c98c4e259a0b9c1730c0e25b22e0c44502da10aa2dfc149040501364b4896f0f1a2214325404b809a012c4b445bd92e610fc1ce83ce8b77101c204827888870ed41d98274887310e422189808b731e9c3d4827c8b6f122c1cd84808b6b169c4c145919036208413e458f826213722c6c64912d1162e4b9840902620f4a2bfc43113ae10aa295c973081204c41ea43f992ea0a5420383ff136e0fe2026c04d0a5625ba208c411085508765f1821d17c915f62d885b3130515ee2ab8598858724d44ba82c312d515e625588888aef370425e8dc28aeb36e46dd891a8ae71bbc36a457192ea1ccc27e856f914222944c1456d89ca23fa2a6c4950ef1152e5cd8bb08a9325b42fe86dc8a8b1cf446884d68a030e5428045438326063c2cb422f845e25b22a0c4171301139e4468a1b112106ae0d584e68a7f10a44f0842c86231174188453d9b460aac6d2453b938e08ba29cc39b08fd0cae67d832b19f914de6ba8d77115222ac13e453584fa14c639087ce8a5b267c07a451f92062844484450b999e338a14dcd39053634ea282cdc50a0914261d384768a0f0e6c23c44f189e2373a282c4f11b9913262fd85e30991140e498892d13051406245847e89ff223c4ba44fd92ea222c515888e89f727344b944f98cb219744c144f79aea102c6bb44f58f2e27d43ca44f38eee287c3ba44f19b920ab46e544e58f6e1392277c6d714221b72276c79d116e1de2275c40b09b913a64b681f30459139e0cc862489cb1ed413b41c5838a25a2271c19303b609f2270c79b0f3a260a150c2a112e913761e989cd07a913665f1821317c9135e4b7878f143e1e32118c23112d913564ba84ab0699)) (q (ReplayFast.packedGroup 6 0x19945cb47e398921ca46254405880a1f8a2e2c5c50b851fbe39586430e5a346439783d90fdd09ae390877f04d61f3a41ac27d07161c84418c9f30ef920b640d8530903f170c13b4811840a1a6a407c17312cd203612d80f0901733cc684480992da096c403c17d045913a612b84e88137026c4c0473192de125413e87310dad20161ad83468ffb27fc2e447ef8e7635343f287ed9ab61fa66b68d7c8fcb181c1f584f10c4e0eec28283e28fc7100c4c0477b97862f5a3bcc77914261dea3f0c5590a451ea622a87a88fab174434a47d38aaa148a3e1c96d045a26f4119453588c211642af85348f83116413e87210f991efe0b887bd887e15fa3dac8290a3a1eae2b086f50b311ea60be84288f4f156434b47a5829a1b6a3d1c96b0972052c31e47a18182095c07847978d2a063c34d413b896604ea3cac6e70a911e4e23b84b112d51e4605980b504e91e3e37386d30dbd1e3622b842c8f17081c4da82088f1307e40fb8702897712b425d86a68353259c0d189b103511e1e1c78a090db11e1628981388f07182c30482768f03192c4b487758c1a10aa3b9c16d04e90d461bd80af06a1139e27389748da71814301827688cb145409c413b92ea052c25c813b0da61b24151846507e91db613e84950e661b5a3b2c55f0d32065c3e54763887a192a3aac17d02ce259c0b985728c9710ac4e0843284c70e74325424f849e098c4c04753853a09ea280c50112ed1d464bb84b108ee1d3e0fc81f704e91d36140827a8e9707240e684c48e93051436247478392073413c474589161202381c2d105a609d2321cd091a160cac6778cd119b518ce4b685fd0dce1a8a199c43d07260cca252c975080a12941ff462392ea12e40a483f48c33335c67546179966331a300cc8719390efe6438ca286e30dc41df457597d22ffa2b5cbe9180914f65df8bd28a672efc5ec43bd877a2ec2297cb73171905de0bb8b86899f2dcc5c344bf878e188c60043c7878e18645f543c7878e185c5ea43c7878e18045e043c7877a15d45d943bd87620f1c5ce43b182ee0ef45c44177876205dc5ba445f82fa25b40b3818308be259a24dc3871069123633281e30c65119e381856a87131c0c2994269928a14ba040c269010101561c48054851f119c14742a9897e0aa2146c4bf05191006267849a8517133c1454249899e092208bc4cf022d01fe267807e8077133c01d42d785ae190a186c2d7160a0c3429e8b1887630b5c1d88401160d0fde1fb848c8c0f181c24647439ae6360a3a0cd711b051cfe6b98d808e7735c46c047359a9e3582397cd4f1abd1cb668e83e68e5733e4687472799ee343a392ccf91a191c8e67b8d0c8e3f333c672471d995232fa38cccab197d1c5e6558cc08e2b0bdc64942df98160b7a389cc0d05bd1c465ef8bf48e1f2f845fb470d97722f2a005c00b17511c2e0058ba68c872c141d842d78c860b5c56f464395b62bca1c8cdd307210f8e6e88390878b374c6eb43bb9ba2375a180c30117210dae1808b8e80170c040058b92860f0dac5bb43018c860eec1f183c5060e0c0459f464386d62dea317c36b16f10e466ea839089e3371c278448d9b6a1232313cdb10c850fde6c683f68c0f362c1fb43eb9b120faa1f3cd2b07cd0f6669483d88537349c14d86071a650a6e14d8d3e85ef315c17b43cb98aa0f2a1e0cc5307810efe62783be85bf307416f43b798360eda1c6cc1907190dc660a83708c472f9c30ccbd10c2f2ef4300cbaf0aeb2e641e3cb85077b05dc5b843b1962e0c320bbc53d02ee0f1c1de8b37162a0ec20bbc17716c514f6581840195b62bba165ca6f05950eb653682ca872310041c883ad1bc10e461c88de88803100429e83ad1bbd14f61c88de687ef0fdc6d085751b2d0fde29e8daa87d70fac6cf85751b290fae29e8da887cf0f9c3038d3687cf0a6c6a143d987b2181c69a43d98536350217bc3d907ce0bdc63243e78c3231ca1ecc61719010f2e1e583d905ee318a1ecc61918e10f2e30b8c7e87830f041e582f718c10f2e30c8c6e8783185c63e43bf877e0f0417b8c5e8783186463643bf8c2e31ea16fc2df077e18bc61543bf8c4630e21dbc3f7076e18bc61443b78c4630da1c6c3eb071a18bc613438d8c4630d21b8c3e706e218bc61243718c4630ca1b5c36b07b20c1c59d83c086d705dc5b3430d861a0f2c1df83b716710c360bb8b6485970e3430082cb06e20c341b5862687430e844b945ef9b32115c6cd4125852205ec0a281248b1333ec67e85d50b11154e4ba87330bdd153e14385530a9d17ce4b486570be50e061c0834a8beb00042fa439985220e64095812480e70a1c054808f00e517b614385ec8a7325dc24585388e1303040f78257030a08da2c7c287012601ca2bdc9730812163a2a2c5830af50fc62a2896e85fb0bf44b3420392d60fb41f88202889f0a44227447d88fa25da383c31b13a20c7218cc31f13420c62382c59b13f21682380c69d13f61a6a0d5c1ab12cd14b629680f889bb13744b944c9909e132227ac4f512dd13be277896c8c9b19344b446538ca625a223bc47712ed11fe23f897687eb0fd44ba4007800e1c22327c64f12d1194632889688c5b18b44b346ff80021c5237ec88b12e91bce44989748dcb22344ba42ad855a24ea36ec0050ea91b6e444897489b71e344b742af855e136a36cc6d912d9) (q (ReplayFast.packedGroup 6 0x25666ba88b91aed255e2c2878491371a0448c856102661ba434a477591361dd44b6495582ae09f20e7c96f00920df416e41cb839e072c4c049538aae148a4a8c37b0041188648c86f50d0a247230fc61f0c421a524a7ccf31ada342448b88dc913f0ddc44f453b92da14ec118489f856e227a274c4e912d925366828d070c6e339c30c489f86ae0d3a39ac0b710e11c3e3878bcf17b505e62cd81790b3118d614b837706290f9e1bd85cf0c690f1e1e3873487830f9c39a438d871a0f021b5c36b17451f8e1808ba48e6b227c39a43cb913e357217bc3cb0fc60bdc64a494b879632421ecc3cb191d031e68d83d8818b0314063466b832e19ac33385888edb1db44b7475b823a1d6a4a4c43712e501860da806090931d5c42447958f2a25b23c9c68112ee1a0c3c94397872e0a743a64763857e1d8a4a3c45708650ebe4ba84af075d125e4958496893324ac24c450d8a2a143245cc41b117125161ce82810be9250e0f880c50b1d25061cb829d05751e1e3c3896c927719f42e586030b8513ee27d828880fb158c4af807c8a5f0b542974939811203da20ac41512d524c60a6820d04ae25aa33dc9350cf524b6060834a9253246433c43ab87520eac13a49278d0219da491c0b90d75248628c877c923b172c34a491b887a10aa48bcd1907b1031e0638274922b1eb44bb441584ae1052487c15702a2194a485c1f30cad242607b899701f11cbe1e3872e87630ec41de854b03a22e02450cd050537228468b829a8f171e2c4b548598cb62162483cb1302122c42482c4f70a6e25d2481c5cd12dd240665689d9195d23fe4b6838f13fa1a8a445c25701ed1d6e20e87e0859b0b343ad896e91072f5c5f647ed92ce147444545f987d6227c3f644d98bf2220a10ec21d09b226020c4c9690bc2234431d8a0b0c9d0186030801d0311217621d885c8ea712c42db45ff87521d4a286c5ff0a1922c64b584b90b7d15066ba8d77082615022eccbe30d522f920f4c4ab116107960f281e9130104ce09985d912cd23a604886ba9173102c20c897504f222a445c48df9a1235f468c8d6d07b2237644f8d5a91b7157413e43f592ea11541fa43fd92ea11541fe48d981e22694079412f825604bc4b386e70d2915ce4b686d30ae5230e08d80ed118625b2372c9750de6281437248d7812a0c6a469c6e90ac21662461c6e70da61b5245fc003066a09e245ec9190d2922ee04a896a9173000c13e420b83a6193a0e2c03f0389081e4b5820b133e081a459c17f116625aa45ac8d1069922ce04a8614916324d448548af92ce04cc0d246ed8dce1bb40d14133826625ca456c1eb0042173c13c487392de173465b41f583ea25aa0f5c0fd011603da0f1cb95172e078c0f582788fdf025418a47e58202040c4c04083810609e2283c9770916141a2c3c29904f9137e06080c309bd08ae115858709bd1d0e48c886c8dff1ca443f86fe8e5b25bc465879d108117be4b985ef0e850eb62f78873075a32f46668cb70fdd18be2f787e4878f21cc396429b90e60a6a16ac2d50c5d0dc63f1837087831f8c1e042cb85aa0b2c1e38c0487971f8c1e547158fc61c521b5c2d506d50c1e16a830686030b54180417785960b540bb44bf85aa0b2c25f48a585960b541e38bfe877b0b5416583bc87630b5416583b081df0b5416580ee8e1b002c38646078bde181a1fbc5ef07ed0fae2f783ea8e6b0eb439a472f875a1cba1ecc87307b10f9e4398d1f07cd22861d68d4a913f0eb46a644b58b06161413b437f896a11441bf82650071227613a829d0629226e0b9817112cd226613b88910e361f1a44bc185030e09d2449c5f117762f0a354c6ad0d5209f2151c37706890a8615182a090931ce442447c98f92284c3e548918f621ecc13b488f815e03da0e2c1bd1382071219bc32f066e2602446c35b069508d64b6817d04aa08d2445c6f50c49222616582d50762152c1de865f1705221621589e50859220e64c896f197632f41738ca11906322a43fc7570eb209da438c2bf06ba0d1a385c3870689002e16a870b10fe2e0443a8871001521fe1b5800a90eb07445b643ad9a8a0e846a342d592e62ccc59a82d50266259a165c2cb0a420eb2439cd23105e3482438c3070601140632f8b6e810f25dc2568500810b021c042831a864b25bc20785db09290c6614a8325063121be4fb859a90db1ca42b087c6886b115421a486b8e7a2252220c44112e5076e34a81db0d311f5637a87d490d316ec269486789422196241848090c705c4430c43f0855217e164883586ee11a2418c49510691fbe6658ce119e61fba3bfc8310efd1b2622b86c8907f1e7c41f42e985d209e232bc4af09010bf64b386570ba20bf44f9862c90bb10dc4c0480792da0954403485b92321a6242cc65704f91d0e6b787430fca215e6be8d7f09ee358c6b441dd972a07745cb440992ea050420484d28927124c157430d8d2e27fc34c42d7892a1b5a077c2d701de0c3242acc8b194107465ca81d1172d214e67d833b19f921466ab8d689097025407842898e52257c14447cf972a19b45cb459186f603e42e7842e832f33ec2c88cfc831f065c0c787ca83231f3c0c887c690931c6c37f484783de07c413a4845820a151a421c83f12ce10fc4b9484192de1b2450c840e907f146c4618778907b172c13b483b83a6086427e4837972a) (ReplayFast.packedGroup 6 0x291c5e485b9178a2a5454bc4cf0a952a5658080ee83cb33ec67e8a5706720cc40f24a9381220c521c5c82907152a460a2863c951f28646bb4a8d86f619cc1854a8b8ce623a23f4c9170fd12a262a58bc4854b173c18a82a105492a1e2a5853c950b33ec67e885300692a0e1bd80c1061500d64108034950333bc53fccb71492336a1d6cca107590c7e601838c8107152c5e28bd680870c7c021808294fb02544bd41138226260253dc0950ce129e614b827a897f12fc1b84a778176024407847e98e7623743f4862e9433106420d8278871712541c546dd92de1164398827d092a286439086dc94eb02bc438497d92fa25a24edc5270c99253666e8cef129a276c682448392ce120c4cd81cb0486068a525c08b12111a5e34c86970dee292a129c25301e9175e0fb87488983175c2604a738ba21c02492c09511b1247e492891f130529c61af89808c2f180430b418f8abe063c1864a6f90021f22493c9771232249a536c17f0b1909ae135827c94d7141c4bb4a1397c6284c5f240098df60022534c6f50faa299e3b2827c94cb095c060822c92c7258c4b54a6387ae0f4c495893894c30304516480992da03044044a5f818213a228bc9670cb6145c2e44a5d91521b7252acb8114aa25a252dc1530b3906e60dc80f094b303a407381a094ab05dc52a40cd942609e2065c0cd0195295e4298279066b33ec19a8cfc94ab152c28083b08197032c0d041918322125245fccfb19fa214c45f81968ccb25a433281888cdb1994336827c841708441054a5397c62fb21c5c7790a320e2a528c37b10951a4e108869290cb09740c7827c8d0f20a444c46858d0a1a1c44c44a389462192527c1510b2d293645188a71305292e09981a6940b22a413e449f92ee120c24f847e93b70cac66846278c3a1a52282c6270a09266e24184871301013e025804e8aef15dc4cd43b1940a276c1d845ef8aee17ba1d6ccc30aee0eb2444ca0513b62222317c5770c5d185e66186168597276c50282ca8e3f330c38f450b9986142a0bbc9db02ed12fe4ed8a05097d22964ed8a0511490ef64ed8a05077903be4ed80ee8a9728142a5470d940a1c32005ca0500162ee45e644f18aee13c2282c5770a0929266618cca948f28145db4a45940a2ed2521ccc31999290641485210b3128fe24a88408de725dc24184a108fd0f6e1eb83db08fd179e39e86f28983179c26084e0947b25dc23f89c908f128ee2cc80c3068928e61be8344946f076c2304a3584ba28224d6c347135a0d3a519c25d141528c61be80c1068926160fa81f3059d1b1609586c48db3030c06086d88bbb1a64380892b130900c601885dc927304cc34a410784a2041c49c41d392ea17840e984ff040a1a4a517c673068928b61bd834483a7074c10c84fe81370f4c04d809f879e027c1e943f589720fd22b5c56b071928a664b8901193115de2bb896a8b732f742f842e3892a16e44b7845305920a7c1bb82e2944f1e643cf8495143b156c50dca09142f16744f885a0942b030c1be8344902308644084a13843625aa505c68f06c216640a984e2907b144441e4a098d2a138c34c474982561d22503c72113a928165d581f51759224e5e78bdb1125280e4bb84b1139f25dc4e784769403043c07949b7905226da4ffc263085527ee46e8d6c8ee705d43b949f98aea0dc24fbc529081d27be399840e93470c744d1831e93db2f8c10b8be49107086c5dd8be51786220a4f5c96d04ae03043e140ad84ae05c411e80ad046d27a63a381310349279e1cd876293cb12c431e49df873e19ca4eec82f069d201e4b680c1100d272e4e589db95ae030c56c4683978a2f5c4b041f583ea1a0c4b64963812a258a4ecc3d91949275641485610f89141e245839b0a0e272423f49d386b62746057834a812709d40498314939f278c23d49cd8cfa19fc13b49cb960203ba3dfc39b0f7d26de289877c885b1114216475d8eba1d842cc4587811626da01ac3351036161a019c03500661df24d5c25713551fbe25c87ee938f0ca40458706938b25b437482ce938325b434082ce937b0e345f68c02936f0cec38349b38af60c6626283190636022c13c49af82560f3a3f1c56113410e660a48398871b1f8c1c643718fc60dc21dbc7e3076d1c4e3f1871285bf1f8c16f49ab86f6025438380210989269e14f84f4934324643e3499f916207bc4b545878b0e09e2364c4530d912676056810501ed266e1e585ef1aae354a310c5610c4119564b682550459177605f80450055170e2ee85c303b219524ccc0951115265e033827880870c7c0218314932714744b34991905214742cc498f92ee24643d686ae931b0b2422e853e89b3329c26c480d809220324c5c63719cd262624a838b0a361de2328c9690bc21984328423592da08d44d3880692c32fbc5dd853c8f0317f44b0878085d335d46bb88ab12b103ae6568caf01d60ba24c3c62d13e618aa4c2c133079d1f0609481350f8125fe2ac86870d2925f6293865b0c9925ee4b5825712f30824033861492e3158c2cc48db91b611824b2c6f70d29258e12b861492c311144b343f592ea052c1fa454f8ace153a4afc6850d0e09da231ccad0b7232ba16ec96f08c6012416e495d812a0dec18a45a58b4a16ac29b47e398221bdc60743018fc60c044ad8b8a86030c045d1495b972a2e5c5c189c51701)))) (q (q (ReplayFast.packedGroup 6 0x37e1e283908087259c021896b12e60e941cd843f0c960b443c481b881a312c44b383a502ce10fc1cd82d1048a1c0c3c484810f22163c251856301a20d5406f848281a30d2c1b7824f1302072c24182430d2e0344109827284331cec66d862f19ea237a10ac1f50d0211da0e0c17f0bb5026e24a8ac480df228c3f4404392ce010c559896a8087259c4b9839b00de1ba42b08829008625a422b809b12d602ac10a875b0f8e1c6c0e089d70fca08620e0c56110521f1c38d86e912ea25bc39e82f903a6076c0e08acc85f325bc3748561105211841ed85270a320b341f883871475026e4b38973073610fc037804308ae026c4eb857f0e2617d40b68672813725a44b38973073610fc4b7896b0156026a10cc8d3118e2a3a10ac973087e0e6c535848b12c1026e25886e90ac21e4c53185dd105225d44b9869503b604cc5648a91079e122c3a487c90eca1a3438d833b096a22e42f1819f09fd01be03789d7106901be021896912e60e6c22b809b12d602ac4b38975015e25bc39e8973073610fc3c9837b145a274c16682d105a601bc3c483db126a178437e88ab040a08641e685eb02560d4204dc9730736026c4958919147a25aa04dc96712e60e6c21f896f048a010c4ba896908ae25ac25880af06f62b2417c8095152228b42e78ab1059a0b44169806f0136125414c85e1085e22b427e80f902fe085452d40ab9256246451e409b812a173c20782af009602ac04d43dd86060f3a1edc96f14de125454542e3859a10aa021c96712e610fc1cd858b12d22b3c568837b0ac220a44b9839b07b612b4229896f08ae1e4c37481db0bba298c34a83dd02660f3c245825d0eca1a34171827d0186000c2938a2d00860b344204ad1956625aa567c97312ce09142288449073625ac057809506f6274451683550f1226c42518251111d0f6e495891907b51df64b7879f1082051c3be4acd896a231a088c11116252b2e294895695930a8439e895c95230dec46b45eb8ac617aa537c55f14dd2a2e420882915210d461688a8b0e05031e68280c6837319cc0dc42f986b60d4421184b106b60dec1a888d70f120be42404ac792963292039c1f900e52b16293840e9587158437481da8e6325bc24a87310a4e210240fc783103d2a4629385348f9b15743e640478aba20043e8402b808e00aa46bc4b111ad29a64b584b103ee2a42358c1db0d661ac418940a9815229a22f3c2f506350f8e4ba89350bcd0eee1dd83e294a722bc34a48838bc21bf2331c88314a51986330866313052b06414851311a52afe07784ce957b329455dccbb14712ade1ab89ac9537023c35d4a8f8a32286a534c09101f1296e025863a936326c44b94a4999ea3422338c09512111806339867083cf2e540f38b96877f0efc54c8a490b9a32643004a4787ba298a521c1070809258644d83ce91072f3c4b58a5b1106258246dc12d0246236a519ca9b172919b65ca866d172d1c4e1bb83448d1b1a3451942f78e260bda16fc2df05ed1c56389871489e30b7c38a43c589e20f121ddc4f107751c7e521871e948b290c6704a399486337a1b5c36b148d0c061808a46876f30241db485b9742291225ec4bd12d5120e24384828acb1aec2b2885a9417097453449e58d1a282a4afc95f12ed1f960618a388d2f0c3434b47c193ca25aa056c1f301590fd61fa89748a0f141c4bb475b826e1f0237fc43f12e51bde19484b906ee023414f832081db03b43ad45d7823e048437f44358726059c21f8434848f1bdc12343a5874a175a269c4d312e90dc655b8370879b0f344b942538fca094c4c0488f8fca223a328c9690df2194204dc09b0a59293602581050a5924de5268d76918f20a4469851313990b0604780f080630b0401843898712231a452c96b06f602540dc86710e9d06e61bd896b04c202540dc89e482cb22941b8403182ca00c2453c17f11fd228e5478d748d07228c6bb4009926e00222b5cbed0ad516d66ba8d77114e35dc29b85a5114616d21c6cbcf0d050b2e165838c8fd334243f44ab9842a1bf23e6c8010f99152e2a58532956f2eec452495f92be263a559cab312d92ad608280fa956707cc4f54995834e26540d24a4999722922533c42f121126c620289b08d0b097434281db14cd26c64cd83d09107152c002888303c50f5e589810f16210f464b983d713620f42157c095124a012c1574ab18abe20843e447499256122c3e342af92de0c5445682a1053212542074245888e121c1af8245055d05860b08748813725cc0808103013610ba089c7210f321df2088cb110222044a557c91912ed17de6ba8d770a6e106c20c85f6842f0e1c49240cd842e03322ebc1610bad1d461bd88d680df25dc501875103f201ba2bac371043a15d24e7c97703e6273a46cc09504c2236252dcbcf17da258452d85d8955b0dc42ba821b97c62f942ec821b042e18c24e8c37b13a12aae1e58d6c9553030c1bd830a86cf012c1b349e3847208da1e6c3d313c60f3252dc7cf0a9504c652d8598813704c404d4aa7915622e2480cb6f12ce25a45c181d1152d21ce524890110e52a966508a9895270dec549433199f633f4198833913010eb64b78c970b9a0eb2551c67314592a8660383b6953f0dec060830a806b0cec01a4a9d973e29120b5c16b07312a6e2468b96953332dc524433f84c20cfa54ac3070602) (ReplayFast.packedGroup 6 0x13721fac2c914610f5612b884704590ee61dc8a0d071d06f64dd81bc877f10f41cd864a875b0e0c07943a989620c521c6c44108550e26130896a80f703041bd896b04ae25745488095004201ec1bac97b04f10d760b8860d12d90d363ba842a85af2e044b4896716da197c54b410382060dd407b420f8d12113a0e4c96d0d0218ca0d2c1a5063d070e37388bc828325d413c85bb0281009e683829a803f009c00f80f28347052c130820e804b009413c413f839204fa073c0e701d2068a09fc13f03850b2e3b9839884df25cc21f89af12e5019e0338208842f178c40f41af876617d201bc05d006e0c6a0b1c96902c61bc20d6c0190026022c262831a834f030c1a241a593960b545c58a9d071906864ba829d07520fd20b7c29d0fdd0596057835d0eed05760b3843f048903f64b385fd05f9039633f852281a3158c03c87c8819705740b787c8808f011c4b940b38eee26b4168867280df1e7c49040479232259c4b48167142210fc4c6848312de011c6d6839b11ea23b447b84310166259c0b3843f048a0e6c03784308167032c4b48919008e36b450880b312d5032e44d80430e5220a422b839b12ce10fc2b0859d0b321d240a983d50aa62822059c967087e059c1cd843108b611344b3843f01a210aa037c0c31149011e6a9896712d2059c4c6896f0b9a10fc2418d631b0a011c06580b31906339c64b8d1116de0c1c180800b12ce25a40e88b8317162a745e4870f16020dec05780ef111a24046688bc517ba17c438a871d0a16039407e83d9194a32ec51c8cf30e561cbc037889b01ad01be0e481cd14ae01ba07ec38d076d039607e8a4a819725a44b380e512ce25a40b3898d12de173464b8b6f060e0c040e88b8317162a745e48aed139624045e28bdd0be2002c387838d076e0bdc38e8c8307b2329465d871f142224642b086950d322b0c5dd80cb1136011c673843f0906358c6888d85160205941bd85611052259c0b386d101820d8452089e5034a00143a3808b021224220b2cbf9063e322c2c783bf12b2241c0afcbcf02c903d649b8d7481cb059c21f82450ec6277c1bd830a81972dbc4b3896903a22e0c4e58901008e059c4c6843f0906358c4ba89191a223614508812d026a17ec2ae8123060e0c045c58a9d17922f145ee85f115da002c3878bbb14360e342ec80c312d62f3c1db8b0104c20b2c17b8095097e25444a58c8d0bee0eb2023c96912ce059c21f848312ea26344b7891914221eb449a8697118e10c40658123026a0394414855d008e1ca402186af109e12d450d40cb92ce10fc4b48167142224643d6848312ea24d44638431019609ba072c96f0f5a24d439e896701ca10fc0b380d7035e06b4400855f12d61a640af82170ff10396099879681af26544b340cb92ce10fc0b3889b0196035c07281af035a03ea072c1a701ca069206dc1af01e9035e06b80db034109be4b3843f12d2059c50889190f5a120c4ba8935118e10c422b898d12de0b8c2b3893d105209bc4b3896902ce26344b78a1112320b5c21f87ad090625d434b884f096a0d3441485450aae254c28c87db0fa21c8450d434d8bba12aa137c6af069a0f8c02181d50e5212541c5877d108226dc13783670712231216bc967087e25a40b387ad090625d449a88c70862115c4b3896902ce10fc3d6848312ea26344b7873d05ae0e8417186d715861252463c3a107361aba16bc97512de1cf449a86af069a0f8c1cd81d505c60b5a2b3c2bf13ce1044357454590521512241c39308aa10c20f1cc83090507762b3852283af2e545cb81e312ce197c4b481dd03ad18f64b5813f0c79124e25e896b012a173a223c44709250ab618782ac91730b2450a477786f60d2a312c8290a3a165a125c8290a3a189438d824a8c4b160c37786d3096a067c312424b84961dda413c82f13591fa628587228de3072c0e144258de210923f1c8590b9118a632d86288f870b243e187e50f691f0e16488348f23246429a462b8ba218ac10887008eb725dc34089190c5d1ade37786b685870b0c130896a8d6f12d436a41d783ae09e2212c82708491a0e4bb86811251109649e89110d6d0a3641482ff01320a241468364836f25ac0fc81b5036e1092156c2ad130519f633e891c8c2b110421943c987920ffa0c0c1810eb5177e4b582610bbd0ff602482610d050da66c283ea828305041fe428d851a0da2254c4a9130110b60b3842c8bbf25ac257814b0c2917162ef85c48d070e0c49242c18d0635d20bdc18102f609d433982c08ecb0df4517475b82f609d2375c39b08651a5e42688488c5f19e451586768c2f0dec45645ff8ce622922f7c3d9157917ae12d8a768b1f339c2c745dd8b0a2b022bfc9cb0afd0dbe1aa836f069503d60d680f489b332ec38f43bf99060efc2418a45129a33cc14d872b0c86355c397891711ba17ba1d6c4d9194e1c5c38f8ce70759163e4b78c830b9a322c65d871f075915fe2978a9c835306a4457896489ff0e6c3de409b813625ba162c2c514f102e64b681fd01721f0a241c96f192e173430b447786ba26b21edc5ff15450f161aa837306950e463818a6086770d5420242f99036281a173c96f19320b9c552427386f62232127c37b015e0d2a05ac4b5138902ce43882bf016602d44ff424585a20e74215424390521f8a109c2bf0f0106e649e86eb0d45)) (q (ReplayFast.packedGroup 6 0x4e6287813890d7098c3de4817895625da1cbc2d1072d167e437859e901f0dec07b46a9826e1aa219bccfb102e33f20dec9770f5a1a0a0ddc1bd037507b60f683368b7f25ac25785be8087203c021486984ca00e2407c7290f8d20361bd8344900b24643e547f192d22e0432f879c8fd7224c55042db80960b6c26b42b18e9e0ac2126c24d13c51f8e22484511301162e4b983930b150b5e16b853c807b25ac046803d041111c61d084bd08e2147a3d3c3a90e9d1c6633f87a68e2f1c5c38c8a2919490ea61c18095052e0ea2267c9cb099d1f5e06e80fa8cc7198c18f47a18e0611a23cecb8b1539099e550826717f11dae53e896a8eab04cc2de433b86be0cea39cc37b13311c4e128888e8dd70d2c1e28a708d9b25dc337c74f083d125e52f896c880325bc64b85cd1549017e2008496807b00f402f831a8cd32e545cb86690cde260a363c5610b4510b622e82b908591b06458889c89b7136c4bb46bb897a12c435546b5883e25da33dc67b12ed1676374859c8d37077413e46038d021a6a2ebc84d0e72175a2cec55b142d160601f8a008af7122c242456d891612c4240444f92ce180c227456786ee0d3a284c27710fe182a246cb97172a2f8c5f28a130d5a1232214c6f1101e10a21fac8f711fa0fd4164837d12da069c1a280bb017e110c284845d0eaa10a2284c96907ea0df416481a711fa23dc4e244eb92d605143e0437393f2284c1b944e7872610c213fc27f14f11216256848489b712b428444a782e218e2248c0b701921ed21f6c0c106590e6621e86ea86e717644b5800313da09e2141c8ab1105099e0f9896a847324642b08698822f110422b8430822b0b440d3407780ee25aa04cc9730506101c5314077822a25d425380c302e20dfc4b9843f072610c4122886308920b4c4238675073208fc11c8703011e1aec04c8077130212441b94115822a08f40618171100a0b4416984bf12d5045608b807112d21b1c36885850b0622e44b788d1022a136c16882d309ce24d4255826702e2045426d82d105a60e9c0a78973087e16dc1f6843084cf15b413b81190bc604cc133886a89cf25dc0a7847d12d5136e061837b0689099e4b9843f072613aa08ac8b9094e01c4061817106da136c1bd82cd05a60d2c1a98114822f129c03880c302e2099c26d836d059a0b4c164837b111a0d2c1a981158d9a1b044ba837b12d225bc46880c3117625ac3d08257108e183c445804f046e16342638051047224c425a811700b61ce408a85a90649136e168836c84cf0db406182d305a2099c4d5896a84cf25ac12b88470286099a253c96b0186095c2a844a3812225421b9c57b0acd01c6038896a86db030c1bd834480e301c4061886880e301c43d1897482c7158c1a84071818605c4038896b04aa07cc11b823f047229840b18703011e02644b9843f0736128c2188365889a116c4c0409986e60d2c04c888a84430dcc1a9834a82c70e944b9413f8fc610c422b86da81030b24389407192ee01c4427884d096901c6061896b04aa05c403882370e1207c4381837b034d01c611e8221047208fc061896b12ee1b1c35a86d106f6025440686710f4225bc02580710b0a1b44090876a80e312d41488aa90952069c04c82cd06a2158c02b808105e601c43ba86770cf6244c48687eb0fae1fc425984db0f3a23342be84c10986160409f407185220dec1a8867101320254406896f04aa15444b9817111120dd4179831b0eea12dc2538071130205342f1844d02c504fe2e3849481030d9403e808106d901c61a9837b14f602542a8843f0db6139c22b88d1027e10c4262839f04c60c6c18e8351096e129c03b859d130209e450c807108d50dd625e8493035a0dd2444c973087e12e41c989b28d8b09d413186c490d307bc0f8870306f60d122dec973050216f216ec96f07060a7c16e481f8542269a292c975072621a209cc525027119ee49a867b141e1a9a232c60508c9159e4b982790b76159a3fcc5a501e91f8e22a83a708611e1621687c312cd1df64b9843f0af51dd6150873d134512a6061837b0695128625084a88ed725dc44889268ec325d414f8622858f07dc0fc82c685af272c16b43b191120ec44b3475f8eb21e12348c51d0dde168a346c39b12e50b661c382d909ad183e025825701e10dae1b58b9506020c1c5b78b6d13862e5a0b4c96912ce05a4307436590560d921eac75f0e421d843f142178d221a3208cc119042d0ef61ea896c834b0ef40d2462b8c56259a125c24b12cd1ade35b896c85870b0c4b4409b824e026a05ac0b512d91da61668344892724d4249413f827e25a2305c60b159506e60dc896c8013233c0044749826a236a33bc9770d56289433b43b9877225b228fc51f12ed083e304820e884b230421246978f621a5a1c0c82f070119ee33d89768e570afc55b456d823604844bb89350ad9005e00b801303ad1c7e130855087f325d425c83f88387172c0e1463991a218e44ba442f852a050c2174551812a25420eec55103b91bc621489bf086518ce1ce87628c5f1bbc09842d794aa0b5a2f8c85906250ffe3178976871b0b341c643fb92ea0ffc4dc83fa8b3b0d641a981ca8b1f0e1c057834a8acf0a0c1e8455d8ed612543b481788a47059c4b341cf92de0b240e744bf908e19d20e7c45d039d113e4b385cb0fd910164b98393080a) (q (ReplayFast.packedGroup 6 0x2702077ca9d10ea03ba20fc4e50cf510562aa85830b310fd64ba845307f50f660fb85be87ab191c42c43b78562224a1c2c4cf150d0d561c28868867b012419e425386aa094a077c0ef153a216c4ad8abe876301fc5c5885b0fe20e465b78abe871f259c5b6865f0afd02ce38680b281730aa4158870f112602e21c5c2110a850dd649a837486f332f451c436b997a29121a1ccbb14890c7e4a58ca686030f6438b42df97de0eda16dcbef063d0b661b58bc685ab0dac5e4400b86d6002a15ac301178d0ac61808bc885530c04005428d876214ca145c3b10a790a261d88bc4842f272c29741b593960b52077c0ef0a5d01861ea896680ab1a3c10b401d836a00740308055009d0a161588976850712c456440db81b625b213fc5fd0df21b8c36f4259909e195a120c43d0519070e34481c2847725ac04a8414845f107c4bb422d856a09fa0fec28312e907ee45a89748137048c04d41e58f5e153a0f0c45705b5077e22b82d8836f1d643054139824e1aa2073c5610d21036e2c288c281930dec46c40b38e1e02ca05ccaa105bd02ce3f582de80ff03bc16a407d8f86148a034c1e503be078419840578e5217a2029c0e7019225cc21f80db12d20fd44b781fd0f5a0dec3d987b1057e0b4416980b900a607f43d6813880a7142414880b30ce609d42518a770122013c07b805100a60a2c03f82a900d2015c182807c80d30d440db8069012223a423985ce80d311cc237805d05ea0a2403482a4827302bc1bd896b096202543c48979115902e64b680b90182123c38140e781b625a40fe87ad06f6032447788fb11fa23dc3d987b107da069c196896d017602fc3c1844310de0e3c378896b08ae12c44ae809511660a8436087a481b7036c258896a81b7036c23a80c902ce039c06d81f712d5039e05986ff085610c416883431149036e0fe80c903f604e4116829111221bfc1da816706f610c42ee80af049e037406d80e6845b02cc0fe87ad045a0dec1a18703006e024431e83e6845b2a8c064815d12e507ee4b680b9101207ec1c841fd83fa05fc47e88f711fe07f44b687b10f661e0c4b4826112d507f612b896a829f158445e41398c4222444b580c911fa23dc3d987b115661b4c35b8ab3015a1772064c0c90c42259a08cc867023103264b388fd11ee1ecc3d8822f1122259c28a87b30dae25bc43f828511fa288c3d88139029e08b40c280c903fa0e42064c22d030a22443d986d712de21fc09c80c906f60d2c1a280e306a1053e25a8a8306f6298408a814f047606141a88563105225bc06487d50dea165c4b580f10e7108ee24b896a845f25b436986b6845b1eb444887b30dae25bc43f8139019208bc064836f0d1a08ec120822d03e625aa117c22f03e625aa117c22f003225d4256837b111d08b64b980c910ce09643f18975003208b412b896a84b310c44a4885d09420de4324825912d504e636b896f12ce145447e8a2310521b1439a81130dea08e42b085a303b61a540c98a090716184c09c46c592ce1ec43d98a2311fa20a436246d792ce23f451187b30f62217c414808101861b1637a85610f5620f434a46a3930e259a2a1c6250a8625521f1c45708aa13520d5c5e3035621244b441d583aa0f8a32bc5e3116913864b784e11306232436b4631828e293a316c7890cad15e655386e489e717f430687bd12cd0fce22b88d1079225a21b2c9670dce174438082110c590a5648383d70c6217ea146c441087e264c27941b7812223a4239831a82330d9442e843081f30dec446403988b600e2078c5af0b5220c200cc1b70d4625bc078896911a225ac04a84b10032030c516837b15920afc168878906961a5c34089190d8a0a1c47487830ac61e2c07c89690d2e1e0c468814d07e615e207cc8b3096a213c0e181190bc6131c44a897312ce04cc36d804b08160e6c242843f052a03e405283d301a60a32362c6a312de030c51686970e060a4425a45798af225a42ee852901a61b142c6478b86f62a4c19087ad10061f22362c17f101d17fe3b986c48b6f0d6c4e841b792d612c40618a2d0f1216dc4b940f192d612c404a80c3145a1e243c584eb0e060afc1bd82cd04c21a8c4b789190d02030c4fe8239158603c4356838b036e25cc22085fe9093110432546a381860202033c69704ed0066061801912de0b245164059807a265a00cc059003224d44b5809513fa23b447884bd018628b43c4869700f618f425a89690c121a8c0bf8067116501664b589351522160c47688f10186016426285510e3e05fc12b896911fe1e0c4244059818624d41bd896b012a12f42e78a9113fa161447788e10d2e20a425a8291145a1e241a8856300b209e40018684913b00f413c45318532005413e80350a6121264778a2b1091223e4b5809504ae1dac45645ff873610c412285fe8f0f05fc12a878691171f14417834e90e7030406184ee8d9b259c42c85fd0dce0bf413e851b0996139e2e4813308820f3a1e4c43f02ce10c203cc56300f2268213dc3c904f505e628e817885cf0b9c4398a98867f115427341cf92de073c024833f052e19ca0c5c60d086100de04580371211015602a818a80230044006800f12ee110c3664889874e12020a9c36111a6097437481531411220e3d6874290df07d44e2406f905201ba3b6c92b0916147a287c96f092a12cc46885270ed9) (ReplayFast.packedGroup 6 0x59c26f89750d021ba42b089191052177434b80470c7200ec0d48521148215142cb80c30d7e1b2c25a84ab0ce2178c2e185a90b6216cc2d7857104f900ee1bd843f02ce06cc0d8853f086229dc1698262807312dc01c4037843e0c3a00dc02912ea25ac4b380a3012a0dec21f81670d02158448c85dd048a029406180190b06152425585d30d76124c1528037054e1d1c01d801b03510296014896b12ce02144ba80a30bba1ba42b085811b0a20a448c85cd17f206d45b782170172320c1db8aa10602325c4ec84d9087e059c0e886811a22339c1678361026229045c18a850352133c39183671916328454c8643122e0f040528919012a0dec0b386810e96067418d85eb09561aea052ccd119b633bc682829b0aee36b40298a348147059c4c64085887e25bc0e7839f04bd017e1a289df0c9500a64bb837b0052136c4b58a6902de0ec2014c37b12ee00a40fa87930f8213ac4b583b3073626d437e80950962235c3398209054a11ec1a580a3054e0bc4052805e80530dec4bb896b012a098425880290f6a1ba44b5808512e500a606181a700520f9c3c4863c810b0dec4bb8a03010a1e240d3408592ee12c41bd8261007202544b3816707361bcc21f8a0308fe1e24495834f0ac229044d68a53010a072a37ec2c907521d9207dc0fb12dd1b964de817707ae1bdc10d464399ce190c1728cf286d7339c393872319e60cac66882ea85cb0d0c172836a8bab175419b86e48def2c4c2d78b1080df20a403781308c0302541bd86008b030dec04a82610e3e16040618a1686e70dcc0f140fb892a27bc13e403f807e043c07d46ed96262c441eb85af15091b96330866a8dc70dec49646c7992e25bc56386c68b3f033434c454d815e1532231c5af0b3d0b9e6468ca105cd0c661bd831881d72f9409c8be2802b048c09384628027004c00a80ea8dbf0e4c3b146d788b21ada363c5cd15751b1622a83930791086628582eb0e4a1cbc10c445d85721172360c17706cd1ade2ac87af0f9101be03786a98e3612d2308c3950c21137e02584df018615244b5468f92ee24d44c74689859a1d5c43f864b0da6172c220843f0fd919ee03e898c81f7096c06080fa89bf137c4b5463f92321eb43e844df8cf625dc34080cf0dd2012c2a480c90db2137c3da863e8cf7012c2a480c901761ed44b381670b9225ca31fc63f008d195e15f8ab68c930b241a246478aaa04ba2a5c54b0a2915261bd854881df2e2c07745c9874a1c0c2d043e3916e17220eac97507920fcc4ba84ab03aa0f8a322c1c7157118d634089768a9309844254367979e152216fca8905bd033e067868112ee25ac0fa817f009608bc1d983668c27078c66e425f8592097a308c48b1215182e54c836a8a8720bc1ad85428bd31eb43c8459d8186030436a447788ee16722dac7e50b390b7e5e78bd70bd20b7a2d1c2bb00da291a175cc8b05d5167641385988a932a242d141519512152a02ec15100b9117622e87848a5b24142da859c86cf0dec4b58a690ce6212a175c31f05d50b162278276833b0e6c30985a082d325dc448875a827b0e5c0c040cf827a25dc32280cf0dd2011c067804b02fe1afc28e88290f6a15240578ab4827b25cc09e89670a5a05745348672827b033c35f813d015e1ed209ec04b02fe0dec425896a819f25cc0b4804b019e182c4b381670dd210fc19f8975058a030436a813d12ee1ba43ad8891033a053a162c37b02fe012c425896a82d3033c025860b02d225ca134ca87058905a64b38167009605fc1bd8a770c8a1ba42d08703052214b406080af0daa04f40b4861104d20d9c0a885190e0914b6025837b0a59182e0bf837b0186212c4b540cf8096182c025817f019d184e3c4856c8c1705fc1bd80c3109625aa067c7b5019e02bc3bb45eb8f661d6a2f4cbbb150d16861cd88608a5b05fc425896a828f16a42ce40cf819e1f5a02ec1470b4100a60448a9100ba203a011c023005214b21a7c0a5069d14f65c08969064205dc29e45bf873625ca247c48f12d916962d289050b5a03d22d1cbd70a2915fe1bd8924801f14b44b5400d801e00340b6886a8a9f05fc10441ed972a2e5c0f381ed03ad152637486c68237030406185488003046c000896a824310fc0904001894a25d424283a70c5a07dc0008aa28a9b0dec533412182ea221207ec9670dce03f208dc11b023e0484495848b0ac21a1a241c441090501ee340814e807b25ac0f9807b04ae0dec01e4125801a1d3c092454382f21532252c96f0d2d0fd641783570f8d0ec63c48aa2870725b4340879486f30a2c543890714650d764b788d113ed05ce0b9818312ce0d744b440eb81d6240a16ec96f05920b72197c2170fe22dba190cb8107610bae55d837905cb28a46504021812a0082162c56b10a90a7e16480c106ee0d12079c561123214642898684811b25dc25889ce805b25d414f839307ea02342dd8453094a0e0c020809505920b9401682eb01e60944132854284f707cc3a9408d811a25d425c8453053e0e4c252876105920ddc37b837f04f60ddc197832084f7150c08386730c6a0b1413d847f1052220a2a1c85d086514f65448501051114ce38188628a5f047408f868b0d6d148e2f588a714ed07f64ba86fd03fa281210bc217153a216c4ad84ce837706ec4b4451597760b6c5e78a8689431bb4529448f8032))))) (q (q (q (ReplayFast.packedGroup 6 0xff664b8ac712de1b1c0928cd10cae017a1fccce70c860a9c19e43f7897a12c42e943f192d612e4060896b06f602541f8896286f325ac04a88b106f10fc60a6860f0b19019e4b488d1098e019a1f5c6f707ae00d21abc72f122e27ec3a0833d051235d46bb83bb083622ac12d88bf06ad04ee673836b0c321cbc013813a87b3095c060855087972c04576880b054a33bc66d82e70dda057a1e1c3d702bd0a2e576828b150d0de63398550851720dc1458379026a17ea1d8c4390fc610c21d7c37b068903d607a803f104a166a1c8c39f0e060dec1a2438b92de1cf4468852701360fc4166870a871316cc2b743438e4a2284397813a865f0cac04f431b836a0cba187c2d511250c0666880da8553325c64189d900be068210cc25b0775037e3928a990e5e1cec66d82891492037a0f0c2e700bd068e4b681ef0ca90686645836b0c860cf206fc0df122e0c3a0bdc1a3137900ee64b89d912de173426c897512e613dc6a98d65007605ea048c091042d0606542880a82f72b1c645836b19421cbc54c873b0c860e22092c5cd068503264bb892f0379028e2e586a2813f1c94524833c812321d43ce404584820eea00accef002a29fa01cc96b07fa00e4057837b068900e601c80c9008a259c4b9843f02ce25dc048858e808b25cc05780c9070e0684002896f007225dc49a8681131e213c02286c50145011637381a1007225dc0028681126a263c427896f008a17440924045819200144b7858f06be02bc1c082bf007225dc3d68919059a0b441c38681034224d44c785b714de0e8439e896b12e6125429a89890efe146c41f872903c204cc30d809f008a0984057818102f6023c02588451211011602281170862086420741e1807225dc34086e7029d04961808605024904ee6ab82f50552215c144831a819300140d0803912ee24d4340896b131e06f43d68919074224fc49e81e10dce16dc53782cd12de0324025813b098229cc24a41e1807225dc00281a1126a1a044c783a112de1cf44b5826112e6259c1e481e10afd0c3e4fd830e807325cc057896b078a0dec01c86708713096448b83bb0bf2090210cc45b009608621b2c25b07750d8e3a082dd09ee358a1abc8a107d6355c42b434f9aae0aa2142c97508aa0e4c1a7897507260b441698284869f0d3c21941a192e625d422a8393034225aa1aacc9712de173438e434f92ea11541c98977075e0f0c51e41a188120682187cd7d061d0cf639789170e7627ec1448d7d06370eec187c3eb04b50c064b3862b13e60d9217ac3cb0e7d0b7646e873e855323746b742a799e61c9a152ccf31a15002e005871085370aa4387428d80161c3a144cdad0c0d097e6d683f684b736b428242599b5e181a129cdaf07ed09066d78504844720bc1a5421f86ae150a06cc9a501b108664d48252814b1b4c05240f393e203ca104c41f12ed073e1d3862c80e319fc03841cb94ca25b20e1c52f12d906ce25b835483630f644b541a383460a320d4c25912e9068e10b8288834302541fc854c83070e441b3413d8a161c9202fcc8300bd03b606980f681170b344d6408784b21422038c58301d900fe3fc85a70b4900ee6b2897309ee354c6d78c8b080218dc10c808719a1006e28c8462800b00fc002839312e500164b9803f073e0e7400d8005016e05f44b5860101b21ce2002c973027a25d400287c3007625ba002c37b0036096c01f89e101821584374813d12321a040be896700e220a45208a17026212840458747000a28220a0c919158504f64bb896b096200f400d410985a22032022c437089a10c201fc01b018200fc4b5801b02fa1ce4064804501b100fe00d803f12e603044b5813d00e2259c14f896f021200ea09ec97509720fe40d0871f0e72152404a8141008a016c42381a2807f006c060803f12d605f439c80c9008a03661bd8345049e0b4406c84be824b246434b897f04ed00fe374801b12e60424340817d12321ed42b0882906c2259c5208131087e286c002803e8133026413c410992e625ac046801a807f259c060803f04b60dec04589e904f1022e045810901ed0466005870f17760b62080c3b5024903e641484b501cd00e6057837b020209844e88a2d0d1a00e41af80d30f120b4403981810231006e00d896b015e0254130880f01ba093a06dcc8312de325c2e685ee814b1acc3c18046814725d434b86810ac212d44148691020a242404b85ed0da612ac43f84df12ad024644d8a5880bf322c200402992ee1e24501401d815e03e200dc97300360b7422a80290d021ba41c9805f003a1b7c1e4851d0122006c02f86df0a3a06a402f87b48123158448c85dd0a8a1ed441486870d121b2c2e5811306c60e2c351401d814a160c02f80290d02036c37481b100360e4c22a83c9014a030c051840905ba0dec0148681138e12a441781b306f611540c1813d0712024429184a3067a007429241b3867e1104120844f096a089411184bb06321c7c4b541b18ac22464414867d113106a6254882f072611541e482dd06f60bd43838091027a0cfc220844f09a212d2052c05f0f69028e02f801b05ba00a401d405f80361b144b3401b803625cc1bd82bf087a18cc02f4085806a275200dc973003625d4014867b12de00ee28e86e90ac2177434b8545038609da00dc96b0052006c49e893f12ce0214130837b087e) (ReplayFast.packedGroup 6 0x1ba43da80468237140423c4101822e1ba401b8973073605ec0e388e5142223dc47a88ed041a25bc000821103aa1d144b584af12ea046c106896f006e045c4b9817b07361ba40e3821103aa1d144b584af12ea000447688f51422239426f814d105e04044b7873d07360f2409f81df0176088a080c967135a022c1688465144e12cc1c08673052204043238276829b25cc01b839b022e1ba40bd81c7042207543a2896b095e137c106896f12ea000447a8a11029a25d44b788e5073610fc0b383f305c6289c420414d92ce14742cc85630aaa0574148893b03561c0c05d8a9a823725a40fd808711a20534143855503ba1254138882f135a022c16882d30a1e21042ff83810c82046c4b3427187361664098851d04fa259c2a9843f12721372108c03712e6045c0e3801912ea05ec4728a110d7e160c365820d000212d42bd86e90a42028c2b088290a321b142cb84db0d29083608b8037038e25cc0bd86e912d622e43a981d58a4215844148130838f25cc501896a832b1464318859702ae112a0bdc39b0dd200143c9896902f6239447b896b0ada090c0798561105217740a785450e36165c2cc86850f0609dc35f84da82f7280c4b54145824604d450e413985c2128a08bc9730272259c4b58037022e23e447b88e5028a25b2030c9670a3a1bd4121852114de1584414862502b216ac318851700c21f241388522828b1bd43a98561105218942488a0b0b5e1ce209cc9eb12d504be2b084590975045e4b5896d011a25ca067c9f9091a0dc2066c359047e111a044c54b0cbe12345b7817a806f139c0ca808912ce033c044803712e6259c25f896f032a06dc06684e6819f25d400c87b4819b147437484850af624ac2b08829012f15143108898806f02244b3851d09ce065434086e9097e25bc4b48005006e174404b89670ba21a0437480cd074e25cc00080cf0da612d435181c7042224ec4738602812f25d426f8019094a25ac3c381d5050e15543db87d30b32025c41789ad0e06051434e8139041900de27384bf12de06544b480050112259c28e86810dd200dc273819512d203340448967097e00144b980010da615ec051403792ea137c00c84a508be25cc1cd896b022e113c0ae82870aaa1edc0ee8a170b3212544178825011626b4259884105a21c0c41983811192040436c8037025d0756369815d109e17120aec6d30ebe09da08bc96f0aba045c1c68840819f259c2b9878f08be1134067848308ca0b12051c9670dd214842b088290bba2464312889902ae028a066c0050d02160c3db87d3012e177a044c4e7032a02243408973073625ac2588501090102260ca84bf12de05740db84e70d021ba40ea838703aa057427381950d021ba425f896f12e60e54000843f12d612bc3a285210ac220a402989191136000c28c85270d8a1a5434c81310e8615142cb84b5079a1e0c0ab8199080e16ec32980cd0112153a1c3c97512d606a4247801911a21cf4252808709ca03040b887d303ba025c24a8973073610fc1718731081e0e1c30741d582ba139c0ca81d5032a12fc4b7815d036e1ba427384ad111224ac4b9843f0af61584414805311361f243a18685079a000c2dd837b0b0d07563748975091e25ac258803c82bb065437484e7097e25bc4b4800502ce25ac1d6897509be006439e849712e605742e483a507360a1c1f981d509ae144c339846c892f0654273896b12d20eb44ba8005097e25bc26f816712e60e6c21f83f305c621043cf87530a4111b654d838112e10eb64b486c512e50656282896b0a7e259c37a849702e60bf425f85050a7e25ac274897512e625b424b817309ce09ec4b9839b12ce147437a896f11a215844148053123218943e4825d0e861f1c0ca885900c209f41d6809b08da2b2229fcab312d513a64b5850512da139c25f896f09d22acc4b544e992ce1bd44b986110ac220a40298919092218943e487c709d206540b982fd00c203c439c453d905e1b8a297c96f11a235dc48288770135148e4b784ed108223541704521905217a2282c80912d114064958ac289d7116413e80ab140d139e4b98a0312d5131e0b884c689a31bdc0d242d790522bb416b828b16262c442e880f0897f139c25f84d112e61a0437487bf09fe0b240b987e50da9139e4b388b90f69136e0cc890e89a30b244b58011045e0ecc55144bf89a212fc4b344d1956625aa263c17311fd12fe3da80c3010112ee390863e8947247c3e5447b95da0c6c29e8a8908c72c4c58889070b5228ca219cbd70cc50b9e51881a7138904fe0b3815d087e168409f82d30865049664682e70249107e3d6868b0b06107a22dc68b0f6e1a9a1a1cd53068625ca226c2cd0f51105e166834488270e6c51e410d86561c941ab401399de004c53f410b9aea35dc20988a3082e042c086443986fa192221bc2b505350e265898b110bf616c41c443ad89ce1a8a087c37d0ce60d12020c041021e0eb2219c14d0bfd05e637787cd0d5205e21f1c4f907c6260a1fcc6fb0df21622086c10d13010e165c0838512d10a2e5c0896912ce2dbc267828a861325a40cb85d506110d5e6a989731ac625d41ab4125824a0fe2200cd6312ea339c6a9840112e50a2e5438501051500264198008870b259c5b6865f0709107e2ab85ed0fce2012204c941151910063218cdb19de0d5a0f0c1e119b5)) (q (ReplayFast.packedGroup 6 0x1b1402386c3094e1b3c1f8407797f22a844ec84d91602029c645805f05ca0dec1cb832f1136053c5dd8cdd09ba078c2018059082e0d2c11082d706b215d202dc02b12de173464b8c83009e00145c0811906360c3c38a871d12d625d44b984f71aca011c6a98d11006e2db4267810080b302ec165867280932f3c4b9897509ee359401b804f1b0a011c015896f0b9a325c3748d531a22320c57681b512ce2db407e838f0a3a197c15883b705361c5438e804912ce14744b58975009e002437480c10da2095c1bd80950a7a22c41a281630b3101265fc8aa11602276426c837b0f462e04267836700be0ff419788290ac2337451d862503c60b341b880f1162100260428047009e00dc4bb802b012e22ec1bd896f036e1a044b58059006e25dc02786810056011c042809706f622ec4b58009138a12a44b781b70b0612ac024405982d2213c2e983f70926016c4e28161018605fc2a788b30042016202dc96b06f6095c1ec876b113901261fb85e6801300dc027802b008e0214024809712de00244b5805b12ee22ec1bd88d1018201dc29e860f082e006e1bd80c104ae03344b780f707b2006c1ba80fb0532062426287750c8903360a380f6812f25dc49a81bc8093011c015896f010a013c0db803712ce0122042c04f0056011c01b8975010a025c4b5805b92ee25cc02d84b912e60e4c3be8319012a0dec3838323064e0e5c1bf83930d02045404a837b0e0e0c8c193837f072605c4060824d019a0ec208ac9c506f212a40bf825106b2131c1d8405b8ac225dc48c84b9012a0dec4b781b70d0204fc4e280c30b060454343860911fe05fc459854f06f2016a0b0c56112321a044e288ff0b061824343405b81ee050c02d85cf04f104fe4bb8919012a0dec21f839312de1a0437481710182129c11d82e30c1e08e456186ad092a103c15087ee814f2f3c0b08bd7137a1234053409792d602140da800906360ac414d8b81008e00ac4b785cd192e00dc0278c83012e2dbc267819b12ea25cc042843f0726013c015896f008e00dc0b884a705c6070c042803712ee013c4ba817104ae25cc0608237047e10fc126837f027e226a0e1c9770d0220a448c8561037a1eb456188050e921f64398419b97f213c4580871d08f616e455089d909b2037c5dd806a81bf320c64b89d912e625d427b8d6512de17346a98d111916328406f89770d0227140618973087e25d41c9889b06f603241a540df99a218dc6c280de81930bfc1ee4097805625bc01b8977009e011c0db8975010a1ba434085fd0b3a025c0e486fb02fe14741bd8095105215840648425101e105c276857d0c49029e5e7816117ae2e045dd80a6812f14741bf8973087e1ba40b8824d04ae08dc11f819b027e20a448c8561012d04fe1108404810b25ac042802b12de173464b8c83036a002418d82b10536011c4b3865f17022db42678a890b721c5438e803712e625d427b8d651aa63444080c4b9012a0dec4b3865f12de173464b8c8305be276426c810101821ce41ec823b0ed6016c2e782788203259c32f8bf906ce3614154408592d6011c01b897712ce013c4ba808501fa17f40518101027e04040238967006e25dc02785fd0dd21a042ce89190ac206f406484250cee1894499824b116e15f439c413f839205fc04a836d095222c418283508203259c3da408592ce00dc4bb804f0bfa147437485830aaa070c29e85988013013c015896f008e06dc01b89770d0225cc002813f126a0024042810102ce25cc21f833e820306a44b58209109a12ac08080b4827f1e8c4ba408592ee1a0437489670a3a17f4264820909ca213425583ff096a1554489890d04fe166441283e2808f25a4023804f010a001401b858312ee16144b986c512ea12ac3408935131d021601b804f12d200144bb808512ea24d409f410192ee0a1c22d83a1020102164b480470d8a25ca023c969009e001401b89770d02011c4ba80850b061614255868e810b259c3da40478f4625a2015c2c9009e1ba44b9803712ee25ac1be89190ac21774023807d087e021400681cb03be043c0158041068902161be82c912ee1a041734041812a158448c882906fa1ba406180bb017e19cc43983610262098c2fa829702fe1ca44d18041010900ae00688290d9618243068a41113209141438673005621aa087c2c9128a043a0efc97512ee25cc44d843f0bba158441486810dd21eb434789350742213c42684ab0822251c25a828700e20794098877303be16f418189ac83bf075440287430bc21f7c0fe83d280fb259c3da80c3087101264bb84c902d1011e4bb8969000a01f43e180490f5a0b0c02386828397114c1c986f0838f2dbc5c084cf12d2259c580847a835703041a2413f92ee1eb409f868283430ddc1a241618636058200fc01f115d05ee5808017078501ae576806a82c32eec5e1415d825e09f20a6c829025d046e5768cfb19fa214c542882114661342053caed0dca152a035c08908c6152a028c36710a9013e0a6811b12da25ac1ec81cb04ae201c060837b030e08cc528834b0e72029c027806b00a105364f5896a823725b416483ec822f0dac645831f1ac625d46738d531a22190c0d0835705d233bc66d8cd106520c72028c0510492091a080c1610a65037e55d80de806f040408b8037029a1e4c08d88e5158505361cd8972827f) (q (ReplayFast.packedGroup 6 0xdec5e7830f019e2a8407989d909b103d6668850b12e6354c27b830f1542036c1538b011b0a0aa419e880b10a6065c19a81d70dee1b02079c34b12ea25cc27b8d53097235946888bf917762f0c5eb8d8501e30aa44de8be303fe179a067c04112de173464b81b500c2001418d82b10536320c5fc84f10e3a2e041878aa113b213645e7897509ee35944b48d110186361415487b517762dbc5e180cd899e10ca064c96b001207bc0f8870300c208a41bd8344814f20a40ae4099905204bc27140978a960aa2042c969039a0712038c2930ab60262030c96d00120dec4b581ef03e21c0c0d540498a82228c25b81ac808f02543f7870707ca0fa41788046806f2c041458b8116de259c57680370dee033a020c04112ce1ed416480c303410106030800912e613fc0ba804912d61d3c163839b00821ba42b081f50fca02ac033869509161d52033c56110521ba4098800903ea0e8c0558ac3028a13aa030c041009225cc33d82c912d2072c0ef4041801201044b5897309fe05d43d3404185922854024897712d625cc00680410dd220a4469810f01e50106164800512d21ecc3d882a30f06043c020404f8b5a04e2024c96d05920fb2023c2ef07a100de5b78b0115da2e04145817b155900ae673832b1015006e2a0810704a2042c07b4009809e00dc01580470092006c02c800506362e04673897712de1a5c2b0882919a2021446880091b0a24f449f85cd192e1ba46888c83179e025c18781190e2a1c7428580610d7e1b2c36884b5160206541848bf909921c8c5508b6f01b6133c405847b00e20d5a030cd1112e6354c0158047009e002401b8977127e24f46c28049010a006c04b8d63014e25ac02c800511760dec2b08919105225bc0db86810dd2027c3da813106c22dbc03086c30d9e183c51a87b300cd029e027803700b200144b780c30182027c3da8b6f00c1025e5e78037009e00ac023804900360164673897712de1a5c2b0882919a2021446880091b0a24f449f85cd192e1ba44b98d11036a13dc362809717020c6c5fc830f01722a84580871d01b6142c02d86bf0d9612d40ca83090992202c5b78917099e0d0c23d807199de2f5c66d866300bd016e4b785cd192e2bb40da831b01721c742858b81061e2a8406d8c8313b22f3c67385611052354c4b987b502622dbc267847b17ae198c645805f0c86336c48b8cef02760d0c0f18cfb19fa214c542882114660f5c1b8405992ee25bc34b8561123220a40db86810dd21cf434787ad109e12ac3e387c9096a01dc038875d0ece1f6c27a401b836a013c02c800506360ac414d8b810092011c01b897711760dec042802b12de23440048d85127a24fc2e68c970dd2354c4b98d11190625ac187805b0e2a358c38e80a70036049c0968837120a03245fc8aa113b213641548367099e2dbc28e84c900ed006e02c837b1a2225cc6a9802b008e013c004803712ee24fc49e8d85009202144b5805b1ac6029c4b784170b9a325c6418aed036a001418d82b105362e0418787150e3a2f3c45d8ce711a2006c4b7803712ee013c374851d099201da00dcb6f099e03344b7837b082e088c45d88d10da2183c00d40cd97f22a844ec84d9019a25cc64181230f9e026c1b382a100be045a066cb0108f62f5c3318c8b00be0aa41fe86431aee17dc0868389002e33bc1b8861281931b0c367860f0bb5029e4b785cd192e320c0da804f000a0c6c158829b17020c3c38a871d179e00dc06180c1013e2fe455089d909b20aa43da8b6f099e198c5eb8bbb17850166023802b12de0124004804f006e25dc34086e900b2029c027802b12de011c0db803712ee01640d484e5009224d44b98085087e1a04064802b12de013c02381b7006e25dc02c81a909ca012434086e9018620a42b086970262021c0a6869a81930dec48c889b0696231c06440a78e7a23442f081fb09fa238c408409f8dd200fc29685190a4e1e7c2a3866701e9016601b8977009e1a040a08973009e00dc4bb8049010a00ac4b7804712d623440db868106f60e5c34b868f0f5a016442784ab10f60e2c20b84b503ba1b7204bc96b072610fc0b8816b04ae10c4299808f040502160248047005625bc02786e9006e25dc4b3851d099201de34b85450a1101865c08aed099e339c0da831b05620a6c668896f0b9a325c01b8c8317f213c4580871d0a1611ec2dc8aa101b60aa4153833d101633ec67e88530236208451983d70349016e4b9839706f60e4c04a80590e0e0d141a582f305e20bbc1378350809325cc4ba84f71aca00dc0278d85008e00ac4b785cd192e354c6888c8315da25ac0248cd100b601242b0803712ee24644148cd112e625d427b8d65009e00246c2802b12de011c0db85cd192e1a043748d531a22320c31b87ad04ba29bc33680610d8a2e0418d830f02321c5438e850b010a1b4403b408597f22a8406d809f19b6017c1b3841f099e22643108b6e80b7339c002805b17020c6c09f830f02322fe438a8aa116021c7406d850b054e0aa419e880b19f633f4429833503ae0d9c1f5817680ef04c451b4061806e25dc3d68919009e259c07e85fd00c101264ba896b06fe2f3c4b9839309ee359401b8977009e3614023802b12de173464b86810dd2354c6888c83009210fc3628b8106360c3c08c87150e3a01dc015896f12ea013c00489730092) (ReplayFast.packedGroup 6 0x6c03086e9008225bc49a802f12d225ac004801f0f12012400f800912d607e44b481670b9225ca024c04912e500be0ea85dd0d2e160c00c84ab12bd007e01782cd00e201044b7801b001225cc01d81f5003e0fcc1d0868e803f25cc21f896902ce0744020896f0b9a325c57681b517060244158829b190625ac00d8061005e0b4400482d3108e2fe4278871d1776224c55089d909b22f0c02d84df059a09845808d631aa6344401d873d0dd207d426b837b108220cc3cf8799092a17ec2ad81770986152c645805f05ca01bc5b7815f03c633746c2832f0bee02540e6801e80e3259c037402f80c225a426f8973005e0126004804900ca0e74339837b068901264b3851d0c9611044d6882f00ae0122017c04112de006c01d873d0012059c21f878d09ae1c2c01780bf04c6192a02dc96912e6016c1668061001207d402086e9003600ec4b5814b04c201c44b3806e80e325cc1c9896908aa25bc3be843f07e606ec042804b00e228fa02dc39308aa10d44b3851d0c2a26b4417804900af0184374841480930184020896f12ce1474374809706da087a01dc96b00360184020896f0b9a325c0048c83036a25d46c2804903e60e9c5fc8bbb056a10dc278871d00b602244b48b8106362f0c4498267013e00ec004804112de018400d804912d625d41d3805b011225a404f8aed063606d45dd82b51126099c5e18b810f1225cc2e68c9703e62fe4641843709e21c744e48d850de21144224847f093e2c042438d11022205dc02b403b92ce2db432f84cf1a22152c01d409f8ac220a437481f508de148445e8883024604a409986cd0dfe0f3a044c00912d60124030801b00b61e244b98975074e1ba422a82850d8a10a40ea85830145016e02d800912d61e24024405b801225ac02489751392016c1d3847f03ee26b417d83da80b700244b5804912ea11bc0e7805b12ce0db43da405b809225d44b5800908de073c0fc89730b420e5c3b9404992ea006c03086e9008225bc00481f512ee016c0db80a70112259c28e809f059a0dec2b08048814f14840ea88290ac224644b985190b06165c44c81570c12028c36288bd033e066433b86bf0625027e044896712ee01be28e80610dd201044b7800903ea20a42b089190c421894089806f1411022602d801b00c201044b789771a2236146b2897512d61ba42e68c97001207d46418aed036a25cc27b83930d8a10fc5c0831b05622eec14d8bc311261c5438e8d530efa0a5404c8bf915422c044ec817701121364645805f01be0b9449e893f065e33742b089190472078c260809f16de147431080a70a8a21fa053c51d0c3e1de204fcb0100360184374800903ea2bb40af817b0f9e01c4053409983de07c4299405b813e259c28e897512d201044b780610dd225cc1c98099012e160c2aa805b0b310266004804112de018400d8977013e259c37481f50ac222f411c86250c4201bc04c409f92d225d43628972812f0b3443f864b0882113a02dc82f0115012603086e913ba28ea023c5d70eda0f4200dc0090036259c023896b0f6a030c3c48a2c808f25dc020896f00c200144b4801b12ce14743748047099201da023c061000a25a400d8967008225bc2e68c97190606d418d82b10536197c5c08b6d099e2a242dc87150e3a354c4b989751aca13dc688804700c225ac004822903de07c4381837b0689011e5fc8aa11b0a276426c8bbb012d006e4b9896b0092011c2b088290012006c4e480610dd207d43c4841312561a6434a875106f60be40d389e4809325ac023850712e5011e00d805b00c200144b48019001211cc024847508de1ba40fa896b03f226143c488ed11ea23940a2809f00360024030805b0092011c4b9409f92e606743b982810e9a0f44150837b035a15e202dc009003625ac0fb8975095a1e244ae829d1545015e035803a809320a4237847500a625cc3a1889b087e0f3a00dc0610dd200240fa89770036158448c81da807f171c107401b80c200144b4804112de25dc067801b009203242e68c97036a0c6c158829b19062fe4278871d19a2142c34b8d11170200fc25a84c916de071c5e7830f099e2f5c550866313b2322c02f836b1b0a100201fcb0100820184002896912ee0324067801b12e620a46688d1117f21ba400481f5059e0d8449f893d1b0a00fc02d4049819e25ac25c89730726012416680f30de101260208061000a25a44bb80cf003625ac4b98393113610fc1bd84b9123220a44b788d10fde2b243a883e501360be41e9805704f9006e06480cf12d625cc0238d6300c20014020896f0b9a325c0da831b05620a6c6418bf909e21c746888b8100120dec6a9809f018612a41ac835311762f3c1878bbb15422f0c4ec8bd709b2361400d80f1055208045f189bc8037006c058826512a2012204fcd5312ee0324067896b12e6011c6b1804112de018400289690b9a325c0da831b05620a6c6418bf909e21c746888b810dd200240fa82cf127e24f46c2809f179e0c3c55089d909b20aa43da8b6f038e0332023c397072610fc1bd8009008e1fbc1a583ef005e1dcc21840f387de2572067cd6512ea01044b785cd192e2bb40da8061000a0c6c158829b190603245fc84f10e3a34445c08ce701ea01044b78061000a03244b585cd192e06d418d82b10536320c5fc84f10e3a2e0400489731aa6)))) (q (q (ReplayFast.packedGroup 6 0x96c0428d5310a1022e0518005011625b2051c03712ee00244b4808b12da1ba455489c08117002415f83ec81030194035836480df253c0354059922e01564fd806a806f002415f803707660ed45514037814600dc004889f01020afc1bb81a700de20ac02a896b017e0ea433740558ac2239447c88f70e8606bc02a8009057e03140c283b5123625ca02ac15312d900de01b800500122a0c4b6404985b20a32022c2d5051900de01b81b506360ac44b4865f00022e0464b80a300120afc6888ce71776224c024808b155203345fc896b179e015455080110ef6011437a8009155225ac15f8a2d135a02fc05d882f0886158405588d30f26189a022cb6d070a0b6c32b8a2d06f626b405f80bb151a0ff4668882f088605bc2b080ab00b201841b087931ac60c34317891703260f046a985370089022e0048a8312d9012647c88f711ca01245418008809303044b64037806e0014053403796de2e042678969036a085c158800912ce028c15f8ce700022eec44980b915521ba406480cd17f201545508b010cae28b44d680bf01760124668882f08860ff42b0836102621e4c030896b179e02ac01b803b14122b0c0458d63026a065c6778a490a6e031c6a983c1008b27ec16e8044819b2a0c00440c98d0223dc47280c180122aa415f8657008d02e60048a8312d9028e051800512d2002405182bf01660ecc1da8aa281670024554879315062712053c009150625b2051c009150625b204fc1510a29025e40582a519f633f44298cef104228cc1348a7e80bb0174098882b135a0b34207815502b21c12028c05114fd0246334881d0cd9022e64b81e080df0adc2b3404580d601bc02240898d020502043c32100fe03ba042cd7f06d101c66be825e80df35f4129406b9afa0da2033cd8504b101966c2828880c7136415340618a160a9a02fc4d90e45016e54485b880b30f2c0044037806e25a200dc0590035015e17b835480ab02cc1aa400180121cac000404997762dbc10b8bc300d6259a000c00900022a0c4b6400192d600044ba801b074e12bc004895d057e0a7455482150156011c0298011151900064b58001003625cc0fb897500820022000c009057e00044b3897500360e9c374896b095e0acc2108973073201244ba801b074e25ac340822e8093012441789ac809300244b9843d12ea006c1d3856112d612bc3e5886d14c60f7c20382070d2a174422c80030b3d000600d800112d625d437481f5001207dc0fc82bd009211141d386f10ac2168c4b940478dd2158434c8695104e0152000c97500360e9c4b584af008e108415980090ac21ba415f86f108fa08544d6882b008628dc33e813112e6000425a4047801225d4199897280832504546402f972a2e5c0f385e4803701044bb801b12ea002415f8057008e25cc1c98781005e00244ba897307260afc2e08408808f25d40048969008e25ca02bc009057e2ada024c4450ee62212023c3930ec501064b68a9f001100be4b386f512321eb441482fd0a6a145c004876f0485007e32c865d07a9006e0178bf912da007c668801b19ce35944ba800915da06d44b98d5309ee00146888b8106362c046c2833312de325c4b58bcf061e02e401d8aa112ce2db41aa865f099e142c1b386c7158e04941538371067a1bdc1eb818080770afc1bd8445110a05b40b78a8c805f00241bd80c10615007e32b8008803725a4002896d12d225d4004897308aa05f41c982ec801325ac004801f003601840fa85bf01562b0a00fc9770036018400481f512322b0a00dc0090082018400d803b003e00bc02c896b12e61e240fb837b1546069c033402f808200ec00f806112de06dc4b58009008e2724024800912d6011c4e4802f0a7225ca024c9670a3a25cc29c84a509921e2413b89ad105e015a017c04112de018400d8047001225ac0f9803b003e234437481f5126a129400c848f0f12239447a89ad028a20bc02f802f008225bc030803b003e016a017c00903ea25ac023804112de0184374803b0032007c0f9848f11ca289c00d878908ea24d446881b70e7a026c1bd884112e610fc01781a909ca25cc37481f5069a10ac1a28063018608ac33986410502012202fc0870aaa09c44b94047808225bc00f804700c200ec4bb86e912ce132428e8076808f018400f803b003601044b7897312ee0024023875700b6021c143805f00ca0e74339839080bf0184020896f008e1d5c00f89770036002401d81b700b606a425a86e9010e15543ae84e503ea07740728287143e25cc21f873d05c61dcc140808b14c620bc098827d0fce297202dc2cd12e610fc1c988850de20fbc1f0874d09ba1dcc0998287041e21fa023c03b003625dc020896f00c2007c0db88d1001207d402381a909ca016c2c1855501ca07743fa873080b712ac347404989aa15540ee81fd14c5011e4b781b712e610fc4bb893511a21cf40fa8393005e0b4402383e1081610c43b98287095622542f184e50d5e2462023c973087e24d426e81330256083c38184e5050e12ac0238276805f25cc378842b07de018c3a68673075d007e00d802f12e60184020896f0bba20a400f897712d225ac37480090f120e6c024801f12ee25cc004896b03f225a40b385c88093259c28e864b0a8a110404b844f131210740bc402f92d6007c4bb8009139214e44b9401f8076) (q (ReplayFast.packedGroup 6 0x34405480430e521c6c4b989b10f0610fc19d82ab077213bc0dc84310b160f4c49f86e1031a0b8423585cf004901ce0048001015e28b40e7878913a20d7c1e2837f12d201044b68681007a1e544b384af074e05240b683b10142081a01ec17f015e27441bd8095007a06c43d040638be225a202fc0e101aa1c4a02eca430b7500860bf8020808f25bc2e68c971906339c4ec805f00c60cac180401b8036011c40c8668808f006c048400d80320032020c019000100260048000807306443bf4037992e320c38e80368037204c40a866c80232c041904009803200e44b6400180120afc00080c306590006000800d12d900060028001002225dc4b987ad001224d43408919118e1d8c0238041003625a2020c009057e2ada008c05d0dd2002415f83a70ac200044b9843d07320f84008868100a62464531872907ea26b2008c00912d60044020405d92d601cc2b080050dd2002415f805d12e60e6c1cc80ab135a11dc417804314421dc43e2405d808e01cc03b85610dd225a403e896f0002234400482bf000a1cf44b9839b00ba02ac4d684770cfa20bc288861d0d2a10744e6846107ea08940e9407d8ac21ba44c8896680ef002415f83bf12e501ce3958008808f011c006896c808f01cc0238973073602cc4b4800908b901ce039800d12d901ce0028073008e002403b880112d60ae4374855b12e60e6c055837d0b6a1dc444540778e560022039c56100120ae4006896d0dd201cc3f2807c80e701cc0048047085a00344b682b912e625ac4b4839b09e60e643748561015601dc56186b906220764349407780ee011c4b9896b073613ac002407d935a20bc0984077913e0022039c00905721f944b385610dea2642023c001000a25dc00482b900e61a0402386570011011e3d689190d1e213c42684b5008d01ce006896c80c3010c0c54007803225b401c89690b120fe42ea80610dc21a843268a4d000d00ae4b386a309f2206400f40138056004a038c0af0c2d004e42a8ce7002501b60bf815a80c325a40cb866b13b500f6039808f01d900ee01d826a805b014c48c896f14de125439888410a4e0e042f4401580961642005c96f0b9a036c6418c9713b22e0400584f10e3a018c4b48321157e1dec04b89bd122e21541e08085005a29fc67d8cfd10a633bc4108a33150e005201bc855005b25bc2e687e901b6202c01b4015802a262c450401992d600b4056801912d602344b94019853e01c44b4806112ce1324016808100321a044b5896f094a03f42868277007a09ec4b9403d9232014c2ac87e10f9201b4258803c80db25bc468873d0dae1f6c29384d680c300b44b580ad053e00b44b5897503e60e9c35a806112d600b44ba84af00da00f2030c02d12d625d43088972805b0a7c4b580b7005a08f40b8837b0e1219d40f887a0805b02044bb802d12de1a5c038896b12d2259c264825706f602544ce80f8805b00b40b8823d12d602dc384867503e21c0c196402d92d601844ba84b912de020c2e68c83192e02040388b8102322f3c05b896912ce2db432f83070f3a0c3c38a871d12e6354c12b837b012a2c041ec8739020607ac03b8abf00fa0b7c22489d9005a25ac04a8257044e1dac1f3402d97762a1c01682d301b100b64ba837f0b9a320c442843b043a15ac688802c810702dc438406192ee16dc48c896f01021a044b580b700e21eb404589350d1e0ffc030897307421b443678083047a05c404c8674810725a4468891912ce03f44be850d0105022e2db897712d602dc4ba806d047a05c44b98393013219d2041c6d7095501b63d6891914de25ac4ba896f01021a0405b807112d2259c07e86e7084a125403682cd05a20b4c423825706f6025411d899f0c1e1c0c420872d128615941a588d50ac60344352882b0ff604e2036c7ad123229bc038896901fa12544b380b70e720dec04a81050692183c2f4865b00d9009e4ba881f0d92188a00ac8a1004e33ec00a8cfc810325ac05b808101060b4416983bc810702dc4b580810a7603a41a3408192d6061c05b8739021202541278897108e034c4914015866a186440d837280270054093801280a3339c40582a510a60cd467781d700a1004e6738cd110160a940098a8480fb25d42dd83930a4a10bc1fd401599a20bac42a8cd110160a9400a81968077259c28d865b0ffa00ec4b3407b9776027a01dc51b0c5100b64ba8d65005a13dc01d8c9710a900ee673860b00c600ec48b802b054a3344540407786422e044b4896716da197c55f808280e325ac01c817d016e068c11a81f10e06095411880e9068d00ee397803a80db146c2a340618d861a0a006ca8300110016002896f12e601f4002800d12dd00ee4fd82dd00e10036004800d007500de48b8a7f00f500c60308cef10161cbc45080c7069e01b2002c0310102259c4b6800512d200dc4bb800109921bd4000851d00ed01c60358071043101b6042806d1ac613dc4b940819506002203dccef11420f04042406d85ea020201dca8d073a08b2018c96b001225cc01d8005100e00c4319884712d900ee4b98009057e25ac01b8977011624642b08445000225a4468803b153e002201dc96d0dd21a0403d803b0d32028c0b68a8d155226b4060839d057601b441588eb11e627942a98a628147002415f8445085609141cf8a8c810b2aac3a080650776) (ReplayFast.packedGroup 6 0x358c6888cd10b9a1a3c28f8ce712d60dec20b80410ad200544b9836708ce1c0c21f812b006e20e406b83370baa126c011804d0a4e2a1200ac42b087e25ca006c00917022dbc1838969003225b43ad802d00622abc2ac87c900361e745fc8b01157e0d9a003c01912da25d40378011000202bc4b7800912d2358c55786351a2233445fc85cd1702325c00a8007000202bc166880c800f25d400c896d00221d6c018802d000e0064004802512de014c557896d12d200bc2844007960225d40088001015e358c6888ce714ea0dec006896f0b9a325c00c8bf900122e045808321008a320c278871d19ce354c4b9896d00de1d6c018802d12d223445578cd1156214bc00b85590f92006c1878aa101b6011c009872f0e7601640048b01064200645fc8b81000225ac1b38007157e2dbc414851d09d9005e4b7801900120094029896d0a1225a2006ccfb1aa601bc668896f0b9a325c00c8bf900122e041908045190613c438e87e90e5e25cc4b6875b006200b4557896912d60c3c55080db1016245c4fd8363001a01ac6ba8d770a5e22a443c841b08320a4c2af82790f92008400f8312802b1a3c4b5851f097a046453a837b1176320c278871d082e0054150873310fa0c5c6bb8ab1160219b403f8321076e2a8406d804106ce004c6a9401592de173464b801917f200245c08119190613c438e806f12da25d41bd875b006200b400080af00a625a44688d63155e3344580807f06420edc550804701b6026c6a9872f008625cc01e805106ce245c00b89fb0029010e0378cd101b625bc2e68c970e3a339c004896911a2000401b80130582001a020c01912da1d6c0188053155e00f604f85590f922c04029801912da00245c08969013e2afc08e8b6f105212d428e80790d2213b437c826d008100562fb8363002900be004896912de234439e809b00de00644b686b70dae1f743fd87ff0ca21382008c019001225bc4b689750076014c4b480110bc61422008c019000200244b7896d12ea00ec4b488bb00a61e0c057832d0eee0d0446880110b1a05fc06e80f680230004057832d0eee0d0402580dd001d002e037801912da25d431a83a10d1e0dec0008a7519ce25bc029800912d223446b18d1119a22fe423482d3002203ac01f897304c60a1c5dd80830f06026413b8893179e14a45508b010be62dbc005401180de00644b689750c6a0e84347837b000211a421180af06960d7c4b783c514ea320c00489691176339c02988d11ac62abc6888cd117f217345c0801105420c7418a84bd013a01d4355803b005a00c403e896b036600bc04c804509e20c3c550805f013e1bac1b382ab000e00da008c06f003225b44ba863507421a3c1bd8001015e0d2c415896f082e00244b488d1155e026c4b58071097a1d4404b800100de00644b689750c6a0e84347837b015e0d2c1af8469084600244b4896f12d606cc6888a75082e234404d819700e201cc25e875103da2fe46418b81023213c45e78ce71ac633442e6803d177602340218b0100222dbc187877b157e2a8428a8036811b0064004896f12ea014c4b68635011a25a200fc01917f20024190807f076e2a844b4806f0036320c5c0811909e233444b785cd0baa007c0c18036814300644b680090c761af4327409f960200644b68009170225a455f8b6f0086142204ccb811602021a04bc82d156209f2038c019001225a44b7897512da014c4688aaf0a3e1b6c01d85e30a1101be00080af04e501566a9897312ea359427b805480b301bc0064013992e320c02380130e5e016202ac73b00a9016639d805880ab0154006405980b2003200ac06b0019001600a800480bf02f4058805e80cf01c400240659052039a006c00d00ce0192048c2af0009023e2908976811b006405a4079803201e2045c019039225da044c24312ed021600c8794801b00341dd401980320002024cbbb00122e040244083977600245c082d8801b096c006824080cf00340334081811225da01fc03f12ed00a6006802880fb02944bb4079870625da03bc68712ed01d6238897680e7124c4bb4061855a25da02ec42512ed014e34b8976808713244bb40418a0625da01ec8eb12ed00ee3d9897680731ec44bb4031927a25da016c93f12ed00964278976803b354c018400d92d60004057800912d200344b68681004a25d401c893510be00741bd896f00a624643b4873d11a200b42f0883b0c8a07ec27e818911ea0814294871903d100e64b9839b000200344b6802512ea00244b4885f003a20a4252803900a624642fe878312ce156421f8060807325bc04a84b1000200944ba800912d2007441488d115220dec057828300a62464558882d0ed2026c13e85310bc222b400a8a6c804b009400082c9106900960218041001225a4000896712da1a0401e89190dce25cc2fe80fd00a60094061836f10e225bc1d3837f13a20dec414835f082e063c01c803b10621ca42208003099604cc02e83d2808725cc01280c3000228b40218449039e27441af809506f60dfc1b7805f1335010e4b9802501860004516878913a204241d3843f08621dcc0718a9a807b0004012835b095100960048001003a246402980af145a1e2416989d106be20bc1e28109012a0dec1bf8969008225b4340803d0f2a259c25783a700be01cc1a882750ac601d4069828700f2))) (q (ReplayFast.packedGroup 5 0x13c45e78d110016359400885d9001a0c3c5508037137a2eec3bd401180de1c8404440039aa6001c688800b001e25bc037801906f600040578973072610fc2e68c9717f2320c0048b81001a0114278871d000604246738cd1002200245c082d51125004655080db008e1cbc02a8917101633ec67e833514ae0ce4295858b09f60a3c24e8001015e0d2c1af8498801f002c003806f155e00044b7800912d229bc0578013092a003c4b7801912da00240db8968801f003c14386d70d6e149c008806f155e29bc00a82d3024225ca00ac00912d225bc22b8527092a0eac37882cd0e0625ac3ee802680232104166880c801f003c00080af06f6105a007c013001e1fcc00b400f92de00244b4801513ea115c009806f155e29bc24a8637003225b40058c830c6a34446688bf90b9a2e0464b898f0cf20e8401889731aa610fc0c5800f00de2abc3ee85610f91003e26684f50f9e1cdc0068277008a0b540df84f10e3a003c094800912d227d446588d5155e29bc00c896d000200445b7851b0cb6018c2a386f90b2a164c027400f80b62a8406d813d0e5e01540078916802f25bc004806f155e29bc24a89690fee13d200ac01300de2abc537896f092a00244b488410a4e023a009c01912da0202008c00917022c0455f400f949229fc03d88548017001c00080af0022002c00982cd1019002e0038973072610fc00c896d001225a44b5803f053204dc096812700de2abc0058001015e1d6c4b7805311a20dec08488bb0972105c007800902e60014048806d081d003e442843105a60fbc18b8093025600540258529001e09dc07f8559006a1f2200ac00912d2178409b812d11a200644b680010142199442c80d6802700644b6863500de1a3c43d800912d21784557800b0eb600c4016896f002600644b6800912d2156435b87fb0ffe19843584013803225b431a868f091225bc029800912d223443c188170ca214a41ae872d04161e6c1708060802315844b7806f000e00440048969003225b4557800b000202bc468837b0026088c12e401384fa105c04d401180de2abc0038a6f15620dec45d8706801b00245c08b01010d002e44388810a3d001e0378aaf003225b431a8d1117f200245c0896912de25d46b18053001600443ad802d0062001c0b985fd04261e0c3658b6f0ab21f8418387c90196006c3ce8045152a2a8402b801512e6354c21f82e30a5e00340378cd101b61f9c009401580122e0400c896d12d2001c2fe8b6f060e25d403780110eb600b40188aaf12de014c3c185590f92006c3ce804517f22a54550800b0426320c27886350d961f8406582870d7a05cc00080af11a2) (q (ReplayFast.packedGroup 4 0x1745578635001225a44b7800b001a172c0db8076801b1f2400c896d12ce1b9c00489690bfa03f4265869f0056208c432400b8006259c000811d023e02bc006817f12d60dec04a80f7020a002a006c005003225b40018967001225a431a85830109002e00c896d096a0192003c01912da00244b4802d0df6022a002c001015e28b44b5802912e5000e001896b000202bc516802912e5000e4b5800b12de00244b4800511a2115c003800300020594127837b08d226a420b882b06be320c557801912da18d46888bf906fe0254041804909e200344498aa100be003c67e8069032e22fc19887b90f761e7c4218143081a00cc3bf84a1084e134a007c06f122a25bc2e68c970e3a011c66880db19ce202c48b83c700a9002e00c808112d900160008003122a093c4d4803b001225a400c896d00721e0c003800b053225ac25c809500ce00140e0400b92d6001c0018915007200ec0008165049e0dec4d48417190600244b4801912da1e0c6888bf9097202543f782a11776020c024809b09e200344498aa100162f3c3bd89bd17c62f944f6821b0d5a00140108324801701bc66880db12de173464b871d032e320c48a8ce710aa29fc00e4003800229d40018019010225b2001c06f19a2003c6738003032e25bc2e6801917f2320c0048b810232) (ReplayFast.packedGroup 2 0x2217c00c896d001225a44b7800312ce001400380390076002c2e5850880170004002824f135225bc1bd84171056000c4b38165155e00644b686350dce00244b485fd01fa132c3cb8830800f15840018967000a001c037801912da))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x41004202000006000006000000004000800088400000010000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x41004202000006000006000000004000800088400000010000080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x41004202000006000006000000004000800088400000010000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 52, 82, 87, 91, 107, 122, 157, 158, 181, 182, 205, 213, 218, 228, 234] 0x41004202000006000006000000004000800088400000010000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 41 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 = (z 0).1) :=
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 90 ≠ false
    have hv : Q7.OrbitH7.ext p d 90 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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
    exact (j4.mp hpred)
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
