import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3943a86d0cc1963084504a)) (.fork (leaf 0xfe17c2d81f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0xee15c1b817)) (.fork (leaf 0x17627c4d81b) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1ea1d432855) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xcf597242)) (leaf 0x1822c457891)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1d21e434867) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ee3cc6b8d3)) (leaf 0x16a2b4548a5))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x14224447889) (leaf 0x14d693524))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xe75c7250)) (leaf 0x1f62fc5d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1ca1d432845) (leaf 0x10de14266))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1a233c2884f)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ee3d479873)) (.fork (leaf 0x12622c41803) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xae15429843) (leaf 0xdcdb2362)) (leaf 0x1722dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xde1ac3382f) (leaf 0x128649276))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xc05792f0)) (leaf 0x17a2c4568a5))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x5602c)) (.fork (leaf 0x16e27c4b893) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xf5de4258)) (leaf 0x2023045e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 101 [102, 97, 109, 117, 69, 37] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 8 7 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(inc h 15 6 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 12 6 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(prev h 4 5 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 19 7 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1a233c64851)) (.fork (leaf 0x1c61ac32863) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x7e0ec1782b)) (.fork (leaf 0x17a2744681d) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xd65a5348)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1ba36c6985b)) (.fork (leaf 0xe21b43582d) (leaf 0x1398c2))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x11b806)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x2023e46c8b9)) (.fork (leaf 0x16a2644a893) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xee5d5254)) (leaf 0x1822f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1de33c5788f)) (leaf 0x1422744c821))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e634c59873)) (.fork (leaf 0x15a2744688b) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xe25bd24e)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1fe37c6789f)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xc758730c)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x14620c11803)) (.fork (leaf 0x13e2744d893) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xfcdf225c)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 10 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 17 6 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 14 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 6 5 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 21 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x19e32c4784f)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1318b2))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1422741081d)) (.fork (leaf 0x1422744a88d) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xee1cc33837) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xd2d9e33a)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1c23646a8c9)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x138840))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xb355f2bc)) (leaf 0x16e2bc53827))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1a22c448889) (leaf 0x1478de))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xea5cd252)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ea3646a8d3)) (.fork (leaf 0xee1a433863) (leaf 0x110619430))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0xee1cc33863)) (.fork (leaf 0x14227c4e821) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ee3cc59873)) (.fork (leaf 0x19224444809) (leaf 0x144e82502))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xdfdb824c)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1021c436869) (leaf 0x12c651278))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xc3d802fe)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x2102202402803004)) (.fork (leaf 0x1b22644b889) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x12e82c)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 9 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(prev h 0 7 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 16 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 13 5 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 5 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ae35469853)) (.fork (leaf 0xe619c31823) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1722d41c835)) (.fork (leaf 0x14227c4d897) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1fe3bc678af)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xe214426849) (leaf 0x12581a)) (leaf 0x1762cc49833)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1da1b43584d) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xbc5712e0)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1aa2d44e895) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xf1ddc256)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1b235c63857)) (.fork (leaf 0xd219c32849) (leaf 0x115623444))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1622bc568ab)) (leaf 0x1662ac51883))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f23d4798e5)) (.fork (leaf 0x15e27c4788b) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xe45c1380)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1e6394718a3)) (.fork (leaf 0x1ea1d439865) (leaf 0x13466127c))) (.fork (.fork (leaf 0xa212422809) (leaf 0xcb58f240)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1b62744d88b) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xff5f73ec)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 89 [93, 73, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(prev h 3 4 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 18 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 14 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 7 6 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 22 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1a233c6384f)) (.fork (leaf 0x1be17c2b81f) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1422744d895) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1ea3b472865)) (.fork (leaf 0xf21dc33837) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xda1742680d) (leaf 0xd159b244)) (leaf 0x1822c456831)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1b235c6a899)) (.fork (leaf 0xde1b43582b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xb155b2b4)) (leaf 0x1ca2b452825))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ea3545a875)) (.fork (leaf 0x16224446889) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x129822)) (leaf 0x1762ac4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e636c698c3)) (.fork (leaf 0x390360680ca18822024) (leaf 0x134838))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xee1cc2b853)) (.fork (leaf 0x14227c4e899) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1f63dc79873)) (.fork (leaf 0x18624c41803) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x12689c)) (leaf 0x16e2cc53837)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xde1ac2782f) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x11e88c)) (leaf 0x1da2c45688d))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x6a054)) (.fork (leaf 0x16e27c4b817) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xf7de825a)) (leaf 0x1c631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(inc h 9 4 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(prev h 0 3 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 20 4 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xd619c31843) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x720dc1a833)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1021e43a839) (leaf 0x13d673282))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xd85a9248)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1f63746d85b)) (.fork (leaf 0x1da1b435865) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xb956b236)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x12b8a6)) (leaf 0x17a2b44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x114621440))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x14227c4e89b)) (leaf 0x16629451883))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15e2444788b) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xe35bf37c)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x2023846c8d1)) (.fork (leaf 0xfa1d439865) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x120890)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x15222414809)) (.fork (leaf 0x13e2744d81b) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xfe5f525e)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 11 4 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 2 5 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(prev h 14 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 22 3 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xce19431823) (leaf 0x106605262))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x7e0dc17827)) (.fork (leaf 0x1422744681d) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xfe1dc2b837) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xd4da2246)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b235464859)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xb5563234)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1161f7)) (.fork (leaf 0x16625c49883) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x12a8a4)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xde1a433827) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x2023fc4087f)) (leaf 0x1822844f891))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1f63cc69873)) (.fork (leaf 0x11e23445883) (leaf 0x145e84506))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xe0dba24c)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13d84a))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x11f88e)) (leaf 0x1de2c4578a7))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1722844c889) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xfb5ef3dc)) (leaf 0x388350660c818a30842044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 10 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 1 4 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 13 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 21 4 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1e6354698c3)) (.fork (leaf 0x1ca19431825) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xea1942a845)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x2023c4768e9)) (.fork (leaf 0x2022043e841) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xe214426811) (leaf 0xdbdb035e)) (leaf 0x1ee2fc5c8b7)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b634c4d85b)) (.fork (leaf 0xe21bc35867) (leaf 0x126645274))) (.fork (.fork (leaf 0xc611421803) (leaf 0x11d80a)) (leaf 0x1762bc5582b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x7)) (.fork (leaf 0x1ae2644b893) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xf3de0258)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ee35c63897)) (.fork (leaf 0xe21a433829) (leaf 0x11762726c))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1ea3946a8c5)) (leaf 0x1ca2a4528a3))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x15e27c4780f) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xe65c5250)) (leaf 0x17a2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1d2394718a5)) (.fork (leaf 0xf21d42a835) (leaf 0x13f84e))) (.fork (.fork (leaf 0xd214424809) (leaf 0xcd593242)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0xea1541a815)) (.fork (leaf 0x1b627c4d893) (leaf 0x14f86e))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x130830)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 12 4 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 19 3 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 15 4 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 8 3 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1be344678cb)) (.fork (leaf 0xbe15c2781f) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ca38c52865)) (.fork (leaf 0xf21dc39857) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xda17426845) (leaf 0x122894)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1d21a433829) (leaf 0x1378be))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ea3cc728e3)) (leaf 0x1ca2d4548a5))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1a224447889) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xe7dc8250)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1e635c698c3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xba16c2a853)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ea3cc71873)) (.fork (leaf 0x18622c41803) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xae15429813) (leaf 0xdd5b3364)) (leaf 0x17e2dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xfe1bc3584f) (leaf 0x12964b276))) (.fork (.fork (leaf 0xca13422843) (leaf 0xc157b2f4)) (leaf 0x17a2c45688d))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x5b036)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x12d8aa)) (leaf 0x18e31461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 103 [104, 101, 111] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(inc h 15 7 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 12 7 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 4 7 (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1e234467851)) (.fork (leaf 0xe619431823) (leaf 0x10960b414))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1622b41882d)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1d239464869)) (.fork (leaf 0x1021e43a869) (leaf 0x141852))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x124898)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ba36c6585b)) (.fork (leaf 0xda1ac3284d) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xb8569236)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1fa3ec798db)) (.fork (leaf 0x16a2744a893) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xeedd63aa)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x17e2dc4f897)) (leaf 0x14227448821))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x15a2744680d) (leaf 0x148689510))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xe2dbe37a)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x116a2b)) (.fork (leaf 0xf21d439865) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xc8589310)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x12222408809)) (.fork (leaf 0x17627c4e89b) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x12f82e)) (leaf 0x38c3986b0c818e30843046))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 2 3 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 17 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(prev h 14 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 6 7 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xe619c32863) (leaf 0x105e04262))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x15a29416825)) (.fork (leaf 0x1422744a81d) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xfe1dc33857) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x123896)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1c23646a859)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x11de34270))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xb4561234)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x12e25449883) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xeb5cf252)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ba35469855)) (.fork (leaf 0xee1bc34867) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x2023e440879)) (.fork (leaf 0x1c22844f899) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1f63cc718b3)) (.fork (leaf 0x19226444809) (leaf 0x145683504))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xe05b924c)) (leaf 0x1ee2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1c237c6789f)) (.fork (leaf 0x1021c434831) (leaf 0x12d653278))) (.fork (.fork (leaf 0xae12423843) (leaf 0xc4d82302)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x2402803004003004)) (.fork (leaf 0x1722644a889) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xfadee25c)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 1 2 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 16 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 13 6 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(prev h 5 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 21 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xe61ac31823) (leaf 0x1338b6))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x20230440841)) (.fork (leaf 0x17e2844f88f) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x2023c4778e9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x142854))) (.fork (.fork (leaf 0xc214426811) (leaf 0xdb5af24a)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1b634c6585b)) (.fork (leaf 0xda1942682d) (leaf 0x125643484))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xbd5732e4)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x5)) (.fork (leaf 0x13e2644b893) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x12c828)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ee3646b857)) (.fork (leaf 0x1d21a433865) (leaf 0x1368bc))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ee3cc5b8b3)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x19e2bc4788b) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1288a0)) (leaf 0x17a2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1ea1d439835) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xd212422809) (leaf 0x121812)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xba1540e815)) (.fork (leaf 0x1b62744d81b) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xffdf83ee)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 12 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 3 6 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(prev h 22 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1de37c678cb)) (.fork (leaf 0x1021842f821) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0xbe16c0f81b)) (.fork (leaf 0x17a2744d895) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xfe1dc39857) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xd1d9c336)) (leaf 0x1e22c456831)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1b235c64859)) (.fork (leaf 0xde1ac3182b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xb255d2b8)) (leaf 0x16e2bc548a7))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f23dc798b7)) (.fork (leaf 0x16228448889) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xe95cb252)) (leaf 0x1f62ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xda1ac32863)) (.fork (leaf 0x1822844f89d) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ee3cc71873)) (.fork (leaf 0x13224444809) (leaf 0x144681286))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xdf5b724c)) (leaf 0x1ee2fc5b8a7)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1c23746a89d)) (.fork (leaf 0xde19c2782f) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xca15424845) (leaf 0xc357f23c)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x7506a)) (.fork (leaf 0x1422644b889) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xf8dea25a)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 103 [101, 111, 119] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 9 5 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(prev h 0 5 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 16 3 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 13 4 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 5 4 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 20 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1c61ac33863) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xea1cc1a833)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1da3945686d)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xd95ab248)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1be36c6985b)) (.fork (leaf 0xfa1b43582d) (leaf 0x13a844))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xba56d236)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1aa2744c895) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xf0dda256)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xe21a433865) (leaf 0x114e22442))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1da394568a5)) (leaf 0x16629c51883))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x19e27c4888f) (leaf 0x14968b514))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xe3dc037e)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xea1cc32855) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xb212423809) (leaf 0xca58d240)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0xba1340e80d)) (.fork (leaf 0x1b62744d893) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xfedf63ea)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 11 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 2 7 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 18 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 14 6 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 7 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 22 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xd619431843) (leaf 0x107607262))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xee19c1b827)) (.fork (leaf 0x1ba2844e81d) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e23a472869)) (.fork (leaf 0x1ee1dc33857) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xd5da4246)) (leaf 0x1762d459833)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1f23646a859)) (.fork (leaf 0xe21b435865) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xb6565234)) (leaf 0x1722a452889))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x2023e4748d9)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1488e0))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xed5d3254)) (leaf 0x17a2ec5683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1ea3646a895)) (.fork (leaf 0xce18c23827) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x17e2bc4f88f)) (leaf 0x14227c48821))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e638c698b3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x146685508))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x12781e)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1be35c6789f)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xc6d8623e)) (leaf 0x1de2fc578a7))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x11620c05803)) (.fork (leaf 0x1b22e44c889) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xfbdf03de)) (leaf 0x19e324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 10 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 1 6 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 17 4 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 6 4 (by decide))⟩,(up h 87 [83, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 21 5 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1e635469853)) (.fork (leaf 0xda1a432845) (leaf 0x10d613266))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0xde19c27847)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x20220438841) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xdc5b1360)) (leaf 0x1722dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1b632c4d85b)) (.fork (leaf 0xfe1bc35867) (leaf 0x13b846))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xbf57723a)) (leaf 0x15a2ac5288d))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x4e01c)) (.fork (leaf 0x1ae27c4c897) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xf4de2258)) (leaf 0x1fe2fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ae31c4b857)) (.fork (leaf 0xf21a433849) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1be36c678cb)) (leaf 0x1ca2b4528a3))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ea3cc72875)) (.fork (leaf 0x19e2bc4780f) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xe6dc6250)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1da394718c5)) (.fork (leaf 0xfa1d42a835) (leaf 0x13666527e))) (.fork (.fork (leaf 0xda14426845) (leaf 0xce595242)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0xbe15c0f817)) (.fork (leaf 0x1b627c4d88b) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x101dfc260)) (leaf 0x1b633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 12 5 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 4 3 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 19 5 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(inc h 15 5 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 8 5 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 23 3 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1121cb)) (.fork (leaf 0xfe17c2b84f) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x4207c0e81b)) (.fork (leaf 0x1b627c4d81b) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1ca38c62865)) (.fork (leaf 0x1ea1d432835) (leaf 0x13766727e))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x122814)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1d21a433849) (leaf 0x13783e))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1f63cc6d8d3)) (leaf 0x1ca2b4548a5))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1f23d4728b5)) (.fork (leaf 0x16224447889) (leaf 0x14685c))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xe75c738c)) (leaf 0x1762cc5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1b635c69893)) (.fork (leaf 0x1ca19422825) (leaf 0x10de14426))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xb215c2a853)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x14622c41803) (leaf 0x14267d284))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xdd5b324a)) (leaf 0x1ee2e45b837)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1de1bc35867) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xc0d7a2f2)) (leaf 0x1622b45288d))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x5702e)) (.fork (leaf 0x1ae27c4b893) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x12d82a)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(bitC h 36 1 2 (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(prev h 15 6 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 12 7 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 4 6 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1c234467851)) (.fork (leaf 0xe619431843) (leaf 0x10960b264))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xde1ac1782b)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1f23a472869)) (.fork (leaf 0x106a0b) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x124818)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ba36c6589b)) (.fork (leaf 0xfa1b435865) (leaf 0x12163b272))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xb7d68236)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1aa2644a893) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xee5d53a8)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ba3544e895)) (leaf 0x1822844e891))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x15a2744888d) (leaf 0x148689288))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xe2dbe24e)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xc7d8830e)) (leaf 0x1de2fc5782f))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x18620c21803)) (.fork (leaf 0x13e2744d88b) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xfcdf23e2)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 2 2 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 17 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 14 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(prev h 6 6 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 21 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1de33c4784f)) (.fork (leaf 0xd619c32863) (leaf 0x105603262))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x14227c1081f)) (.fork (leaf 0x17a2844e895) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xee1cc2b837) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x123816)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1c23646a899)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x1388c0))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x11a804)) (leaf 0x15229c52889))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x340580a012223846010) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xeadce252)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1ba354698c5)) (.fork (leaf 0xd219c31827) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x2023c440871)) (.fork (leaf 0x1822844f899) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1f63cc718d3)) (.fork (leaf 0x15226444809) (leaf 0x145683286))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xdfdb836e)) (leaf 0x1ee2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1021c434851) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xc4581300)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x610a212422843084)) (.fork (leaf 0x1422644a889) (leaf 0x14c868))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x12e8ac)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 16 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 13 5 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(prev h 5 6 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1b6354698c3)) (.fork (leaf 0xe61ac31843) (leaf 0x133836))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1722dc1c837)) (.fork (leaf 0x17e2844f897) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1de33c5786f)) (.fork (leaf 0x1021fc3783f) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x12589a)) (leaf 0x1722d459835)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1be36c4d85b)) (.fork (leaf 0xfa1b43284d) (leaf 0x125643274))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xbcd722e2)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1aa2744a815) (leaf 0x14a864))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xf25dd256)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ee3646b897)) (.fork (leaf 0xd219c32829) (leaf 0x13683c))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1ea3cc5a8b3)) (leaf 0x1c62cc51883))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f23d4798d5)) (.fork (leaf 0x19e27c4788b) (leaf 0x1458da))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x128820)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1e639471863)) (.fork (leaf 0xea1cc2a835) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xb212422809) (leaf 0xcbd9031e)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x7a0d40e815)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xffdf825e)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 3 5 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 18 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 7 7 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 22 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1de3446784f)) (.fork (leaf 0x1021842f851) (leaf 0x103e00260))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x13a26c4a88d) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1da39462865)) (.fork (leaf 0xf21dc2b837) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xd1d9c244)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1b235c6a859)) (.fork (leaf 0xda1ac3182b) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xb1d5c2b6)) (leaf 0x15e2a4538a3))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1a224446889) (leaf 0x15069928c))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1298a2)) (leaf 0x1f62ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1e636c69893)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1348b8))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x20238440861)) (.fork (leaf 0x14227c4e891) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x18628c41803) (leaf 0x1438d6))) (.fork (.fork (leaf 0xb615429813) (leaf 0xdedb624c)) (leaf 0x16e2cc4b837)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1fa3746d89d)) (.fork (leaf 0xfe1bc3384f) (leaf 0x13c848))) (.fork (.fork (leaf 0xca13424845) (leaf 0xc2d7e23c)) (leaf 0x1da2b45288d))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x72064)) (.fork (leaf 0x13225c4a889) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xf85e925a)) (leaf 0x1c631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 9 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 0 4 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 13 3 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 5 3 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 20 5 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ae354698c3)) (.fork (leaf 0xd619c31823) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x7a0ec1a833)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1021e42c839) (leaf 0x13de74282))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xd8daa248)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xfa1b43584d) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xb9d6c236)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x16a2744c895) (leaf 0x159eac292))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xf05d9256)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x17e2ec4f89b)) (leaf 0x1c629451883))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x15e27c4888f) (leaf 0x14968b288))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xe3dc024e)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x2023846c8a1)) (.fork (leaf 0xfa1d439835) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xa212423809) (leaf 0xc9d8c240)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x19222424809)) (.fork (leaf 0x1762744d893) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xfedf625e)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 11 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 2 6 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 18 3 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 14 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 7 3 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 22 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xe61ac32863) (leaf 0x106e06262))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xde19c17827)) (.fork (leaf 0x1ba2f45089d) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e23a4728a9)) (.fork (leaf 0xee19c2b837) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xd55a3246)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1f23646a899)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11f637270))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xb5d64234)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x2023e47b8e9)) (.fork (leaf 0x16626c49883) (leaf 0x148860))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xecdd2254)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1b235462895)) (.fork (leaf 0xd219c23827) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x17a2b44e88d)) (leaf 0x1c22844f891))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f63cc59873)) (.fork (leaf 0x13623445883) (leaf 0x146685286))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xe0dba372)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1be36c6789f)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xc658523e)) (leaf 0x17e2bc5582f))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1b22844c889) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xfbdf025c)) (leaf 0x1111c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 10 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 1 5 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 17 3 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 13 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 6 3 (by decide))⟩,(up h 87 [85, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 21 5 (by decide))⟩,(bitC h 33 1 2 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1e635469893)) (.fork (leaf 0xea1b434865) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0xbe15c27847)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x2023c4748d1)) (.fork (leaf 0x2022043c841) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xdc5b124a)) (leaf 0x1722dc53897)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1f636c6585b)) (.fork (leaf 0xe21bc3582f) (leaf 0x126e46274))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x11d88a)) (leaf 0x17a2b4558a5))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x87)) (.fork (leaf 0x16e27c4c897) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xf45e1258)) (leaf 0x17e2dc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ee35c63857)) (.fork (leaf 0x1d21c434867) (leaf 0x11762744c))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1be35c678c7)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x19e27c4780f) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xe65c5388)) (leaf 0x1f62f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1d239471865)) (.fork (leaf 0xfa1d432835) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xd216424809) (leaf 0xcdd94242)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17627c4d88b) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x1308b0)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 12 5 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 86 [85, 82, 94] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 19 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(prev h 15 4 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 8 4 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1a233c6584f)) (.fork (leaf 0x1be17c2b84f) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0xba16c0e81b)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1da3a472865)) (.fork (leaf 0xf21dc33857) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xd0d9a244)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf21a432849) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xb0d5a2b2)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x14224446889) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xe7dc838e)) (leaf 0x1762cc4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1e635c69893)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x10e615428))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xbe16c2b853)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1f63dc798e3)) (.fork (leaf 0x14624c41803) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xb615429843) (leaf 0x12681c)) (leaf 0x16e2cc53897)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xfe1bc3582f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xca15422843) (leaf 0x11e80c)) (leaf 0x1da2f4588ad))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x6704e)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x160eba296))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xf75e725a)) (leaf 0x19631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(inc h 9 3 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 0 2 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(prev h 15 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 20 3 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1a233c48851)) (.fork (leaf 0xe61ac33863) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1622bc1882f)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1d239454869)) (.fork (leaf 0x1021e43a859) (leaf 0x1418d2))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xd7da8248)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1f63746d89b)) (.fork (leaf 0xda1ac3282d) (leaf 0x12263d272))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xb8d6a236)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1aa2744a893) (leaf 0x149862))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x12b826)) (leaf 0x1fa2f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x398370680ce18823026) (leaf 0x11462126a))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1be35c4f897)) (leaf 0x14e29451883))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x13e2444788b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xe35bf24e)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x2023846e8a1)) (.fork (leaf 0xf21d439835) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x120810)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1322240c809)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x12f8ae)) (leaf 0x1151c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 11 3 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 2 4 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 14 5 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 22 1 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xce19431843) (leaf 0x105e04406))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xea1941a825)) (.fork (leaf 0x1ba2844e88d) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xfe1dc33837) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xd45a1246)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1f23646a8c9)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x11e635270))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xb4d62234)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x112a23)) (.fork (leaf 0x16625449883) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x12a824)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xde1a433847) (leaf 0x11161b268))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x2023f44087d)) (.fork (leaf 0x14227c4c821) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1f63cc71873)) (.fork (leaf 0x1922a444809) (leaf 0x145e84286))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xe05b9370)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1e61dc39863) (leaf 0x12de54278))) (.fork (.fork (leaf 0xce12423843) (leaf 0x11f80e)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x640a813024043084)) (.fork (leaf 0x1b22644a889) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xfb5ef25c)) (leaf 0x1ca35462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 10 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 1 3 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 13 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 21 4 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1b635469893)) (.fork (leaf 0x1ca1d432863) (leaf 0x10c611266))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xda19426845)) (.fork (leaf 0x13e26c4b88f) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x2023c4778d1)) (.fork (leaf 0x2022043f841) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xdbdb024a)) (leaf 0x1722dc59837)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1f636c6989b)) (.fork (leaf 0x1da1b42682d) (leaf 0x125e44274))) (.fork (.fork (leaf 0xa611421803) (leaf 0xbdd742e6)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x85)) (.fork (leaf 0x16e2644b893) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x12c8a8)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1b235c4b857)) (.fork (leaf 0xe21a433849) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1f63cc5d8b3)) (leaf 0x15a2a4528a3))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xe5dc4250)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1d2394718c5)) (.fork (leaf 0xf21d432835) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xb214424809) (leaf 0x121892)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x13a2540e815)) (.fork (leaf 0x17627c4d893) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x1005f93f0)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 12 4 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(prev h 3 7 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 15 3 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(prev h 22 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1de33c6584f)) (.fork (leaf 0x1021842c851) (leaf 0x131832))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17a2744d81d) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xee1cc33857) (leaf 0x140850))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xd259d338)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1b235c4c859)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xb2d5e2ba)) (leaf 0x16e2bc538a3))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1a228448889) (leaf 0x14785e))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xe9dcc252)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1b2354698c5)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x110619268))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xde1ac33863)) (.fork (leaf 0x1c22844f89d) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ee3cc69873)) (.fork (leaf 0x15224444809) (leaf 0x144e82286))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xdf5b736c)) (leaf 0x1ee2dc53897)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1021c43786d) (leaf 0x12be50278))) (.fork (.fork (leaf 0xca15426845) (leaf 0xc357f2fc)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x79072)) (.fork (leaf 0x1722644b889) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xf95eb25a)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 9 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(prev h 0 6 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 16 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 13 4 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 5 4 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 20 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ae35469893)) (.fork (leaf 0xe619c31843) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1e23bc678af)) (.fork (leaf 0x1021f43a83d) (leaf 0x13e675282))) (.fork (.fork (leaf 0xc214426849) (leaf 0xd9dac248)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1be36c6585b)) (.fork (leaf 0xda1ac2682d) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1021041f821) (leaf 0xbbd702de)) (leaf 0x15e2b45582b))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1aa2d44c895) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xf15db256)) (leaf 0x1822fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xf21a433865) (leaf 0x11562326a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x17e2dc578a7)) (leaf 0x1c629c51883))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x19e2bc4888f) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xe45c124e)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1e6394718c3)) (.fork (leaf 0xea1cc32835) (leaf 0x133e604be))) (.fork (.fork (leaf 0xd212423809) (leaf 0xcad8e240)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x13a2340e80d)) (.fork (leaf 0x1762744d88b) (leaf 0x14e86c))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xff5f725e)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 11 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(prev h 3 3 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 18 5 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 14 7 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 7 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 22 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xd619431823) (leaf 0x1328b4))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xda1ac1682b)) (.fork (leaf 0x13a2544681d) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1ee1dc33837) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xd5da4346)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1b23544c859)) (.fork (leaf 0xe21b43584d) (leaf 0x139842))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xb6d66234)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x2023e4748b9)) (.fork (leaf 0x13a2644a893) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xeddd4254)) (leaf 0x1822f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610f) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xde19c23827) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1be33c4f88f)) (leaf 0x1822844f821))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e638c69873)) (.fork (leaf 0x15a2444688b) (leaf 0x144858))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x12789e)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13065927a))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xc758723e)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x12620c09803)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xfc5f13e0)) (leaf 0x1ae324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 10 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 1 7 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 17 5 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 2 (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 6 5 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 21 6 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1b635c698c3)) (.fork (leaf 0xda1a432825) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xee19c2b847)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x20220430841) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xdcdb224a)) (leaf 0x1ee2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1f636c4d85b)) (.fork (leaf 0xde1ac3384f) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xbfd782ee)) (leaf 0x1da2f4568ab))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x4f01e)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xf55e3258)) (leaf 0x2023045f8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ee35c4b857)) (.fork (leaf 0xf21a433829) (leaf 0x11862926c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ea3cc6a8d3)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x12223c46889) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xe6dc638a)) (leaf 0x17e2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1da39471865)) (.fork (leaf 0xea1942a835) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xced96242)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x13e25c0f817)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1025fd260)) (leaf 0x1b633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 12 6 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(prev h 4 4 (by decide))⟩,(up h 86 [85, 94, 118] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 19 6 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(prev h 15 5 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 8 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 23 4 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9aa137c1d104dd0e661ce8399035911ce3cf87a513b511c64e7896b1506259a22ec41509c5116e21384518a22136221cc8850871112e46288c313b5111e1ee83c708870d6c1ae81a6887705c44328439911206ba21bc6e9084e130c24c4119822e04640d6442194621cd2207c98912fe137a206c51309b1102e415882f035110261ac8357034d0fae1168a1d04510f9640d89c682e32724430817110c90f8e15b83d586960d1c0d343bb864a0cac0d643b99c8e395a146c28d19550ede1468ca887670a3465343ab851a32921d3c28d194507860f08bc0874707845df43a183c22ef21bdc1e117750dbe0f08bb8843f087c5d9435f843e2ec21a6c21f175d0c5e10f8bac860f087c5d54245848a2e52180c24517250bee1228b9085f309145c742f7848a2e3217ac00b17090bce1298b2c85e3094c59542ef84a62ca2176c253164d0bae0748b0a8493092457d42e984922be2126c24d15d909561268aea83df2b7412a81ef159d0b7612a8aca85a726ec3f24155936a055201fc9b5007d0b3616987d713950aee4bf85b10e690ae641a883d07f60f1215bc3d7078d0ad63778a610dd90ac62ff89ad0f1d0abe1a981a6855b271c25f82ab85ca0c62154c6f10d021b52150c6590cb6276a14ec1b70b5220dc2ce428d993e00046504035861600d4189428993821b5452d86d2849f2c0c582808d8b6602344e44245971206e45c5421f974e2ea40b541f1972e28545cc41ed97862f140c8c19113821aba0f0cbb5037a2eda0e4cb7516e62d1c50840f796ba03da005c00b16de2d740e5800b0426094c5b781c9163a2cb459f800b04a603a45b781c916e22d545ab8b4716762cac1448b1a83972cc45078b3283932d7458989ff1629002e14681e104a62cbc1098b21049e2c441248b01048a072c0f681f1043e07240058e551ca62a42005c00b153d07260e48aac843f087c55b41f183e22b120f6c1ed15a9072e0e58ae4848b091457941e184a6084c0748249049a2d0c5a28b33165a2c7458f8b15161a2bec576829d03de07845668acf15922af40758aba853b2b7456c8636851b094c10980e916b22d6c5a38281167e2cb458f828996162c0c4fb8b0485032d1c5988a091665095612a8ab903622aea12ac1e11579094e59181bb1649084e074824f161d03a61298255042607bc0f08adf15c22b645668acf15922af40748aba84ab0934577425384922bf2127c24f049a0914578424f84922bfa126cae700062ba2124caf5036e2bda122c1cb04262b8a0e5c1ed03962b4a0f6c1f103da2b0a0f8c21f03e22ad210fc21f048a394c7288a8e848b002c54e421f83922aaa109c1cb03de2b420e5c1ed03962b020f6c1f103da2aca0f8c1f1042639447278a8c8427002c54d41f183922aa20f7c1cb03c22afa0e5c1ed03962ac20f6c1ed03de393c7268a8a83df002c54c41ed83922a9a0f0c1cb155e07840f68e4b1c922a1a0f6c00b152907860e48aa28397072c0f08e4d1c962a220f0c00b152d072e55281c993722a82005c9b5152500260048a590015071e0048a57001507160048a55001507060048a53001506fe0048a4b0015001e0048a350015001600289eb000d06f600289e9000d06ee00289e7000d000e00289e5000d000600089e3000506e600089e1000506de00089df000506c600089dd000506be4dd89b713ad06b64dc89b513a906a64db89bb13a5069e4da89b913a106764d0800a8327267c0054189933a002a0c2c99b0015060e49d800a830324e4005417f926e002a0bec8eb001505ee474800a82f31fec00341778ff2001a0bac7f7000d05ce3fa800682e31fcc003416f8fe2001a0b6c7ef000d05a63f6800682c71fac00341618fd2001a0aec7cb000505663e28002829f1efc005414d8d4a001a0a3c6a1000d050634f8006827f1a5c003413d8d2a001a09dc693000d04e63398002826319c4001412f8cde000a095c66d000504a63358002824f19a400141258cce000a091c5dd000d04862ed8006823f175c00341158baa001a089c5d3000d04462e88006821f1734003410d8b96001a085c599000504262cb80028203165400140ff8b22001a07ec58f000d03e62c6800681eb162400340f18b0e001a077c585000d03b62c0800681d7156c00140e98ab2000a073c0070aae0012072c0070aaa0012071c0070aa6001206dc0070aa20012067c0070a9e001205ec0070a9a001205dc0030a96000205bc0030a8e000205ac0030a8a0002059c0030a860002058c0030a820002057c533001102b62978008815714a400440a98a4a0022053c4cf00110296205800881430bec002409585f20012042c2eb000901e615d800080eb0ae40004073856e0002038c2b5000101be158800880db0abc004406b85560022034c2a90011019e0be800480cb05ec002406382ee0012030c1750009017e0b8800480bb04ec000405b816e001202cc0b30009015e058800480ab02b4002405381560012025c0a9000901160528004808701c4000403580d60012018c067000900ae0318004805300ac000402780520002012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x6dc2ce41cb801214d2061c2fb01862df45b98b750ca1030e35282ef16ba072c1778b5d0d4a030c1268b4f166a0bb4303824f05d2095436082dd158e27bc56441cb968e2d340e5824c81872cc40618b328edf074414a82708b23357c2c88d60835706ac4e0476d81ae034c0d3476b935a0f123b4cbf90df22fea3b3c41f034d1d9600485348eb7224c44d89da8d831b0456d42ef85de2d9a278c4f11c391d662788e1a8d4b0bbc5b4424f849e2c1a303c6a5162d0b2e11a8233035a0b2c30383128eaf027c15182228d4303740ed86a08e9b086450b821c865b343c1968d108d4306dc1a586a08e8f31243b28c4a8e73357c4458d608e631ed42b586ee8e4700140d6471d990a0a64641470d98ae31646248c4b187a28cc61a4709912a276a370c3c5140e0f3a36fc2e508d50c3e18989ed061d1b464e6842b0d8f130424746c593920e644e4833f07ae0dca318c0d904e1182619f83ca8abb271c1ff804889c3272c16784ff08891146443888313b50ed64168831070f11444e7431d813e0bd628d822285e308c411542eb84fa099a0f4c1eb03d2069a140c4e1139d094e0c78266848b0ed444589c8843f15dc2bc8213863a271a0f8c9cb083612942224153836215720a8c15102a627020f0c3871a9503de41b8833035103a61cd839713b1002e0f886c503c2087c1248ba5048a0bc4175800b01d2084c1298b8516e62e1c598828101ee2ccc5ba8b050c1103de5858b1f01ee2ccc5ba8b150c6103de5968b1b16562d045aa80f716d50bae1758b3b05ea07245a842f185ea07241788b5516da002c5c346c583da2f3a0f8cbe317c21b145e881f117a51b161248ba106be0e8c180c1ed1799092618086c505de2db412482f116ad1b165c182ef16ce2d745c08b7514262dca177c24916a62d44140824d83de2cda124c1ef05d62cf20f7c2ef0d8a1b1c124824d0d8207ba363c24f16111b163528b188d832b642bc8ad68d7f32440038c928d7b332c0028ccc8a67363c2038d90896f12dc29989cb1bde24b46f844b7938237bc25b8df08a6737bc2548df089e313c470c84f51c2d13c64e585331c3213c470b45338a66273a35dce37038e38e2179ce3f00123902178c2eb16820bcc352821316390bae17886bb049e0baa35dc6a516351abe65f82e719791a9658980a316291a8e6848d1d1a3e343c6888d03148233e2350c08100ed1a7e2b086248d3b06bc0dd81ac8d370b7c15e46998faa21a234bc5630dad1a564e5816d02c22432349c001058a0af2348c5ab0e6916361ef83d70b1a18a2344c9cb02ee05bc48846858bc615842ae46739076169c2ce46338c6618a2338c9cb138e1f5448b816d02ee205a337c8e50fcd19b60b580a30ea2088a335c5e10bc606a2334cdd308f6375207fc6e9027a03fc0d746679392198c53f88668ccb272c4898a791229048608881210c79198e42f89c8827b1b9409e86e88cc30cf419981ac8cbf1ee434786e48cb7146c2cd8599012e06b22cdc15f0b3519666af8d61073e22744e44639939e258c53f896a855f0d3c1574637939a12fc24c44f189e218d627a89ca8c5f1ed431d4049938e0eec0d68049063d188e36889c08c43271c202804f063113d64be84f5139d187e31f810f0c37192c0d74607846208cc11b81ad065e174c4ec460583a607540d34095862600d44e5844d088a025403381ac8bbf03641e445dd92f2272a2edc49f095627622ecc1e303420a5413245d789f208dc10c45d582ca088a2e9c49f06620c4a2e8c1d500ed051611981d3028a08722e7c0c50192069a2e6c4350866069a2e5c9c70642101a2e4c9790b6516fe4e4886514f2219a087c63f021e18ea2d9c8611391168e48789ca8b3708cc1154599844608a40308597846a06b22cac899113e06ba254c4a9139914ae289852a8943212c25045339c2e386429989811391161e25f85868b23223c44681ae8b1f13fc1b6458d8b5a272218dc31b138d162e5ff8c148473312411c8c4a8b13236c460458785ca0c8a2c2ca5f0c89160e4e68427097e156a2c0c8691391049e0848127035115fe4e684270982156a283c98d0a0d15f62cf84b48af719f433a4541939a12fc2a0455b891e27320e0ce0303823812137c7990f5209bc2acca2f04cd0e7e6af839f1ac1155e4b38a7712d915561e48a450789154e6998d468aa3366c0df8d9c8a9b388c2a6454f91b615161a883c48a87183430985450a8514a62948e2c8a9b14a4715440791c6101c4e3454b8bce189a270c4e1145a13622a4c5450c81151e1348a2b04c9151652e86428a87183430986408a83104c247453f91c615dc28f453d8bc2167229dc41b139514e64e086f10cee1b5a29bc6f30dee276a23acdd308ea3752299ce170a023862297c933091d14b640f8a61103914ae0eb84e28a53389c0e28e288a4f15dc28645258e5e1cb40d4451f8c7629a431e450d8f6a179431d45079322276a282c72b0e5206a227bca47078d13760f3826489ab1b9453886e689a71894534862284df1ea413744d193821b3c53886cc899f262c4c789da899b1f8c40a44cb82f206ba21dc43b139112d6425872b0bda1672250c84903510c7e4e3831f147a0c6a18fc31f138d127639389ce891b0714296415382a61a244e544878982130c372447f83721c7c33d867488fb273c38f847992fe259223bc27903ba) (ReplayFast.packedGroup 6 0x1924314493b8f0605cc2d14939894a244a49bc5130a421a9249ac42d0826109c4e586c592f60bea033c9c913960b3c222844d00ce1b1248bc22b140208b248ac4f305070a0c17d49138922288c3c34767883a1d9a488c2c30f7d1fa617187be88630b1c3df442f886210bc0d3450181b20fec1e844f5813a01f43f4428389ea14044e541ab93820a0c0a481aa921f10ac472490d8bee093247bc8ef11e206a2479c8ef11db1f8c3e648eb9ad635b41cf8d5311d334d469f48e7894a2734209863691cb146c0b2846091c736dc6e343ab9b56361c1d548e19ac635d2428c5b71aa9207e69d8d54903b34ec6a7481b9a2a34aa40cc2e919fd205e6748cfe8d7f33a468246bd8d7e1af240acc4f18c5200e6278c6890030dbc61c47fb984630e23fccc23187d0c1e1838c1480ff01fc5f847f797ae2fc238ec07f17d51aee5eb8bea8d5f1a7440f8d648d3b16dc40e8d508b6f16dc40d8d3c8b6f0e9c40c8d2c874f0c5c40b8d16862f0ba438e8d0085d316dc1748317074e32d22dbc6af19d50ba62be82e9102a31ea2bec53d1006319229ec52310023142291c36f0ff630ea1b7c36f0ff230921b7c3070fee305a183c1ed06de30020f6c07f060e2fb203fc2f703da2f62016c1b1009e00b203bc1b7018a01fc0f28076867b0cf4410882706661a72278c8470b4a06dc39085c30a7912de0db85b70af9055e291815683df07bc428425583de2d8c12a86bb16f50bde0f782f7096e2d920e0c1c109e11b0636084f0907b070441e48c98d8220f2459cdd11bc122b66e78de0914337446ef489d9b9e377a44dcdb11b85223e6d88dc0911b35fc1db48819aba35c243ecd5b1ae121ee6ae8d6e90f3356c6b748699a663522433cd0d1a4121966868d2290c70e8467a428d98de0a32430cc710519217e6238c5a90bb311462d485b988e317242ccc1d185d002e0058c0c90af002c605485196c60bda0f7c85103de2ce2428cb35169d0bce71882f2874738bc179435f9c6238d2180ce2f1c69030e0618bf485bb030c5f9400b8186002c5fb424985ba2f6a061c85106020e8c1af80c304922e8a428c2dd17bd213e16e8bdc85e738cc17945299c4a14a2278ce1509e120f670984f08eb338443ac48319c1e1d620e0cded03811b066f581c08c0f37a436045519bce181a1dbcd8d076d0ece6c583b28a6736242a885331b2915462a88da0903f353440ecd39103734a440ccd13102f33f438ec6af19cd0e8665d83a086f732e41bd434d996e0d3235eccb3062d1abe1d3871d0d7a32c43578cc08d7b1af4667471d99b2336a146cc8105190be663f82f885db31f417646bf98f20ba21d3c815074e1afc63b871d190d1afe35f8c94902b3184401cc4d100330dc3fdcc210ff3304c3fbcbfd06df2fa4183c1ed17a90bde5bc825483db1aec0f6836f060e2e6c5bb82f683db07b45e346bb96c212de59a8b4a849f2b2412743b9958e093a179c3b905e61aec71e42f385e639121dcc3b9096e1aec71d44b785e6390a0e0c1c11c0212dc6fb41c18382382a360c6c11bfe12dc6fa46c183823822303c6071bfa12dc6f946078382381a1dbc3b70a6636621dbc5511b490ece1d985331b2d0ece2a88da287570eac2998d92875715446cf43a187420eac3578cc887571af466b43a199b2338a1bdc37b07421abc66343a18d7a33521bdccd919c10d361a6837b0d5e33121bdc6bd19a50d3666c8cde862f0c5c1a686af19850d3635e8cd0862f336466e428d851a0c5c38e8c8e862f1afc64e42f9876e0be438e8c8c85f31afc64d42ed87660bb438e8c8a85db1afc64c42e987560ba438e8c8885d31afc64b42dd85ba0e840618b9f06990b760f68bca84ab09541bd831705f22e7212ac1ed1791093e1768607049e0ba412a82dd0d811fd66fc84c31bf51fce478867f0e3e19d23f8cd8507be360a2e8c1b701321742384cd5f1ac2196438442eb831e0baa34cc9c911221a623f7c35507f60f1234dc0010d351a5e4e086f50d2d19ce0db86728fdb03640f18295034209c2342c1b10d09177616189c9059a0b142ee88628af706e42bd47eb836e027403b47e9836e174215ec001058a105c15e47e7836e01fc1a280768a9f101c2a747e5836e14f225ac1b709690aa615489c08fbf273c4bd88ef12c9116e22d89ce891f123c4e647db871e28fc1c847d98c4e298c316453184ce288413541c787b6071c255853080131ef4004893111c226ca26fc4df139d14b629689c6817306ec05c47d789be273a26cc4d9139d1b5e36b89c086db0db44e447cd80021f323e5c91113951f260e289a28f8f20544e347c5838e14c23e1c86713911f0643189c88f7f000415e47bb90ca27222c9c0030b2506fe0df88ec8f3f207c4e3479d903a271a3cdc817138d1e4640c89c6888b11144e541438372050a1b5c36b13910dce1b989c8882306fc208437186e22722353c1bd0d4d1e360db80768f1306c4016444d889a272a224c4491395125e24b89cc892312444e64495892a2732249c493139919d60dc86748567001c1594787893227323c2c91313951e0e48a89ca8da71b4c4e046cd8d9a270236ac6d513811b3e36789c08f03245c4e5477f838e26c2190c321138d0c6618c89c68ef3259c4e7477592d6273a352c963139d167648689ca8a6b25b44e744db92d2273a17dc965139d0bbe26d89ce849b))) (q (q (ReplayFast.packedGroup 6 0x1b3a574c7b513112b9e4e584a509c12b962778a2e94870f544f0436b9392290c1b54ac39392022456184ff1487290c1b64ae3837a06ba54ac9c912fe29624eec9c914aa1f021dcc3b91b9a22cc55789dc88df0ee4237488d87722772360c3b90d811fc63f8888c87572a543f883aa8aa30ee42a845338fe214ca427c7f5109d1af64f386bc85d31fd44f3824f05d234121a6c9e7069914f63fa824f0a7a31a21bdc9e706f5218e4f3886285bb1fd416e42498fea092203fc24f0fea01fa061c7f5018516de12789e70fea16dc6a743178fea279c12783169033093c3fa89e7103120063fa824f1001148e3fa824f0a451a7612789e70fea1a721d3c24f0fea279c1d38d2a8e3b093c3fa871c8afb1fd4127857c95c3093c3fa853d18c50c1e3fa824f060d07b63fa824f03d90bde3fa824f05ed07263fa824f03910dbe3fa824f06de30fa42cc00b10b121463fa89e7049e2142464c3b9119107061dc81c0907b0ee441e46078772181a44dca951135223e54a888e87671fc41d943b78fe236041db4adf952a36b256eca951b5d2b6e2f585ef0351145e28b84bd08020a9c0e54ad982ca050a0ccc1a7055e0b8c1c44195832a06640d34ad793920b3c1eb833f06d92b564e684a504ce124406e80df0ecd2b4e0d081a3034d2b4611c8c569593036c2b5861e8ee7270434b85630dea2b223b8c7730ee206ba567c3f707892b3641c883b03512b2e4e086d7159329b4311433d9a1e0cf46884ac7939a13240cf855a94af231c52b4ac585321ee41144ac39392022427f836a9583273c39389930d4918261ec8608957f2dd43288b72957b2cc459985e89577272469b839f04a9089628d816704492ae60a8868704392ade3da86ee956b23dc0d487d312312ace47b885703512ac60cd829304d92abe6ee8dc51b912ab64e085610f461b3a555cdd3124e3752554c295017e09aa553c24f0fea07b42c58768954b12bc0c78aa38922293c2494aa1861a2a7e193832913b10da61dd82db06410b361668369011a16ca045c089011616ca2b3c5670abe054a24ac9cd095e062c24a4a9d9baa23d46e98dd511f2249c07c86d29537271c1968d1c95330cb468c4531819a09e42984a9387ba13de27b83c890af272c4bc87d30b45002e3fa885715322f9454b8a9300152a6616e800a952f070c5e84a95939a369c2168da88feb2e5c0a88b9887731fd44e6424f952a093c2b283b8952b27041dc803d049d2a4e12480c288cb17e42e0824c815f118423280af08d92a460c784bf09352a3e3b48bd2951b0b94545c4bf08c12a2606689e0805f011c0178788924f249c49281ae950f0fbc1e84a7b8bfa15c40a94a7987b20f42535c2e507ee0e4a534c5f90bfa06a2531c64101da18ea530c64d0c9e276a52ec6490b76191252cc9c9059a295e2d885b294ab298c2c04a5382ea05bc3e04a51835e15b430f4a4d8c9216ec3204a4b8982126a3f2c5c10fc929160cd8a3f8536151a254c4a91395234617087be87d30fa446889c8947b171c28f44e589ca138a32ac0cd07ba0f1a329c6550ca6276a373c63d0dcd28e613e818f04d1129e4e6818f094e1242370c3f70dc128de378868d0ddd28d6378868d056928c62618790945f14442714a2d813201da515c16b08d1279614989e494471bc40d74a218de61ba250dc4751bb51f3e3e787cc8c7b044c086863c84ab34fc0f7cd531acd07260f781c904a9060e0c189da9433346450acced1a051c1e5fc870717f5284e3408a118f460aea507cdd3124e37520e1cbf903862fea504cd5f075e3582503cdb91b91280e18083a293ff2fe43828bfa93fb307c613459589de138a091cd5f0b2a3582088c111021a1eea08ac123022a1eea08fc581023e16ca4fbc2e308c127d60f181e5034d27ce0ec81db034d27be04980b893d7271c3c88a7b07c91bfe5fc86ff17f511be6e28475113a372c6ed89dc88db11bc236427584fe09d44ec46778cee19d23aec75d13d51b9e09087ba82671bc437786e7032214ba096c12d026606b24f6c675035127ae3b189da93d3355c6b549e7995a0b4465749e5833609924f1c4bf0f0d137614a84dc8f3f1f843cf49e187b20f1a4efcdcb1bb5091612281ac93bb2324303852910620c042a683a293af1a1c366446d88da27624eac761035d274e35486ad035127466138c3c938b273426089b0938723742e385770c7526fe2d2824c8283168c0a08780937b1914533863e937719242de86409373273c0ee89b789e60bba4d7c9af139926d62e1824c936716c43d18624936327340cd855a935f066c264855a934709d4145826a8c6b1e644c045038a0618d23abc51b02ce1d5a4d0c8251046276a2d5c6490b5618a22c6c9cb095e2704343892d0f05032e1ee86490b19031e06380cb034d267e3ca86b30f1d0b4616682d1139126761138a190451266e0d486b502a5265e051809b0c7526263ca89818d561e3a141c4ed050525f626184bf0f8d25de0d081a3055d25d63ea859c826b04dc09a89d88c67169c31987e492db16ec324864682b708cc0ad89168d6b1adc35a81a88d731ae4248496b8146027c31d47d18fa21f743e640c187f603041e84969925e1bdc3744967852609c24b2c7c70f22058c07f46b38d661ac40d449638532028c31d44f586a6031c27a494f861a28dc1884945846a025c11349438b5a) (ReplayFast.packedGroup 6 0x1de2351cd090d4511e64e7883508f12f3639c8d4a93fb315c386874713f92f2e277850f06a207742714bc9890612140d6442d885a2732598c56f16612f1e25884a50cc92f164e684af031e12422bac7ff0ae91c2e5fc870b17f52f0e2bb87b502792f0668788271a212efe11c8c52977b36cc6dc4ba1939a1aac5d086b8929f12c4252859c8c1b12144a7460b8c1a182c56549c393861ee25ddc4eb0f892ee64e685f7143e160a5d2cba50ce92ede22c89fa976b0a6431d4bb38ade1bd43744b01960227225d8c9ad0e362ba24a7c483129d2ebe04180f2975b270437a855f15952eae54584bf00c7018c2354ba98146089a5c0c29904d92c06580843a93df020c4f74885939222145c04ba7852a088a5d2c16b15152e8e05980b70d5219f43478b98974312bc4e04b2381262c8a5cfc2370462276214ec721053927c6119815f13f5084e4e3832113e2084a5cec0a3165d296e38f87210351250e1aa86a48c5718ac52d894295bb31d41428c7281872b740618a2717dd030e0618c06944f2fe45fd8a2717c92e6e69383551a492e6647b89ec972f26cc0c789c0972b09dc06c818f0edd197607c81ae8caf195c32e81ae9727074c2158ad894c70a6413881d093c7171c53142d785ae1efa2fbc42713c5015e2fb85fb035101562d3824c808b015402b804501712e460cd8270971f0f5c167803496f70cfc1fb8b7a83872f4c3fb89c1180630140e18be50d752e3614c85770dd115662ac826897170f7c3dd496783a2259a5c4c5e50f1d2e1e6b38d690e72352c40e4b8593821bc434186d49707022410a4b818faa27725bfc3db13b12df613c80cd04cd2dee1eb83ce96f30334549462b8b5a19243154b77885210ac38149f991ba28f210dc21b13f208724c1c83513052dd606c8a4486e327241b889f906e52dce043837096e3099c505826c9467272c4c1c9791541217e4c187c890b7217c42d8c491896310461a8a3296df173426c4627939625ec2d141138c4e044c3124b6d84f207741384b6b8a0625e426f4b698022005c15782df07ee0e22550c9cf05f629d429a4975935a099a07ec0fd01de190a489c9cb0dee1bcc36186f1089606bc48f89749137273448986370f0e130c4b2488f8bb62a821dbc3b711350d361db888e85db0bb41a642dd85ba301a56ec0c31811226e56e889a966f2b746df43a18a66358c6bc437b86f6279c1d08cf695bf0dec67947a986f633c2299c53315bd0ece6be83b28e07037459b4701873e272409187030e021c22142c28513821ea255ac97915692ce600a8b3896cf09e44f9826a95672acc4e54b6584f203340cd8966936b20a42d489b495d712bc5754ac9939e1c6c3ef4aa5819e2b22499c9cd1266104c3c348f3954a27323d6c5e50f5a193431f458d894a1632422c84511e5243638c85a9121924e649c89cc8933130c24c4aed88522bb2342c5710d09210e42189b496c72084330882715c52c1e6e98dd50cd22c1a52ac1e501ba0d4c3f54a5382de27240ba8a5514a5105e20b834f05c61a4a473c8e713991fde42787f6896b169c2e284b496c3007c00c839890d71f4c4354b5f92fe136a5adc99309b52d66214842b034d2d5e4e785cd05dd2d564e7897f0e3e11c25a9c5cd0f7d2d464bc89ce969f23dc3bc4b4d8be62d2e3d887270c692d264e68b45894a12425a1c42911a12d066bd83b2967f15dc3724b3d80a21e2259dc27b04e6276259cc42f11a115d62ba89648cff1a3c33f4b3781be069a59ac56506152cce06680f28cff19fc33a4b318dea1baa597c29507d52cb607c80ed0ddd19de3458676884b079c5174423884610940d34b2b81ba1e32594c0d101aa069a3f8c7f1111d2c9e6728cec9493292419d89d8809707b4183858b03862f92022c04500960862592cd6700b72b7c6bb853280b324746ea405780ae016c10c405580aa016410c4b238042006414a8598964318a452d862a94471bd451149ef8042007c00c859713dd2c7e18a8312955f2abc3034985930a1dfa19dcd0f06763442524cd11066e343a520cd0f14823442470c8e107551f5e4e782ef14921f5a3c8c5770f211e7e4e388d70f3d2c7646d863a9537236c46388c08beb17d459981c916ba2afc05f8b4705ed1a8e3518a9a94af25fc52b4b1b94ae27224f7c11913dd165e119859696330d2458bc4f309c52c564e586830b452c3e378868d0dd9137e4e7851103ae137a41fc83f108606a251dc1a3001a00cc5874a0584da2814132431b938e084c51d831a96270a5411b850b013e08a2588c4290fd12c3e0d385cf0f112c362ba8b0b8d5a2c262b08152960f12044ec46858d5a1a122eac51b0ba92c160688b048ee331243b88c4a859712941654b0581361e32581cadd1b792c062d681ae95ff05442ce4afd8b4e1f4c0d447cb8f96272a536c7970b6218924a7c927000606b2165c94f006e0b2a3e5c7cb14da1e0257dc003075206b257cc13f0dd52bde4e487d312f2160204ac9cb059e02524fdc22b13f6089a53cccf91a36339440b49b58bf226d251cc0cd147128863d78a20839f0cfc06683f714f107365fc8bfb039a073c0d64af5880a027c1c44af38c92186a578c2cf094a0c2a532c63f14ca190a032c21500ca0862577c2c9062504762bb863e8237046c08e89d895db0d041718910814302840d64aeb938212944e58687125a)) (q (ReplayFast.packedGroup 6 0x1d642a64c139826206a211c513084533166778d028753227c1d44cc3867e0f3a627cc4f044d33063fd8564997f346465ecc791a7d2a6654c8c7882231924088864498cf319c176407b80f61e32050c39300a6028265dcb4716ba2afc4004cb9939e296c23c4cb780a60eea4efc3bf0615165650c8c788847108c2ca457d8afa1af2446c34d0766227458189df111918c613b81dd0c6128fe06c8a3e996b1ec451a49279ba6249c6ea479f8f3e271a5c3c6f10d061b4a3cfc8210f3d1abe6a08d53170e1abc6b34cb38ae6054a2efc5df034d32c61a883dd019a0f42657c0330f1132b614383ed17751dbe05f82790edd24360d485c312190f861f087c49957205c40d4ca982d205842c047118e221c4c0d44ca7879215545c54ca5989208fc625406984ca01a41334ca383be0a541324a47992a291c646424f849e1a746a5873911c1328604981ac993f0a5406c8264863b116418e47cf8fba1f3a64ec91f13b5326e68789a11a2132662b1864b0fb1325e1a883dd018119d63478674889311244e5472581b2318a206c35108191a064e086f10d021b5a02ac72500a9137606c84dc8c47270437a85630c4532265f28c8881e303c431443f387e60f4c1e44a1999f6271c672832d143132561f488c7078d324e4e7850f0fd207a426c45c5918e189202ac5c500a918c614d86309923101c1fd8a4c99131c746444c8f887216b42df4109821206a2646c3e9118e0f22476c7d311d9322e0e88ab08d3707043ac869a9913162c547804a953333ec4e38cef1a062a62526ca4d14a1321e06d8a5095f7357c6b08a0915f6048a642c5a70fc9320e4428b009903023457cc7d30b65051e0a38af8829305245c94c7f8fa62772422c7d3108931f629085110a6931863da8c6094bf03940718af30c8a297c5264c7b95e62a942b58a6794ce1912116c0a304590a061a8828098d31f4c38b40ed81da03e437449b7939e0d244db41bb837606ba61bc33f056d30c6203896a983b0abc1e24bfd98d218a2567c355106a2b3a5dec171022a06ba5cdc81910352b766af83a51ac12af62bb865e940721dc60749e78fa62c6a418c821035d029657189d9062602941e847f595c60fcc1e846af873e34d234dc5290a9a280a2efc4090d3514ce418854c88df0fec2ef43b9986e2cdc1dc846f1779012e5fe8abd00950eae5cd8bfd157a14ca127cb9b157a2ff456e83ab13ce093c3fa86af1ae92a9e5fe8abd154d223661b888c90372e6c40d42e997fa2af456e82e88a7b2af45fe853c90d32e6c43445539736154a03fcabd00fd16de5cd8abd17fa2b742db4317957a2ff418b4819957a2ff440c4801957a2ff44004523957a2ff4291469d97362ff455e8add0d390e9e55e8b9b17fa0e9a38ecabd0e3915f655e8bfd0af92b8655e8bfd15c10c1e55e8bfd060d07b655e81ec83932af40e4458b97fa162a1b7cbfd157a0dba42ccbfd10b1002e5fe800b183a30c2428cb9b17fa2af456e88508a5330dc294454d986e153263ccb9b1a5d306e5fe8c1a98332ff460c4c77973634c263acae313b20fbc1e74091812201ec5954c738a0613bc17d4c718b0a1902506c3c7141a0f3a637c3ff01b20f124eac75f13a931a61f4830a98cb1db41e24c6387f61512630c5e511ba26ec528496397fa2e6c55e8317103630e41d34927979206ec493459b82be08cc2cd8963044d31760b58a8c98b724ec5114007800e276262cc2d1061d31462bb810f12c92ba638b8ae89007200c1764c4f82d61b924a1c4db150a250a626c65f1841311e46d811c988b17046104c3f82ce245a61dc10f17b130e667c8a4119f530de70f851d1c4130ce621870c98231ad43da878e981f272441488c70f752ff660781df18212b4661a8c4115a1285e06683dd078d11364e483cf07be2ff2224c44d142e1122617c5130e31309645a88a50b01308e5818dca98431ff43ff81a8982f112c2c04c15852a2ca41354c13902e159640a86bc807b159401e89c080ef02741a28076981b17c43ff8b0c94031d9c569849087230e4450083929817312411d8c4a84e30a540c7827d017e09c2561c3e7158530262588492907f06a441f87cc980f2af45ae8abf03d930062cb822c85ef2af417b4bbf985230f45df4ba7813e2e9a5ffc7a91a0d2ff62d8866297ef069c04e83888e33106c1a885948e2f1c5c38c81a884870eec1218a9e85ef0bdc55f4bf58ece1e1a5f9c70307ee2f525f8c9cd094a106c3c34135895e124a08dc11b026a18fa4b3c19b12cd2bf64e489dd15fa16fa3bbc2850eee2dc2129c27703ba094a5bfc2d1059e295a561c9c9059e2b0a571c3d316fd0ea61d4889915c52bd6172851b15e9198668786611a212fb61768c5318cd2fae6878b631a212fa62c981ae94e729cc3524be79576016a52bca5713912f864e485b117c114ce56e85330fea279c12786af1af10bb656e82ec8d7b2b7435e42f995ba0be2430cadd10c10a3656e828c862f2b7418b481995ba20621d3cadd074d2f8e172852c97c327244bf85b294e729cc29a4a9b8bce2a6a0f1c5d503c52f7e28d809707192b8e57181ac946312944e64341897e28c216ac34105aa1efa070c8bf01c20f1a5eec29304c9013606b804d0f112f6e06c85e913852f664e388db12c92f5e49d814d035d014e1c9805307112f561eb833f07a12f3e4e7897f105a) (ReplayFast.packedGroup 6 0x10a428d8bf7196e014419147b38f661c9c5c44d1b91fa240436747e7932e1f9a0cfc325033d323e2a98878958f235c61088c09023109c4d745af9256346a10bc151042d0cae2d38b2085b320446224241864a0cac12042478b5e1cd2120c2470481067e16c8320832f283c6478aaa80f3353c4e78d55135a065c03c842b06a60abc0cf84c909260fdc02882e506460bfc5bb83c8832f35542648ac70ab6065c1574d5b9226188c5c281ae9aab26bc6a789cf135a0fdc5bb83c4827704ec3694d5189621e1a6a7c427135d35160658407079d2a7e54f85db062501162cb804503591f6e4e789790fb52e263cc8b8896b7273c3938b5a96bf308454d449b8336126a486c8f70f9511ee240847b13b108b64e7871b16bd03f600180fd0b2e08b2205c0c707ba0f42125c40b1219067e0cf8d44848f092c12381ac9a9b379430340f98ac61f6407c8aca80b301646e943fd87fa0f22022c0830089159e2b381a88317143c5464135831604d2656c4ab195935263fb8c030ed1351e494844a96db02fc5b64709925a1e1a1d9cd4b0d5e23ac02d83b30e1131961ff8c649a8b065c0d3477f92561dfa6a1c3f707a12db60cd829b16d9106e20d87869a7b20d41aa86e098a7314c17c47618fd2069a348c7610d2133f63d48cfc9a5f0bdc6974d3b8f662932261c4c3139934e668e88689a6721544268d351ac20ee2698c5650e8e0cba697c7f7180534b620d8b48947b271c3d885ff0aee197c6228a0a800f35841d680068ad715ac51e4cff938e33ec1968cfe979f273c38a8bce9a5710742484d298aee2c723edc8f715410f8604d87da86bf13ec1f042f386be0bca3cfc79f035d349e289840909c531260eb8b1885db200c62482ec9a4b15dc087453d819e14f22c4c5ff0b11348e6b383b298771abc1d947938f2618a2505c9c70f6a236c61d49ed95be341a4f5cd69076527560c78a3a904f1ad44f6418d972a2d720a4c18d029109de27983430a55094e0c78253141609da3ebc50312f21f5a2b7c9c70ade209c4f5470f8e1e275439a43a382d608ba177c50312f20bba180c301074531166228b1c8dfb169c2d940ed81da06ba37dc6fb0dfa276a68bc1c90d7533f66838ca39a3a301263bc3d7141913661a884d898db110c1c34be99b7637246ee860703820c045f483a28773341c68e886910f20ee2617c28b05e1306e6ac881f1a45136628784d89783336c63c8bc1102e1dc42b249f98aee1ee44fc4631830e18c21dccd03180a336c6ab83b897d3331c2a88dd71bb211d46d988e29747307c61387f919f915366ac8d6a89bf375c2a643358a22075c26f820313f50cbe60f85230aca08e2121cb9f066a0cba120c24304822a7a2ccc0930b31244e07180bd160101562f580549127374c3068dd48a8b0fdc2a246c98ad61ba207ac6c901ea244a0bec89102f6224c0be8be8947707745be472981761ca45d148618022003c51d437b90c20dea146c28d06f5218e43088628a530a34431435f8a520d7a180c529060121a663b8868983331dc6a24c0598ee350a16ec2dd1835030e0618c1a85f331b417c4bcb980a306221bc4b1086d108e0eb8422940328044e645758aea271a5d8cd17139d2dbe5b789ce970f1c6c65148ed970e2702415c82b11d909c60f382709287250c4e74b8d83ae30ba5b2c415179517de2fb89cc957717fc5d84395873a146c19f83f7012e0b941ca49839306273a40ac29317191dde0e88b648e2720dc38942d583be1dda160c2c105a919de354867682ab05440aa46af8d5e2aea35ec8150d79348e6b58d671119348603e82148ba3205c40d8d40811f02042e8407b811e01ea68dc8cf13092b8657086bc8173021c05c4cdd83fa08aa63dcc5310052efe66e8bbe9213242c48489dc865f0cbc2cb453d81b631ea176c53d05d909de13b81dd04d9299e5798a670c3d34662c587f8847f34d411f4815900208e440a4d1794b62f3a68acdd70d37181c2a8869a8e132c0c6dc8dcb1b92376c6eb86070a9907be0f783b2800f2b7400387088387070c60c4c799a3631e2689c351199133766248c528eb71ebc3ad4cbd8a360fdc66e42d385ce0b4a1e6c33f07ae0f3250cca19197932de1728cb6914f1ee429f47598dce229c087454d83821544294875906be15341794cdf880a337a680c12311c10e9e67283a7157d31263a38c3484ab340435e423f84aa016a11dcc4918961dc411f823b0e45343659b8dca9a170fdc6584d059a1e208c6884d01999a205253ccce5138e33ec1968caa9063343c6888bc1106118962b68a6481e303c43124a4198f2290453c4cff9a06336a67ec23918a533561fd8cd499ef357c6b083a5874a0eb44ec4cf5867e03a43ed4281939e143c1404cf38a7e271a1dccd6b1a7e2d046a983b7164a0ee2635cc6b05f133c645386e699d70fec06c82af0789339e06f82af19cd33a66e98bc91ba90ea61d783a88b0b293457985848b3727c42cd4c0398063062673c7e90e052fde1578bf695df0c945774ce395f62382670c48515f62c9266fc35919a9337617282af11a22fda389c5a90e252ce62048b39034d336e68c8c78865f0cbc5cf4cd98d76162a66bcd3f1aa51c4e389846499ab026c1c44cd387f61db41e24cd18b1630a2667c7b5167d33362c587fa9997357c6b08a09075133261fd80d90789297e2dd8a5e998f)))) (q (q (ReplayFast.packedGroup 6 0x37409389cb1176180c45a80350e0606e461087e51086093405189cf07860f045428979126e27241c783970736037c4fa80dd139a2b4c3818b770baa124414582970bb504be26d82fb0a4210b41c785d50ab612441458297097212ac1d28cf50b7d04a606e89cd15a6271c5bb89cd097e156a093c9cd094a2802086c6491641040608089c682131a0c1444101996e0b9419040fd9912336201fca23056900d61e183c1006a271c01f80fd11a20b844e389cd097e1e1c17e832081fb03744e684bf010b2b4c2ad403f96ee273201ac0d901ba037c04688bb115e0f0c45a83bf0c061ff43ff8577139a00d44e48041007e16943d18c2113a606e433d870305860db42818085178a244434b82e701fa04bc08080df09da272c47b8c928203273c3f982bd139503f628180850cf603f40ef8a5b070d03f617d8677050606bc4e5893b0d120ce407e8708807f22bc01a89cd0ffe1ff404688bb078622d41df807116ee00fa07ec4c30f35021621685cd139e296c17d407193920b3c2c7403f99ca03345a385f5109e03645ae8abf00fe35f40618c2d183e27f44e68bc517a22a9c5d182f90f522724005885b10c6180c2bb80411a6e37943b489cb1b6600fc0d289d30d5629c42ad8d7f0a5e040462f85431aca152458e8cc118ce30d432586110db633bc35f823915561b345f286a31a12258c341831710ca06bc63c85531a7e371425f8c49162a3834038403f978a34dc4e48ce501be02341e183bf007e36cc4e580cd168e17d442780d916ba2afc03f8d7d018630b460f89fd17a22a9c5d182f90f520f0c4dc800b10b6218c3018577008237943b4810911ee0c8c6e2810118be27146b285491982319c5f28c350c222a7467786bf062e08e462486a31a1231e44b18e0d10ca34fc2a9839f183500fe01f81df13e624546c9403f939a2f1430180d9007e06e40d081a91afe04042a185490c2213440a88b92807f180c06c85770082272404683c3077e1c0c161836d0a0624540938bc50aee02144e68bc5139612c46bf870904a200fa042cc5b051101c66b08c1a808319240868642806b27345bb88b511761ffc2d385b1184206e438180fd006a169c61081b90e0616c43fe89d30b5a273404683c305a20b1403a82c313962f144e28129008212c41448a23010a01c201ac7fd13a616b44e6808d07862f144e2812902aa0efc5188035163e1e1a01ac57703721c0c45783c3077e28c44998b490d260b1401a825104ba0b9c189874d0f360ccc2cb41559396010417784b10512288c3ea8071127623c44db40fd939a077c0ee825d02b6272c20e8b48810b0bbc4bc81dd139d01c64e6894f02f23092020c9cb03721c0c5e280d90aee22bc1e188b50782180c3c384910986095c128825d05de00fc1688071057e0b0c6128085110a0102042c65f14461bac0b5868b035e2bcc2b180fd0b25010644c8390807f130c38180cd01be0f0c1df89df06261efc01a8b35007e0c5404282e70082165c3cd8157043a2d8c00f815482531ffc3fe88bb116a054409385a7184206e4094867d0e06272c1628a3118e61112084c1390211209e142879904d519e63458679104d365628f85bd01fd119e2358a1d08cd322e1428c8a9893144462442459ac2282412247e1938e1f843cd8821062518be57981af0b7a190a2fdc5710bf618ba525c19b16ee292a6c9c2c306d9364615b870316ee2442560cac1139d0af617182bc9b1f27043cc86ab0ee536364e086ab1709362e4e5868712f624ea6c4c9cf135a2104560cb5b150a2b026c3c8f7139d36164bc8d5c96a72d4c0d34d83935a2dea3c1c68712f61e0a6c0c9c707ee0ab258ac16902ea1e6a265cb1509961e02496c017002210242898388895324b42544d7f939a12c42484d7d98061da40e14d7b8322124266ccbe513822f443b48cd880c7018c2304b8384f213cc0ee8b828d031e8c34044658e5611926bcc2e517550b5e15f82d6977f2efc5d148d79ac6319a1d9c89d0765133646b84cc8bbf35a402d4339802e004400a85de866312e44fb4243846608d41218331067206b26bbc9c713e2305e0d683bb05b6084a313c6870c4d295e4e4883514ad1ede4bd88f712dd1eae3d587b708a12cf62288c16892b130424a4985925626120cac1a7032a2cf24fecc2715a2310c4fe4d758b62231c3144d718af215dc1564d6f878a17a26b2c7b90bce15dc58e405387ee0b940294d6385ee213c5f78c0318520dbc5df8c649abb273c4d6883505f5001e0038d5e897712ec24942ed8a460bb2570cc3515c116e62dc824c9837301443d8c1a9aab02043c641cd839a27043b44605834e18140b2822a9a9f0f5c5784d2d9a5a2732554c27903a22aa218bcc1f186a08e418b4819983e30d411c88189983307c61a823919812616462898498cb0bdc4278bef18061aec2c58ba3183e148c11c8802952312bc54848118032006c00e855c89932b4c3b744a3880a0ab20adc9cf12f2056a028c0510992104c252849a86bf066c24942f582ce0bd2191c7b50c69088e251828706bd056e47b82fa80f3110c632405187ee20444e789cb12f226bc21680791a9e14d4550852105f6077c26482e5085610a40b38293128a056c11183bb013a0c8c02881a6838f13f40e34d4f935e20444e7807906aa20b441d88390d661ecc0e8829302b60fdc26482e50856) (q (ReplayFast.packedGroup 6 0x234c32047a7939e26b442089348ee3200411c88028e47302c3918770883f1e9c4e6841d083e1c0a3f2c9c70aee282a3e2c04b157d16862d08bfc8f4f098c3c8479387ee32444e34791968a273237cc14b15b103b65e180ec8daf028c04f867f8f6a17fc69446758322156a333c9d30ce917d66818cdb0bea34420e6cca5039918b6164831082ff1f1c0bf879c8b57308427b43cb880e236c1e5445d95862722226c11f0b02225c0d743b98a1e11720d5c1ab13810ace0108023138e0eec16d84bf042509762ff88db021d04862bb812081df06bc51180ef0dd5064e0c989cc84a30a4c17a41ff81b20ae20cec9f316f9064e3438193106a20b43d185b112f6317c0ce8b5d03fe10846a5883906aa20ec4e9844d13a61da45bc8ce50392213c061800b168e2afc03f8d7d185a216c29485b10f4635cc2f185610c5a26cc57586490ca20f7c42a884d192a292c1e78d351ac22ddc5f280fd07ee0fbc1fc8c29138e33e46198c6b1bca23cc3c384910f522f441d386d70972097412b82511a0e119441886f910ca33b415983b91c1a143c2718bbb09ce2762226cacd11ee2e640dc867f02d6146c0e882270cba245c0518387078a0f3c5bb8ce704ae0c14248438787ee33ca0ffc835105a2de467281c9109e030c0058b47157e01fc6be8c2d10b614a42d887a31a9635cc41c83551076258438a8a5b1c1a30d456885e30ac231ac31689b30f5219241ef8c95079e2ddc1fb89c719f2341c6f289c511e621945f28bd10ed2274c1d386bd08ca20c46778d32833b20d41aa8cc88327064c41a80cd1525064e41d88390d661e541aa85e5032615844d98aeb03fe32520c9c5e50f26269c4d5871b0d0e28443c8883b10721acc5cc813f033a1a1c38d8acd03721e443c989ab134e1e9c22683f7138e101c508835510a6325446685ab12f612c449481930f5a15da0c9c9db03260e1c3e545ab8c4e12941c3419d94da00f40ce41ff84c62ddc248419d8bca1e5464c85b10e361a1c508897b0b562c840ff81af0c9e1f540ce86671a9e362c3e58929193911362f285b10e361a1c508883b10721acc41a835512f60f3c1f483d7164229b42b08b99027e2bcc3ea844d033b06740bc8a61125224623d3c83501b21fba3c9c71b06451e4641d88390e3623dc4a985ef133e1ed220dc9cd094a106a0e6c7710006302c0d641bb8e0e06ec0e6453183ba14c2266c4cd138d09fe13f87c48f0706a43f1883e8ec7261c3b18591912e091648f87c8815b1644001824480df01bc05580ad13b11dd614c87b104d11c3638689ce8ec31ca40d4470d91ee25ec19c46cd884e2c62349c09f1801056e4e7883502b51a061738be28cbb0a643dc822a8c67028c2e3822686d30da40d642bd857a0cf2313c627139517d666d8bc11042343a2e4c05b073e359a05cc097017116e648288ef11fe270435986ce8b6f1f64089865c892f27342608427092d16d628d8bf688572734215855a870f098c1c387028b5f20ec31945ad939e109c14045a1807a18b20e5c3f9039509362d085b50499167e010801903a2196a07ec2f701f9012e553804b138116661578cd28b172e2c168830a8abb179c46c85488aaf06a42b8899a85bb0b745fc80c304922f4c5e88a2517f5148628e899489db2cf44e442ed85da319207cc0f9138113661578760866b0cd44e744a383ae2b9224ac42718910c1e1838d6288cb0c1c46b4197832e2722222c79919150efe3c189ca874f1a044e04397892a27320cfc19f138d0e4625189c686bf0d7c4e643238bca0c8a09ac13513990e3e26c89ce870f34ac4e6436d81ca244a19cc9cf0eea2a0417d43338aae273a18cc7a70b5d01564178054848b09146af41c39a92070a18bc791138d0c5600e801903990af6011801f039906ce0b581b30dd506ae01c81aa840b212c4df41ff8c9a1e4a018c32100620c620f4c017178a2702094c59f0b71042e4f888110b32157201ac9cd0ab6287c3c3401781ba037c4e681290b9a042c00b88a5006a0f0c45a82bd1396339c0f0c2d1058627242d981dd05dd04a64e6812916ee1e1c4e7810b002e229401a88b51462272c0aa8ce6838f12943c341a584f6071a0abcb3b04d904a64e7810b002e229401a89cd078622d40948b7702aa339a094c9cd139610740948489058a1a4c22b844882ab0b4416185c9139104a64e6841d1691042e06e89cd01be0f0c0aa81290e0606e406e89cd15a6036406f8035115e22d43018b770ab612fc4e387fd0ffe15dc610846513e6059456c820503fe042c28d8ba9049905564e781e90a1e2dba097c7991b19042e292810b176a09b2094c703037203744e68ad30bea213c0668b4701b22d7455f807f0186002c45280350c062c84324864b01be379445783c30252077c5ab8b77138a156c2488be5097e12f43b48d7d0e3a271c67c8c2d0b161ff43ff8577184223cc518885b18523394282852514b6042c5e889cb1b66310c38684ab10c630d462f8c1f198218ec6328aab145e2b646358819047233bc35f82991c1a1ea463c83a704da341c3518d4104e607dc4328c191ab218141f58869110214240f08dc5149216dc6a98d691ada2232094c0dd139a037c1e181290b9a07a428784e282531c0c0dc80dd139a2b4c06f803511760f0c45288b50782180c0948c210fca093442180a313ea049c4e5812f01be) (ReplayFast.packedGroup 6 0x10bc4e78727064510be64b8b5d03850f1e62f89ad16f10ece1ee80cd135a13da0e1c9cd0392213c0e1867917a2066c24b43318392213a178c34f018107ae2d68abb16f106360f589cd0eee19e4178884f17a206340e441e9986a08e40f442f18492070c33c81c913822d745ca89cc84e3329418a870b0e4508065b68679138209c20f5c00b185a216a092c42f0fd1010e47989c112be258441a8a7f06aa0ecc0218b65024a07aa021c83506aa010c1e241eb8a2603740dc89cb0cfa077406f842f145e339c27584e705a2168c6bf8709139a064412b84bd097215ec63a816b05e104964e5872880870ecc02189c10d51010e1d989c112be258441d883906aa273409281eb0a1e2d944a989cb0cfa15ec0b5857f0402010c3338226824b25844af89c107661b3441a8355107220ec4b0895f13820ecc2b989cd078e0494287816b07de07741ed842712a6139c333833104e607ec3ee86a3044d0cc6133826b15a60cc421946cd8af62d944e546a3870211822bfc1eb0fd515ce41d8839138225844ac87990bca30421d9c9df138e2b342b98839139a19ac4e0856119ca37941d989cd033615fa1d9cb0d16ca2f4412480c3001620d44168b79168e0bdc0e18c2d10b6344c5ae89c10f8a30a4619886312b225841918c5f18d61ea435d8be5157e1da41b78bbf18ce33b4351886913be33e4681883b1072274c0ee89c71ae6352c4e58db303260cbc40b839d1832355c44087f11b8a143c3668d35100a038c50788ed0de20ecc21b881b05321ee42cf8bea900b352c4758b411606372c4598a0b1a2220c419e880510ce166a505c81b0d5e0ecc40e805b1ba637545f4848519c526de29189b693bf20d41aa854507ee0f3c06e80df139a173417284bf0bee021418287be93af33e4681839c93730d44212408f8696023a4dbcd3115c114ee28189790a76138a4dac7d3023d267e52d89b4826b27342608134933b273c41689930665266e2168427130500e601d80390d9d26562b887b513792606216848e8e0b2fe45fd8315124e1c121ceccff1482336a05cc235073a02e24b6c51d0a1e1de2006c013001a0f5415b495d835219ec3334085810a2732279c4f312a7109c271493799b631e461c8816925b06bc343897b11ee24ea490c5f90b8234a22c7c72b190902064e480810b1d247e3c08d429233101c46d83ce82df109c0b7491582d6062e213818a92271cb43da8b8882df07740b7491196b22a3246bc9930a0a1a92409cbb314de2cc23cac2850f2a09aa155c4c30af2204c155468f8d1e11fa46ac4b1094a12bc4e589c10f46275a44acd5f112a35820b7c34302dd08b64e7882d04590aae4e383f70555191e2bb864691a70fec1a783c482ab0b140aa89ca822f045c5d748658f722192446c18f0ab1219e3dc896c90cb15dc46d896c8cf32f943b48678909b27f4635466597ae1992425c64f11aa190a414c171022a288a254c4a90c6d1f7625c84bd13b10936425824c8f1f149419140fd81fa1fea2dbc8c70b6d135e216851d09ae0cca3c2cc0913991e063c08263139a12fc2ad478196ee27323a2c9c10ac22b2a35dc86510ce30e468342df880a027c16f892c8d6b0bdc35d464791ba191a24bc9cd095e125a33ccbef18050cae46385ed065518063a287490dc9175605980b701761cb433c407998de0d6c03c454b898619d2286c355108231ba256c7b11301121e4ce8c4e88f7276423d848c87270e4c1c6840712d510d6579854a88670a2c14b89d885eb074413c826a84c3130c25f8b3f138d096e4e488290b0107a66208c56814300c40504161923624844ed40ff85121bd4317402796b2009c15640a7939a029c4e780ff086a10cc38140ff84c20e3c053c9cd16ee0bd426189cd0a1a2ddc1318821138e029c17a84c10d6a036430087b50aee043c31f80df01fe0b9c20f89cb04c2096c0b580ed12ca05a40b0816d1afe07a42438143055e12b435a87b5083e272c3008a85178a21344e089dd0f3225744a9878e895b1e044bc8d911391121e3c289ca85eb098c247425b8d6a098c5bb8821138e15dc3da8487091d029e06c8263139a2ddc41089c70a4e028c2bb87b501ba037c401826104b6170417a83eb0baa146c0cc866d0922156c29783f907de135405389c1095a2e7a286c9cd16ee0364300825b04c20004381888d0a1a0c8c5e289c08a1b000438180ff01b21ed4131826104b618043c589cd16ee20844e385770fba143430f868d090e123a446c7270f6a1754051896b0a4e15e46c089cc83771c2c0dd485596ee20820cfc3f7033d214e60f82390af91f5e05e87d681ff03fc5bb89cc8faf033c6434403880627620b7c50f162d03fe130838f04c627344e28853138e14bc2488d7f083e272c1308601095e2e844e0879901b21ed42bb8b3f0f36043c07f816b02ee05bc3eb878502851f5e0b78177083e272c13086010e06213400089c90fae1e04529895d12a620ec608478582a22bfc542878490a7098c410484d81ba037c38182c309b120de41b8c84907f10344e7450d8baa15dc051850c9007200c4e28803139a098c5d0848f0986098412d84bf01b2271c46e87b50a4e2cfc28d866c8b4302342d0482f8ae210e463f81a89043273425f855a8c23185c30885be903331b44e7412f825e2702316c3250c59200e5bb89cc8fdf10a459446418c9e))) (q (q (ReplayFast.packedGroup 6 0x17e414e44df9846376c303887b164a1fc46dc88a11b92137a4f1c8d913c52cde1c28d4a85430a840d74b319bae36cc503456794d2159a2a8c19b0aa12c9e593850a963f2c9c3b840ad9b8a376c6ee8dd31baa283c6e4848501592c663f88b1895ff21ec2a6834d15fd2c7655182f2952f21ec2a68ae4839321f440e834d13d62b8203fc1c9152e01fa56fc8ad15bd2b0e4648ac295b322744f488c91682308c56c4b1993d22bfa0e0c1c108ea28b258bcce50e152c0e43e8d530fe2216c57fc89d1682232461182f31bb62a8a575c9e915cb1fc45a08ae1913a308c56fc8c915b3376c561c3011547181c29943ab8d3a35a41d543a19ace0e82471c8e31bb1228659b88a095372cdc6e64a2d96062282512cd591ad921f66ab887c90b7355c6b646a38d46216a464ce0d119120f6706883c8a67383429948b3935a273a28cc33f0d8d061e28c8186893712f424d45ed83922892102c5ed04090dbe45989cc824b0d5c09243458cce0dba0eac1d50689260655189cc838f071c4e6404b8cce012a20cc19113010936390824c83a710640e9466785ee199a491c34b14590a9620984c105491ace56d86b280ff01fc60144838aa621ea0e6c483124a12140e648d7939e1c6c386476580760c2a218c4a51b650f960b6852c86e70dcc15b4377938e1e6c53e83e486e70f5c48c80a6858f2724163843106ee0dca3a3c8351535145662987470fed126e28a8764854b129424d4187854a072a005c00b030d016602c88d70542248a151c6bd15390896151822491d7351408746b383521acc58447839a961e0a44accdb17cd1e0e475850b1aad1bee6a5887d10f2355c1cf8d35144d142e391850b0f05196632c88950df51c0602c88d713b51bee37d8700954f0d441aa8aa0953b33bc681839c950333946554a7f804600843304a73817a033c41840e581ca039c4184a6f8032006c3304847939e211c3864a6d99ca289a357c8f71339016e357805a9247374c6ea80591556248c3294a4b941e048a1e3c443078d29061fb8554947f34644b04937926e34fa51cc71b139d266e61a899a9463272c4c387d30f9528a666887f6839b0cf40e64a2799da1ea2512cabf0ccd266e668899a943f334468c46a78d7e24da0a7c14f0d4d1ea638887a894170cfc63b46c787ae14022b2c32d19f915464e684270d8d091e6638de50aa104564e48115048d0af6347856519ca32ac15e896290d720e44bc886a93bf1ed408e469f816602d434f411182e204440d7432797ca1fac38e83268c7318e4021896e8e631bd439841cd839a304a12acc3504720952056c0ad1b71266e61e896184722fb24afcd5f1ac22824655889f17d522066778cfb1532340c69f87831ab222041a68d6b1ada1ce46a58d5292bb0a643d8822892b3028c2c246c58d5632d2138c56504e21af2068c6c5139d01ee06881db00f5244e6508c0081db15dc076811c91af374c4918dd48d5f352c35748b3897e1e1a418c831065a271a3b8cd390a161dc2446c323031e270241dc2f70cf22f4a3f5cbe50fd51ea665187a90a1730e46814345813a0d146aa423d812e142c11e82288dfb272441d86fc90d30a2c139826c90cf179431545bf85321ed4132402f834600ba0e3c413097e071a193ccd1151e199a165c9c7064e0fd4190424384860b2a07bc9c901ee16fa432caa105f6077c3ab4225813e1d5c514822485ef0bdc6018bcb144e1ad242ecac5090d216668c8bed047102b602d80ad1acd213e5ae8abf0e390f361fb83cc833f067c4e3484d897e119a40dc9c9130e1f0240bc50f05ca337a1a1c3430ff51a7e56d87990d3d20163588ad08ff714440eb84f28ff31ad466644dd86b62b4c26e47f7986a08e461e8c528fcb17fc3f241c98392300c5e58a271a2d1fae1988bef179619e45e98d168fd327045e887691a5d1f163338cd117a61da20c6c8590319070e35186b110b62b440e1407f866201fa3d4cd1f18091e0e68f8c188ee3347c43447239a3a306235dcadf0d751c4656f8d088e171ea435d42f998aa0be237ccc5518cd0b7616e8c2a8d9b0b74616400b85ba002a061c0c318551ac60618c2c8d47030c005404b80961fe2347c04b0ff5199e0258c2885ef0bdc3fb41e185ee213a0e4c1c90fed01d625884c30f0d01ce039807503c118c64bb8d42860f0c1c3b8436986d2271a092c015024917564d6899a8b1f1ac4489457f91ae273a2bdc71112b9113622689c88ae730843c1455780ae155a176c30705d9144e4d68b4c89471aa434744978bce2192217c09f165d103620689ce849b17e412642618982098220acd85139d074e0e986f8870f0fec1c343c7882a128a047c0d3011d0ece53989ce820f15e414c81070c7d0a6e41d858e851b23c42ea40ed821e03b213ec42d1389063642d818c84030d1c56941eb84fa22320e1cc6b05190636426828c817f02fc47989c0830f30d411c885c817f0634061884f03922d7416e8be504922f440c38631139e02fc1d98a3e817f0b74061884f17ca09240e48b5d17a20a6c05f827d03860b745f280c3109e07245ae824917a20a6c0ef8323147227320e1cb911399063600581c3183e06342948c5f139a07aa0e1cc2b10b614a44318c5f13fa10bc62f81c3078e080412488f317a1080610089cc878f273c06683dd135a13da0e1cb5d078e070c4e7442f83d2) (ReplayFast.packedGroup 6 0x11d40c68b170aa6019c5b286ff19ca32aa086cb411b6a21ec592834d02191bfe6e28db5103e28940e48d4b0e722e4227fc677035112de47984b701ba037c4e58417024d12de4e589c7082613e425289810f0e35ec0d184b9097a15dc27f8be500ce03a469a8b4703c2307c061883b18be06344fe8c6b162e154c6f28bd113821da461386b510b229b44e58413094a33e455f8d7b09f235cc4e387b910262c3c6e281230dfe34fc54e89b7096e2d7237fc9cb08ea36d45b28a9689ff074428d841709ee049c1ed83d3013a2e7c42e44f99396271c252893289c3234c2cc44b79396104c66489770f2103a607489cc884722746868adf1bb6108c598448d9b722a6c5d488c906022abc29940978aee29fc537833d0cc2165c09e8097158909de6728cf9138e2f9413b41d59ae6272c23a8db516ca2d5a0a5c9a51352276a074c9c719f22d1c0f08c1f018620ec4fe8c5f18d6309c5f286c716ba2afc38e806703aa231c47989c10ed221644f68bd1136e2a74593839f047205bc0a58c0d096e30d45df8d410a9a15dc46d81d10bce146c2cd818d162e2c7c43d80411bca2bb40d28a3f1302129424f8db3069a03a43818165128a19844498dc515c2138469140e987ae0cfc0e8851b17aa151c2df8069150e0fe4219896b01d22e7c27c848d044e114c22c848e89c3339442844b792f20a6c6b288f70e961d5423841d5938e1b1c0e8851b04722f945a38b5d157e1c74576839f03c2307c061883b18be06344fe8c6b162e33e46138d73186e0cfc0d283d7147e2ddc38183cf0a5e05240b281d307f20fbc4e08bd11b661da442c89b713da2c7c54e8b2710f61fc40ea85770f72229c3a884d483ab30d45df8d410a9a2d044c084b7093e2c945cf8d53166e089a0a5caed1396129420984e102962ecc38181d483ef0a540e881f686eb12d447989c10e5202563b08c211089021e1eb89cb09fe129420982cf0f2202540d181a116c2021c1ea837480cf27342d68067139912862f287b50c8d08be1d58db880cf08bc37f80671392271c5e088db014e2bb40ea8ad3138e2f2c2bb87b504ba236c4d685f3181a0c8c2c788f313021cbc29284a1184212c447b87d1025e29425e5c8f313812f064e486c7867e1b1a598cb310d352ed619f83729587376c56f869b171a2cc2323c5bd0c92191a551cabf12c52a3e4c880088dff08bc4e489c7067e0dca28ccdbb15360d2a24bcb25057a34346d9847515bd0af66dc8a9b175202b4561427792c61bfc15e422f91e609da0fbcb710a8e2ca45c9816503ee08ba163cb41076e2c9468688a1115a11d44648db3060202b45514277939a272413b8aed147d09de69b8b4703c2307c061883b13fa317c6358c2717ca2f4435a89c10ed221645368cf90a322afc5ae89b7153a34fc4e4839f0a9a063458b855310f609dc6a58d531a460edc4e38067058e273454788db0bce37944e684970f722a946e28aab02de26042188ae0951f30d411c8bbf103a0e8425b8db3094a26023b3c5e70aee30343948d650f72311451b84a10b82181659d876111ee1f4225bcde5096e273213bc9cd139209dc5768a3e84ef14644e389f91392273413b81d1053216fc13680dd01be2bb428d81a70ece181213bc277151e36cc2528980951f317c5e889c10ed214641638de51a6e2d1c0f08c1f018620ec4fe8c6b184e2f9435a885914da33e455f8b5d136e2a7469f89c9073e15340c68b170aa621ec4e389f9186a08e45df881f1a460edc46d85e70aee019c0878aa5155637145704a3f83422b4c38181d484ef109c13b476783ee2e4a28cc51913910b1e47982c686f3258451f8a8f00950b1e4e68d37168e078460f80c3107627f462f8c6b184e2f945e886b513821da442c8a6d19f227b44e483d71ae6063458b8553176a2d7455f89b7153a33bc69f8bc101ba037c6f282c71bca307c69b8b4703c2030c41d89fd18be31ac6138be517a21ad44e0876910b229b411c89c907ae2ed467c8b5d157e26dc54e8d3f1ae6063458b8553138e27e461a8bbf103e28945a0839f067e21ec59283cf076e12dc1bc8db3059e0dc2163cd4b0f060e7c19f887d1aa62d0459283cf076e12dc6d984ff024e1d9c1634bc1986e27225dfcce512c52eee4e38c50976b074464f808f040228325d4cdc511592e3e40f8d2315c112de6dc8a9b096d1d866068760943737145838ae0896f37140b788ad1b9223246ee8ba8869737142fc40418aee179c46d804083831ca425b410d9b6a07044e54041808204320e0cdb91536286c303853303820c0209dc6f102761baa033c067139902064e4834b0101019e4e584a5139213fc5c7841300cd12de25b81a89767272c252841315da2b4c2484b9190f60d346918b90975f0e7c54b483b83c220ea11ecbeb047a2922450cb41076e228468688c91bb62ea65518300963334dc4e48b1716311f7e4e788490fbd2e8e4e7899317451b363668ad0963329b42a98b18974720b426d42f39b920bcc6ee8aa29633352c1cf8b18972337144e58db508ea2b825c5c9ed163d2b6643c8ad896df14cc1804b6d824627a25abcced0df61e0c5724ad98fe229b456c4b1990f22c625a6cd530a9a2d26691834d15c12c764648b1c968b01645324b3d8f7234a2304c40711b6182259dc8db0bce29322fcc8ad17d113a6274827e8977273424f84ba853b)) (q (ReplayFast.packedGroup 6 0x19c4e381ff12f203a446389a5135222fc45d8c0d0c56066444288451906288c5c284b1125208bc47880d9052a07442bb8c9f032219dc09586eb093210a40e4422f918e2bf40d4888714c20caa0a7cae1045e36ca003c9cd029e271c00389f9172a271c003814f00ce12dc5ed80e913f20dd44e0872912f220b4442899319921c945238977154e250c1b688ef0e560b5451189d30e8a06a2104c5db130107e61fc849a839720d45af419795a6055426c400791e6271c03384b7029e352c4bc8b4703c2307c061883b18be06344fe8c6b162e03a469a855319f2309c5f289c117a21da439486b510b227b45368007052a0a5c1458b5d157e0a6c4db8cef153a1e0c69f8d53032e0644356898111ee2b343ed849f09562a9c5af84270b2226e20cbc2951b8a0a6c145829705320c644bc87671ae62d040cb84c309c616140e5835506a20abc0d887da839737946b98a8f09ee0f141ed83d3114e2c1c3aa87510e9618e415a842d0cb21e1c21884de832f0a6c2bb8979032e135430081b10ea613aa003c9c700ce12dc0a789c103a208f40cb84c309c6001c0c8854b16ee0992003c9c7029e019c25b823d0f72270451a81971bca146c26181cb125e3714547829b157e15dc003823d0a360744252893303a6105c38181a704d6295404e85770f7207e41d184d4800f36cc0748d35168e078460f80c3107627f462f8c6b184e2f945e886b50ed221645368cf913da0c6439481d11a96063458b8553055e08245ae8767136e35cc6778a9d0f0634fc5a08d5304ee17a45bb8ce70f0e127c2558305000e24645a284de84ef35cc4e0826b104e13dc139827b0ee60f4c58382768b23139c63a458596ee095c29744eb91ee18e2271c1a1085509de09184de841307fc5af8cc8832f2a3c14d87b90aee0c64394897909aa1a343a887530e7a1d2431c88ef0ec219ac4e986e9032e161442585910a6d065e06c85d909c1053e47989cd01d234d467c89c700ce12dc4e0823918be307c5a3883b184e30d461e8bed17ca2f4435a876904aa2a7469f81e1018627f46358a6d03a225e40c68b170aa6053c6b9819716ba15dc55f8bbf103e28945a08209105a221446e8dc504ee0a6428f85bd14460f1c6d988850b7a288c2e187390a3621dc4ee87d313a60ad46f2816b09c6137a13bcdc501d234d467c89c700ce12dc4e0823918be307c5a3883b184e30d461e8bed17ca2f4435a876904aa2a7469f81e1018606344fe8c6b162e154c536814f032e2afc5ae8bbf103e35cc1048739164a28945a0887b076e08bc6d988dd12f220b444285770b3e13ac2f48de509be283c13b8ce889d7167c11e8979105a291c0e4836d002a0d3c4498de50845138e4a28892878f104c25289331af61ba213bc0030c5d08f60d180df0a8d08be0e984170e0607220e9c1a103a508260a78d7301d234d45a381e1183e030c41d89fd18be31ac11c8c27186a30f45f68a6d19f2019c25b89c117ca2f4435a876904aa2a7469f818d162e154c0cb8abf16ba2efc40f8a251682352c43e881d076e177c6e28d0d115a08246e284751bca1c72104cdb31b7237246ee8de506961a6c4708dd71abe3584504889f112507ee672824e83930744135826515a6295404e81f907d5065e0e880d90bb2327c0d184e0829f271c03384b7138203a469a8cf90472317c60f8b471076309c61a8c3d17da2f945e886b50ed2095454e8d3f03c2030c4fe8c6b14da25e40c68b170aa620d44638de5039227046f28c0d118e20d418c81d112f234d406c82950bb2145c64f826b104e06440d1827304f61dcc6e281990e7222141b68197160221ec2a68ce514461a0c5c289290fba07ec463883512f223fc483890b121214d417d86fd110615cc267812b029e0ad20fdcdb3069a2b84691881f047a32aa0e4cb5d008215dc55f88db0e8e179c13b87fd002e339440f8a251b8a025c39c888510f6348c51183b7039222144e081d10826129449987911af6068c0d0881503f60f1c47f890910ea14d20fdc8271ab507266d981c90532299c69485c316be274c10441c99382221451181d104d6099441381910346068464c8aab16022b845c284270a221024271807503f60722104c68b056907260d9822a812f2d1c0f08c1f018620ec4fe8c5f18d608e46138c35187a2fb45368cf9138e27045f28bd10d6a1da412a8a9d1a7e207c5128abf0aee2d746f281d1031a2c5c2a98d4b0df6146c61d859b076e072428d8de503a208e467c89c7183e2f9423a8413094a24cc5b28d7b15be025c1d58d0c839336cc6118ba904120a6414b828b154a2aac0e48ddb084e0d44517869b09ce13ac6eb8a49045d08260e88239186a317c67c89c7183e09ac132859f034625dc5f58893075607242118427145e082452a422f845e37223eec517084e110c517870909ce12e43fa87dc8333074428d83fb013e10bc157819903f22c1238ecd4b171a21f440e85df114112de25b89cc8dff28945a08b03179a137a0eac9cb08ea35cc6da8d3f03aa1ce454b44b79396104c25389cb0826019c25b8c5f01d234d44e389c117a215dc2f388db1bca1bfc46385e70c56271c46d85771396104c3dc829b094a35ec4998c4d11351bfe0e8851b0b3612946bd8933012e2f945a386b50ed2307c12a883b184e21646778cf91a060e7469f81e1018627f46358a6d1396) (ReplayFast.packedGroup 6 0x167c330426d939a2e52127c83b184e30f45f28c7b172a08be4e08bd10ed21fe2104c9cb139a12944e3800703ee24cc2098d7b025507ee2f988c7158d04ae0ef877d025506660cc8cc883f3363c4e086ab0f32240c47f8905025e1b3c21c803d1a9e27720fbc00703ee27041fd81f9000e1ed20fcc18901b20fcc0cc83c483ef2e544e64199939a145c0e8842f162625dc1188208831317cc4d686348307105c2cc417d9aa628945a083b70bbe146468688e114962b7a0abcd4b0f0621f4572414f83a230ba095c51b174e05ac2bb86e4800f001c4e640e99b2a0a6432d400791e6001a05ecd531691001e25b8b4703c2307c061883b18be06344fe8c6b162e03a469a855319f2271c6138be513822f443b486b510b227b4536817d16ba15dc55f89b719de2a7469f800713f21ee46a587831b8a21f46a9812b019e02f406d8a730dea2cec1e38de51ae636cc5a08ce5069a308c65588ad103a177c2fc8db911c237245048ddd11263452095c9c7138205f4003806705361ee425b87290aee25e4074812b03221ab453889d313022b3447b83c70fa612c44ee84cb14be053c08f412b81d234d467c89c700ce12dc4e08c1f168e20ec6138be517a21ad462f876910b205f455f8b5d136e2a7469f800713f2352c6a981e1018627f46358a6d031a2c5c2a9887d1b8a27b467787830f721d9c51a8d7302462d0459283b71a1a22b46f2834b11c220740958ac2829f17a4523412b924e29bc6728caa81f327740bc87ca800f03a469a8cf900ce270460f8b471076309c5f28bd10d6a317c3b4885902fa2afc5ae89b7153a34fc0f080c313fa31ac536818d162e154c61a8239177e207c51280071ae603e45398ce5049e1a742ef8b4119ca29b40a7873910f60edc6dd8a9b0255053e5a08dbb15361bec1db812a81f303a469a8b4703c2307c061883b13fa317c6358c2717ca2f4435a89c10ed221645368cf900ce12dc0be8abf16ba26dc54e8d3f186a08e45df881f144a001c6b98b4103a2063458b855301f206444c08de5094a127c2558db3029e1ce443d8b25076e0af42138675097a0d444dc84e710d231d20a7cb4103a2352c43e881d076e177c6dc8a9b069623846af8d6115ba0eb421981f902ad03e64e38067168e078460f80c3107627f462f8c6b01d2063458b8d350aa612dc4e08c2717ca2f4435a876910b229b40be8abf16ba30d411c8bbf19f226dc54e8d3f103e28940038d73168207442bb814f0e7221ec59283b71b8a343404b86830de20a246f2834b092e3394127843714fe29bc07c414f81d234d45a381e1183e030c41d89fd18be31ac6138be517a21ad44e0876910b229b467c89c700ce05f455f8b5d136e2a7469f8c3504722efc40f8a25000e35cc5a0818d162e154c6a5887d103a0edc2ef8dc51a1a37941a588e11abe3584504889f17d607ea095cde5069503e614c865a812f23744bc882d110a15dc641862f0bd2291a003c1d1138e05f42bb8067096e270400388bf1162025c001864b19321f5c32182850532028c13680f903420f0c38183eb16ee0b5c2cb409781d2019c25b8979106a231c00388bb11620b544e089c702fa01045118c0d1352269469a8b4703c2307c061883b13fa317c6358c2717ca2f4435a876910b229b467c8abf16ba26dc54e8d3f186a08e45df881f144a063458b8553035e2aac3418dc5012e1ce4422887b1a460edc09581910d52274c4c0822f0b4e246c4218955178d04ae45d884513821a0c6f28c0d1352269441a8979051224a411788f10cee04ac4ad82b50532053a04bc067096e001c4e089c702fa22c445d88c7008203a44bc883505aa06bc3418dc51556288c6f28c0d117e26a44d28d35168e078460f80c3107627f462f8c6b184e2f945e886b50ed221645368cf9157e2d744db8a9d1a7e30d411c8bbf103e28940c68b170aa6352c43e8c3b076e060c5a381e1183e030c41d89fd18be31ac6138be517a21ad44e0876910b229b467c89c7157e2d744db8a9d1a7e30d411c8bbf103e28940c68b170aa6352c43e8c3b076e37940d1897719ca025c06e82570846167c5f583aa8307260425884a5051236cc3548ae11566255c1958bc70c9e19340b0417d81d234d45a381e1183e030c41d89fd18be31ac6138be517a21ad44e0876910b229b467c89ed138e019c25b818d162e154c0cc817d1ae615dc3dc8dc5030629cc37a83c71b6633946768d0319b634fc0c4873910f615343f88b4103ed06266f28ced01b20fcc6b986fb0f06318c6648ae512ee374c6ea854713021204147837c830727040c4829b0f7215dc06c83f31ae61ca46a58c6309ee332443e83db12ee151c147829f03061a3434186f1146e04cc1e386ad149e09da0c1c12313d22d041db818286fb0a7c2ed42778f0a2aca0fbc0d907e6318c27b8cc907b625dc2a3828f053e060a0c4c0d911a633244bb837f06fa07da0c1cde5130210c450d417d938212dc0cc872900ce271c0ff800712f203a446389a5135222fc45888bb181a2bf413b82d5144615dc3dc829b078e1d8447b87d30f9606241d180cf0c96158c64c859302fa1e840c143a3835e132c51b84b106eb06444c040f993820994413819101f10b566548a530a5909de4638979136a07020ccc0d9052a176411e8ceb096e03644e0800703a20a544138c9f03221dcc135823d0bb2))))) (q (q (q (ReplayFast.packedGroup 6 0x2c7224ac4bf10aa138c211446f95562baa226cb41076e10c66868ade88470fdc60e437397a227045138ca306e6119220fcb4713f2301c4cd43f196ee27921e6c293187d0f2638d87970bca13c460843c78d0a06a20f7cd4b073e07ba1d6c4751b650eae40f85c887470e7c2a6437f873e21ea1bec8d913750dce3838830830f131c0c3435d9a9633b437d8a271a062b9466d89e9141219821adc5e50f3232620ddcc1f19b60e7453f80e503750d2e5948a4483ff272c0ff8413139907fe0ff893913950cae1ea83d707a102064e482cf01010be64e5841315cd032e6778a9d01950af65a382bd157d0bb6325862485af146c4a24255982e271a0ddc1bb04a90b561eb8cc2857b307c5e8804b057907e60fc8866857b2fb411c42ab983e21641558ced01790aae37c859480cf307c68c806684ef35cc196872315fe34fc1e68d3484db030c351408187ae0202127c6ab0322151a0bdc17b13b508fe51185bd0a9108be1f883c8810b0d741ad808484130d7426e40798342068c03c41ff9396239c003415782ae207a0fcc3f71919066653c8b8e817b352c69f8783017905f667286be82e72f941174157968e2d74551401f852a074400f802116462874489410d968e213a07eca3705562c3a065cb2702ad025e4e7845b193e0d741ad8ad2800f001c2d689cc80cf314c11c4007812e032c4e389f900ce001c41688f313821b1428980d9021a25e46c78a0b01f904364e689cb094a26040d181a1030503f65238c8281f325e435740cb800e025c3d889cd138e019c065804306a217942bb84270a1e2e845b288f302de07744e589c11b1e14ec36287b30a26255c6898a5d035e1f5407c40cb80ce025c14d80070bca2afc4e38577021a37146a587b11bca307c5a3883b184e078406189fd0d462f9447989c117a2363c3b487990d561b143d985130d6a346409189ab134e35cc5da8d3501961aac3d989a71356271c2bb87b112d2144c2f28979139a1294499841f078e26046678a4712ee18ac66483c51446101c4538a65162a1d3c39d824514c1032e6d980fd138225e44e680d9199211bc0ff8a4712ee032c4c081af09621f5434c844d13ba14dc265874511ed03f65ae8a5d05da148c55582f906f62c5c07e412b8d3214da086c0070bca271c2bb89cd1396104c0338417094a025c39387b1130224cc5d0888d1786333c4d689ab134e107c2538bb515a625dc12f8a470ed627046648407114e1e4c4b48a65162a265c3a7873b14c21e344b987c9011a05cc33140fd8aa62b6204bc9cd012e019c021800702561ed42f289c7021a272c4bc80fd11ba109c24a8ba1110a318407684c300ea07da07ec9c700ce001c0958097021a36cc4e589cd19f2307c5a3883b184e078406189fd0fee08e461a8c3d157e2d7407e8c7b13da1a8c1bd8b17163e1ed42f285771bca2f946a58351033226b44d589a71ae61e2c3bd837311d634d4536887d0fe2371447989c117a2363c3b48853155633bc54e889d0f0634fc5a08d531846376c34d8dd71b9236e40be8b2483ef00d40974199812e271c033800706a2352c095810d1b66272c4e68cf9183e2d1c41d8c2703c2030c4fe87f7047230d461e8abf16ba03f463d89ed0d460dec58b8b1f0f6a17942bb8de517ca3714213849511e62e8469a89c117a2363c5c48a6d0ed21e642c783190e5e254442981cb001233bc54e8d7311d61e0c69f8b411556354c26f817d8cb2048c21b8d8c821b2e344e6409799f2307c5a3883b184e078406189fd0fee08e461a8c3d02562afc5ae80fd18f627b4351837b162e271c58f80070f6a17942bb806717ca043439c882d137a14f446e864d0c9e149c2e188f313822f443b487990d5625a44298a9d164e05f44d689ab134e29842678973066637140cc88f70e8a1bc45da8096833335cc6f289cd139636d4043847511d22a5a0bec9c10d561e644e385e50f6a191c4168739139a379467c858f03f635cc0be897915560c646e284cf19ca0ccc47b81f90e8a36cc3788aff106217420becd73139a37944e58db5010e11d469a8d3f1b8a2bfa086c9cd138e019c0038cf9183e2d1c41d8c2703c2030c4fe87f7047230d461e812b157e2d7407e8c7b13da1a8c1bd8b17163e1ed42f285771bca2f946a588f313822f443b487990d5632644298cef153a2c9c3c1887d041226b44d589a71ae62ed469a8d3f1aa604346e2817d103a07dc6b987b50aee2b940cc8db30cb20f1a104cd4b138e33e44f68a9d164e21f46778783139a1aac3da85771bca163c191872f039635cc5da8d351a7e354c0868dc502fa20740fb8d4b176a34d469f8d531ae621f437f81991b66048c37883c683ef249c5378a80821b35cc6f289cd021a13e409e81228333352c6b98bb5047e2282095c067000e07dc53b872f0e5a04ac4e381cb1a2504ae4e38067000e07dc0958a770e5e1cb441681fb01b20fcc0cc412b968e307c4e38067000e273461a823903ee093c396872f14ee077c67c851b13e233946768d030d8e34d40e58d73025609dc66d412b99f2307c5a3883b184e078406189fd0fee271c0338007139a30d411c81f7049e27b4104826d19ca33b43c18d4b0d460dec58b8b1f164e21f46e28a7713820c6435581df0a36379469f8d530efa036414a812b0b3e2e9c523893102d60ad432c8b251142224c4334277852a) (q (ReplayFast.packedGroup 6 0x1f4c52d41158f4625fc2d882bb022a13aa0c4c4bf09c60fdc4108637034625dc65e8305079d037e25f89cf12fe16c438a829b038e037c47989c10f461a1c39484e305761a440a7842d16ee13ac0d18422829f270434386750e122ab455940b98d8e02e2016c4bf080a2b4c27184931652069c027802d0606161a06fc34b11e6270205cc0b91396104c06f80b9139612940ff80f9118e179c4c08b97007a353a06fc54b03421e4205cc0b9029e02e407c89cf12f2231c2f388f3138218ac06f8315138e001c128857711b613040cd859f014625ac3c286430db61b8c13e8445170a19c430d414f96f61644260800681bf03e405c88f31382273c41a85e712f20a6c3dc8729062a271c003857711b630343b08c450982066c15288f70fa61f443c28141149902e607c89cf070e02e438d87b511e627040c481d1176a095a05ccde501f20e1c28d8c35157e2d745768dc5168e078462f80df18be03e41c38c350b622d1c0f088c70bce23cc4e08bd10fd21da43d181d1136618ac5908c07100a070c672803d067a19444cd8c6b19da1c2c3888771062a271c67c8ce519da317c6f28abf16ba0e7c6a58dc5168e0b046a78be51b661af454e850b096e350465580b917d5037e6b98b7b0b220f5c19f88f319f2130425e84f7079e27045e887e90a962f9406e80df07de1da440281c319ca06840b283070d7a049c635898119da2a746d9870b17fe12ac3b88b57029e2c1a1c3c9cf0e2a1ee447989c10d0e28441a58b7b0b220f5c19f89c7098613041e7857709aa1cec1c3434b8d0e273c38a8a110ebe1ca43d1829b0b62231c2f385c5164215843278af302b623dc2bd89a5135221ac3ae817912522ad2151c34b000d03e607c86c7139107be0e8822903fa09aa07cc9c9139e03e40f789c7054626b45da42a383de03e44e489cf06e6273c07c82a286e7271c5da86d706e6094600381d104a10dce55d88f313810a8e2f28b4b11e627020f7c315139103e669b8b4703c2166441d86b116ba2afc1938c330d46317c635837b03de2c5c2a98cf901f2272c23a8db517ca04344e4839f1a9637141b98c35047629b46f288f313822f4425b8769054634fa1b9c0f91396105c4e4833f07ae07bc4e385770b321ee44e684a5082626046bd891912660684569851f0cbe1c0c0db85bb0b56226a0f7c0f9038e272a07ccde5168e07842cc883b0d622d7455f832718661a8c62f8c6b06f62f944e4839f1a6e352c6e288f313822f443b484650d76154c43c8315138e33e40038a6d09ce339467680f9076e27241eb89cd067e03e407088f30b320c540038ce518be2d1c0f0883b0d622d7455f8327186631ac5f289c10ed22f442328cf913da271c48c8577073e352c69b86a306f61aec2a988791bca37144e787b90e2a299428f864d0c9e17040f78d730b22152c2de8372876f30d465d86bd0bea0edc6728ced13821e8c4f689cd1bca27241cf8d371b8a22a4020833d017a10c46d98cab1a9e12942098831007a35ec1d343b79ae6123219ecdd31baa283c5558925086907be4e78715134a3034226874f0a0e24bc26a40f9968e2afc2cc8be511e627043b48c5f16ba2f4423289c9062a001c6728ced03c220ec3588327186631ac69b8a6d09ce33e44f689c7073e352c351837b0d76154c43c89cd15da37946e2833d0b1e30d465d86bd0bea34fc0f783b701f232ac5378a73124e02f46d98a3f0b910cf64e48315138e27346f28d730b22152c2de833c8b93104c3c8458f8f7224842c745bd949e06843c88db28b1f273c38a87df0ec10c564e684bf0b1d08ee61a8c3d13362fb41bc831513fe08ea1d0caed05ca12fc4878bf286f3307c55f8b5d168e0de207ccd4b1a6e34fc6a989c9073e207421883a101f1169614984c1186e152c5bb81e305aa0e04472459f939a130425284130f0d16664e681d1058116464e684e30a95163e4e68aed09c62fca026c9cd09822604368848f085216643b6804d061213da2c2c9ad14150d2e4e6819b0da20d2a2bfcdd31baa283c670454b986e2bb4381453f960e02f229dccf917150d765ff835d16ad14664e684c10336104c24744eb939a123c2098b77148e1e1426985630cc90dce55f8b5d13821a1c3d18d371392273c4bd8b470d220bb41b98aab09d510d62b184348197335c065436b95c613da065c0cb141e33bc54e878301960eb46e98dd5164a121457d41f583ea07cc1b5433d93920e7c6a58d370e16154c43c8cf91b8a33b45138b191a06139c6e98dd5141e1374242833d1129016e4af805a8a2f273c2098935108e272a246cbe7075911c64e789ad0fbd0eb65a083b7075911364e7897b11ee11c21d6c48d075a113227cc7b90b76297c29f8d6e89d72b94273cd4b073e27a226fcb4716ba2afc3474497939e125c35244dd968211341db80f988ea36cc07c44319a82352c51389e9086112de43c8b4c886330ec40e881f076e10c2179c0d90aa903e66dc8a9b175223246e282f280ab273c02a80f881a7273c25f80d3006a272421684b6898f273c25bc9791339035e2d280a308420faa069c3ff097e155401a80d301ae2d62218c3a10861099627182650fde156a24dc9930afe141424bca8509b512561a38b4285830fc44e24257938e290406f83f7097e0b9424a8b77006228fc12b82c10cb502b61bf83a30fe22d0461188ad015a) (ReplayFast.packedGroup 6 0x1a5c46a8374805f016c03481d1012202e469a8b4703c2016c60f80c311e61fa44fe8abf16ba2f4433389c10ed2301c033826d06f601a411c804b186a137c63d86bb0aa607446f280f91a96371417284bf038e0fdc06584e31b662f944298cef0e221ea443e8115017234d45a381e100b6307c06188f30fd227f455f8b5d17a2199c4e08769180e019c136837b00d208e40258c3509be31ec35d85531a9603e40658be510a633bc3d4887d0e220fdc0e38db3097e138c172832d03a237940ff8dc5139e014c2148b770b6a291c0d1802f0b7e09bc08f80f91a6a37142f388db00822a9419e8ccb017a05f41ce411f9ae6339435f8cdb1a7e1e0c5ab8d530afe0eb208ac19f05960c840188a990cb60ca40ca828b052e10a42da81a3130212ac67b853e8123271c003825103360f344e284bb030e0fc4118823716ee1b5c1b54053897e138c1fb81c705ca146c47989c112f220840c4884d034625dc41a88c7008230342da8cbd00a60554168860d0b4e2432034cb4703c2016c60f80c311e61fa44fe826d157e2d745e8866713821da4603806706f6379407c89cf03fe25e405c8d351a96371414d872900d22d1c0f0805b183e030c47987e913fa09b455f8b5d17a2199c4e08769180e019c1bd804b1bca03e44e781ff12f202e469a8d4b1b8a0b9425f81c707ee138c6d98d7101962f942918c650d76154c04883f71ae212fc27181c7139e23cc4e08729053625e4091842d16ee291c5678aa1023e1ee414d89790bce311c3b089a513520454326864f0fa605843e5411f884606c40d181a915fa1e143e987cb0282047c0bc84cb15e6288c2b185931012201c3e64123897e138c1fb87b911e6270441086370cea068c4bb80fd022a051c211409199f60c840188a6d13da21f40ca842d16ee2b3c55080910f721da44e785e7116217544d289a914ca2a9462f8059199633941554091884613dc0d182ff130101a64e38cf9000e2c5c260819b054a1b444e2827d09760d7c2a987851b6610a45bb84ab148e08a46b984f705fe0c246878ce517fe328c43e80691ae6273c4e0872905360d5441c8acd078a13e44e9866b0ac2101c47682ed024611ba034c069138206c43c481a915fa06d43e98547023e363c265406996b20abc4f98091078a13e4449840707f22b944f48d5f1ac233dc44c80690bca04bc69d42298e520a6c4bc88350bce236c0208c0d0ec20bb457e87d30995065625f84e307ee208431b897705fe0bf467383d0828f0f3c1828ce6822b1ca43dc829b106a179c60682d90c09032e25f84e307ee23cc4e08051033626bc1af88550852151c0da858705fe0c0c1e883530329016e02d89cb038e271c2bb8cf91bca104c25284751b6a03e42d88abf16ba02e469a8d4b1b8a273c5a381e111e6105c15284911af624cc4e08bd10fd22f9419381a115a61da43d186b118661c0c1a28ce50d46291c28a88630e16134c2a98563019630d428d809d060e29b437d80df1ae60d7457281bd16d9037e2bb85b10f46134c065897f106a2aec0208171144620540f740cb8ac225fc2d887150f72197c3748acd10521b0c508405b81f2037c4e388f319ca2d1c0f087e90d621a8c55f8b5d17a2199c6198863180e27043b48de519f202e469a8d4b1b8a273c06581df0e361c5462f8c351452266c58b8bff14da33b42a9887d04ae35cc02d834b17c9032e07c80df138e23cc6728b4703c21fa435886a3157e2d745e886671866218c60389cf1382064c34387a30ed233e44bf85b1017234d46e28a110842032c07c80df138e23cc4e08687139e28443d1897f0b621a4408a84c1033609f4275411593821a1c4e78a1112fe1ca43dc829b032615dc3a187410e7a1de428f84d511de23dc406866b1619032e514851b03a22c5c1e68553019610b4527842916ee291c5f084d3022a1f4c2b1856115a62ef40db84fe819733945a387e917a2301c0f086b1157e2d743338c3313821da45148c3517ca0c1c37d8bff0b621e8c0e88687139e25fc2108a111bca15dc69a80f11ae60e1c0c889770ee6032c62f85e50f6a0c8c12c8263045230c43b540cb968e2afc5ae8be5060e33b440085771a9617d40658d3f0f0636cc6a983ad094a24cc592814702450e1e6728b470fd22f4460381e10d622afc5ae8667186627043b48a29186a0c1c37d8bff139e064c34387a31bca15dc4bf85b11a6a35fc297879109a236cc2b180cb18be17943da86ab025e121c5de80a30c2e31c21a5c3f11389016e55f8b5d1a962d1c40086bd0bea34fc3c18d53075a016c592425794ae303412b40cb968e2afc5ae830719da20046a586bd0bea032a078c6871422064c3d1857712fe16c446385e714ae30346ba81710fa62bcc09f81330b5e274c5cc40df817203e44e782e5097e146c47989c10d0e064c1a580b91a6a03e406f88e711e633945a381e10fd21ac4351880510c62f4460389c10ed228a438585530b621e8c0e889cf03261a1c6f28db3186a12fc172832d12fe2afc5ae8d4b1b8a231c2f38a5715762a540b889b30c5603c43e98c5f007a158419e81af1336296c0de8ced0df6108438883cd17ca1af435f8cdb1a7e1e0c6a9834d113a232418085330c0e376c6118d231412332c1fb83bb09c6161c1888047077a2c442da434b87ee138c0c4842d08522ddc5fb8a470362068c5f0811504af))) (q (q (ReplayFast.packedGroup 6 0x307c06182f713fa31ac3888c3505d206ec285802f01221ce469a8d3f031a1aec3b88dc5015a273c0ff8979005e20b429a833911ba22144e088c7181a21fc43a855d181e2bf43088af30a8604c429c40ad9ae63394056401799f62e6c0be881f118e179c46c88c11a460db400b8ae1067a2aac41382990a79037e4e08319097e273c4bc802f105a264c5d187291542171c3dc829b0e6e1d2421688ef11ee1064254866b0ac215c44de863b0a7a190447686ef11be2bcc21c82450a6d02ee4e689af03362ddc0e88bdc815b153443d8239186a07fc60f8aff09ba1c140ab8b2480b300bc4e78091105a16c44bf80591396273447981c7094a104c4e089810f0e06840d180ad02821b1c6758b7f0272060439080bb09b502b65a381e1005e02b441d86b111e627043b48bd117ca1ad46688c330d46317c635837b00b2272c0e38b17139a12944c081a30342271c49984131af633e46f284751b6a273c048882d0e7237145ae89f9083e2afc61a853b13da1af467789d70a16045469a8d3f15fe35cc4638b7f0e8e005c28d84d9013a037a09cc7a3139e25fc2d8847d027219ec28d8449030f07442108bb6830327344e384a5126627046068c21035213342bb4141939e25fc38a8ba2822b271c2bb88dd13821e8c49985b107ae0b3c1ea87e1166a134c1d38c9515e617a43ec40e58b161f0205dc721040a21cc6074059817607444e6805901b2176464f81a309c10166479802f012205044e380ad19ca273c416811517a22d1c5f286b505ee317c4e08769133633b40f0880518d6070c58b853b19f22ffc4e68de5063202ec61a87391b8a2d7465d8abf11ba15dc35e85f50a1621ec02c8db3094a104c49989811af628840d0817d1956343c68880e51a0a20946ca84cf0f7a125c1d98c9b08a223ec399885e80b323cc01780910282271c0568ce5139e20b408a8bd1168e2f9435a82f718be27043b4899b19da07844028c6b19f22ffc61a8cbb0bea142c55f8b5d0d7a13c40e18b170a7627346f286870f460c6405d8d7312fe371402c842d11de23dc4e98bad0e8a2ab437888fd1afe10e44ee81a10a9501662bb88dd0b62273c4168739076611f44c7898b10fe21d428f87af193632ac6a08aff00b21c0432188cd10d619aa0becd731a821534163881f0a9634d20a0c0bb028201a44e6414191e6024401789cf09e227340e384bf028210b4478814e828300bc0488739065a317c5a381e1139e20b408a88f317a20bdc0e1880518d62704672870b186a2afc5ae8667187a258467687111a7213c4056876917ca1af435389cd097e071c6d98de503a202ec4bf8dc508fa31f40a78b7704ee374c6ea866908a612040a0828b052e2b8c27b414184d607f41154123908a048a05dc02f012205f447989c1038e271c60689cf105a13c45af80bb028105f6048817c82ff1ff4422417d918e16c401789cf105a179c27888f313820c643438b21136619343278561028223dc51883b310ae06042674161964635da06bc9cf108205844bd87a30d0e296c38681d101ae08120b0c49b139d05064e78a5b09e21c32091c4f1078d02464e486c70121047e59a8313074e15bc3cf4115939e264c38a8496812327240488315138d03e6161849481370d5404d40ad939a273c15289c504fa272c4bd833903be0fc204dc841056d02464e48091139a0c5400389c503362ddc2a382928123272419f802f11ba2d1c5ae8abf009a0f5c69b8c5f139e07840488c35100a070c63589cd1bca0c544798aed162e27045e885530f46199c61e896114da026c4e685a5138a210416081df1269026e5f285770ed232ec35e8cef13ae34fc04d82cf094a104c4c08b35126635ec0d081a315a60e9c3f0854b13ea02745958af30bce168204dc9c119f2273c01784f113920e7c69b8dc5139636cc67280f9015a273c38f857709e223744208c0d0bce308452d88f711821f8c26683b3119605fc498898b10fe026a056cd73015a02e457f40f99382272c34389cf12f636cc3868339181a1ab455688f51ae6375457f40b980ce207a04dca610ab902464fc802f805e273203fc5611365019e6e98dd5141e0732026c07f107500be05c80f9005e273c1fd80d911e6270403380d9148e273c15c88f307f6013447989c101b2291c4e782b905ca12fc0e384e3139625e4034805b0722084c3108579032a0abc216842916b22a844f9809b1656335445d88bf011a25b458580910b65013608a83c512ee260402684a5000e012c4e54067813e019c4e382510b6225fc3d1812313961a1c0e8811f085e0f142108977170d048e28d84a50826105c4c0878715a625dc0f28cd508be2e9a08fc7a312fe16c4343825703a210842174067813e146c57a8b6900cd045647989c101b2291c15c83fb0a2602f44e581ff094a104c20b8b7f13021e1c569844912ee026c22b8455071102f647980d90572012c5ba800681231f4c282406981b231bc469806786a600b202dc8f31382071c4e5872912f2036452382b9181a144c57e8067034625dc034842900b62d62034c50111e627040e389cb12f212fc27182e501b2291c15c8637060a1efc02d84d880cf12fc06c83fb1302156c2a3849f095610a4147829f005a0e941a983e080b727cc0db809b165632043b0404b92f227042d887150f461a1c0b886911422288c3af8bbd0ac6) (ReplayFast.packedGroup 6 0x2ac12b80f0815701644e38577005e237467c8dc502fa32ac6888a7f14de03a2038cc5f0472010404a8c35168e2afc5ae88f317a2199c61e8bed00ce2f943b486bd19de01340f0880518d6016467c89ed153a142c40081c3162e14ec02c8007139e005c0178ce509e21ce40e88cf9138e37140558c0d11ee16c434387a3139e13c42bb89791152269445d88bf181a18a441581230c9a193c4e98bb114b601c423f40ab90f6379462f8d73010234d469f854d152e02e416340818a3627340e881a50b22152c16a84bd097205941f78385173e089a038c4cf0a3a10840b5865d12d1019e4e681d1033613041f8848e808307444e48041139607fc4e682f9041a081c1eb808115aa08040384041939200bc02c8017139a02ac00380411b66074c0124041957e2d745a380ab064e01340178059138e27e45f286cd0fee317c0f081c3162e04343b4899b0a76272469b8a6d06fe30d40038de519f237144798bd110021af46728a9d1a7e0e8c0338abf16ba2d1c0558327009a00bc02c89c713f22f9436687f718be07840e18b17021a1da44cd853b139234dc536837f19f230d44798bd10d7a2a7469f83a3069a001c67287a30aee379446e80171b8a22a445f8041067a02b457040679ae6019a012c9cd0826129416786870f46271c2bb88dd11e60f5c57889330f2235ec59a87e1004a1a5c1d383d501c218ba033cbaf075a019c1d540ad939a27241eb8d3703a20e7c576851b067e348c51f859b103e26046558d0f14de198417e839916e502ae4e681d1033613041f8848e812b00bc02c89c713f1016602c81c7139502364e485b10552188c21d401f8032007a02cc059139e273447989c1011a0a5425f81d104ca068c0c8802f0a1a138c06c83ff104e0cac3b989c912f232346418b85095210a40e4408d939e01644e6802f015a02ec0558d350e7223cc4e084bf038e36cc6f2823901be023406e8c1f09e2025400082e10852274c6a880ca812b317c5a381e117a20bdc4028c6b03862afc5ae8c070f8a08ec35d855313821da461a81d113ca2f9435e8cef0f5235cc6e28ce50d4e34fc54b8dd31baa19a4240809481bb00bc05d8739139e016405680ab1a6a317c5a381e1139a23cc5e882f7100a31ac0e18abf16ba301c3e2823b0d76154c4e08769186a074411c80df13ca2f9435e8cef0f5221ec25f84e31bca0cb46e280dc81bf273c0178059015a02ec0558d3518be2d1c0f089cd11e62f4417b880518d6070c55f8b5d180e1f1411d86bb0aa627043b48739097e138c0e38de5186a0cb46e2885516ee1c0c0cd81911aa200041708be50d7a33bc3d4887b0196307c06ec2e919b605f46728962819727044e689cf0d0e13c455688f7029e2ec452d851d174902ae4e684bf09c6071c1eb800d01f22b4c38187851042023415b83fd085a0d8c1b08365139a2604255849f0ab223cc4e081d1015609cc5cf850908f60efc10b8bc681770c544e440ad939e00bc00b89cd11e62704454805911761a14056831512f2179c3158841110a288c05d88a9139a23cc4e084bf09c60f041e1885516ee1c0c468819106de354417082d105fa0a2437e83210cfa23dc2b940bb83a20fdc6b880bb053216fc0e48977162210a41e8830506dd02ee42088850bce23644e0861f137a147c2e1887714062bdc57e86110c26274c29c40ad862a2722055c9cd1302151c24f8432812b13dc0e483db086502361e9822e801b03740064059815602344e68069011a23cc4e08769139e02545a381e117a20bdc35886a300b2273425f84e31bca00bc39c8993065a317c6e28b5d13f2301c55f829b0bc633ec2f688f718662f3c635837906f61aec4f68d39015a032c4e640ad97ca0cbc54c872310f629e40be40ab838e272a04ac08d139a01a40468059139e00bc04a80590196273204ac82d12f20a6c3dc8315110a23cc4e08729139a12fc0e383f7012a35c40c886ad14ce1e143418ab2812b1ee429e8b7b01fa22144178a6681231ca425a8094811b005c45d89cf11e62704394802f00b212d44638979105a1a140d488f70fa61f3418a887115f9016618a89c8802f016400b8007139a27140e883f0802f02444e7805903fe25e4017882d139a23cc25f89c109c602ec00b80d907fe323405680d9139a0ffc64684bf09c623cc4e089cf03fe25e4017882d17462a840ef872b085a10643ed8637095206c42b0849f09560cac476888506da2c0451185690ee60a24142882702a2240414c828f053e27742d986e911160234305821d042a2c2c12080ab101e0c7c4ec8ae301f61042056c1d1052a08f4127882706561dcc442836d035e2e1438484290391005e47989c1005e024402c89cf03fe25e405d876917ca317c5a381e1183e030c5e882f713fa31ac0c689cd097e138c0e38db31bca0cb441687391b8a2d746038abf057a1aec1978cef0e221dc40e8823901be30d417481bb0a1621ec18a8d351a7e15341a6801718be2f445a38c0716ba0af455f89c10ed20cbc6778c1f186a0ba40dd8d351a7e00bc4e78091105a07fc4bc888503c2030c17b89fd18d61c44285818d0d761dc425f87391b8a23742bb80ad085a23bc4788419095219ac07f88f1138225e4463804116be288c37e8901051103fe6b98a971baa283c47c80fe815b317c5e88b47180e2d7415e8abf13821da41978cef03c2)) (q (ReplayFast.packedGroup 6 0x5c2f287b50a7a00944d389ab04da30d43fb8239187a0dec47989c117a21e643b486ab09be339463d870b144e33b42a9871100a223742bb84a118c204743d68a23170a2b2c49484510c2101a600b89cf004a161400b89cf004a26b400681ff005e27244bc882d00d2267402a86b700e227340ff813501a6001a034c00d010e005c4e78025139a26b40344087844a001a038c9c11b1e1e640434025805e005c03885e50f6a14f44e78025139220b400681ff12f20264477809b001a026421689cd095e0e5c31b8006813727043cc86ab010e1e3a04cc00d168e078460f80c3139e07fc01289c912f200bc00b882d16b607a4136807116ba2afc0268c270fee0dec61a8c3d0bca1ed429e8239110a34d429a88f313822f443cc87690d56137c63d8ce50d7633b451385530e22014463088dd0de2149c08e8acb10e61842028cce519da005c0178803139a379455f8739001a07fc60f8dc5168e271c67f8051038e07e469f8be51b662aac2a6857d1102066204ac95d090d01c600681ff139e00bc01289c9105a25e4442801711e627046c787990d5601c447788f115b6021c0d485250ce604a426d8873035e277447e8b8480e300944e489cf005e20b400681ff12f20bec04a80251392273c017882d002e1cb4038872f03f601a44e6409590ca001a043c9c113921d142b086f10872346c4ee4071804a34d40068b4703c2307c06189cf03fe27244bc802f002e20b45ad81e904da23cc3f48c270fee0dec4e0888519ca1c2c2a98c35187a363c4e68de504721ce46e289c719f62044159832d097e01445ff892702e6328c63d85951a7e01c404389cf11e223bc56d89c10d561e6439785250e8a158437885b90b6e36cc6b98a96810f136c28e829503a2042a038c9cf139225e417d8c7d03be0582012c9cd139e005c01283a106e5010661086b2804b00340ff8017005e273c5608803013500364e68071004a003420987910342068c0c1400d939e00344e4897f0b6200bc416801711e6270401287970e36272c34388851b1e108438781d1085d003600b800d004a16144e7400d939a01c401289cf002e1c6c017800d0bd617bc46b851713961e440d081a3030500360388017005e200c01289cf0082273403888f31382009400b802f10060fcc3cb89cf0e360adc179809b001a0d1c200893515a626043c88d7f093e12ac4e58ba1095a1a1c0688ac911e22ab40d489bf173e021a020c9c9105a16c44bf80410459021e0e88b9c80e3273c00b89ad005e27342f9871b0f4e21040128bc51382144c5d08989053201c44e584a516fe1e443c3825f063a1122038c5f3139e1c6c4d689c113120a64238868701ae303455684a9138d0166436886f0f8d009600b802f004a272c3da89cd11ce129420989c713021e1c35c88dd0a4e097c12c82610a3619b2012c025139e00bc00b805912f61e5c38d880311e62704343807111e627043438803139a13c42f28797056e00342aa8347080e2b4c4c084b1094a1ed429e86ab1b1a26ec556892c80e3272441682bb00e22214355809511e6270435586870f2e1c6c15d835b100613c40e381f9144606bc3a2828d029a23dc0434095938e12842bb8c61144604fc55b40879462092a038c1d1139a27140b3829312ce135c66e4059805e005c4e7871b135a11c41e44025805e016401780171b12273c4bd85c7132613c43cb88f3004a273c401809b0aaa0ccc20388f70bf500964e089c90d0e20b42d8835b004901664e588e7138e27e2012c8850e1d005e02c8025002e2734033c0070336130424784290545005e479802500b2273c00b802f01b201c404a89cd094a104c4c08d7b0f0e06840d180ab0d8e02b402c88f300e2273c00b89c1015600bc04a89cd094a00944c081a103460a5406c89c703a209ac033808709c1019e2d887a303a21a1c4e684a508261e1c25e8981034625fc06c8067084209cc103827b04160fcc597846d0132113c1628126815b138405687210e3e0602056c97f0b6220b44e087a3115222fc5bf808d0b8a11243658455030d02ae4e689cf00e212942098d7b00b2271c4998519012a25fc2d8802f105a009406c88f31382204c05586c7004902ae0558a47087502ae38a875f14250256038802501b223cc4e087a300b2271c00b802f13920f5c16789cd094a104c59a8981126635ec0d181a107c622a445d88bf0226047a038c02501b223cc4e08059138e273c00b802f139627342ec8071170e068c04a808719d5025601286c71391021e45d8c0d108a296a038c8f3139601644e089cf139a009406c85d9052a271c017807103a208f40338cea80e3009436389c880cf1a1c3d1897b0b621084048842e80830fec43a8ca6804b009447989c0804b2d1c0f08b5d157e013435886a3005e01644e388dd19f2317c0208025139607fc672852911e614645e88be5064e301c4fc87690aee1b343fb823b186a200458b853b19da17d46728ced00b233e45ff850b1396273420984a51bca273c0ff897f0b6200bc00b8dc5010e34d43c381d51176303c438897c804b27340388db303a6104c252802f00821ce462f8b4716ba2afc02681e1012a2014635805903862c5c11c8c35139e005c41688f317a2199c61e8bed0a76019c5f287690d7a33bc67c89ed153a142c43d800719ca37944bc81d1138e00944998d7b110a) (ReplayFast.packedGroup 6 0x5e5698558801b0d346118a2d00f201ec5b74007804a2722001c00d139a0d0c00185ad1399000e4e6800d084e00b44e4800d0086005c0ff8979139a109c4e28007005e221425f867511e6270425481d70a22000c2bb803d0bce231c3158a23006a033c325853d0ac6164c2ae8299101619b4077403d802e00344e68427138a001c25f8063010a18dc21383f7028e1512017c9cd001a109c00180530059005e4e6800d005e003447989c10f4627242d88043002e17a452384d30ac6013a00bc00d139a109c0168003139223cc4e08087001a010c00b897f110a273421389c50b6215dc46e80990c5e064407183a70de200d401e8437096224ac49480e50f7a0242017cb8d139500b64e384bf05ca0fdc0ca8320802f00340f389cd0a220d444a9802f139a00344e48043005a231c54a805b0bce23cc4e0807f0a22079c1a88953084e271400b8a5b042203c452a89c715a6160a017c4ef139500b600688f313821e8c4e485b1008600bc2f48a4709a6158c027802c805f2734006809b139a00345c689cd001a109c0c489c70a22079c1a889531392010c04c81a10346027c4e6802f001a109c0c489c70132068469a800311e627044e48ce5168e078455f8b5d009a1ac45688bd103da1da45148c35138a2f941838a270d46218c3858d4b00d235cc6d987f1010e33e41a888010b62010c6e2826319ce1c0c62f8a9505c6177435e804b119e025c6558d53103a216c4f585df1846281c456808100e20c041238dd711c6283c680409f948e2a5426c821114a9026e5c689ca809f178c2f089c912fe16c434388f7009e19ac52d8a110cee2ef204cc8f313822734006802f084e15dc28881e706a2254c4e2852f0132026c47989c10f461a1c4e6800d084e35fc26889810a22079c1a889531392010c0018ce7152a0c1430b8919023a029c1058b808137153c2df84d512d605ac1018226813305941078142812f15dc00685111a1e34445378a73104a0ea45ef839317d61ef43ad40918f5e1142043c7a31931012e0178c3500062afc5ae8b4713822f441388086805f00bc006816f139900be017800d16ca272a017c099001a273421389c912f2010c001802f110a1ee44fc89c7097e2a444e084a9010a19d402580910bd214f404b80348123221402587b9139232541e2836d080e15ac01a404b8f72179c4f1837d006b27045118109035d00be4e68099001a109c4e489790086000c287835101361ee401a84bf152229ac172891501220fdc4e0808d071235c4017813312b100d600189c9139a026c3dc800d06a2143c04c84270536010c4e380070aee1c545e281dd0e32270402587290d0e0f7c01a8a111232130c28f873b09a9026e0068427098226c2046c08d139102662d689cc812f18ac1fb83df079d024600685e90bce1512046c7d511322772043cce5198a24da01ac035029e272a040cddd1a9901ee6ed883c80f3376c6a640719bca1b02034c55310f9019e09d89c080c7138c4e6405b80220492001c9cd001a05bc001405592e2262c4b740518be22c22027c9c9130e2be2001c003138e0b94202800d0a1e273421382ad056612fc0c58bab0c6e013c024848f04260bf402e8b39081201ea017c063020100b64e689cb001a13bc0ee83b906ae0d645698d2c800700340018b651395000e4e6802d01b2003412989c103ba109c00189c91a260e3c523809100b602f2016c00d03ba2734213800311e627040068d130a260e3a00bc9c9130e20cc4f34003801a144400b829503ce000c04f842f0eae078c4e68427005a001c04f81e7052a07bc10180d51a4d00b64e6881705be00b2001c00d002e079c4e68097002e273400684271392079c1da802f11e627042888b2313e207fc4bc8067110a12fc254858300f2138c33a88c706da288c14486831906000c3b981ad050a0b6c60a8357057e1efa017c00d002e27340f382950a220364104826b0416254a00bc00d002e00bc00689cd03ae109c04f83510a56080c597402f844a001c1a88af4802f089400b81d70019005e4e68017001a109c4e480070f2e14441da840f00e200344e684270a22005c4e389c9000e103c1da8051138216c43cb868700aa27241da888513821a1c6c786ab0b621e5c4638c0d1636303c1b6808d005e1f4c5118929125601d438b87ab0e6a04fc3764055810227241da88851382363c2d887970e36015446783350e3627241da89c10d5605ac0b2881903621c5c3e9881b111210e451182a900d20ad2040c4210e6a27ec0b5808107d20d44506408193821aac4e485b10f2e1eec0468829125224ac3d582b480e3272c20d8071001a109c38d840c80e301c41f488c706a22832038c9cb094a003421389c90b62144452c844908b227ec210815109de07c2034c9290f5501564e485b10b661a7c6344051801a27342138bc4802f005c47389ca805f27245b583b51905005e00681d7002e363c1ff89c9139a17dc21384b116d60ed40978c8307d2231c1a883ce804b1f4c40d40179772003600b89cf004a00bc03485e5001a01444e18d83138d014600b89cf004a26b4006802f0101003600b80690bca273c4e6800d03fe00bc4e48979105a221402889c300aa131c4e38995085a12fc5798d5103ed014600681ff139e00bc4e4882d12f2221469a8b4703c2307c061806916ba2afc02689fd184e)))) (q (q (ReplayFast.packedGroup 6 0x7cc430803301f603ca038c1b1156501be4e588ef10ad019e1ee8024800f273c4e5897b13821a1c00489cd019a00bc03d8071138200bc00489cd0322001c4e380090f7227340d081a3019a290c5768ad303b6019a003c06f138e012c4e589cf032615dc3dc897b0d0e1ca438a89211842236c003807f17b206bc3ea8081085a01d434a859d02ee1e72038c981096201cc3dc89cb0e52271c304833f13c2248461080a91566012c05a8a7b01d6159c0298bbb035e01c4297407380e62a4a03dc9c1138e00243dc89cf139625ec34389cd019a27241ec84f712422bb403d80090f72271c4e68aed03462b4c4f9806680f726042588b7d13e607d40d882d111ee168a039c9cb0326271c2bb87b912f61a1c39489211842236c00380a915662f6453d852f013601c6216808080df03345494067819a027a02dc5e5007901564e386ab0fca17fc3ff87fd11762ba2004c8f300aa079c4e68427001220fa02cc9c70aee1ed44e486ab04ba1f9451187d51849002600489c115762de202ac009139e033454988f313822aea01ec65113bd002600489cf147627340d18009139e079c20684f50b9900260668a93139a033400483dd0c62033413c855880132aa4004402592ee1402004c009139627342098791082e13d45694009819a02ac4e680cd03d6270434380a7138e236c1ee80bd005e06440d181a1004a079c22184270a2210944d183d101a2016c03d8009004a079c4e681a30342110c2888427084a03344d1807b00b60f741e8819103d6029c4e380bd02fe02643f9816b007a22fc23b8203053218cc694403d939a27044e3817f013223c40178577012206443f9816b14b619dc05b88db07ba20d44bf87b700aa263c01e8071117a22943c380670196130c4948a2109da133c056845105a206fc4118312807b263c0b5802f032227044e3857711b627341ee897f012201c43c384c30682288402c803d1156032c06c403d906a27044608d4700cd002654383f9010a1e1c2618009117e22ec01e8bba8013271c0178577019a07ac4e081910986288434384270a22068c0d08443084a079c4d183dd150e0f441fc808511b620d44bf806f114a1ff403989c70aee236c41a897f0f7a002404b86e9129a0244511407380e6071465689d880e7296c4e0897f0196068c0d0844303221a1c1ee89c7010e1e6c1738ca905a619bc4cc85210f6e06dc2d48ad300e62d4a037c9c7005e15dc06681eb138206442618a210d0e236c1ee834100de22ac06580a505321ef413580d3010d01be0c889c70aee236c4608bbb1186231414c87bd04d601bc13a822b038a14dc0d940ab84f21562054c6ad0d522aca052c9c70aee236c3738bd8810f2684186830f00760b44055817b0b01021624480b90bb61fcc0548a2a80f7273421380d1019a01ec5f884a509ca11040524071939a12241c1846080b7273406681eb1382271c6064025939a068c0178191014e271c2bb88db07ba02f44bf80cd03d627040128413094a03444998787097a016c4e3802f0aee03340f589c1032212944998a2111b60f7405980b10ffe17f40428a7b062e2eec01d82990f7a0c341358795066e09d40e289a1134a261202dc41715a627d40db805b117601c414c827904d5016e47b89c7106a03340438cb90b561f3c02d827904d500964e681a3004a13d45ac4025939a03340f580bd014e0354012802f032227044e3857711b625fc06e88bf117626944d480df0a36064434389c711b625fc05c871f11e22d543f98677010216340c280d681bf1264038829905e903764e680cd03d602f405380d5004a06840d1819113821a1c4e38835010e02e43c380dd114a30840db85a9032d037626189cd019a07ac4e080a7138e15dc46d897d0682058c02d82f4817325dc28d81a1034620d44bf84b109122acc0db85a9053a093456984d90bba028c17182d1071a119c4a783af0c1900964e681a3005e06444e08687138e15dc46d83dd106a25fc0bf809914b623c45aa87f30cee021c01280810a3a262c4c788bf134a0374214848b13ea019c49480ad188e02e42a4406793821a1c31382d1061600ec03386d90da5037645488bf0a3a00bc0c889c70aee236c4e680d70f0e12641a08a2100b203664d08c5904b5035e0b589c70aee236c244858d08c211a448e82e7015a1f1c36e8c4681ab273406681eb1382271c60640d3838a09d2052c4bd014903464e6849f09721e1a053c9cd019a029c13c855881971e943bf40bd939a272406680a704f2156205dc9c70a5e16fc5dd406793821a1c01d803900ce02ac36987a5015a08fa05cc2990cd902b632982a08157270449486f70da5029e03b8aed15a5027e46d85770fce179a04dc6870e261ee43948ab30ae2157c51b81ae80b7016c51188148133267c0d4409780a6228c373409193961a1c4bf87d50d12362c3e5807502da0dda02dc8db0aee272441a897f05320a5402d8007010f23c423e4085834612944fa8001058a06a41ee876514f502063ea868907ca1f2a03fc7b90dea159c37780b50ea61132003c8db0aee18f40298121000e29a203dc3ed096613a203cc6f50d91016e02d805280e32eec4b2805b916e33c2026c04d1399014e46d8d24809f12fc36f404d897e156a025c7b9146900f614c8476805f27343bb400d90b60032012c8b511760342006cd230019) (q (ReplayFast.packedGroup 6 0x272446385e7011a22140b88a6b0c2a018a01aca23006a12a44e38577086d014e14c87b508ed013e5bc80028097013c1a880390c92000c0258d0b138d013e00180cd009e342c001404f8a9e271a025c11d0bce285a01ccc970005004e0c886ab1475003e13c804b011206840ec800f002603341ec8b7d0fda18245ac8b93029205444e086ab1afe1e6401c805b1665012e0d081d916fa013c06681a100960764009800f16b227244e781b904f2298c2478d7f0da21e4426181650286054403780570ede27244e7897916f2271c2bb86ab0dd2236c02c8b1501d9013e0d084bf085501364e78979159a2d3a025c9c1095e06aa014c06100be086a013cb59009900960148027004a271c025807b000629d40e789c91a7a25e417d4029939627344c9851d004a271c1fb84bf082635e4172846b014200a46c04027804a271c00180cd009e000c01389ad04f2273406689770ab1013e1ee8d42804f273401289c707ee000c28e86e106a60d3c0278027018e2a3402e8820809f2a4c00140298a82104c0148a8c8097273428e8993004a271c216804f1af22a3425f82e507ee3604050855b0053017401482ae805f06a45348cb2804b000c5bc8073010a01ec53a8835009600bc6ae80248097025c012402f939a12fc001800704f21474281893d12f202044e58821009e1e1c0d18977087a10fc5888ad313e63482012c085106a01cc04888f31382021c4e68003019a09e403d8991131a147403589cb12f2260c45f89a5115222c445d802f0322009459e87b90aee012c3a78c4712d20ad409580ac805f1dd45be85471302076425884ab093e014c394897900060f7441a80cd04f2264c28e83fb005e0a3c14f82af0362218401980fb0206045c5998afd059a022c1d283110fa60e2c0e08b630d01014e59e8921188e014c2bb874f13a602a426a87d10d0601fa029ca35167a014c623874f165a0ad409581ae80d7273400183dd019a001c13c822308261e4425284170322068c0d08977126628042058b6713e62a1c03e8b2b05322cfc3a6838102d601ac0574097810a20d4039809111e627044e6807b000629d43558415135a272c0408791004a12944998a3c80e710b404b879100062de44e689770322025c49f894b0122021c00180cd038e0f7401284a5082e0f444998ad3080e2af43dc81b700e616ac02a4097939623bc04888f313821ca449f894b128e10b40438085139a000c066807b1322263453a87b90aee2a4c46d8a69012e033454989cb0322009431d892100e631143a7815b11820ad407a8152812f14bc04b88f7106d025e46d85770ffe1ab446089691442112a048c9cd00061dda043c8f31382000c4e68085010e028c35085c10f720f640668aed17aa2a4c5698835130212c425289cb0e5216ac3a386850ec2179c4a38ab30fa21a0c3c94087800602442bb87b907b20cfc06683cb0a3d02160018007183e27240488b5d010e2f943f587b911e627045e887691a2e287c0428754810f000c4e68776810b27240438085000603341ec8091067e0f2c2bb809717da317c33f8b78812f312c39f851e810f000c4e680910eee001c60f833f010e2a22048c33f07b20302043cb5d0662030c3f589fd18d6317c33f8754810b264c4e48003039e34dc5368cf9067e0e7c03d8d4b1b8a3394017845d017e1c2c50a89cb1b66323c04289c9139a000c0668bd507f2101c19f81a515262bb41ec808904f2343c19d87b90aee021c4e4830305fa03cc1b885e70736046a043c981147d021665f8d53001a374c6ea8a0f124a033454987b91675020603d842d082628ca03fc92f015901ee4a48941129a2a9c03f807b138e000c0ee827916ca272c04387b111e602140404087800601ec4e380cd00fe27344e589491282253455382eb04d6270414c87290101021639489c0810303341ee8a17192e24842d5407f939a000c06681dd000601ec4e38949128225345538a930a3a13cc4e4874680f7342c001407181120a1c27e821880cf10b43e54063988e271a02ac9c70aee2f62017c3dd0a0100263da8bba800f019c00388e7000e273425f806300aa10a401789810f0a002425789c080cf16b44e640099396001c0e789c907ee0024343872916f2102c3898071055d00be00389cd019a00ba02ac007139a0334410802f87ba18c2003c8f3000e0334549400780fe2704004802f138e019c36286ab000e27342138c9700f601541c7825f0a5d01fe4e6816f000d019e4e685ad000e28ec03f802f0322001c00489c1138e03340338a35053211da033c00700ce27340c8842700f501fe00383510ca901ee00389c9008625fc4e089c700122734066802f07ba325c65884070f7201cc03d8957129a2d944e38a8f138215dc3dc89690e2625fc4e587290d0e23dc47785ab0bfa29ec2ba8567118201d40d788c301ea1b543b1847280f71c4c4e385770f72273425185ab17b2130c03a8bf11b16189c4e581af0fa6159a039c57700a622ac3734067939a05bc003c0cd1526001c4e789c1157500961ee8024800f273400384130f22001c4e68977034200bc0c88009139e1c544e380cd07ba285c2528417081614044998ad3080e06dc3dc8577157a16ac5dd87c717b229a445588bf11720564090863d02ba01f43e1828308f22b5a003c0cd139a001c03383dd05e209e41348b71033a) (ReplayFast.packedGroup 6 0xa011c003000a09e404087af0de60ad2000c003003201bc01089c1003e272c4e680630f72008c0018005003201bc13c80810f7224844e580211382018c012801f0aee236c4e6808d0122009c30185fd14d2013404c80010fa21d2400b803f00ee1d62013c9cb003201bc01089c1003e1ee44908063004a15dc59e874b009a0142011c9c900ee008c59e875104c20334001851b139a00140e8827904d6005c110842913ed008e00189cd000a180c5348001002d00860018005139a074406682ea803f000c002827903a2064406682668033273400c801f1392179c010805b1182231a010c00511b600344e3401f939a0014576801c803322d400c89cd0aee29f400180051552074413c80cd114a22f400e826b00ea0a6404d863f0c29007600181d109ea01ca00dc9cd094a2fd200cc005138e2734006c00303a203345be83dd0c61002e00183ed01410016002808b064623cc4e04005939a002c1198235000a271c1dd82e5097e0fdc19040058116012400289c900ba027a005c08b000a2724024805d013e021c04b8239011e307c47989c117a2001469a89c7003e27340af84bf001630d4124867913a22f9401c8d17003a2d72005ca191b8a000c04b801f138e273425f82e502be09e42ff81df0016352c46c802b07d60fdc27a8d8100620da408380cd04b2020c0258026801700144e4808f17ca025c0058087183e0b740f48239186a23cc4e08bd1049219e44e88c5306f633943858d35010a01a40358db3003e05944e389cd097e057c355816b0e62272c6a9800d0006271c0d883dd055e247a006c04f0002003427a8002801b069c00c8ccb124e003200cc9c70032006a00fc0970a3627340ef8227013a1b5c4e3801f085a2a3200fc9c7139a12fc17281df012e01ac4e580051392146c4a2809111e6270448884630362013c3e987cb090a2f2400dc04700ad001628d8003012e021c47989c104f2077c00280290466245c00f801b004602240a280650a06008403589cb157201c40de83e70bae273411380a3013a1b5c4e3802f000627343da85ff00d6272c000805f034e068c0198035000601b432b81371276223c25884c5092500d63228579018e32ba017c04f03622442015c7b50bfe273446c83851ae225aa00fc003010e025c002823304f2077c014802b0006021c002801b0046022413c814503be00a4010804900ba028c33f89c7003e00ec019809d034e00040278557115e17ea015c51b044d008604b81df0d260a52002c00307ce09e401e80050c5a007c08c8003007a27341f380050c5a09e400f812d097e17fc010803d0729008602c802b0359007e001878100fd0016001803d139a12fc043809711e6270400f81df0d5609e401b802f00760f9c04485d70f6a17fc03589cb0082008400282c9064a0b6c57783690ba6172c10f84b10956043c51186d3157208c401a4041835a0e52017c00307ce02242eb82b3035a165c02289ef012601c41f583b106ce0a441538a9e803f000c019803b11e62704355808b0bfe012402e806b1396273461088db005e01842c4801e807b000c47989c10d56022c2ff804900ba01ac4e589cd138e308446d803d007600cc01780610b12007a01ec003138e15dc46d83e7011217fc47989c1009201744e68041000201ec01e89230991007e001861d001e007c4ef406b91e6000c4e681d113821aac252841311ce0f743c3806b0006273425280a5138e1b5c26184bd0486146c2bb8094814b000c050c4fb04fd023e00189cd0eed01be001808b1551007e000808f034d00760e88b2f003e041400e4009801201ba007c009001d0136004804c804b0024012400d8012003204fc0090396273a035c00900d5026e0048155139d018e00480628087002402140998012361a027c009009d0186004806080bf002402f40978012127202ec00900b9016e004805a812300245a8408d80122a0c4e7408b801222ca024c0090091021e0048a38810b271c67d8ce50ac9012e1ee8033009500ae00d802b00ad02060e88ab1139901a60348bcd090501fe04483e701e500e663d80391999015e02b89c6804f009c4e6402f984200ba009c013139901ee13c8b3280eb0d3c588407395a62df2003c007000501be0a589ce804b00944e7406b8a26273a031c729139d018642489ce80bf23bc4e7405d8e5e273a02dc835139d012639689ce803b095400c801d009101663da8c4680af0eec18d405384d628140d085ce809f14944e7401784f2005a025c0f30ca1010e4ba89ce80731da447989c0806b0fd4201402d83221aac1334013883a129a004c9cd0006033401a89c70a9e014c0098009007200d44e3856d01b6033c001861f005900d66858002805b183c2f28a3b13aa06443b940098012004e5b289ca801300244e0818f095e2602004c351000603340298035001205bc4e48799084e004c0ee845b0096013c0d782b1135a0a3439781cb005900260048d0b0005002607380350f3200e42f28003019a001c0298427002607744e385770a9e277c30a861d0c3200242f2842700860d243fd40438006077401c89c906a2285c17788b5022100263428bc50aa2002405d80750342068c268844702a219f45c180f702ea05a43ce4035800628ec0d081a3088614c44ea8039019a014c213801302de012c140850f139225e4021804f006a))) (q (q (ReplayFast.packedGroup 3 0xfc0b582d70046000c4e58019011a273400281d104f20094135829900de236c0408577139202443ac801f00422704004803f02d6009c261851b085a27dc00e40238046273400282d100ea0072011c7cb0c1a118c171801c8013000c0028279003202042bb801f004227044e681d1004a09ac14c89c911b6272c048851b12d21f54014889702d222440ba81790a5a00243e58023085a3172014c9c9003202344e580910faa22a42c040278006001413c8019010201bc2bb801f004227044e681d1004a09ac14c89c9011a236c4e580910eb2146c59f8055027a01e40b582e5097e06bc5458463124a1f540334025819a) (ReplayFast.packedGroup 2 0x6400281d104f209ac14c80810002004c4e0802d0022005403788db0bce22ec5dd84c30035000600c88bb0006006413c89cd1396003c0e880250086068c000807715da069a000c0030032273400281d104f200941358299010201bc01080011382007c4e5857711b602344e480910eb2146c01384c30012)) (q (ReplayFast.packedGroup 1 0x60018005000e09e44e6800f03a200240298001002e01f43a684a500160a5c1ee8242801f000c00480010192031409340098006033400088e70006) (ReplayFast.packedGroup 0 0x18b790002271c002800d1399))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4400000100000008000a0000000040000800880240008a0000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4400000100000008000a0000000040000800880240008a0000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4400000100000008000a0000000040000800880240008a0000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 55, 59, 74, 77, 87, 91, 103, 122, 157, 159, 175, 204, 230, 234] 0x4400000100000008000a0000000040000800880240008a0000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 37 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j9.mp hpred)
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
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
    exact (j4.mp hpred)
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
