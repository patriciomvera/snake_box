import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1e61d439863) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xd4da2246)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x620bc1682b)) (.fork (leaf 0x17627c4d893) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x10760740c)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xeddd4254)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0xb5563234)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x11fe38270)) (leaf 0x1b235c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1f63dc79873)) (.fork (leaf 0x1021e43a839) (leaf 0x146685508))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xe0dba372)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x17a2d44e895)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x111e1c436)) (leaf 0x1c234467851)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16a2744c895) (leaf 0x160eba296))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xfc5f13e0)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x11f88e)) (leaf 0x1622b45282d)) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x12fe5827a)) (leaf 0x1be33c4f85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 10 4 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 24 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 17 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(inc h 1 4 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(inc h 31 7 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(prev h 13 7 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 27 7 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 21 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(inc h 36 4 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e23bc758cf)) (.fork (leaf 0xf21dc39857) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xd212422809) (leaf 0xdbdb035e)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xba16c2a853)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x153876))) (.fork (.fork (leaf 0x10aa13) (leaf 0x10d613266)) (leaf 0x19e32c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x2023fc7b8df)) (.fork (leaf 0x14224447889) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xf55e3258)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x11d80a)) (leaf 0x1d62bc568ab)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x13b846)) (leaf 0x1c23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x14624c41803) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xc214426849) (leaf 0xe6dc6250)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1ea3cc5a8b3)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x117e2826c)) (leaf 0x1ba35462855)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x13a2540e815)) (.fork (leaf 0x13225c4a889) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x1025fd260)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0xcd593242)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x136e6627e)) (leaf 0x3d0760e81ca38862064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 12 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 26 5 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 19 6 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 15 5 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 29 5 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 23 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 8 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(inc h 38 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xf21d439855) (leaf 0x13e675282))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xd85a9248)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x20230440841)) (.fork (leaf 0x1ba2844e88d) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x10a60d418)) (leaf 0x1a233c658c7)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x19e27c4888f) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xf15db256)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xb956b236)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x13a844)) (leaf 0x1b235c6a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x14968b288))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xe3dc037e)) (leaf 0x1ee2e45b8a7))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1da394568a5)) (.fork (leaf 0x1822844f891) (leaf 0x2b7))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x114e22442)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x15222414809)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xff5f725e)) (leaf 0x2023045f8b9))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x120890)) (leaf 0x1da2f45682d)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x133e6027c)) (leaf 0x1da39462865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 11 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(prev h 25 6 (by decide))⟩,(up h 103 [104, 101, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 18 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 2 5 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(prev h 14 6 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(prev h 28 6 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 22 5 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(inc h 37 5 (by decide))⟩,(up h 114 [118, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x114a27)) (.fork (leaf 0xfe1dc33837) (leaf 0x144681286))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xdedb624c)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x2023c440871)) (.fork (leaf 0x1be2fc4f89b) (leaf 0x15587a))) (.fork (.fork (leaf 0xce19431823) (leaf 0x10fe18268)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x5b036)) (.fork (leaf 0x1a625449883) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xf95eb25a)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x11e88c)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x13c8c8)) (leaf 0x1fa3746a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1922a444809) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xe9dcc252)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xb155b2b4)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xd219c31847) (leaf 0x11be3026e)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1b22e44c889) (leaf 0x14e86c))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x131832)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0xd159b244)) (leaf 0x3b85f0b015e2a85308e)) (.fork (.fork (leaf 0x1021c43786d) (leaf 0x140850)) (leaf 0x1f63b4758cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(inc h 13 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 27 3 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 20 7 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 16 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(prev h 0 3 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 30 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 9 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 117 [118, 125, 101] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1e61cc31833) (leaf 0x1418d2))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xd65a5348)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ba2744d88d) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x10960b414)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x2023e47b8d9)) (.fork (leaf 0x15a2744888d) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x12b826)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x11b806)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x121e3c272)) (leaf 0x1ee35c63857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x1f63cc59873)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x148689288))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xe2dbe37a)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1be35c4f897)) (.fork (leaf 0x1c22844f89d) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x113e2043e)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x14620c11803)) (.fork (leaf 0x16a2744a815) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x12f8ae)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xc758730c)) (leaf 0x1da2c45682d)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x13e8cc)) (leaf 0x1ea3a4728c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 10 7 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 25 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 32 4 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 14 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 28 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(prev h 6 5 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 114 [116, 122, 98] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1fe3bc758af)) (.fork (leaf 0xee1cc33857) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xdcdb2362)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x20238440861)) (.fork (leaf 0x17e2844f88f) (leaf 0x154878))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x10e615266)) (leaf 0x19e31c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x7)) (.fork (leaf 0x1a224446889) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xf75e725a)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0xc05792f0)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x12964b276)) (leaf 0x1f23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x15224444809) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xe7dc838e)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1de3ac678cb)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1378be)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1422644a889) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x1035ff260)) (leaf 0x388350660c818a30842044))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xcf597242)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x137e6827e)) (leaf 0x1f23a472869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 12 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 26 7 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 20 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(prev h 4 5 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 34 5 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 15 7 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 30 1 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 23 6 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 8 7 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 38 6 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1da3ac728ad)) (.fork (leaf 0xf21d432855) (leaf 0x142854))) (.fork (.fork (leaf 0xb212423809) (leaf 0x12581a)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0xde19c27847)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x152874))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1338b6)) (leaf 0x19e32c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x10ea1b)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x12c8a8)) (leaf 0x10e1b9))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0xbc5712e0)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x125643484)) (leaf 0x1c23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1f23d4798e5)) (.fork (leaf 0x2022043c841) (leaf 0x1458da))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1288a0)) (leaf 0x1ee2e45b837))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1da3ac568ab)) (.fork (leaf 0x14227448821) (leaf 0x2bf))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x1368bc)) (leaf 0x3a43686b0d41a630849052)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x13a2340e80d)) (.fork (leaf 0x16e27c4b817) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x1005f93f0)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xcb58f240)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x134e6227c)) (leaf 0x3d0760e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(pinD h 19 1 (by decide))⟩,(bitC h 27 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(prev h 3 4 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 33 4 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(pinD h 29 1 (by decide))⟩,(low h 105 [106, 107, 109, 97, 73, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 22 7 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 7 6 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(inc h 37 7 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x2023c4748b1)) (.fork (leaf 0x1ee1dc33837) (leaf 0x145683504))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xdfdb836e)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x185703604))) (.fork (.fork (leaf 0xe619431843) (leaf 0x110e1a432)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x2102202402803004)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xfb5ef25c)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xc3d802fe)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x12d653278)) (leaf 0x1fe37c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1f23dc798b7)) (.fork (leaf 0x19623445883) (leaf 0x15069928c))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x12a824)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xb355f2bc)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0xde1a433827) (leaf 0x11de34270)) (leaf 0x1ee3646b8c7)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x15a29416825)) (.fork (leaf 0x17627c4e89b) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x105e04406)) (leaf 0x1181c7))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0xd2d9e33a)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0x1021c434851) (leaf 0x13a66d4d8)) (leaf 0x1da3ac5586b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 13 5 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 27 5 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(inc h 21 4 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 5 5 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 35 6 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(prev h 0 7 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 31 3 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 24 4 (by decide))⟩,(bitC h 34 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 9 7 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 56 [52, 64, 40] (by decide)),(prev h 39 4 (by decide))⟩,(up h 117 [118, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1d632c5586b)) (.fork (leaf 0x1e61dc39833) (leaf 0x13be704de))) (.fork (.fork (leaf 0xce12423843) (leaf 0xd5da4246)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x17627c4d81b) (leaf 0x150870))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x108e0a264)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1161f7)) (.fork (leaf 0x15a2744688b) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xee5d53a8)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xb6565234)) (leaf 0x10d1a7)) (.fork (.fork (leaf 0xde19c23827) (leaf 0x1398c2)) (leaf 0x1ae34c63857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1021e434839) (leaf 0x1448d8))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xe25bd24e)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ea3545a895)) (.fork (leaf 0x14227c4e891) (leaf 0x1578fe))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x11361f26a)) (leaf 0x1e234467851)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x11620c05803)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xfcdf23e2)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xc6d8623e)) (leaf 0x1da2c45688d)) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x130e5a27a)) (leaf 0x2023846c8d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 10 6 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 25 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 17 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(inc h 1 6 (by decide))⟩,(bitC h 18 1 0 (by decide))⟩,⟨⟨(up h 51 [55, 35, 19] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 14 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 28 3 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 21 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 6 4 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(inc h 36 6 (by decide))⟩,(up h 112 [108, 104, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1e23bc678af)) (.fork (leaf 0xf21dc33857) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xd214424809) (leaf 0xdc5b1360)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1b23542c855)) (.fork (leaf 0x14227c4b88f) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x10de14266)) (leaf 0x1de33c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x5)) (.fork (leaf 0x14224446889) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x12d82a)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0xbf57723a)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x128649276)) (leaf 0x1f23646a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x18628c41803) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xc214426811) (leaf 0xe75c738c)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ea3946a8c5)) (leaf 0x1ca2a4528a3)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x118e2a26c)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x13e25c0f817)) (.fork (leaf 0x1722644b889) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x102dfe260)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x1021041e839) (leaf 0xce595242)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x13766727e)) (leaf 0x1e23a472869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 12 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 26 6 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(inc h 4 3 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 34 3 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 15 6 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 29 7 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 23 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 8 5 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(inc h 38 5 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1e23b4758ad)) (.fork (leaf 0xfa1d439855) (leaf 0x13f677282))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xd95ab248)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0xda19426845)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x10ae0e41a)) (leaf 0x1de344678c7)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x15e27c4788b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xf25dd256)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xba56d236)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x124e42274)) (leaf 0x1b235c6a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1021fc3783f) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xe45c1380)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1422744c821) (leaf 0x2bb))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x115623444)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1646c1580))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xffdf825e)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xca58d240)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x13466127c)) (leaf 0x1ca31452865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 11 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(prev h 25 7 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 18 7 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 2 7 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 33 3 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 14 7 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(prev h 28 7 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 51 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 22 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 7 4 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 37 6 (by decide))⟩,(up h 114 [98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x2023c4768b1)) (.fork (leaf 0xee19c2b837) (leaf 0x144e82502))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xdf5b736c)) (leaf 0x1722d459895))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x2023f44087d)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xd619431843) (leaf 0x110619430)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x72064)) (.fork (leaf 0x1a625c49883) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x12e8ac)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xc357f23c)) (leaf 0x1d62bc5582b)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x12c651278)) (leaf 0x1c237c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ea3545a875)) (.fork (leaf 0x13623445883) (leaf 0x14f69752c))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xeadce252)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xb255d2b8)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x138840)) (leaf 0x1ee37c6c8d7)))) (.fork (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x14227c1081f)) (.fork (leaf 0x13e2744d893) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x105603262)) (leaf 0x1131c7))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0xd1d9c336)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0x1021c437851) (leaf 0x139e6c280)) (leaf 0x1da3ac658ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 13 4 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 27 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 5 4 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 35 4 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 16 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(prev h 0 5 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 24 3 (by decide))⟩,(bitC h 34 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 9 5 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(inc h 39 3 (by decide))⟩,(up h 117 [118, 101, 85] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13de74282))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x124898)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1722dc1c837)) (.fork (leaf 0x17a2844e895) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x109e0c416)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x2023e4748d9)) (.fork (leaf 0x19e2444788b) (leaf 0x1488e0))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xf05d9256)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xb8569236)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x122e3e272)) (leaf 0x3d86f0d81ae34863096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1021f43a83d) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xe35bf37c)) (leaf 0x17e2e45b837))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1822844f899) (leaf 0x2b3))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x114621440)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x12222408809)) (.fork (leaf 0x16e27c4c897) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xfedf625e)) (leaf 0x17e2bc4f83f))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xc8589310)) (leaf 0x15a2944682d)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x13365f27c)) (leaf 0x1ea3b472865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 25 5 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 18 3 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 2 3 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 32 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(prev h 14 5 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(prev h 28 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 22 4 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 6 7 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 37 4 (by decide))⟩,(up h 114 [118, 122, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1fe3bc678af)) (.fork (leaf 0xee1cc2b837) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xdd5b3364)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xea1cc32863)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x134838)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x5602c)) (.fork (leaf 0x1a228448889) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xf85e925a)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0xc157b2f4)) (leaf 0x1d62bc558a3)) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0x12a64d276)) (leaf 0x1b23544c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x15226444809) (leaf 0x14685c))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1298a2)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ee3cc6b8d3)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x11ae2e26e)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1722844c889) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x103e00260)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x122894)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x108a0f) (leaf 0x13866927e)) (leaf 0x1d239454869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(prev h 12 7 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 20 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(prev h 4 7 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(inc h 34 7 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 30 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 23 7 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 38 7 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1ea1d432855) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xa212422809) (leaf 0xdb5af24a)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1a233c2884f)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x10ce12266)) (leaf 0x1be33c6584f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x19e27c4780f) (leaf 0x159eac292))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xf45e1258)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xbd5732e4)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x126645274)) (leaf 0x1f23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1f23d4798b5)) (.fork (leaf 0x14622c41803) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xe65c5250)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1f63ac5d8ab)) (leaf 0x16629c51883)) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x11762726c)) (leaf 0x1b235469855)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x114197) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1308b0)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x121812)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x13f84e)) (leaf 0x3b0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 12 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 26 4 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 19 4 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(prev h 3 6 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 33 6 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 15 4 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 29 4 (by decide))⟩,(up h 106 [105, 108, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 38 0 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1021e43a869) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xe05b9370)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1568fc))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x11161b434)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x2402803004003004)) (.fork (leaf 0x1aa2744a893) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xfbdf025c)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xc4d82302)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x13d84a)) (leaf 0x1fe37c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x15623c45883) (leaf 0x14785e))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xecdd2254)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xb4561234)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xde19c31847) (leaf 0x11ee36270)) (leaf 0x1b235c63857)))) (.fork (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xde19c17827)) (.fork (leaf 0x1762744d893) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x106e06262)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x123896)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13ae6e4da)) (leaf 0x1de3ac6586b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 13 6 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 27 6 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 21 5 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(prev h 5 7 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 17 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(inc h 1 2 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 31 5 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 24 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 39 5 (by decide))⟩,(up h 117 [119, 101, 53] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1e61d439833) (leaf 0x13be70280))) (.fork (.fork (leaf 0xae12423843) (leaf 0xd55a3246)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x7a0ec1682b)) (.fork (leaf 0x17627c4d88b) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x132834)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x10d1f7)) (.fork (leaf 0x13a2444688b) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xee5d5254)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0xb5d64234)) (leaf 0x34c3985b0a814e28843026)) (.fork (.fork (leaf 0xce18c23827) (leaf 0x139842)) (leaf 0x1ae34c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1021e434859) (leaf 0x144858))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x12781e)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ba3544e895)) (.fork (leaf 0x14227c4e899) (leaf 0x15787e))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x1358ba)) (leaf 0x1e234467891)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1aa2744c895) (leaf 0x160eba572))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xfcdf225c)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xc658523e)) (leaf 0x1da2f4588ad)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x13065927a)) (leaf 0x116a2b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 10 5 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(bitC h 58 1 0 (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 17 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(inc h 1 5 (by decide))⟩,(low h 83 [84, 81, 91, 67, 115, 19] (by decide))⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 50 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 21 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 6 3 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 36 5 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e23bc758af)) (.fork (leaf 0xf21dc39837) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xb214424809) (leaf 0xdc5b124a)) (leaf 0x16a2cc51833))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xbe16c2b853)) (.fork (leaf 0x14227c4d897) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x10d613424)) (leaf 0x1be33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1a224447889) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xf5de4258)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x11d88a)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x13b8c6)) (leaf 0x1c23646a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x18624c41803) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xe75c7250)) (leaf 0x1ee2dc53897))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1ee3cc5b8b3)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x11862926c)) (leaf 0x1ea3746a855)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xbe15c0f817)) (.fork (leaf 0x1422644b889) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1025fd3f8)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x1021041f831) (leaf 0xcdd94242)) (leaf 0x17e2bc5582f)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x136e664ca)) (leaf 0x3d0760e81ca388620a4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 12 5 (by decide))⟩,(up h 89 [90, 81, 25] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(prev h 26 5 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 19 7 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 13] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 15 6 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 29 6 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 23 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 8 4 (by decide))⟩,(up h 87 [85, 95, 23] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(prev h 38 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e23b4758e5)) (.fork (leaf 0xfa1d439865) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xd8daa248)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0xba15426845)) (.fork (leaf 0x1ba2f45089d) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x10ae0e264)) (leaf 0x1a233c6588f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x19e2bc4888f) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xf1ddc256)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xb9d6c236)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x13a8c4)) (leaf 0x1f23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1021fc3785f) (leaf 0x14968b514))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xe45c124e)) (leaf 0x1722dc53837))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1c22844f891) (leaf 0x2b9))) (.fork (.fork (leaf 0xea1a432845) (leaf 0x11562326a)) (leaf 0x1e635469853)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x19222424809)) (.fork (leaf 0x16e27c4b893) (leaf 0x1646c1298))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xff5f73ec)) (leaf 0x2023045c8a1))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xc9d8c240)) (leaf 0x1da2b44682d)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x133e604be)) (leaf 0x1da39452865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 11 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 25 7 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 18 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 2 6 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 14 7 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 28 7 (by decide))⟩,(up h 105 [106, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 22 5 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 7 3 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(prev h 37 5 (by decide))⟩,(up h 114 [118, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x2023c4768d1)) (.fork (leaf 0xfe1dc2b837) (leaf 0x144e82286))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xdf5b724c)) (leaf 0x1722d4598a5))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x2023e440879)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1558fa))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x110619268)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x6a054)) (.fork (leaf 0x16625c49883) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x12e82c)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xc2d7e23c)) (leaf 0x1d62bc5588b)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12be50278)) (leaf 0x1ba3544e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ea3945a875)) (.fork (leaf 0x11e23445883) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xae15429813) (leaf 0xea5cd252)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xb1d5c2b6)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x11c63126e)) (leaf 0x1b235c69857)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1422741081d)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1318b2)) (leaf 0x38c3986b0c818e30843046))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0xd1d9c244)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0x1021c437869) (leaf 0x1408d0)) (leaf 0x1f63b47586b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 13 4 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 27 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 5 3 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 35 3 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 16 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(prev h 0 4 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 30 7 (by decide))⟩,(up h 107 [108, 105, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 9 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 117 [118, 125, 53] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1e61cc29833) (leaf 0x13d673282))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x124818)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x109e0c264)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x2023e47b8b9)) (.fork (leaf 0x15a2744680d) (leaf 0x148860))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x12b8a6)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xb7d68236)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x12263d272)) (leaf 0x1ae31c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1e634c59873)) (.fork (leaf 0x1021f43a86d) (leaf 0x148689510))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xe35bf24e)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x14227c4e89b)) (.fork (leaf 0x14227c4e821) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xea19431825) (leaf 0x11462126a)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x18620c21803)) (.fork (leaf 0x13e2644b893) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xfe5f525e)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xc7d8830e)) (leaf 0x1da2b45288d)) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x132e5e27c)) (leaf 0x1d2394628a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 25 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(inc h 2 2 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 32 5 (by decide))⟩,(up h 107 [99, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 14 5 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(inc h 28 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 22 3 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 6 6 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 37 3 (by decide))⟩,(up h 114 [116, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1de3ac678af)) (.fork (leaf 0xee1cc33837) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xba14426845) (leaf 0xdd5b324a)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xd219c32863)) (.fork (leaf 0x1be2844f88f) (leaf 0x1548f8))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x10e615428)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x87)) (.fork (leaf 0x16228448889) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xf7de825a)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xc0d7a2f2)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x129e4c276)) (leaf 0x1f23646a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x19224444809) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x129822)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ea3cc6a8d3)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x11a62d26e)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xba16c0e81b)) (.fork (leaf 0x1722644a889) (leaf 0x168eca592))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1035ff3fc)) (leaf 0x1131c5))) (.fork (.fork (.fork (leaf 0xc611c21803) (leaf 0x122814)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0x10716f) (leaf 0x137e684ce)) (leaf 0x1d239464869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 12 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 26 7 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 20 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(prev h 4 6 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 34 6 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 30 3 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 23 6 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 49, 1] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(bitC h 54 0 3 (by decide)),(prev h 38 6 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1fa3b4758ad)) (.fork (leaf 0xfa1d432855) (leaf 0x1428d4))) (.fork (.fork (leaf 0xd212423809) (leaf 0x12589a)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0xee19c2b847)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1528f4))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x10c611266)) (leaf 0x19e32c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x2023f4768dd)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xf3de0258)) (leaf 0x17e2f45d83b))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xbcd722e2)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x125e44274)) (leaf 0x1b235c64859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1f23d4798d5)) (.fork (leaf 0x12622c41803) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xe5dc4250)) (leaf 0x16e2cc53897))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1de3ac578ab)) (.fork (leaf 0x14e29451883) (leaf 0x63e))) (.fork (.fork (leaf 0xea19422825) (leaf 0x116e2626c)) (leaf 0x1141d3)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xda1341680d)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x130830)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xcbd9031e)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x134e624c2)) (leaf 0x3d0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 26 3 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 19 3 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(prev h 3 5 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 33 5 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 15 3 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(finish h)⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(inc h 29 3 (by decide))⟩,(bitC h 40 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(prev h 7 7 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(prev h 37 7 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xe05b924c)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x15687c))) (.fork (.fork (leaf 0xe619431823) (leaf 0x11161b268)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x610a212422843084)) (.fork (leaf 0x16a2744a893) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xfb5ef3dc)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xc4581300)) (leaf 0x15a2ac4682d)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x12de54278)) (leaf 0x1be35c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x13623c45883) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xb615429813) (leaf 0x12a8a4)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x11a804)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x11e635270)) (leaf 0x1b235c63897)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x7e0dc17827)) (.fork (leaf 0x13e2744d81b) (leaf 0x14f86e))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x106605262)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x123816)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0x1021c428831) (leaf 0x13ae6e280)) (leaf 0x1f63bc7586b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 13 6 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 27 6 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(prev h 21 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 5 6 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 35 7 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(inc h 31 4 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 24 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 56 [64, 40, 24] (by decide)),(inc h 39 5 (by decide))⟩,(up h 117 [119, 125, 53] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1e61cc31853) (leaf 0x141852))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xd5da4346)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1622b41882d)) (.fork (leaf 0x1422744d895) (leaf 0x1508f0))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x10960b264)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x2023e47b8e9)) (.fork (leaf 0x13a2344580d) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xeedd63aa)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0xb6d66234)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x12163b272)) (leaf 0x1ee35c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1f63cc69873)) (.fork (leaf 0x1021e42c839) (leaf 0x147e88288))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xe2dbe24e)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1822844f89d) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x113e2026a)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x12620c09803)) (.fork (leaf 0x1aa2d44e895) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x12f82e)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xc758723e)) (leaf 0x1622b44682d)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x13165b27a)) (leaf 0x3846f0dc1b034050060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 10 6 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 25 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 17 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(inc h 1 7 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 32 3 (by decide))⟩,(up h 107 [99, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 14 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 28 4 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 6 5 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 36 7 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1fe3bc758cf)) (.fork (leaf 0xfe1dc39867) (leaf 0x14267d284))) (.fork (.fork (leaf 0xd216424809) (leaf 0xdcdb224a)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1b235c2c857)) (.fork (leaf 0x17e2844f897) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x10de14426)) (leaf 0x1de33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x85)) (.fork (leaf 0x16224446889) (leaf 0x14a864))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x12d8aa)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xbfd782ee)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x128e4a276)) (leaf 0x1b235464859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x13224444809) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xe7dc8250)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1be35c678c7)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x13783e)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xee15c1b817)) (.fork (leaf 0x1b22644b889) (leaf 0x1686c9590))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0x102dfe3fa)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x1021041e831) (leaf 0xced96242)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x1376674cc)) (leaf 0x1f23a4728c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 12 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(prev h 26 6 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(prev h 4 4 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 34 4 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 15 7 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 30 0 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(prev h 23 5 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 24, 64] (by decide)),(inc h 8 6 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(prev h 38 5 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1fa3b4758e5)) (.fork (leaf 0xea1cc32855) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xa212423809) (leaf 0xd9dac248)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0xea1942a845)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x133836)) (leaf 0x1a233c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1f63cc758bb)) (.fork (leaf 0x19e27c4788b) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x12c828)) (leaf 0x3703e0600b916c2a04c038))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xbbd702de)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x125643274)) (leaf 0x1b235c6a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x128820)) (leaf 0x1722dc4b837))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1622bc568ab)) (.fork (leaf 0x1c22844e891) (leaf 0x2bd))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x13683c)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xba1340e80d)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xffdf83ee)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xcad8e240)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x1346614c0)) (leaf 0x3d0760e81ca31052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 11 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 3 3 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 33 4 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 22 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 7 5 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(prev h 37 6 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x2023c4748d1)) (.fork (leaf 0x1ee1dc33857) (leaf 0x145683286))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xdfdb824c)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x2023fc4087f)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xd619431823) (leaf 0x110e1a268)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x73066)) (.fork (leaf 0x1a626c49883) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xfadee25c)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xc357f2fc)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x12ce52278)) (leaf 0x1c237c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1f23dc798d7)) (.fork (leaf 0x15623445883) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xb615429843) (leaf 0xeb5cf252)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xb2d5e2ba)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0xde1a433847) (leaf 0x1388c0)) (leaf 0x1be3646b857)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xda19416825)) (.fork (leaf 0x13e2744d88b) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x105e04262)) (leaf 0x1151c7))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0xd259d338)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0x1021c437831) (leaf 0x13a66d280)) (leaf 0x1da3ac6586b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 13 5 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 27 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(inc h 21 3 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 5 4 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 35 5 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 16 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(prev h 0 6 (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 24 4 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 9 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(inc h 39 4 (by decide))⟩,(up h 117 [118, 101, 53] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xf21d439865) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xd7da8248)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x17a2844e88d) (leaf 0x151872))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x10a60d264)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x2023e4748b9)) (.fork (leaf 0x15e27c4888f) (leaf 0x155ea4290))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xf0dda256)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xb8d6a236)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x12363f272)) (leaf 0x1c23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1021f42e83d) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xe3dc024e)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1c22844f899) (leaf 0x2b5))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x114e2226a)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1322240c809)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14c868))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xfedf63ea)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x120810)) (leaf 0x1da2b45282d)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x13365f4bc)) (leaf 0x1da394628a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 11 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 25 6 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 18 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 2 4 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 32 7 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(inc h 14 6 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 28 6 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 22 4 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(prev h 37 4 (by decide))⟩,(up h 114 [118, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1de33c5786f)) (.fork (leaf 0xfe1dc33857) (leaf 0x1438d6))) (.fork (.fork (leaf 0xda17426845) (leaf 0x12681c)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0xde1ac33863)) (.fork (leaf 0x13e26c4b88f) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1348b8)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x5702e)) (.fork (leaf 0x1a22c448889) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xf8dea25a)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x11e80c)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x13c848)) (leaf 0x1c23746a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x19226444809) (leaf 0x1468dc))) (.fork (.fork (leaf 0xae15429843) (leaf 0xe95cb252)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xb0d5a2b2)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x11b62f26e)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1b22844c889) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x103e003fe)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x9a12422843) (leaf 0xd0d9a244)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0x10a16f) (leaf 0x1386694d0)) (leaf 0x1de3b47586b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 20 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 16 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(prev h 0 2 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 30 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 23 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 9 3 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(bitC h 54 0 4 (by decide)),(prev h 38 7 (by decide))⟩,(up h 117 [118, 119, 53] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1da3945686d)) (.fork (leaf 0xf21dc39867) (leaf 0x14167b284))) (.fork (.fork (leaf 0xb212422809) (leaf 0xdbdb024a)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0xb215c2a853)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x10ce12422)) (leaf 0x1de33c6584f)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x12223c46889) (leaf 0x159eac556))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xf4de2258)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xbdd742e6)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x126e46274)) (leaf 0x1b235c4c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x18622c41803) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xe65c5388)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1722dc5a8b3)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x11762744c)) (leaf 0x1aa34c62855)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xde13c1780f)) (.fork (leaf 0x117197) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x101dfc260)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x10813f) (leaf 0x121892)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x13666527e)) (leaf 0x3d0760e81ca38852064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 12 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 26 4 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 19 5 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(prev h 3 7 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 33 7 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 15 4 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 29 4 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 23 3 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 3 (by decide)),(pinD h 8 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 38 3 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1021e43a859) (leaf 0x146685286))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xe0dba24c)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1de33c5788f)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x111e1c268)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x640a813024043084)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1606b9296))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xfbdf03de)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x11f80e)) (leaf 0x1da2c4568a5)) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x12f65727a)) (leaf 0x1fe37c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x19623c45883) (leaf 0x1478de))) (.fork (.fork (leaf 0xe615429843) (leaf 0xed5d3254)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xb4d62234)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x11f637270)) (leaf 0x1ee3646b857)))) (.fork (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xee19c1b827)) (.fork (leaf 0x1762744d88b) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x107607262)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x18a15426845) (leaf 0xd45a1246)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0x1e61dc3a873) (leaf 0x13b66f280)) (leaf 0x1f63ac658ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 13 7 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 27 7 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 50 3 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 21 5 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(inc h 36 3 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 17 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(inc h 1 3 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 31 6 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 24 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 10 3 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 57 [58, 59, 121] (by decide)),(inc h 39 6 (by decide))⟩,(up h 117 [125, 101, 85] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x126643e88c2892b18b431583228927248c176448f82ee06ca246c755064505360a688ae890f22c433a89630cd908861108227064d11fe28c894b0a2d11f643b887b11850d9e1b2891706cd11ee596819b165d11a623488b288f30e3448d838e88930d5c2244477915e03441eb814288eb03441c344738c42219c4274471866e159c2d2855e88df0b4c1678324828f051c457446d865a1032233c79108cd11ae146828f064111a613d876b08cf1e54193406f80de0632232c8b1085a01cc0c642998e921d3419141939162065c47f819284f722cc3b382990ed509de13d82770641095e12b825d0649118e6a58d5a87d70fac5c7446187d62e3222fc3eb171511761f58b8888b70fac5c3435d86ba2a8a22cc35d154111561ae8a9e88a70d7454e444f86ba2a6a1d5c3ab152911361d58a9288970eac548444787562a3a222c3ab15190eb61d68a7688870eb453a4441875a29ca21fc3ad14e110f61d68a6e8863002c533441f877e2852202c3bf14250ff61df8a1087f70efc50743f9833227ca1d7c3af13c50fde1d789e087630ec44ea43c18762274a1bac9c507820dd44db43f5878226ca100c2010dce22d21f9c867098e19221f8c2fb05d90fbe142832087db15442a988c287d72e0c0008b8487d329e42ba8a7a8287050c4574039846a00e411e43d9915a177449c85da877327ac26489ec80ef136403b88b0875b29ac19b8a6c87572a2454580d3915e034c45b438594f223e453d436b954a2a9c1b1c107115d0d7654b834f1531072652c8a5711e628ba04ec09d1485002e0058a5314860d6c005839f077e294c0e48a05142a289c00583bf0332294c0e48a55147628f45178a2314260f64501435b943223c450d41c9948627ec47289fc80170fa40e483bf142e0e7c50483b913f20ebc4f4836306ba0dac1c283ab06b6002c6ac8d5712f1002e005898686b70d6c4ca43ab8756267a1c2c38513590dae1b589bc86bb0d744e64363875a276a0e4c3bf073e06641d783b1145628b450d8a15140a281c4fe89f513c627541f5837506c626d44db89b1134a07244d143eb938a14bc4e043e9877e0e7c0cc8a3f148228bc1e58a27142a281c1ecc9f313d623844f643cb945e28644768a1a87830f044d0832913450f061b189a4877f282c19c8a0c873f06641dc89f683330efc1e0839f06ea0d8c4e389c9138226d44db89b1134a06644d143c18762275a1dfc3af13c90ee61dc83b1075a27621dcc3af13cd0ec64e7800313a10ebe4ee833513bd0eb61ae839f13950d761b5835d13750dae1c2836b13550e161d5838513390eae1d583ad1aae35544bb43ad801626121d5c35b13250e7e1ae837513710d761b5835d13510dae1c2836b13350e161c2839f1aaa354c4ba439f8016260a1c2c35b13210dd61ae8363134d0d761b5835d13310dae1b583751aa635444b94375801626021b5c35b131d0d8e1ae899706c60dac6a78d4d12dd0dae005897c86c70d6c4c5435d86ba0d8c6a88d4f12e10d8e005897e86bb26341adc8a91311002e452897a8013002449b800a86b3002449a800a86af0024499800a86a70024498800a86a30024494800a800f0024488800a800b00144698006869f00144688006867300144678006800700144668006800300044658002866f00044648002866b00044638002865300044628002864f22ac45388be864b22a445288bc8647229c45588ba8643229445488b8861f227c005430d9116002a173c88900150b2e385800685371c1c00342998e0a001a14bc703000d0a56380800685231bfc003428b8dfa001a144c6db000509fe36c800284cf1b5c00142518da2002a123c599000d09062cb80068453164c00342278b22001a112c58b000d088e2788006844313b4003421f89d6001a10ec4e3000d086e25b8002843312d400142178962000a10ac4af000d07e6256800683d712a400341e9894e001a0f3c4a5000d0796250800683c7127c00341e188fe000a0efc47d0005077623d8002839f11dc00141c988ea000a0ccc4730005064600384710009062e003846f00090626003846d0009061e003846b0009060e0038469000905c60038467000905ae0018465000105060018463000104fe001845f000104e6001845d000104de001845b000104ce22a8008825f113c004412d889a002208fc44b0011047622280088223110c004410f88820022086c43f0011042e21e800881f70fec00440e587ea0022071c32900110386193800881bf0c9400440dd844e001206dc22500090366110800481af087c00240d5843a0012064c21b000902be10b8004815b085400240ab83d60002054c1e7001102660f28008811b0784004408181ca001203fc0e3000901f6070800480f7037c002407981ba0012034c0db0009019606c800480c3035c002405f815e000202ec0ad0001016e055800080b30204002405780fe001202ac07d0009014e03d800480a301e4002404f80be0002026c05d0001012e02d800080930164000403b80ae001201cc055000900de02980048057013c0024027809a0012012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xfec2e88b6e87f7001c5be43f788ba0fdc2e88b6c87ef001c5bd43f587ea11540428a8108950fd61b58aac87830f042298447087e29fa1e0c36b15550ee61fd855907720fdc1e083f50b6119462b586210abd193e637830318d9160e1fc852d0646125c2c140b1866e040406580b08b9b310c622855d0b99141e17d85068b8b22dc21485c48c971f041784647866e0cc405b80b08b030cd42c044f5866a13d42c046338652160a0f6c00103e60cbc0f6449f866e03fc06680b08013002424f462b8f8212c2311c3350955184e162891b058d182e16488e30585146e28d89430a4118260da890503710e6e32389450c89039e1a7839b018e054405e80e686cf0d9c45a4387870e22da303c66f1161181633888b0853f0a7c459460380021b72228c7db11690d661ac845089e70ce427946018ed222ca2ffc00103d917f63b588b28bf70d443e3436186c222d22fcc33701610a7614e88b285430a8445942a5854a22ca151c2a31165018e19a80628bd70ca40144149829222ba1b4c36911690d7e1af88b486cb0d9445a45dd871222da1c8c391116d0e3e1c788b6871b0e3445b4145828a22ba095c12b1159049609288ac824304844564127824e22b2094c1291159157e19b855e831f063c4584195832a22c22ebc7df116917562ea88ac8973177445644578bae22b2220c7e111690ff61ac889c87630cd425c435b8012115a042c441010a298452b854b14b102162f583fd14860d6c1fe8a430bd602141d88a35143a0fec2ac83b907ee0f042d883f5135e23644d8435b945e28cc1ad83b0810b28640428a1a89d3310c2748c448bef131c43385750c7d048e09188ac8beb22dc21a88b701a20e12045c08f01160c822f9c6ab098e14722f8c8af018a05440a645ef8012115a2d8c5b113850ff61fe8a4a894b129468f45ed894a34722f5c3fd14990ee61dc89ee8ab315644ff45e9916201d40eb818c8bcf13142f2c67d0c85178e4098817093117865f8825f17e5177e5968681165d176e33d856d0c8d176662187971889035611a80d5046d174e00283248ba32da40e88b668b9f2cec59e8b2d165e2c844868b188b9b1e8c46145c98cd622c22e3c2eb11d60bd22e2c2110721170e068838e8b8311ac20645bf916210d4036818c8b7b22c40ca818d071e014c29545bb903216322dac8b308de16ce459826d05f60a92291c27d05e1052e0a588ae8a0f09b417844818f261e3c4614431916a07f420b8360880b10d40c643dd87ba03bc1d943f98b4a16a419141d183a21b2445843cb838206d21dfc1c1036a0eb60bf817d06410eae26b853485c70b8c3cb88b2873f16dc2dc832287170e2c45b438587c6154a1aec32909010b4632389530c850b3643281998ad618fa04ec2d1059a2302005c3850b660d741d583af150e0eb420283f9001606641cf83bf14ce295c5348a190796027450d8a590a0e27b204ec9f3140e027450d8a590a4627f204eca151406284c5148a3b013a293a1fcc3f9144610c40e48a36880b10c40e48405147629440058a688b670dac5584385958a2b0c2d98ab3070a2ad22d9c3af1506113422c844386d62aba1d7c4430b660ff452883af080a28f22d9ca6507fa292c5218a6314b223d452b43fd875e28e451b83cb07630dd450f43af86ea0fe4512437587fa16cc2da83af076216c41ba45b5877227c22d9c559140116c64df849d1381001e5ba800716ed16be5d78005176116b663e87c118fd16ae2d685ab116a33c440f8cf28b5b22b467883c919e516ae67883c519e512962528d1b10e63462252c4a51169168e69d83591a79107e6a180091a8910161fc8a29083e15641cf8a0487f310142d183b907f1168e2ac8a028b432e8c45b8213174106360c688b08b3f21942cec5730c7d166e0638151029516664578155007a051a2acc9fb00ee27f22aaca5714b215642aa83268b2f2fac5ff8c0117e22fcc5f2891d17b9165619383390649164e432861710a5163e000858e8b231ce42c3458f83e607b22c6c80d12d220222c5c4c10c9116262b9864489cb0c0c17d84e50a39161e39f83268b0b0c041764297916a0b2c14b87da8b0713dc24284808b031d4425e84b88aff13d427b83228afb219c3204579999e0e84668456f916a1f744b287de8ad31d94459456384d6098c192455d9886311426587ab1165156e426896b10a50fbe14083ee832f065c458455384220e1a10ec539043a15462a283268a630c04181851e8a5f033c0c6452d8e1a1c3c191452b87320e6c192434986920d1c190452791661dac4b2876c843b14e410e85348a2b06d40de890f0d4914463b388b28a171f6445a45098f4e1eb419344f1916a0e6c05e836489df22dc104839909db0e4447e838a89d72cb40d08b2e894b346468d84a510d222ca274c79f0f360c9a273c8fb0291139626188b289c72b8457b44e1927a14fa26fc76f1165126643c849889bb22bc0a688fd028d136e68283531a0d136648581b4891f072c24744cb98860b5462244b785de248417544b5982a30aa259cc8b06a23232257cd25095d12c614182ea86af0d5c69744af86ae34b2254c4a9116512b62d38897101912ae27a84b889530a8448b82a2894f333c1ce8cd0894b346420e8d1a89471e7446143579a520d5c69544a18c6218bc191448d8eae123224fc8951145126e29a894b0a6d)) (q (ReplayFast.packedGroup 6 0x310c1708c44805f22b4192874d005e1e4a417c8ad0ada183425c482d99623312415c44308b11a1621b842910a115861fc85608c0b246c1c64509965a1a14597422398861424622421f8446087c2fe42258c0a08942e44009904e0022414c20f070d20961f288ae871722dc21283970715208e0b981750641207e39789670e6120760e080eb036d206e45b8cbd094e1be46638cdb0fa110e621c88b68f9b0e5c3e64815965a1a3c59745618ac2157a3eec6e70e3a1bcc63286f508be1f72408c077057d19fe33c867e900b22dc10784ec8fff08a432247fd83aa0f841ad47f9864e119c3fbc6ef0f1919fe33f88c28fe330ec62847ef972207fc5c947e7820a06ca0f4c45703d212e23f0c8151036230a3efc3f910111f7637c8ca30fa21f6e65a87d9998e336a171c2e306491f5e67d83e519f91f4638085ad06ae1a1c22184af08b11f361ca88c08f9319f419347c78cfa13ca3dec7bd116d1f160ea88c08f872c2c59047bd872a0f441c747a980020c8a3d2c50b045211020dcc1b3120606e23d1c543099e14ea3d0c545044117a6458843501a217a220ec875083a22ca3a2c63f043e19123a0c7450e82230a3cfc8b5077a22b42b9881f0bad1396180854309c907fe10081ff1165161e2c3868f0d261e7a2c3c68b0d261a54347858711851e7e3a183268f3b2084409880e8f3710a421b884c8f2f05dc39c478984261e2415f4793915a049447b812a83f722cc0fd82cf05491e2e45680d50e9a049207ac0f506411e1e03b80750a691b8637086ed0c051e0e198832f064108de11b891504750a6e2eb829b0a151e062b886408efb1aa43bdc5a70d491ce604487388eef10b421d884c8edf0cac19e88b50edb2194427407b916622d40fe836106d201ec2da419791620654473819689cf22bc27381468ed707c42ff4769841e17fa3b3c0bd02511d9635281770d8222c239fc02d0e7d07d60fa85fe8ec705440aa846e867707cc19080b7067605ec065c0cb0bf11d4e1a2834306410486090890102451d360a8815506491cfe0fe83c304691ce60e581c101d606f2276c4ed116d1076439841d11691cde456803102aa049a2ddc5a70b751cb6431884e8e4714041d8471f8de2180a38ecc5118a6132c61b870b9832308a384c8b7086a033c1c34707995a330222ecc9d18e61172382cc4918b91c0e2e88c388dd7307c61c4691983e30ca33acbf7181919ce5e68be08b5f2f345f343f787ee16ba22dc45b0b5d19c65998b468cdf2ccc5a6466d889e2c72335cb071639199e5838b22888b111457b404380862b4a332cab915a5198e0218acc8cbf2ae4566465b8cb619d4625465b8ba219cc61a45d18ba219c461045d18b4219bc60745a1888e19b45fc4447800e17445f140078b420fdc2238007173116862d08bce87ef16ac1fb866b16bd16ae2d186671691168e2ca8665166916562278663163d113e227865f1611113e222865b15f111161b5844f15c50dae0218445159d010e21e836b157500a619480430051098e135873d0e8e098c2ca44ab8eae12ec19a862509aa12aa26dc8310dd50dd61ba869087830dd452383c10b56297a21ec375087a168c52444a589b6129233bc67709491a2626d86888e0319dc34446ff999a338237ecccb19c11bee6668cde8df3332c66f46f7994a32ea37acca519711bce63484608dcf310462b46dd987e315a36dcc4118a91b6661f8c548daf305461646d5982e30aa369cbed18051b465f78c028d9f2fb460246cd97de3012365c45517b10fae5a983ea8d932d541f546c796562cfa361cb29167d1afe5958b408d732bfc589469996022c52005c00b15dd1a5e0058aec8d23291c21e43758d220dd45104691943a28d220fcd33083d1166698841e889b34cc69b44439a6234da042c08515ad0fd60428ad4801702140058ad8875f0fd455e40858d22110c22c844d010a0ebc542469187ea2b02346c3f5157d107e69a841e86af349c1ab44a59a2e1292344cd15094917b668985ec8d0f34442f644db99de136a33bcced09b516c667585b08b5b33a42d8455999ca1562230cc7b08c1117e63c845e896731dc25985ad190912ce2598c928ceb30c4339cc1d0ce3302c337cbf50cdb2f7c2e8c5a1179511565cf845488a72e74229444b9736112a2d7cb97088d168600385d10b5e2e542d08ba48b5f16bc5d945d1977a2efa1f5cb6507d510fe5b1843e87f72d841fd445b96ba0fda003c66b08b6001c5ad85d116d5001e0038b788cd72d14333cb310ccb2c6c331cb050cbf2bd432dcadf089f2b2c222c36b156d10f652e83c086d716ac1b5844f088a29f452d843c86d70dac55445ab948a168e50e8a30877326c41dc4463935e0ee220fc463083e168c6a0441f883e3522231c4630b56168c69f45ab883e351a26dc4db1a0616ac67c44db89b634322d8c5b11a0216ac67b45b189b6342a2acc55919fe16ac67a455989b63422230c4610b5a3222230c4b3192d117e22f85ad190d117e2598c9488bb11742d68c8288bb12cc648445588aa11742d08bac88bb16bc5dd4455977a2f1a229c45308aa16845d544558b5e2ee2229cbbd1789112e22584530b422ea2229c5af176d112e5de8bc2888f111c22585a1174d112e2d78bb4888f2ef45e043eb87d6111c2e88b72888f001c5c0443f88c210fc2e88b70887f001c5bf43fb88be) (q (ReplayFast.packedGroup 6 0x70c460498f869217fa4c6c5670c7d262e26389898d66167a4c3c2ed012a208a4c2cc651229040e08180450bd5260e1e383589303218c42a497f8e96219c454c617115125f63a5893e92f702541904979915a121422b4623897a188a4bbc17710e924fe4338617127d254e4a9863e92ab255445a40638126018a492c925122d25d65e48bd092e70dac22284e302b22b1a4b8cc4d12df244c63084b28fcb1f946684967856a30ba49cc51d1272147a4b2c6c10d4923461208326917f329c6588cc90dfe1c041ab88bf095e1a1c436c8d10b590ff643683fc84d32fc41348bf292bf1b8c301491d97e224745f947058e0a11724adc8ad0256236c094495781e603dc19049558ae62064285495392be18f24a2c8b1162e177c48dcb21166d0e3645b83d7071a246c4a247db89fe1f6a2cdc59b115d0e3e1c380c9071d23a635985da8b9f2cf42e78b1716411a0e0dd88e903650dbe1b78371057d14263418509064d25461d188c08a5f22c421a852e8aeb2cb447c8b2e82db22b40e0812482d305a40b688c0817f02fc2ba88ac929f314466d8c65198e24544a5c4ff196925262618326928f22dc1eb8386928b22dc1eb838e92870e9445b49418c5224fe43f885686a30d44461493b917a000c19249378c3e219c42b493580060b6c1924933819a0e1a05dc0bb016e22b4354861f1263219c31f491f90ca215a46ec8af029223740a54619819a22da05cc0b9016e18fc43288b48aef22b409380bf817e15dc45a417997ba2ff45e4867282df18640bc88b082cf2b6c56e816702de0c922a8c5430aa1206e091806902491f4629c89470a791dae137820f0ed51bd606e832488af22b42b9881908ad1bce27d851c853b22cc14e891f053d0d3e1a783268c9f1f1c19342019166219c10044df9166137c300446388c6332437f88d10fa1117e231864f19322fac36684b50db21bcc37a881b196a328c22f8c6518a230ec613859718252206231864f193230046098bfb11010ebe1f48ac9115e22b455a8159075e2b4457247dd88c6193c64c87dc9253118c40d492788c61f4233bc4630ced249632786f288bb3264327845c8ab3118c2ac44b38c9e12ca346c3e90d19116e3f7845a800f0fa43f783b9000e2f9a225c7ef0895168e1f483b90b462d32229c7ef08a51b2e3f786ca87eb0fa41fa492187d20eba021c3b907d2010a042c3e9010917461dc87ef07d21744619444787d21fbc1dc844687ef0ee43f783e907ed19b61f483b90cd916561f483b90b2916861dc83e90fde1684606466387720fa433145ab87d20ee42d5491987720fa42d18b46888b0fa41dc844486d70fa41dc836a887b0fa41dc843c83930fa41dc81c8889f0fa41dc844f16451ae600586b88d33002c34c470387d21fbc1dc87028e03118c38044a588c61292344c4630d1116c623185b08b5b118c2d646f799321bda48bcc990de92456327845e88c3193c63584609227326465044ff9932328a27ec4fd09fe0c8a488c0cf0bf1243e19083ef041e0afa07fc0ff02060c82484c8b303fa0bec136829e920b22dc481c0d10329240630f86171162072c0dd48ff8b9e2c0c58548fb9026205c46148f98d261a3c19348f786220baa47ac67d05a1084e10988b691e71d3c3a8832291e322cc136846f095123b65f8826317e50b5e16b82dd118123ae314887f10991e6e3cd843511cb18a445842ab85560ab40c6454b94b2152c52b48e3943213ec50d48e19166306c265883e91b322c421a80d1031d1f8e19186e30fc5235e34b832291a7072c0dd48d199ba32f466248cf999e22f4668425b87720fa42228ac884b3096412d88c0919b22bc0e588cb81a2052a464c3570d0e12bc45f48c7874e22da462c3010927124c1774697916a218c1eac6e30a15002e1f48697118a2b1c3eb83d5001523161fa800a8faf056455943e994f21f5c53c8a7b07d202fc45647d7916a15dc53d4463916e1f5c45743b9918a0ee42458462918b22b42318035077122fe69c841e87ab0ebc04240838106074c40e421b81f20f541d942198436086429a4385870a22da45ec7ed0fd60c9a404c105020e20223b3c1510ecd22ee03b84d705850f961f283d7101d22e610482cf0c1522ae10883110591079629d81e50a6922a643f8850914b132426382a2914722d42b88641048e1142450c5470a92230a100c8b30402131c28844df9286137a44fc4c9098e12a23c0c88f12821e0210ec3270922087244ec543099a14ea44dc3d70765226609e813b071d22462698622801321f400447818cf61e02447c67b0ae21912446c0f71159222e4578045115e0f8c068810302851ece35b86b3036e03ac45642278c7e089c321430986121ecc45948898922221a28bc02d0bd507e60fc81eb0a2d221e26b849a910b10842a7c40f081915362a7854d1185171e18885c691070e1c1c7820900fe0c92440cc110fbb30a461d87dc90eb10ac20647e783961f9a439c08906020bb2437c87b001121ae03b818c90d30aac15484ec90c31b7c301485d998a335a0afcadb02be2b72341cb2d0d062cba42dcac90cbd210e33e84c506e920fe61183c1986e31321bac641129e190a0e4c37503920f0241cc0670e9920de26984f4906b2f445f2460d95b6183456e43f38ada1acc1f94833999e1fb466848319166019c16984a882b32b6c0ac8adc85c3) (ReplayFast.packedGroup 6 0x16ae4718a210b5524664718a21123111164718a210889072647181c889c72884271444f9442238c22746b994421ae2005ca2100162bfc58a47039382288447189c30e050d5e5158356895f28ac2574a599382304252bca2115f929565108afa94a727046094a519342230418582f49437286c11e4a4f8a5a257a526c4e10a75292e3dd84970e55274616889d09493107431f48ef85da23bc17a4a1b8612286a110c27b04410c6618c809105d51f2633d87c8811f0c2411a4029805a023c01449d18c860e6c20e89d0948f00b40204a45817e18fa060c0c10bf11e8e18a84b08b4313e43dd87a30439111e51089c111c6111c33a8a2d0b4123265158689119129064ea8339117928fe05f8450947b27542ee49cf886a273a48bc56b122d28ee51088e30cc6138c3eb8444947319ac51bc66f07f528d6432899294670f0c0914a31841e0b0a040c08106491df6308877c86370c6c1ad40c3916203440cb40b3818602cc2fc48e5886a2392516c91d17b928ae45b8d21086e348a34cca2115fa1a622e7cb270b9d1ffe12387fe945301dc035853e833f1a040cf88b0844318e42f9851903ce0882513c0f1115d289631f82210c85288e05b80ca94432bc40b78af291ff22c458c8b2511fd287e044830105d9097e5f8825f17e50916122823c81fb252c66340f581fa03d250ec673091719c422d4035891600d44564a1b806a146250cc6910e090b1e16388e70591285e596819d165d28560e680910371284e05e812686d7238c521854b06d510f6471843c94232c3459089d2941f244c5f4461d8c361874191443d8a9610f2506c495094227944584933916e1d4c108893294171d4c24f4a09806200ac0934939898218f22afc5b70abd147e28f851d127200d435b812293430be44d047a790ce185c342434f85b61e9c1a74a0785a601ac309456397e2158c5f94a0597fe165c5f88bf30e8e2f4439e857514070fec59b8b4a94032fc44ffc7b917e527f6137832093f701f4192496192c221324fcc8e112dd10c645a832d086122e623788b9058a01ac19249f7849608e2486c5af121927d65f8826b17e526a62f289a893e70a7c02b82a493e322cc26389f0819f033c32343fb93860fea22dc9c308b510fe4e1843e8d93270c36443eb93860faa223c9c3088d16864e185a093e322cc433851092c3258442a485990b222824f7c8b3064a11bc0fb82a293db14bc0b988b086cf22d419080b706cd0d3e1a7832486cf22d43c1852b06cd080e10185fe93d7025c17649e991262254450498d898e26324f3c27905f60bb24f2c1cb0365010604780410bd520e615282a103ee20e24f1c411082a26d24f0c8b704221714032838686b310541ac404d809201340c6439381a20e4a027c049009e0afa4efc2c900aa0afa4eec429086e214a3edc8670e96214236acbd117d6165c3668c130daa309c36c8c3b124a314437c89850fb6249a4edc4f90d561a924ecc5df1675275e1708223000614aa4eac943118e0c92307cadb0c1e2b723a3cbf10e8e2fca4e9cb39160619aa49dcca719612346463893a897307a446884b893a302fc1b044bf897e189431f446988d222ca4a4c005064d24ee4a1893a872301941c84469929211a24d1c8b30f22268a4e7c8b701a2251a4e6c107091d272e4338857139318843128322938f271c45b43a9904a0ea440649c787c6140a1e2c3c5079222d440c88ac938b22bc0e5810508ed270e5ac86b716ad02160428ac915a127066048287180d209641288b6937f219431f49bd8c3e219c26380bf0d5618fa1ffc41d07fe214a4ddc027025526e624b8322936f08142ff4503916e10ac23a45018a02140c19149b582ae054c46043b1897a0ec24acc80f12b2201a4d9c8670c2e0dd24d8c8b7070a0f8c108892b9256177201cc2fb03fa00e24c6c8670d6618844c649af84da0c444bd49ad956a19944568ae515ce0564563865e935702240e084d989b206da2fec3030bf926a61138326934f1b0427c853a8ef7225c36084f90ef5269644b839f0d8213e43524799989a313c2ec8c2f0d21128e3cc84a293471b9426f4633827e18ca4d0c2ff118125ee17d82f492c723cc4af493f811223121a0c33f06822262443c7bb110d18ce1fc8632921b2fec2f081788fbf218c47b46c790321f7a35fc6c70d7e2cb45978b251632243458b4917916a219428548f7909e258c42a46f79486238c0e445bd850223da27fc5bd116d118623084fe8897118448b43fb87f6112a1fac3f515d102160428aea89ff13fc37b44b389fe32da22ac4b31892318a229c4530fde11545ed491588a62f5a489c45317a912ce2598912920b319c48a4899812625ea3f1c8630fc5220e44188b6832722c421a806d0326016416147678e9624fa21cc87f116210e448246058ece22b209dc8b7027604f430288988f671aac3d9488d8d561adc359888d036d267e27c86bb0a8e14e23c4c4370f1126761db83c3078a22b42d3858c8f3f0edc3cf49518eaa1c7a453c61d097e1c8a0fac32f041e07d22e1c8b70856170a437c33f0ed51ee639e85630e8e0d3a2c7cccf19a215e44a843898f7221ba06dc32f0502083c2c740af916e02bc06d83888dd307fc45386e88ccb1a34332499b84da0c4410882c6933309b445542f181220bc24cbc0e51181265619f83410641264e30f884e9323)))) (q (q (ReplayFast.packedGroup 6 0x16f62ef8b18810f1a0c0db8087075914c63d4889887d31adc4df434f833a2992127c311049e27dc4d782eb04ba091416489df006a13ec2fe834f0a6100a64588b4317922ad449080850d32295c58786bf07d61b2c58c8a2f087a26b452a8b0b164223fc5a7843f1226219c0148bdd17d21b344e989f484f728bc55a88ad1486152c1f4402991622d0c5e48ab51242021434c8a57161e1afc1f586cb145e10f44d68a5511fe2d3c21f8913098e22b42f0824b135e1b4411e830304f61f7450a8091154605d40b985bd12ae00a41f747dd91622f2455a8921010a295c5878b19145e10f44d68a5516162c8447f8b4f087e244c4568a430a962b841f48b4b0cd60fec3ee8bd117d50d3e2a2834e93a719ac4e987dd97922d2c50283fb14a62f4436b87dc902b238c44047dd985e31643ee8a59121a116c3388b2d165e20540ce88ed124e220460c8be5135e2f72571ca59107f20fc4b74ae196322ad44568b3713a620542aa83e8925b12cc66343658d6e254a1afc365125a0d7a56fcab5115a243422d86710cd6152c1f448e397e22fcc3a388e2921b2f244864ad989221f420f3c1e70a312b5e4578ac902b2165256ac4c70a8e1ac404749f5956a22b44578ac902b227d248ec8ad038228ca0bcca59123a05e21e5c0890795117e62c845e85b3310c62282d905be230252ec26d013a184a519c8ad006628ca07bcc51124a26144a58a5c81e703dc07983ef0ed2255a569cb4f087d2b3e06788988cbb19743348850959b0c5404883ef05d52b2e04a83ef157d275666789d519a1138610e855109c12a0e0198a82958b0e7c4064ac395ca2952560c3c510192afe3b48898957b1c343878769092a226453083370a592aee07980ce95732614626894b12de22fa55bcbfb14b105b6019816c93eb197c271495d984630da0b4cc43188a298c16f82d902d120ae1fd8bd09017202c4ae880e8f330c5404582ea8b572f745e48c2f156a16ac22d817914b2308c38e8c37130a252c6638cdb0b5a12941ab882b095e17b42ac8cd7198a32c44b78c4d0f3227d45314ab197ba2f24617867108b605e452c8c230e3a30dc4c2894b198e336c2d684a506ae20ac25785ed0ab2335c6628cb112de313454c864093ff2fa436684b5179230bc5e8846317ca310c62288810f5a27fc5f84aaf97e22202556ca3708c527fe5f486cd096a2f246178bd108c62f9417089ff1101249e61788ed126a2ffc36c8a53124a309c37c8c3b124d2aae2718b0c9553290c2a5844e954f2a1c2314aa589c619aa551c31501220baa52fc4cd14bd2a864158a9f8ab22a762f684ae9537116c4b786730cea190250eca1d0ce92a6655a88ad1886311417082db0f5a059c46d867108b619cc5008674952f2f4c5f2434f8f5a0d3a54ac26d05e92a4e335848a95232fec52c8c22951f30bc59289d9169e10fc4898b21166e1b445f48b4b17fe0fec5298bd10dae2f94440494f961a2512493c94f124d2a366588a8b986e25c2544c86310ad2a1e5a583fa8deb0b244ef86f484bb00c412e823891b728bc521854b0cd923264c285ff8df2252c6638cdb084316b44644259841617fa088c42102220b2211dc9a104b208ea11ec23d11b608ea3cccab5115a31343cc82e105b619d40b3867312e716ac22d47d98fb2249a36acccf14823342320cc25186e1e6436a8c4c86bb1404191849706b915b632186410d6e25ca1cdc56d07352a16339867495070c0411a499390ce264a540c2ef096e17f236fc4670dbe137a2cec8710b39067e596819f165d02360d9808d0369224624a889094d729c44918a6a94ff12242a2851a94fb29f4191477b8c521dea53ec3290b050da61b48365083a29123d1c0910f4529ee2b9895294f31b8c22041e783ce147253bca6b096e27c253ac4c7059929ce263819990e20662327c4670c9d29c618482ec94df00b428b8135024d29b63e08315043929ae18482ee8e3f1b8c38f4a698dc61c7a533c5b111911c8e35b80b8897b12f426a872294cb067c1924687894a17b43434a6385c20c9416dcc4305b6311210ec89d0439061e0c3821c926b310c62282e1126a088a530c4bd112111a64d18468852b02fc45a88630dca0a5c51f82951275254637184de90ab1b8c4a8443b887610ac42a4a5f831606242a8853f127a227228fc51f04f61542515c339064d0a4649d82910ee1288613683f093870fbc175408f8a3600d4047851c843f09ec10f8326848b091417a4997932e22da2a7c4230a9d2706269852c932f0f5c45741c5837e07140dd4973817e04a249dc731127a1cd2494c1bf038e06ea30ac6151121238e39e83268fdf06fc0e381b6849300b42f5824904710ee638283b90dab132c60c468786ae12bc41540e58d0e12ba06fc0df134208f206fc0e501bd196e11a823901c6265a06fc9a11182037c17a440f881e104c4604463938228ac36a445d945612cc231892912750fa651088e312e50ee64e088e31442270c22e87ef07720fa432d8c5c917f28ac45f4a5d945624a252dca2b08c522064e08a2b1101117e4e08a2b08bd096e51088e304b51f7651587dc924f28ac4934675938219d2003ca2111c6270c00345a391c628842d146d793821b5a25ac9c10969010e47180428ba327044718a21138617421fbca2111c60fda336c8e3144219b22cac8e314421652331c8e30cc5) (q (ReplayFast.packedGroup 6 0x2d0c050808d1162177c55a8921010a295c5878b17164a2cec5a7843f1792244c34c86bf07d6114c433861710a221f443c8d0f185e22b467187df0f02224c62c8aa30dee26b452a8b0b128a2d2c1fd8bd10b2e2fac52986cd0dae0924653823307860c444bd85c7048a0bac1818093159613ec07980b70a3d08ce5ee813317ca2fec52c8c2918761b9c38e898508c208ca124cab51242021434c8a5716062c3c35f8b4307d622c42ef8b17164a2cec5a7843f08a62f244898aa30dee26b452a8b0b128a2d2c1fd8bd117d61b342cb8a530dae316465e8c2f19c604cc0b38bdd17ca2a3c5fd8ccf19a229641d38c29126a30ec36d871d124a26141194111916a32a425383c318b22a8c37b89ad14aa2c2c1278bdd151e2fc45f9874702661cf4088423388ba25bc32086750ce6116c338866b10e609ea0b3c3e3115d03de36c8c3b01ed044635a89a881071bdc21e8083145d023605088b10c2e219c427889310a221f443c8cbd1a1e22dc671811104da3064140828512462d0c45885df156a24840428a5716062c3c58b8b2516762d3c21f8bc91226185c62c836d199e1a6435f83eb08a6219c61788ad098e059c14088ad050a255c1368c19168622c42ef8ab51242021452b8b03161e2c5c5928b3b169e10fc5e4891306da333c34c86bf07d6114c1e783df0466329c1258253047a0ba418085fd0a2e28bc1f7843d00be26b40468a5513422c2c16f894518862a9a0b3cbdd02662fa43698bff096a294c6138c3b0dce059c26388ad12ae2f2430b8c59156a2484042869914ae2c0c58786bf07d6177c5928b3b169e10fc229833107861e0c44c8a83005a29dc517843d135a29545858a8f19520d343ea824882cf22d465387810bda249c1fd801f00462d2c0b38945161629545728ad1159104465a188b10bbe2ad4490808514ae2c0c5878b17164a2cec5a7843f1792244c050861710ce213c62c8893116e0db466786990d7e0fac229885110fa21e468788ad19c62a8c37b89ad14aa2c2c4a28b4b07f62f442cb8beb14a61b3436b811117ba2f9445780eb02661bdc4d68a5516162f2455a8921010a1a6452b8b0f0d7e0fac5928b3b169e10fc2298cbd185e2a3c5fd8ca7195229641a68c29123a30ec13d86e70e3a19ac4c2867108c22a6c22e424987d2048a119c95706620f0c3c18899049104ce2638bf117e61d1c3a0873d0d6226a2088c3e3115d028614180a1116e04444bb8177115a131c45783d111fa0f8407581cb0e4624a424781bb0c2e2afc0e180c30b7e02cc488810f0232046c4d088c1026608ca0fcccb10b5a33142528cd7026b0d5c550413384c209941924111814205dc45688b7068a0d0c44c81b9039622ba050c0a1156a2484042869914ae2c0c58786bf16860fac45885df162e2c9459d8b4f087e114c5e48913115a22dc4fb8bdd17d21b341418cbd185e209467184c70a961854099816f02fa05fc55f80f30ed218ac1d68517093a044410983770e56333c2c289e70a5a316455182eb145e09ec60c8a430dee22bc154866b096a26b40ac813d18862954564888d0db22c2c4a7844716422d2c50283fb14a62f446138be515be30ec52c871d0c82241423086f915620b346544111916e0a0c0be8abf02fe22b40798769075a145c016832902de131c30a8429115e0f441f087ef027a04d427681b7111a070c088830b0f9a230445a83a310e2254c166857706460f1453c411185060bdc08889a08267028455a8921010a1a6452b8b03161e1afc5a183eb1162177c58b8b2516762d3c21f84531792244c45688b713ee2f745f486cd050632f42148c2f104a338c2068c591546290c37b89ad14aa2c2c4a28b21169628141fd8a5317a21b5c5f288af07a223f41f080eb12520f2c517827b15be19ac52c8c2918761b9c38e898508c204cc1098377199e1be40fc80eb05062a8c30b8867098e2b2c27d8093012a2af45058647127602fc14a80b9116a15f435b86b50f0219f43e481bb0aa21644248874303a214e43df867e83f30bac3048ac90616070c20788c1194e104460c8ab0826703ac494842905061034276810b026603ac21482830c2e219c2638acb09f6024c04a8abd0166282c32380bf052a02e445a857d0d6e1e043e481bb0006074453686f482670bac304830b1321028645b89f7197a0cb445a887106860d1444c88b1115a20942638615014205bc0bf83ad12ae0ca4535862b0a2e1274457813d111a20744a9856b0a5a0c8c39786e103f226a2050c54b098e0cb445a8343068a2264653836d199e0df455a8921010a1a6452b8b03161e1afc5a183eb1162177c58b8b2516762d3c21f84531792244c5ee8be90d9a0a0c2148c2f115a338c0dc81331592028452186f7115e26b432f83d102b203ac304892914aa138c1e586b703862c2c4a786670cd628bc5a58a0507ee0fec5298bd3121a16bc36b8a59185230ec373871d08961be430b840118b20bac1688ab106161a0460c88c1013a1122050c31501420afa305c60b059222ec3e0849a93ef0f8c45745ed97922f445f289ff124a333c6688833074e27da257c4a50ab20d5c2f6844d095e107a391c177091e072c56581bb0e4617e2511c0bf0bad27de617893511da31445fd898514b2252c6118a8d14b50d96092857706c9274e0748a228fbb134c45347a987620c8a341c8971325) (ReplayFast.packedGroup 6 0x30dc55c40ed81da291a1bcc92518a223221bbc4810f5e1dc21b0c18d00a6065211cca1b04710d3659b8a36811b0234508430f83d6146a17bc27907e10bce2d183fa85d31c3c38684ab13920b3429642df899e13ca153c4d50c450a5637c87d88523138c333426596062462130c55109e5097627d81b884a7335c127c5ad0ab21a1a125c94b1962331c6628cdb19ae16b425741a187822412093c12911aa049a099c3af14a904464d68a5481e72ff452c40298052225c0148683022203cc45688b507862a0a079c8ad022222d41e188b70052028412781330342187c079413397922ad449080850d32295c5818b0f0d7e28bc21e89ad14aa2c2c2e786c90d9600a435584c7116e044445688b50786028427884a7195230bc4588b17128a177c3088b5106d2274421f8cbd06ee19f433d8913126a22bc4fa83e30cd62f7433788e317d20fec3698bff17a2294c5f286d717f61b6452c8c2918761c7422586f901d604ca079c6ab098e22b445a83c306d20de427c89db0eca0744457846501e6092a127c029115a044445a83c3116e028451388af11fa093c0d0824a849f22dc01488af07c62f744568159145e10f44fa8ac9144e2f2455a8921010a1a6452b8b03161e1afc4d68a551616173c36486cb0d56131c08888b50786028427884a719520a0c2148c2f19c622c458b89450bbe18443358b5106d22744337843f197a0ddc33e867b07f6244c471893517a22fa43698bff17ca294c5fd86d714b21b646148c3b0e3a112c37c8c59137a10c439b8c190dea0c542a58a430b55092e35584c7115a22d41e1861f137a0da40e5873706c214ac20185be83431aac26388b5014218444e88659126d04ce6178c29187622d445688af02b22b2451783c309e2129c65482830852338c2a58c59137a10c439b8c190dea16ac18a8a428237072c168818f0342066c4604111916e00a408d8429022204ca124ca4f073d08ce3e9880a826713e435584c710e210a44128177023204cc27c86ab098e21c42db86a10d4622bc168822711fa072c0c680c300ee1a4c453839f0a5a1b842a88327092214fa099c8070e1e1c3430e863f0d4a15ac45781d10a5a23f4435862282231aac26388710c22223c4a9856b0221046e35584c710e210a44588611111e254c2b5811082330a0c55141118c220a0c36087dd09f2276c1cf852d1546257c370821314da204427040a1865a1a0a046c5bd166d00a6263808d10ce22dc4568029116a0f0c06d88af01d6072c050816f02e6208c44c888d148a29ba014c8ad116e023401480db0222131c0b7890b02e6208c44c8493111a08cc3ea89be822322bc050c0eb159e2792014c02901122312014cca7022222b445b80a1011a131c4338d0f1606338c125802902de22bc1f080eb0396030c480892913ca1adc0e18acb019602fc08d81190c7a068432d402999c62c0c45b80a11a1e22b40468111049604cc263886710a21cb41878893049205d40b980f31596124c26c82330d6e26fc3e58cd1197a00a2124cab51242021434c8a5716062c3c35f8b4307d62f243658a2f087a26b452a88ff169e10fc4898bdd17d21b3458c8b0b1642281452986d718b230bc4568a15148609ec4578ac90a9628440ac8b4b10560922125c36d199e32f401442499792246422d8673121a29646148c3b0dce1c7449289851296296c658896f0c8219d42238bf117e62cb4597873d0b0d09164578ac902b2111a119c30305f627c20b3c26d05f60bca099c8b707c622ba088c0a1115a22dc04684c710ce209432e861711ee21443c088790cc219642be82d10ad61adc0b38111012213ec27085810dca14b43708323092e14fc4f485130e760a42088c4d901d622ba046cb03116e2d0c050808d1162177c55a8921010a295c5878b17164a2cec5a7843f1792244c34c86bf07d6114c65e8d0f115a338c088826d1832092445688b716062d0c050808d02220a14079826d1832131c45885df156a24840428a57161e2c5c5928b3b169e10fc5e489130d321afc1f5845310ce185c428887d10f21e9c6878c2f19c61f7c3c0889318b2092c09986d1096a08cc1f188ae84672f745f48bff14a6309c61d86e7049e02441198a2f087a22bc4d681d314aa1ecc58582d1128a1a045a580e707f624d45e88244849f2ad449080850d32295c58786bf07d622c42ef8b17164a2cec5a7843f08a6244c36884b517d22ffc5298c2718761b9c45686f7135a2954585894516960fec5e88be517f62964611871d186e2614230845d12de31343208c4313ae24d415384ed017a2b1c48e8a98849722c40508c590fbe224c45b8b03168604441368c191246177c55a8921010a295c5878b17164a2cec5a7843f1792244c34c86bf07d6114c433861710a221f443c8cbd1a1e30bc6718ca702661b4425a824b116e0f8c457424b97ba2fa45ff8a53184e30ec37385ed07f62d2c4a28b0b14aa26b437b843d012228bc18082ee849322d465484a7078608cc2788a2f087a26b452a8b0b128a2d2c1fd8bd104920f0c1368c19185e0974531845e84932f7462c89fe848b31445f2898517f61184571845c846722b41e18a828223131c58188b71686028445885df156a24840428a57161e2c5c5928b3b169e10fc5e486990d7e0fac22988670c2e214443e8879197a1e9c68788ad19c604442638b03116e))) (q (ReplayFast.packedGroup 6 0x25c082860719c60f5c1a087d303ad181e2a8853b0a7a12744e2866f0c0e12443e447e585f60bd23ecc74b11660a1c1f847d3878a1f4c67147d58e9a0c944dd814682bb054c0ae83d88fa70ef445683b70f2d1f1626085e48f731d2c45982870fa61d543a588b3050e22dc3ab87b9104a1f123e9c2fb05e91f1667183290272160c45788ad020a0fc41de834107651ee6188870f1495081e10388b68f4f052c015814283db083c0f64797916a15cc432829a85470a8c26489888ef7263c19047718ae621942eb4769841a07b2103c207138d0e462658c5084830e441c34229848208a41ec441b91660c1420d81fd05491d9e23b814b0056220a3b2c1ef136d1d262278a868e8f1be41254743989e25ba39dc61f123d1cde457874d064a031c46e457d8ec615f2391c61f0d52167a28cc7450ffe0c9a02bc6b703821462028c05700a20b12343c8af01d61a1a319c68d115e2b2456886328e3f2c2c47f8b2713b11bde3598a7a8097012402582ea86bb14b41ae46ef862208444ef444f887a1a345688ac3161a113c04646e5916e083c19f84488daf22bc0a5838f0e991b4e6678cd110660e9c49a43c19142269a149c999062209b414982f485e71654179415f96320f02093c1271159056e56d8add115e057c0ad44e782aa00fc27346cf915a11bc3b18a128d97073441181b8884332f421088b68d930ef410d40f581ea0ef41d946ad862200fc02283ef0de9101645880d1080919be0e8866e8d3f01c40c642598502096234ec0730c911a6625a86d88d0f26d40a541c7838e1f12340c4b90bad0c6e219831a8a6f14f44a6853683af04141d9415b82b60c9206cc0d90d0101be0eb806e8a17206428543a187460e844604681815a17721bccbd10b2e2fac23c86cd1876135437383788ce30c9412b803f04a9042645b8cbd094e2172080c109020119be06981428c6718cc330c7d71585197645b842913c1196e3f28cce8c9f127402385348c9322c421580d103191906458842b120518de48d8a868c67199442d846487571b041d5456d916e10a42b6424b985e0fa438e896f120a092a080c10106410efe5818b0b077d14265ee86d30d9e2fc45f9874717d21cf448985090c4f2cdc21f461d8ed20c8230dc67d0b1517fe34f869d100d0dde0c1857106ed17ee3a889a48b8f1d443a7839f0b5516f6360821c8b57211c40345918036006400e802e875f2ffc26a426b994e1b6449288b517a2165c5f283af08f22adc61d8bf117e61d1c628826b130a1b542ff458591b6155a2b2c4fb14bd155e2ef848a877317441dc452782a2256a0b6c16d115913ce1b68cce844705c411143af994e11e461d86dd124a0eba043c277010d118e667846289a32c5c2e388b0883f01c4309435786ae107a1bac68106e91316269853485e728dc2de82f28053265c01442d18d560b4225ec899091d120648a8be888fb313c4824459898e1aac1134443898e1aac4a943bf8cce02321bbc6110f921922177c44308b10ba62bb863e854f2514543425d898a134427942518c361aac539423d8392197a09ecbff08f1021e17d88ee8053021c0b788b7005222b40bf817d098e0a9c45780eb04a20d0c3a988990652145c09e87b3047909464568029010e22dc45780eb02de0a9c0be840b0aca2b2c3b483ad0652145c191813d0f6629d211ec1990a5a1c7c1914087810e225c45b823d116222b41288343068a22640dc81cb115d094611e84c7116e22c404388ad109222bc47e80eb0e4508f60148119010e225c456887109ae1eec42488410f0208f437787910f1908f626384d70aa2193c3dd88890922074412e87d0814732cc6628cdd0b5a129422185ab08b1023e07588d2810f22b40478029010e21c44a088b10f2e22ba043c8ad011e00cc0148301011207042c2828d051e0bbc4ab83bf010e26ac2f581d1116212740518886811f2094014808f0aca1aac263861f126e26fc53a82d109fa08f425e839e847b21ec431880d0d4a205c40987cf04a20ddc23e42398b22155a047c8b7005222b404788b707c622ba047c5650ece22c40bb842b098e209411e8a27115e23f424781cb09f606ec0ca818d0d6e014c174879d101e0f2440b84c7011e08e456a85430a921ee423e881f03be272a11ec7bb098e201c406870d0e1e0ba440b881313961ac443b887b08fa120445087af0a4e17ec17d87410479159638688548abf189c2b2857b0abd185630889da8bdb2adc07987470ce615d424545c79606177c54945ab953a156466b8cd9094e329c38345a3987a3142257ccd7095d155e2ab85fa8b03333c4688cd0875f308c1d74421896622fc66384a719b61bfc21044b1862212c2110c8b30c6e08822bec8b3060e20e22b6c013001e24ca0a0c141026e22420b5c17d0026282a09fc13f02d6258a28fc6ad0ef5114e364845287d70fac22944d98d921b2a226c3eb0d950d5e1ab844c88870d5c22144d594a61b5a25bca53185111e65298c2687eb0fd452b4085810a295a21fcb51087d11965738a54886f10dc45b437586ea15b222fc16f141911763a48a6888b728244564449939e22da207c1370c650ff60b7890087f712ec30a43f7804a1f0425b43a9878a0ea2137c479116d07d613781f487d31904470426584ca116a1afc35f11690f3e489866b15590f2e3d883fc8783246422d43af98a2) (q (ReplayFast.packedGroup 6 0x22b41d4807d064a04a60188155024901f603c807d0251139642687e510ad0f9e44b8649101d0ad6044809100d222d444b873b116222bc45b83e7036206bc0d58505034e16842a886a10d36232c3dd889701a201dc29b849d0922050c26e8477064e0ea42dd833909ca1e2c4568037006a1e5c2f8851b09920ad44f748cb8c92203a464c8b101a219240c68437109922fe068849d10b611dc403468f8d1e22ba39dc069116a21fc44b88bf0b6e16e4246873a917f225c30a48bb8eaa225c4a048a78d56113a347c3e302850f9e45b83e7115e01a445a81af0356225c355861f10ca203c2bd86450d1e1902261c8f90c790f9e034857111690f6652188a4826f130c09b416187ce0d6a0aec15d136a23040b083d88f2b187c3ca485b893a20940a147e196060bca02ac8af10be01543a64795912e024c04a8069116a203c3a988b68e471d4c02486488c6326d44ad4069812a01a40498783116d0ffe21b83fe8ba707140cb45cb904a256227fc8ad078613fa2d3ca170ba615d227fc8ad0c0a1d8c23780310f250d561aa88ae879f147c458435582aa1e4c01384dc8177105c23640b7887e0f3a05ac7e1095901a630f81af036202ec3558069116607f444b899d0072024c04a8505115e02d40d785a7073e22b400080b7113102d642d88b1016a187445b40b591660bec0fe80b5019623c42da80bf0992292203dc41d082e05aa034c8af035e06c405d88b303fa225c4ce8039012602540348631116607f435584bb016e22b428f8723116201ec1b48355019501a630e88b680c301a4030885e80cb01fc032885e85bf00d42e58122828f22bc0aa8146816f02dc24f88b683f707f42d941ed916609b40fd41378a861e5416f40bb817606bc09b80b703da22da09bc4ff026e22620f6c49f115d04de14181ed116d02ee4568505098e06bc0d888af0356025409b88ad0a3e02ec45341379132000428f898d0c3e160c09b83b1116d229e06588b0876323cc19182cd076113fe0498095036206bc30f88bb137a225c27f8321114e185445848bb912e16e42db88f310ce213a453c0cb115d13fe06d88b6818322c406884fe816b02d406046f3898e1bca452cac9115e28bc2a58a3a884326144b7846108411a7634e88b08afb15f40924829905222da448ca2d156d1cf65f28ab70e7a2fca233c19f08cd1d9e3b1895a820322bc45b80d107ae1b9403681010ecd223e21a890e911b22cc60d84cb06f10eae3dd83aa88db10a42364887916e22bc1078474910701cc202487393161d3c3a889c90c420ca42c144678bbe15d44588003142e0c9212ec7c908ce0974193485f915e052c46f814c90bb1834515815a90b718a44b244e9875a10320b6c8ad01d605b209cc4e9000604e242cc31502cd215643384c70c8504b604c810f025a2302420c209059e0b0a41cc1c5018e0c92340c8ad116a15cc40c87ff07f21a02415cb0311622c5c2ef8a38903b09c4427480f90ca05aa33fc821104e19fa406c3bd0ee11ffe45a857310320a6a3f2c41d10c621d413c88b28fb3007c47647d5836627940e8888711611cf655b85ed0e7a2fc23e9c96f0996313222ec70d08b91ee63a58a888b93034c06885c887ef12741fb872a8f3322bc1eb88ca8f2f00d4290412786260d6a05ec8ad017a0544093478591e6264a3bdc8b703a21b040a587a70b7e220a3b8c0ef11351d661f787988eaf17f411ac1ff04691d2645981710312119c3a58600836b1adc35581b48237046c45843f587ea2b6c0428921156a2acc4838adc84eb22cc13a87588c771f5445645fb8c5217ea110c63b044118761f7861c889f18a44d2435d873e0d72222c445089d1d16222874886ef06441bb473f8ee222d2273c4e7115d185636086148cdf0ef4560417b868a05ec488416b90a625b4427400f801e05aa325c3090c9504e609c8c428ca30bec39f462f803a00640ad401f8046007c0ad4495915e03ac466448583a21b040c64475904a22dc21a847487b7208c3f343cd916e10d427742e388de0b1a090c12111590b3603b8404840715cc4e486b3137d07be42f8858838b052c3d389fa831f07bc101405999ae343c533405580b201540c7410d821a1d2c14388af19c60ef445983f10b3222da09ccc4505c20b8a086c7550eae04343c288ad07f20c8c2428456821b1d2c143896d0f0a22cc17d83f105ea0434317889711660cdc44c81f101260254671886510a60ae43bd410d8e9622cc671828707e222bc3ab8755021a0fe445683bd0b3222da086c74b1166338c14383f1092a22c4457875512da1e1409c866f139221942b5810d02ee214c3f981c50d6622b41de8599116d07162eb829b115e1d1425c83bd0b3222da086c65101a615ac43288b319c60fc419b889903e222bc0e5810505f606ec35b82cd0e8a1324452829f021a04b43cb83bd038a22bc11a811302960f341ed80de8f2f22b440c87710f2e12e2267c551064e133c29e466f915e1d2c1438ce3076e22cc33783f08f0b338c3a588b3050e22d41db83f1115e166445b466f99c6166445b46078c3e21944294599820a0d0444d457b90ca1e020a3c03f028d158645781d30b3112563c2849488af22b43598456892b22bc3a588b3050e1ee424687570eaa22dc4b687d90fca338c1a083d703ae1254303857b0ac20ef445646078f82338c1eb809109ae) (ReplayFast.packedGroup 6 0x30bc0348ca7116a141404a87231a1e03745ee85bb03c222dc45888af080a0124012850518b209020f0c8ad156a05643f08bc918b224545ee8be90d9a2f442cb84d517ca225c67188af116e1014458806d01a210d40618cbd185e063c412836d100e333c2dc888d027e0782120c89719c610f43468085001618cc58886bf11fe10fc22988b7115e17a42a58a43159216ec386870f115a2ad40ac87e11792078625088b7115e1014458806d01a210d40618cbd12262f445f585970d9a13545f2818f06da333c44682510761063e65e81c50f4e02bc4ea8aae81bb22bc45b821107c622ac2ee80dd038900964ca802508ed027e15a88b7011228bc21e868d010a18cc58880911486229458685cf00f20d0428f8ab5159222bc45681591552023421f8bc91226002c35f845300d222d40858897012a024c3a98d0f19c61b042a58cbd185e329c0d881ab0a0a316404f818f00ee134c1358bd117d6165c36684d5058e0c441f18147135e0dbc2cd8a631832118a0c7c51f115a225c68786c1113a22bc0f28535119e12740f084dd02a20554531872117ba14243898be917e62ffc26a86d9124a0a544a5898518a230ec30a8a3508f216dc14b409f80d222d415a8079116e02441a0809501261d4c62c810b112e18a404f8211062226bc45988630fbe156c09f818f10f221f42fd82bf0d5e1e74120409f8a0a06c403488b5194e0ad403c88b7197a02245178091068202540498753087a18cc52188a5161a147c55a8ac9115e22b40ac8aa9011a1a34042800b16221afc2e7843f08a62f24489810b112e343c67186c1113a152c3148c2f034e2f742848009016e1e74467809f17d2147c44b8d0f0a9618a4269826b17a222342cb8be50ab604fc26a888110f2113c5f88bf30d4e1abc3a0409f934e151c2a481ef10a612642f186af0796027a168c6c10c52267c29c854903de12644294141915e0f8c0a3859b08de26644cd838100ee0502163c89d17ba02dc2968be5119e157c40a429791e6306a135c8af115a056455a8ac90bbe164c51b8669162e19b2120c0770781061e30f82d0816f060c0c3409f877e10fc48985df160622cc26588ad02b22ad460d8437185e02dc4468b1705e61964521864500ea027c05f87670589082e036874c83ef1a844034197903212b203cc079115d048e45687970cde048a0c7c8e513b902de58183bf016d0506327868e821709b41418287031e22ca03cc09500d222d40d881af0282218c03c828307de0a1c0c780ca80f301e40a08069116a06bc15a8863021622b418881b1034e0bd417c82ff032e01a445a8079056a0504188889710c618a445b821107c6277412082c913be054c27641979162032c44c812104b2082c1178231058e04943a682dd13be10cc4da418f912e1f7a065c8b1019602fc355861f098e18fa0a9c0dd0ce1050603c8311116609b44bd40c5818a054442f410b80f217d41e7407980d222d40d781ab0126225c03c85bb0a3e0ea403480791132225c45a851f11621b942dd407980d222d428281af0122225c0d881ab115a042c03c8825104225a4413885b116e1ccc0a988b7116a187c43289dd0dae1dec0a085be82a722644438829116223940a989dc80f3042c45681af036201e4314818f029a0cdc2fc86ab0a5a12ec05c418f812201e43608505035e01a431488b70216225c0d881ab0e561cd424e814307ae201c0a08899023e00044598837073d054e0f787d0829b1c3404886c10012141444e8629116e01a445a8897012a0ad444c83ef101a2b2c08f820f03fe22cc43189dd100a053424888bd08821fd430a414d9166218c3608897133e1f4429a860b0a92134c2278ac50a26143447d87ab0ad1050645a85f9017e15ec43282970439047e049809507ce226203cc8b7021622b403488b50a0a06bc0448897036206ac0d388b100f2101421a80770dae01f439588bf07ca127435185b7078a05343a6801d09ea047a090c09511320fbc0c7411f8a5a1cac09f89b8803b0014011801d116609b417d81f713de16d4264841d0d56089c31f8551017e1e5c0904079916201b40c68437085a181a018c197116222b444b874d12b601e41928031024a19bc350814d093a08643c38777031901f6386870f094206ac0d78197112e06c428281a70b7e047c140876b0eca22cc0e283b10b6e01f208fc70d0e1e12840d78069116a226419b849f0a5a02fc3558865097618fa085c069116a225c0448a2f087a1a3404280910c662c4413d8b0d0b9e22b400586bf012602545ee82b5036206bc0d58505034e22dc65e80d1018e033447e88b1162e253c44c83ef0c521b04590843f0002083c229861d101a0f9c0ff8ce31166306443189dd024e20145e48509096a042c51f87ed0871042e517843d0d1a02143198b1104f62c342e7894f087e244c62c88b1112e22b461788b512b6055c0aa815314c61bd4185882b04d6343c206810b1182047c0908251006a1aac263835d0bf6050221cc7eb04390f9e0f8861c875322c445b84350a5e0402029c8b101a21e9c320864900a620e215ac61f01221eec03488b5112e1cec45888af116e03443ca81b1035e06ac0d382b5000a0ea403488b50e7622bc45b81af03561d2c14388b307ce0bec15d82f48753232403b84e50872014c0e283d70b7622b403e874d0d42137424e849a80fb))))) (q (q (q (ReplayFast.packedGroup 6 0x32645788b70b86140c0648052829b070c1e3835882831b343688a2d17d1049621e865e8243135c3dd8540823f0344347410b8d56131c438837681af0a2c39540ad815a035c16440dd95a22b0a069c501098a0c8a065c177011d02de6178c1b184630f41c8844b11c224144a586fb049502ae1968976813f331c051408d916e0f8c2b6405b8b5e016a032cb251675016e44885ec809f024445b805b06fa0ad400487c106f6013c1b68ccf125e338c4128089145e10f434680850016152c521863316221afc04f8cbd185e01a465388b5012a1d4c6878197112e2f244568ab504f62c342e784d9115e2b240ac83e315522f74046843f18b2244c5f486cd00ca0a1c51a406593be28045ff84d511022f945e88b0305e5016e45b8069116a02540498753112e016c21b860680b70ad445b8089145e10f434680850c662c44004834100d222d404980950ea6225c2dd827b161a173c55a88ad1a1e338c62c800b0d7e32f43e08c2f194e06c40d781ab034e0194055838306e2082444c8ccf066e016c4578ac90b3618ec0ac85bf1552042c314808d087e2194229884f0c2a16e447988b305a60b14036882b122a2f244464065835606c415a80090f82024c45b8341012a01a445a88970b7622b40d388af00ca1e9c0aa80d100ba1374458889907de243c013862900020bd403b8125078a16341cf84f505f622ca032c2b5116e0224517843d0d1a0214005863316221afc004834100d222d404980950ea6225c2dd827b161a173c55a8ac9115a22bc0ac8aa9011a10fc22981ab0362343c62c87bf0f6e24f43e081af0a0a01941438a3480cb22dc45a88970b7622b42cd88af0a96290c65e8ca7057e0b244ef86f500ee11bc4ea83250bba22cc032800501a6034429f84871162151c2a887a10c52091c11285e30add027e15a88b7011228bc65e8009185e01a465388b5036206bc0d5850502e20ce462c8095012602441a087531486343c44b88a5013e10f43198b0d159222bc44b88b7104a0f8c1bf837b032e2f744568ab5127a0564554808d016e1a843608241100d027e04f807d087a1a34042818b03121554521863316222c342e78ac9115e002c35f854306721f042dd893d0f6e1efc4568ab502b22aa4046843f08a6019452f82cd0a7d019645785bb115a056455a8ac919c630bc35086bb0d82163447d88b10186157446680d10fc207145e48155122a0de41048065183102de2a18a5f10d614fa04fcccf0daa0dcc3d3407d915e008c2cd80c7115a147c2e940798c1e2172032c26d05c500c60b880b6801301e410988af001222dc1a08031077a1dc2018c8b706821124458851f1159002603c809f04fe00c403e88b7001202440188079013e09fc44b8069116a22bc0d881ab019622dc0d7851f115a18a403c827f112e209403288070bfe047c1cf849f042e02e2065c0cb0d8218a445784d30432269c24e87190e4a151c2a481431016178c2e440cb873e185203ec8b30d5617ea018c505035e0ad445b80890012027c143807904fe024444b8069116a22bc10981b10356069c4588193086a03441c385bb08ea01f440383e50d4616dc2dc839f078a23cc00e8030813f14140d788b70112002444b8069116a22bc03c8213036206ac0d3879b013e002403c8213115e22dc44b879b012602540658897104a019440380dd0c52024403c8069116a1414376857b0b7903761fd839e81970e1c066832100020fec1cf8614813f22c420280d100da0e1c2dd8475115a01f440383e50d421a8c1e28787093a13743a68121003a218c0654065904a1414048851f115a1b0403c8719029a14d419b89c0809322bc18883e300ca051c37a400995920fd400582b5116e0224517843d0c662c4435f88af00f230bc0348ca7116a06c40d781ab0a0a225c5e480491792225c6718ac907ea002c15a88b7011228bc21e863316221afc65e88af00f230bc0348ca7116a141404a809301221d4c52183d91a1e152c28f86c1161a22b455a85cf02b21364554808d087e244c004871b0e221c6462c8bdd0a122fcc29a8be917fe134c13584d517a20b1a004cbc915920fd415a88b7011228bc21e86331622225c04883d9161a173c28f8ab5115e22b40ac8aa9011a024c04a8753197a01e40348ca7116a06c40d580dd087e244c56483f5001610f43198b110d7e136428f88ad0d8218a444b850502822f7428480090f3a2fa404f88970f3a1b0400487150e2e202c40b82d0813f2fcc5ff84d5031e027c39287d105a207bc357884f04fe113a0c7cbf30a0a1b0444e851f115a050405b88cf112e1e740048bdd0a96343c5218ce3185e202c40b8c5911022f945e8826b078221e42c940dd91661f7c3a786ab0bf501264588b190bd223fc06184051486136403b80490a962294508843f122602543a98d0f0b7622b455a81590fc22f445f585970d9a135406e8bdd17ca063c62c8240831f01b4687807719c632f40f08897116e22bc0688d0f086a338c3508807104a31640c741e18f0e079429d87170a862fcc4678c5911010376394871b0e4e07dc29a409f89a61c9429a407980d222d403c8897013e101c1438a34813f06ac0d88079116e027c45888af035e0ad42028049004a225c0448a2f087a1a34042800b0c662c4435f88ff163217a452188a5142210fc229854b00da034421a80c31592) (q (ReplayFast.packedGroup 6 0xa1408180ff0122074c13688b3050e06cc0b788670d09022e1f18211008e0c740458254820709b44598283050e1a0a045c0cd0502022c1f78103045a124a117c22f08ca2b2409242f38122074c0d942e39606280c12d85df16322a9209cc96f0272313216fca430a96198a0b3c31102cd0b7655287d704810b5e04288fe85a3049455242cd898e21c437b40f981f222da0bdc0b902f50b1e5e4813d058223b45f2801f142e2f445558636839307242328ac9047908661188aab04322aca09bc6b9026d04ee00580850d7e23fc09d401d8042007205bc0b71165030606088b6808704c402142c1980211e214bcc01096d0a5660084d485272ffc25b4141922a050213dc91517d509de489814084d72ce421f425b96722a1a12cc3f5162102160428b1080170214005424784b6199a120c25b0cd508c612d8b0c845f10f4332422b887a1a320e4c1c90cc9032606488b0802b00541f3405380a622ba110c4450fc10406039810083df20e445741e18e9e17ea0edc6390441073e4ab81e080c3018445741af86aa22b20d5c04507ed067622282f28327091c458417f848222da074c0bf05bd02ee13880ba816303a405841698ea207ba0a6c305029905960c1819c82c7225c51a41378d7e04da09dcad307d504de0c983ea82231c3c088413183921a32095c8970b75044624b840e81f303444d8406591622c5c2ef806481af067c317860f0b4d027e33e8136812f1234475405782d2058c0b282d88093212c42387510e9e01241cf805711e6140404b81d10d4a06ac0e8835d0a02035a04bc05711e60ca4024874f0ea20e7c45b884b108e22bc04b809f0105025e12c88af01d6015c024874f0ea214b41cf884b108e025c04f88b1019206bc41285c681af125c28781190c5614e204fc6c113b5025e0bb86151161020e204869d0ea5015e0248057116e0cb412888b480af01243a78751073e09644238057078a0ef42c64057915e096407580490e9e1d441cf884704b222dc041831306161f0402b884b013e0f4404b81d10d8222c40ed81770d360024061812d0a29025e04b86151161027e3e088b70852027c06881cb012e0e3c360817700a5027e30a88b0812f072c35280eb0d6e05dc00481bc810701243a5826b04b20a1c19b88b708520bac45b80eb034e2b2c44c8009015a201410781e50dea08c440d405789f201263a587a300ae338c12c88af01d6012419b826b109630bc4b58287098e22dc2148083012e024c04a88990ea6036c1078acb100a22d40ff856b14ea228c0c484510d6e0f141d387eb019602b437a8551116229043e08ad881072ad449080850106044458887a3143e09ec58685cf00161afc5a18ad308a60efc5438915028232f445b84c701d6316424787ef09620bac24982f7116213445ee830b06260bfc60c8bd30b1e12d41258597096e308c61d8c370dce1c744c284610df2035c118822b045e2f245f883650ce605440b48675189a1a444b7809e81af22dc26380eb066e035c35b81b50f6605fc204861d005a145c098813b06ca1e4c09583a10792288a04fc7050966027a06bca750c7e22d405f83c30f9a0d7a02bc259009222bc4258057077a1dc445b4057866e0d1c44c80f90666102445a81b514e9012645b828712d6212c12c826b11e622bc07584290652287c024832d0786036c1d684e9098e221420980b111320bac53881b506160c4c31f847f136a00d42bb4049850e1d2c4b5884710960964135804900ae152c5e48ca718b230bc56488af02b22ad43d18b1711622d0c50f85850266020c32f84e3129e2a1c5e985af02f224840428b11164a276421f89150b2e12dc61d871d130a252c00586bf08a6050426a86e7124a22d45178a430852338c58187810bbe111c1f4896f1962332437f8cbd0e8e028c6678cd1074e111c62c8c2f11da24d41dc870517ba1a441498c1881630334323405784b222dc19e83bd0ee222ba024c8f304b2212c4b580b102ee23cc194825910961d2c4b587510e9e0a1c13b857f092e14b445780eb011e123c35b809310aa131c31f80bf00ae22bc07581cb0652012445b4057916e1d4c0bd8899110e16ac0e780570a360c0c3d081e501ae1cba145c4c7126102c60bb8329115e023c3f386b701260d24263863f017e02c43728898809322bc216821107c61d4c024839284ef05dc39c88ae84d726343a8874f11e60ca42c1425984b2263445642598ea21d3c47983290b0622b20afc59502bd092e5ee8be502f1076e141897682c3076c18f816082bf155c0af4247915e072c0bb8105035d09062148552844b333c66887eb128601e4456821982b222ba0bcc179156d085e21b842910a1004e4c68784801b004c006827707e103ce55b80f3145a19ca106c3df06b507de45b820d138d07be3168a6083cb1f0417a41e19046033c19041b18a8e1ac437941af915e22c445b83d7019106760c888f8814f1acc2c440a580d60b5c05282c1014e10944604197886e21fc34f41938e3e2b4a0c7c5490f6e14f2094c0ff13c9013e02788b680c322b40308526818b031445740ad825222b203ec19d10a9013e44b807d009e22bc0568385019a2262056c069116a10dc214860680fb0ad403488b5001206c40d781ab0502013c12c88af0bea01f445884370852164a03ec3e304221f044ef80ad00fa19c20c4c9171169) (ReplayFast.packedGroup 6 0xccc427403184fa207200ec8b10a3e0072017c8b51952338c07b401d821622cc2658c1b1162177c58b8ab51242002c36188ad02b22f7444b8ce3185e152c5648133010a01940188d0f003a07045178b03024a2c2c1488aa50c4e0d34229814106fa12d461d86d918a200bc459826d154500be521897302da238462c8420803b00c444b861f11621b044ed85b90b6e13e408588b305f622dc0288067003a22d443281630b2600bc3e0899f01a614e4144826704fe152439985e308821e941658a6c805f042c459826d05f60bd200ec8b304da187c45680eb07860074418803307fe00ba033c8b3112e187c17d88ad01d6024418a80ad116a148c0b14031956a2484099808500ca042c45988970c3e22c43608ac909f2152c2658c1b0bbe2c5c00586c3115a056465e88b717ba338c617814d0232290c52f823d15562c84313845318b200c40e081bf034e069451788db1606141c05d834d12e60c4c18588b5194e05041be816d0b1e15ec25a88e30db202dc5e48a84806322c408588ad1166225c30f86c10232316455a89210266021403285df162e002c36181591592290c11e8aab1642189c22984f914be09b417d80eb0a96132c60d8cbd17ba338c6178165116a329c43281690f8200c44678067145e236c1a6814106fa12d461d86d918a224944c286f91296331c66d85ad094a0d5c54e855919ae3314658896f11c205b4581897282d30bec17a4165915a03ac138801c81ef05041be84b501ed02b645981fd115a0f0c18a826d09fe02b430281650b65042e35588b71162014430f88970d82276c27c81e102d2113c30f889710ce06f44ee83030d562a8c12485b70a5a042c0c586e1042629b40ee4249916a01a417588550f82195424d41dd902213820dec283050e23da0c8c7510fb9062e2db824882db2f4c5f28178825b2f2454240bd84da0c5445c4051832202f449e800911660bec249401d916607f445683c304da13e4355861f003a13fc0568605113e106c25485b3064a107420c83ff0c7e014405f8313061618c205ec6ab0c3e094444b84f9127a00244ed81070b6e077424e84c711e629ac23f851d006a14942f584f5073e14b43418001031604b2033c30b062622d445982fd04da22b40a6857b14da0014033895b02da02fc05e4191927a0024180849283171aac30f889704a207744ed85b711e6219c27c893d00121f7447b839f05060eb417581bd02161b845364033916622b4019857c817b0f1414d402f915a0f0c05e802f14660d2c2774183916e08241cc85dc82cb0ffc45c4023965e05945964021804600842b1417182e2060c471401b8316064447140198032006c2b1437d97920d62183c61f06f90b96330822e854b25240ad409b813625ba150c8b31836132c50c4067916626d44f1874d00ce0b941504271916609c4183803307860a942c886ce81ab03543a64383912e16321bccccf19a2196c46787e90a990d7e1358b2083bf108c20641dd83be0774352425f84be2ada077c30b06262302052c0ef014906f645b88b5025a0a0c23680bb083a22cc0248251112e1df435586110d4a041c4598443017e2154034891d03b60c243258378825b13e430f812c8287175c47c8939097104b612888b102ee22dc21580d10396065424e8283127a27140048383037a050c1f083d105d60c2c09688750156225c04188b50a2e0d7a1c1c6ab020e225c352405b8916016a1b7c32d06dd0e0614882e286ff03cc611437d912e203a1bdc899092508b658c822c8667013c258426b84621f5c555413182620b5c1358159115a2acc118833286cb1f241b2437980120bb21bbc26b0bbe189a135caab04d50dce590835a86e31a4c2c0436f84f2105c4bb43658b160c9a18fc0bf08610956476825484d72c64590831f04d50d7e2dd88ac86b7280c06b82e2863b2c6418e88b086932f241a4435997a20d1a163cb1911622f2450782c700fe18341718bd086ab219c321434986921cf43068aa486932f245f2873d156e1f64552422d955608b219cc5af01e503e645b843501f109462998529129a002419c423384a218fc2968232868f09ec03f431d96061f0c18e4339867228844594339918a29ac2f9433396322c84458862704d6035c18fcb0315490c7617180d714050a9645981fd082e0a9214fc8b303fa105c14f43058482122c5e48a850fb2111a181c55b0092215a160ca85142e067c2b1425588ce287209cc139196108b659082e28367310c62282e1150a1eb4500406f80de22c20b0c61f0515053e082889a825f122c06b8264823b0c2417d851082072f4c2d740fb83a21b040d940e3882e13a2057c27313f902a666787e919a102961de83b2813730bc1f4408b875e01ac14a407f827a0b04035ca2d17c900de01b80270289011e35b809b091211fa015c8af020a233401589c4808323dc427816f0bd100ee45b82850502011c18e821107c6024407f803b019a0fbc12a8493045a010201dc10303a60a0414280ff04da22cc04588b5050e218c181816f0d0a0f8c1088047029e00ec03f85dc80770f8c1408285020603fc02381d3029e09b44598283011622d44318091050e21440db80a902c20f8c1088047063a0954249803b01f6038c09788c10bba02bc08e832500d6029443f88d886070a0414280ff0122074c0d9408b8606022c4d843038502))) (q (ReplayFast.packedGroup 6 0x42a1a7ccb1034e0cac0c582ef10da03921a5c0db039d016666d805883bb25c40ee433392e207744968ca7064207820eeccb1034e0cac09c81dc8147028c45b432f9792111a195ccbd0df9028e65e80a280d309b403442cb82fa335c1654253835e094a190c4a7116d0c1665488b5116e32f42538304861b31640fb4305848e22ca17ec4cb0465076660d88b3042a076212cc25911fd02be19080af146107661be84b504610696662835719ba076202cc1a500b100f60aa803c817b03ac0e9859b017900f60e9803c846330bc265823083cf32f445b88b51952129c0f342f1890207aa13ecccf04fa2752174c1830ba50b9e1fc858c85cb05bc30b8404859716c407282ee83f71b6c55b892503f5035645b828707de1a1406a41fb8df2308c0c585a303f50a962968959104a0e3c0e2429b97a2028405581f6852f07fc0fe88b50ae6219428542318db208c2137c8b7018e0e9c13741fb86ae26140fd423d831608f2051c6fd01450a4e07e8cdb0b5a1b6c4b88925196206bc66284ae85130b641a985cc84ff0b84500427d86da1e9a06ec0dd045d09c667185ac84d70f5445a4081916e034421585c3071e020212ac67b073509464ba806a83d725d4045412783d6049a09cccbd116e336c66e8ccf19a220cc66283a7027108c6492823084930b543c642478996082e36d85a30896082a11ec1d906ad08ce36d85a303ed03763eb80dc839307243eb804283c31bf40f041dd831607720fdc0fd03f508c63f8820a842b2f2413b4191832e30dc492819104171be44c2818b01fa0d5c0fdccdb03b107de492898503cf1be407e81e18316336c0eec2ef03b316b407241d7989a11520e0c70719b106be25986fa834f12cc66441a592961bea0cdcc3d18a5065e61d86dc832330ec629400b80161afa0c5cd0f0e0105f6687868881cb343c0724017886e28f200ac01700290406473810081df10cc077410b87a6042a0bdc1fb116502ce05988ae823f047c45740478612011a0b4c247026b08bc11840f186560f5c07840338d8213e4019410999b616b465884a5021204d20b3c5870c79010e0218ac282cb12d436d4163916e0d0c0fb414d874a1fac463825482672cb4597819f06e102a632d80a906a2163a095c60d0609049e10a85d4824305cc19889d282370cbc3c18823032d00ce2488545024100760be80b080132b241228265165a2cbc0118a850d26238a002c009003a22dc19588b5000a187c1a08a21131622ca002c93f115a049c44b88b3098e007445b800906821aac27c861f065622d443283d7020a1dbc4ee82870e9e0bac1858313092629ac01982ff0be6079c45880d1119a28940ab80050416046a093c009003a22dc1a08a208247219c22c40098246049c30f8009131622ca004c2fb04da079400483f0824f007445b83d7115a0ef40eb40bd8ac202f2091c01d116a22dc1eb80f0823b1224290410b885e17ba07bc3ad017503c61db81d681df076409340e98cb602a41f6837881ab03341c240d385b21c1205bc49d08ed009e1158ad105ca198c1358372803325bc00c80268167023445b88b10bea072c0bb834311161a7419040ad8c1a183c15240ab985e1c740358c3a814330bc36e86d91876132c60c835880d70a4c035829680fb2c645ee8c2f045a2a945e8873d17ca0a5c61d871c80eb0d140594069862a0bc2033cccf19a2196c4198581119e1fac3f488a105a612445368a290c2501465ee8304807b00f426e404f85060a1c396401d803a0bec13681e500120bec13682ec804f2adc470401d803a22cc0138111009e2634479404f8396187c28f812b116a22dc21a80d101421ef405086a90d0601a4263828302ee02ac2a7835505d6030c209819b01dd00be41185e8804f22cc433801d116e10d406880510c3e225c4568027116a0c0c355802f0706204c40b8067050e1d3c3a884f901d6276c55186bb0d8a013c03b818f11860c3442a4067902e204c45984c70d56225c30f88670606058c27c89db0c2a072c0bb86bb0d8a046420280770c7e063c3e788c305ce137a027c3c5090a06940b08a7501d20d72017c8b3098e1aac44b861f10ce22d418188ad003a22dc21a80d100a216dc2dc80f111e61e14141817b005e01d418a80ed0f12223c19a818a805f072c01781cb0c3e22dc1fd862300ee05dc202402f873e062c29680010dc6084c3ce89f1023a1ec43d7806700e601b4190802d009e0f141f2802f0881019e3c487c1133e12640bb8404809f22b406a82e8805f1e9c51e4027915a0f0c55a801d159222cc027806700ea290c517854b115a0564355861f01d6072c036807d03c2088403b84f50092343c4908133010a049455585cf00161afc554837708a631642638867183222dc21a80d1185e009c16d8183005e209411940278c3e1aac0e588ad137a131c433874d12b6137417481a510aa009c1a780c280fb22cc45689bd0d56007445b861f01420f343a684dd0786116c192807d01cd019e30f84f9112e1aac0e588ad01d622cc4de84c710ce22dc21a80d100ce1d3c3a881e1073e101446c81a508b221540d7834f000a060c2a888250245019e44b88b70c3e1aac0e588b310ce0c0c4c980670cb22152033c1770809013e45680eb116626f448e40338d560644227401d806600740278166806722c400e88b310ce1aac30f889703c2) (q (ReplayFast.packedGroup 6 0x316445b83bd00621664185831309261fbc17f858f00b23314658809b12e209a4542407199c6064436983e880630ef42cc82ea8033132c517822b115e2b2406e808500162d0c5e4844d14860b7c2a582190b9e2b4c13b8c2f197a22dc00c84c710ce156c427803118b226bc3af87510e9e1d745ee8a0f0072338c05e84a700e204444c6832280e322b455a83cd02b21d145e881eb02da1b6403880ab0772026c542802102e2006c2338b03065e2c6458b857b0f9219a413088e2817b2f245a18a2f045622bc56480dd010a290c16f854b0432173c5698a0f10ce002c2268277185e32f445b88b5194e25544568ab5079a05643a28bd103d605b436c82730156333c6688833043a0e9c476837880730f5c43780f107e22554049834101ea22b200cc4cb185e28bc11588af15920374042800b16862f242268a4305be152c10c85cf15a609dc60d84b50db232f445b8179099630bc517822b115e2b2406e808500162d0c5e4844d14860b7c2a582190b9e2b4c13b8c1b096a1b6465e88b700722acc00c84a701e2338c05e8ca9160605a40df4179915a2ad41e681590e8a0d645e883bf0b5e05e461181a108c2062c25380f119c6078462c89f883172f245a18a2f045622bc56480dd010a290c16f854b0432173c5698c1b156a22b40ac874506b20efc2658c2f0016113413b84b50db20f345e885af02f2308c0d08461186e09b465e88b7116a329c43280fd13ba0cac0c588af115a09b445b83bd0b320fc20c5cce3034a062c0eb83570d2203942d68cdb199e334441983a7128623b45428bdd04220f8c18886ef0ce106fe62c81be817b338c14b86b305f6306c2a58a43168630bc5178865073e15cc16782d318b226bc0ad8bdd0e8a0d645e883bf17ca0ee44fc873d156e236c500861b16310066559829705f6132c6178a2f045622bc56480dd010a002c5a18bc9089a290c16f854b0432173c5698277183612d436c8cbd116e22d46538865073e1ffc4ee82cf05a601e43a2835917a20efc62c89af17ba2f9400c826d116e0fc41c1834115960aa430c89468033338c118821d0032275201cca2f045622bc56480dd010a002c5a18bc9089a290c16f854b0432173c5698277183612d465e88b702b2099c25380f119c60fb445b88af04ce0f0c078829705f620641cf82d30b1a169405e83e50a5a00e43288383066a14ac3c18868817b26bc45788b701e202f21f6cca916060a44171835918b208c213ac8af0bc203e455b88b1162e16bc2ef83b70915099e35988b510ca1db43ff895504ce1ba426d875b04ea12ec2cf439f90ca00c41514367873e0b8a139cb43145e08ac4578ac901ba02144568159156a049455585cf15a6290c1e6854b0e8a31642408bd302da06420dfc1d906b60a9a038cb43145e08ac4578ac901ba021445b8b030e3e2b4c0ac8ab5024a2c2c14882e3090222d41e180eb094e32a465e826d01e2036c67183ed01da0c5401e8a0706ce01c413982cf09fe1cdc0e181bf07c20f4452e43ed879a2f4c0b68c5903210fa65a18a2f045622bc56480dd010a2ad40928aab0b9e2b4c6178a43079a1d145e9816d090202ac6118a8b043902f645b81fd168628bc11588af15920374042800b02b221944ee80bd05be2aac2e78ad307d6085467182fb09961db41438bdd185e32f443982a318b2306c3b184b5092a1b644588b17054e177c1be83bf043a27e40b6848b16060eda1f3c9f907a90f7e27d834c87b3130447a42d1915e2b241684109916a32a4253810887ab2614230834f07320ee21e9cc3713aa0b844b843cf903e02dc45b43cd915a22bc0ac8ac90a96290c55a8b43145e2c0c0af42cb899a0ea20d7c1af05950f260358350832330bc0c843c7863222ba1e0c1c7028d0efe61784cb0fe10ede56488af0a960b6215fc435030a0afa168c15905a10a8661782a0812f225c30a85b70b72025a190c9f9043b26141dc84610642329c0d241a798460eda033cccf19a220cc03387eb0f7e08720d2ccb1034e0cac0c58cbd034908f60aa81f9124a261407e86fd027208f21dbcc37130a25c41db43b9930a0ede23081e1925a0782182c311138507d655d80eb13ca07d444c420b997a32a418285d904150ece35985730c7d09ce139841e83f720d409e81fa8087010c5558b4305c61d141cf8ab2876322dc10883e30bb90e7e0ac839e875f072c06143a98982150c3e343a184f6022a056c0ad0b090e463e286b7036a0e440dd439f96060a4201ec0eb0079068661784cb0341077e20881de873713ec27c87e687330c8465342dd8dd61f4a0fcc4cb0b45055626586da829322bc0aa803f0291066e61b819b08fa07e216cca2f14860b7c16e4243913204a211bc243046d09a613482d886e72f4c0b68372872722cc0bd82af07050e460e88564869b151456c4241956628bc2a58169115a280c1a68b430482147c58c438f916203440e5842b06c10e1e04a889908d61da2022c0eb008a025428b438385f62a521bcca85013507e607e8cdb0e8607e218cc03b06310dde53f8326832301ac118870b03210a2614487f085bf28bc16f437384a20d421b8c093012a0d2a1b6cbdd15a6283c1be813d1406008c476435d865e1a421aacc2f184630dc4b8874305c20b6c348815b065d0d4e476870286a330bc055819703ed09fe6178bdd0e0a09fc1dc410b8626) (ReplayFast.packedGroup 6 0x173c56983eb042a00e400c89af168628bc11588af15920374042800b05f601a452182df0a9608642e78ad307d60854432801f19c62f74136802318b2224c6178cbd116e177c30b82cd115a2ad41e6815901d61d140b68bd3090202ac035808b032e0f5404d8b03065e2c5c02788b7086a09b417d88af197a05d40b9818505da025444c834b015e00546538763061a13cc24a404f93ca023c1c881f509f61adc6538855061a19340334039963200944568ab5079a05643a2816d17a62c0c24080ab00d6022c0cb83d501362f2400440259162072c45b80d1086a131c43286b30ae620640888025031a18fc03986210c4a272429687e311ae000409f839d0486084c19884ec804b05bc2ce4023803231644328b43145e08ac4578ac901ba02140058c2f197a22dc4598c1b09960bec4d7806917ba290c16f854b0432173c56983eb042a12d436c801f19c6009421a80d1039600e402786b30222008c30b801910ca22cc00f8ce3004a00e42658c2f183626bc5a18a2f045622bc56480dd010a002c17d806914860b7c2a582190b9e2b4c1f58215096a1b645ee826d18b232f445b86b3052e15cc15182cf05a6056c021837d077e0f544fc816d0c3616041868ca703ea2acc581815e80472c640c6802700e60df41df83d513f205b402a86210c4a21144e4852d00021b8409484fb16060b642458b2f004615d431a85510239015645b88af03960344459829705f609b415182ab05e9013e45984cb185e306c4d78b43145e08ac4578ac901ba021400582fb00d2290c16f854b0432173c56983eb042a12d436c8bdd18b222b455a83cd02b21d140b68bd3090202ac1f34039915e072c45984cb185e306c4d78b43145e08ac56480dd010a002c17d806914860b7c2a582190b9e2b4c1f58215096a1b645ee826d18b222dc0b7817316060bb41c181ad012a22640f8801501b6083c653892500720ab40c2818105462c6459688ad156a0f340ac832f033a05b45e98c250136120405581a1069d00e645788b701a210d41368cbd10820b0c169815b07020df41df827d0619009600c88651166007c67184cb185e306c4d78b43145e08ac4578ac901ba021400582fb00d2290c16f854b0432173c56983eb042a12d436c8bdd18b232f44588b17054e177c1be83bf07aa27e40b6848b16060eda00fc26d115e22dc1eb810510de1fcc510880300720d0444c8599070603341da83bb0f3e0c2c189838d07461f2c0ae81c7029500665a18a2f045622bc56480dd010a002c65e88b71792113400c816f0c2e22c458c82590bd22b4c52182df04ee152c10c8b21004a338c0388a2f045622bc56480dd010a002c5a18bc9089a006430b825915a609dc02d8c19096a05bc45888b7086a072c068818d0082338c00f85e90a96290c58c86250c4230bc65e852d18b2013c1e688ad156a0564075822116062f44050827b0b5e03cc0558c23043a30dc04d89710012310c16d805517b901c645a8ca9094e03e45ee8a0f18b22c0c16c825b17a207ac39e8190804b22c445b8435115e072c068818d00e60414080802513c9016e00c816f0c42189430b801f116222dc21a88af039603440c6804118b2132c67185e90a9628bc1158ac901ba02140058b431792113412c8ad304ee290c58c8c2f197a14b44d78bdd141e013c4568ab5079a0564110816d16062f440f580ab00121b6404d821c809f15cc3638819009e1a5a00fc0190c2e2c6445b816f115e17a45218a2f04562b2406e82df0a960864590808500162d0c5e4844d04b22b4c13b88b1197a22cc60d84b500e2338c02d88b51952129c07c8c59046207641b6801f05c501c645888b7086a22bc0e580d1031a01cc0828101004a279202dc8b3099630bc517822b115e2b2406e808500162d0c5e4844d0032185c12c8ad304ee306c25a86d9116e05bc2f4854b116210d40e580d1031a290c58c86250c4232f40208ce300b6329c07c852d18b2013c40c88ad156a0564110826517a20d6412583bf0641016e00c816f0c2e22c445b8435115e072c068818d0082338c45984cb185e28bc1158ac901ba02140058b431792113412c8ad304ee306c25a86d9163217a452182df0a9608645908cbd16060b6412d8bd106b20efc62c8231043a333c66889f90fd60e94233805a809f22bc45881cb116e10d4068836107ca2024174404180e622bc0e588b7020a040401287e6803322bc00c88b7009e219c0208287154501660a8837501cd00be01788b0809f22cc00c82fb00d10066517822b115e2b2406e808500162d0c5e4844d14860b7c2a582190b9e2b4c13b8019183212d44598c2f197a22dc02784a701e2338c03880191166044402c4071915a2ad41e681590e8a2f44050827b0b5e03cc0558c23186e01c405588b701e2338c07c88b1062222dc1f18211094e219c65e89dd037a316437789b10772031c4b882db0ce101c65ee8c5907720fa40d9809a80b3219c427898d11e5013e517822b115e2b2406e808500162d0c5e4844d14860b7c2a582190b9e2b4c13b8019183212d44598867185e32f445b88b5194e1db4027887313ba31644568ab5079a05643a28bd1014209ec2d7892501e602ac6118985186e016445780eb18b232f445b83e3062222ac37782f501c20bfc0188ce30322333c668857913aa0e8c1e0405997ba01c465e80fd01d6)))) (q (q (ReplayFast.packedGroup 6 0x2f4414d8be5156e05c400d89a8808722c458c802716062f440f58349053501064568ab5079a0564581803102822f4c13d808b008222bc45b8019116a03c46718c59094e32a45a18ac9197a28bc2f080f9135e22c458b8c190bbe01fc0038ab706a101065ee837280472d0c517822b115e2b2406e80850016290c16f854b0432173c56983eb003e2f2413b8867098e22dc00c88b501e2338c62c84a7195232f40ac80eb00462d0c517822b115e2b2406e80850016290c16f854b0432173c56983eb04ee22dc00c88b501e2338c62c84a7195232f407c89af054e30645e88359096a2c0c13d827506a1008e5ee8a0f006207ac05081f700462c0c03e4023941e22dc45a84a7195232f414d8bd117ca2adc1e1816f004623a44764031915e2b24021402382de016200fc8af116e006445a80f119c631642538ca9168628bc1158ac901ba02146178cbd1166306c26582fb160601a4585871f026e290c16f8ad3003e085425a86d903ee0efc1be82a7070207d445680d70481007e45984cb183622dc2538b43185e32f462c80f101b60bec136821519c612d436c81f7077e0df44c382a6803322bc45b8023006222c421a80d10396011c0c680730032036c07f8243019e009445640198046131c432805d194e011c01888b1115e22dc0688435039606340208ce3159217a416f8361075e2d0c517822b01ba0964569813b003e3064011801918b221946178cbd02b203ac494808f037208b435b84fb028212d402a83cd17a609ec03f819700ae22bc45b80d1086a0f8c18d80c510be095c0e2804f0226045406c823e80af2f74125805680bb22b4359857310321a5c31f89c900b716a44bc405792ba015a02ac4c70ae61ffc53f84c2808f2d0c4578a2f04562b2406e803104b22b4c45881cb02762c6400f8c19004631646178cbd116e05bc0b98b0313162c2c4568ab50a962c840ac80eb024a0b8c0a084b5008e2f741be8481032e017452183cd00aa2f4c1258ca7015603c467183d501362f24004405598b2007c60c8b43115e28bc1158ac901ba00c412c8ad3027605bc01188b1131622b40ac8ab5024a2c645818b0b16420b8c0a084b5185e072c0b980eb008e0df40cb892517ba120445b854b197a290c1e68bd3049602ac6118985186e03f402b832b19c60f5c1de805501de1e642cc847b09d6055c02d405d81da2b3202dc9a10925011e45788b701a210d4108811f076203143564031803e306401184c718b221945a18a2f045622bc56480dd010a002c6178cbd116e177c30b82cd115a2ad40ac80eb024a2aac2e78ad307d6011c1798a43079a2aa42a58a0302822f4c25a827b00fe065c0188ca7094e03c406d83c30162338c44c89e5036a2c5c581857b00b2179c003893511c62adc3f881a68063007c60c8b43145e08ac4578ac901ba021400c8023059a2ad409288ad02b22aac2e78ad300160fac2ef80eb008e0bcc5548a03028212d461783cd17a609ec03f81971252185c62c8cbd124a01c46178c1917a609ec03f8197115e03ac62c8865197a22dc2f083e3062201140188ce300b6017c06a83ef00ba2f240a485af156e0182038cbdd02da02ac6118985186e03f4195805719c622bc07582f30a96290c581805480af0dcc419805680c302ac611829b07a60f5202fc2f5009e0baa02dc1d5085e0832027c895112630bc65e88b705f20bfc184858f03620a241864047968628bc11588af15920374042800b116e008c00f82cd156a049445681591556173c56983eb01d6185c2ef8c19098e31644328c2f197a016c65380f10786338c581857b00b20a4449a8a03028212d436c8061116e2c0c45688af04220f8c18883c7008a011c02f80cd071603544d882f505d610bc027406197ba0df43f883d512e230dc611816d079a122c55180ed154a0a141a58b1680b72d0c517822b115e2b2406e8085001622dc00c8023003e0b3455a8125115a056455585cf15a60fac07586170bbe306462c88951126219465e805b03a62a8c18a8091078e03b40db87b316060a1c14087ef17ba08543ac86cb0386215410b84b500be2c5c15386790ffa2a9424080a909160dcc67183bd0ee1016e5a18a2f045622bc56480dd010a002c011801f059a2ad409288ad02b22aac2e78ad307d6185c2ef8c1918b230bc65e8a43079a2aa42a58a0302822f4c25a827b00fe065c492805b003e306445788b700460b3445685df0c2e21941f18311008a2c0c023805f019a03541c282f505d610bc212804e80b72f740b680ab1846261461b80fd06562c0c2bd805700aa338a02bcbd302da02ac1b983d5199e33444b888c71269015645780eb18b222dc51783bd0b321fbc24982f905fe015445788b707ae30bc6118c3716862b2465e858f19b605f417780e50b62335c6628cb112e20d5402b8495162d01560ea810a809f0be417f81a90d0d011e45b88af115a00c4671804506220f8c10885e1168628bc1158ac901ba021455a812502b22aac2e78ad300160fac5548a03028212d461783cd17a609ec03f81970a96290c0758c59197a0c141f781a903460afc0a38061162e298c00387f1156e20fc1ea4031808a0c441de821b00620a144ca4039892629ac023821e803f008c00c8c5910ca2d0c517822b115e2b2406e8085001630bc65e82fb135e007c0348bdd19c6290c16f854b0432) (q (ReplayFast.packedGroup 6 0x640aa8cbd0c2e1acc1ec857b11c621944548c59021a0f5416e8bc9150901be45a8ca9094e0c3402ac0f119c500c602a8031116a22c407c88ae807b131c431874b02de208c3ed8a75005a15fc01e8779027d017e456881908ae1acc417848908d100c60188319115d00c602a88b1115e03e4018805f00c322b440c8863098e0164359857304d6013e4e4863e8063015458c854b145e290c0218ac905be086459088b7116222bc0e5888b07c6001c02f85d9168608ac16b8ad30276316465e80eb02b22c0c17184e7028200c467189af183212d45e48bd106b21b6c030898b02de013a030cab5079a0ce461185a3130a118419986eb048a00e40cf8ca713aa08ca018c8af0396222c3648031067e0f6a02fc9af11650036049800c80ab001c4bf805480bb117453e4055935e22ca018c3bd06820f7200fc01f000e25fc01888ad11621d2c23988b700aa22d443384ab0a5a05ac21d816f115e072c06880f1031a256402dc825116e034415e892b08e900f63ab8600806300c400f800712fe22c43a588b700aa219c4b0816b087605bc45881cd116a0f0c45b88af007a0344076806f06c2046c0e7852b03e613b42788205064900c65a1801f000e25fc517822b0a96290c02182d715a6016c5ee8ac905be22bc0ac8031090204ec10a8019163222c458183b700aa22d445b80f119c612ac3a5847318b214b4253886702d605bc5e48bd10e7a01ac1058c2500122ad42e5804e80b7007c003897f00aa22d445880f9115d015600f800700aa1d2c396805908ba272202cc8ad0d66016a02ac007003e1d2c02a88b708e61cb44c0816f00b217a445740598c4a1174191852d10ee21ec2bf8497115e1eec3a58867116210ec0b781cb01a203ac02083fd031a1e7435b80770a7a063c2a388a111f60f2a02bc81905cd007e00f809110b222ca02ac87f0c2e2132027c8af039603ac24a81170375010607581cb077a02dc2cc87d4803f2d0c5178a430a96010c115804f05ae2b4c09d88b1000e306c45988b7115e2b240e582df0432010400f88ae8083005c4568ab5079a00ec5e98b03028209ec045834700820e0c1c982bb05ca01ea020c8b316322b2467188b7000e152c5218c1b168632f451788b5194e31644d7824b184608f412380410dd500e606d88b1039600e200bc8b1116e22bc06881cb086a001c25588b30222005c06d805500f605bc31082e501860d84296807312b203fc41287a7030607ba00bc8b1115e034421a88b5101e20640b7862105ca163439f8361091a14b415e836312c20f943d3801680ab22cc0bd82af0705013e60d8a2f0456290c2a58043010a001c56482df0432173c0058b4315a6114c45989af042a12d45ee8c59115e22dc30b880f116a03c467181fd094e32a426b887f04da132c17d8cbd12c201ec3b981ed13e60ea40ad8a01006212045e481fa807300e41a54047999e3344419814c808707244574041999e334411283a50fd6119c197401f9162072c45b83d71442007c1a089ed07060adc384403b82b22d0c1b340399046220a017c4c100b1001e0038005115d008e17f8982803f2884437889880332f741784007915e22dc00c88b501b6008c00382f315460a1407f40078046007c43384c7115e22dc00c88b501e2338c06d8c59094e32a45a18a2f04562b2406e8085001632f452182df0a9608642e78ad307d6001c5a18a2f045622bc56480dd010a002c52182df0a9608642e78ad307d62f2413b802f156600e45218a2f115e08ac56480dd05be152c10c8b43054e0d6c581816880732f441d08bc9168628bc11588af159203740428a4305be152c10c85cf15a600e40178ab3003e2f245a18a2f045622bc56480dd010a290c16f854b0432173c56988b7003222d40788ce318b2129c6548c2f197a03e44d788b1162e0a9c60c8bd101420d6413d81f706a21fc412f8c43188a0b842d787ad015900e65ee8a0f005e2acc45b8019116a03c46718c59094e32a465e8bd105362f9439e8ab70042006c03c8b030b29001e4568ab5079a056407580b1006222640a08bd313ca06d413d808b11622c5c2ef86171606089c2f2800711c62adc1e4402f968628bc11588af15920374042800b14860b7c2a582190b9e2b4c1f58bc904ee008c45b8019116a03c467180db18b2129c6548cbd02b203ac058803111322f444f2827b01162c5c14d8b0304ea2f741a44023915e22dc00c88b501e2338c06d8c59094e32a45a18a2f04562b2406e8085197a008c5518b03050a09b401d8b0b0e3e04dc60c8bdd15a6085425a802f116e22bc00c88b500462a8c136809103a6036c14280ff036e007c0b787b310aa219c2638227050e219c2638038805f22b455a815901da0494148834b005e0b8c58b85df09020b442458372804722bc45b8019116a03c46718c59094e32a45a18a2f04562b2406e8085001632f452182df0a9608642e78ad307d601045a18a2f045622bc56480dd010a002c52182df0a9608642e78ad307d6007c43384c7116e006445a80f119c631642538ca9197a2f2413b802300862d0c517822b115e2b2406e80850016290c16f854b0432173c56983eb179209dc45b8019116a03c46718c59094e32a465e80f9135e0a9c60c8bd1096a0d6413d8351160609d2021cbdd141e010c50786b31486177c0238b030481011e0f58a0f02de) (ReplayFast.packedGroup 6 0xd54348892d01461c14111827e807b010c5648663043200f4457404f97ba28bc1158a430a96010c0428ac90cc608642e78b4315a612041be8251183605b416683cc808f114c10a40418cb6233c44e82cb07b21af435a84a2807b0a443eb81688077219c0038049112e250201cc78f0f6a1ebc11c40319166131c36f89a8805f042445b402d8232001a015ccc504a5005e45684c708ba01641014013853213f43d4400d97ba01ca003c013001a001c459874b0d05004e0158013000e003418388b5116e22bc01586510071004e456800d112e001c18388b5116e22bc07881110026005a015c00d012e001a010c6170cf60fca006c02d195222dc01588af18b203c46718021156628bc5648125094e0034048822f115a00c45ee8b43000e32f4115802f0bb225fc58c82d702762b4c10a8b03063a00642408bc917a20d24035823318460c542838c18805f003445982fb00d100b60108059001a22b4003802d08ba013a016c8b305f601a2015c021116a003403088b305f601a2010c00d000e0244010802b142a05cc0b7802f11661d2c2638867005a1f6a017c651010d00ae0068007116225fc45982fb00d100860068007012222d44328021142a05bc015874b098e1f6c016c3150efe2a02015c00d01222164459402190ca22c44bf88a911660a1c17d82ec803f2f7413282c1065d006e26384fb09ee15fc22f87b30331003645b8007005a00844568c5900621764517822b1486152c0218085156a04d42e7800b16862b4c229821506d62f7465e88af079a03ac01d8bd302da0064240806b0db6003460c8c230b462614230801f01e2338c0f383330dd62f2400d401f945e008455a836b115a001c01888b7003e00b42a58a43026a22bc01d83cd17a62d0c1158043010a173c5698bdd090205b403585d9001a306461185a30016114c10a80190db631644c2846112fe22c458181cb02b203ac58c8895112632f445a8ca701fa2f2400486eb03ba25c409c8ce319621fec40083bd07ae010466283cf0ee2166401581af067e1ecc36a80e9007a0c3a006c007005a008445688b7115e25fc45882fb001a048403d400d915e00346718a2f00422ad41b588ad000e00c4016854b148604d401d83cd17a62d0c1158043010a173c5698bdd090205b4035897f1606002c2298215003205645648b1918b2176465e88b5194e2f240048c25046604cc038400d916e03c4006402d916e00844568c59145e08ac521854b0086021455a81350b9e002c5a18ad308a600c410a8c1b096a22cc1b58bdd115e0f3401d816d06fa308c0aa81f9130a11840168b43145e08ac521854b008602140108ab5026a173c569803118360dac45688af00760df44598bdd079a05b461181f90016114c10a84b502aa22dc62c8ac905f632f401784a701e2338c1dc82dd004e048403d402f968628bc1158a430a96010c0428021156a04d42e78ad30062306c1b588ad115e00ec1be88b317ba0f340b68c230016114c10a84b518b2329c5818ad7001a338c5e48046805b22d402a81e680372c0c1e18865115e05645178009150a2c645f88bf302e2006c30b857b04c600bc1934027960628bc4588b170c2e177c2bd8050801b008445680eb003e22dc17d800709561fcc3fd8801077a1dc40068599132a145c194802d03561bc41918235031100865a18a2f0456290c2a58043010a2c0c38f8ad300622f7402d8bc9141e131c4c680070e96176409b82150d6612ac0328cbd116e04444bf805d0a5a31641918b19116a32a44578ac9076e1bc43018861004e129c078801917a2338c39e806b0466308c6128c190ec211fc244857509162a140108079065e2acc3288038808f07e40aa8cbd008e22da02dc8af003e001c4598065116e016c45a807f00de072c17d840504da0aec17a406f91660a5c08886b310fe185c037841d1076022e26b88b30d661eec13689090b66132416a82af0bb60ea43fb82eb07be0c9a03fc8b700b622d445982fb00ca05cc03dc0db06f501be454807f091a159c322405b916e001c018806f00ca1acc00f8111011601ec4328573039622cc17d8895112612ac3dd809b108a18844e4852d0de21b8421a83af080a09b402d82b30e6a227c0b3409b916e001c03286b30222022c03d81cb11660bec14b840504da0acc151406f916e001c00f803100ca1acc2b9881900f621943ff873f00de338c6538a2f1486152c0218b03161604440458b19164231641158085168604dc38f8ad3042a306c25a88b317ba32f456483b705be009c5e482c717a2055439e8c2303f2011a045c8650ae6185c03f864480df0104037407b9166001c14b816f00f501fe454865308e2123203dc8b305f609b41c182af0545013e43186b30ae6131c027407382560cba038c155124a152c521803117ba2d0c0038cbd145e07e417e8985199e334411288330666231c1a9404785fa0f5402382dc80df072c3dd8803020a02dc1cd81e90452133a032c007116225fc5a1854b145e290c021803111622b2416f8219054e177c58b8b03076e122c5e9822b010a01945698bdd090205b4035800b08a6085400c88af197a22dc4598c1b02aa308c0fc806f11662d0c2a58a2f1486010c003803111622b2416f8219054e177c58b8b03076e122c5e9822b010a01945698bdd090205b40358c1b184607e40058453042a))) (q (ReplayFast.packedGroup 6 0xb405288ad0042053c078801704f20bec0f282f709f60d3430b88650f3e1acc2b987ff0a31000e00b89af0005005e00b801d115e008645a80f1116d007600380171166131c43388b7116a0cb402488af0056013c04f801d115a00843598035007622cc00388b70f2217f4046807a8077016419384fb091211fc538828f08160a3407f80fa806b22bc0158017000e22dc45a832d009e21fc26b83e30c2e17240bf401d800e22dc00b88b5065a013c02a88b3098e185c024803b008a03ac1e1801d070e11ac53887ef0ed208041d68609036a070c23f8369006a0e541cb823a802f005c45988af000e22dc19e83d7014a0b3445640178006001c00b88b706860d1444c84b0802f00b445780031166001c00b804e801f13ec00388b7051629d428d80bf0906003c29840598d6600841bb4057805e00c4177405583aa109c18b820c809f0a0c027405188ba015a027c8b707c60c4410884290b8a19741f188ab0dde054a020c61f024500f666e82708073336c138403399663312018cce3153d00be6718676804f12d40cb4023852a1b6a00dc043026100661d788b0802b0b64457401180220052001c02d000e22dc30b800310fe12ac015827905f6006445a84170046006400388b5005622bc001801b000e22dc016832d04f212ac27c851f07560ad445388ad01d6127400085170852038a00dc01b1169008e45686b3004e01240114027853e13240138755108e0fe441e858d12a60f1418f402783fa022a00cc8af000600ac17d800704f200b425584d70f7621fc30b8865002e006445686b3052e1bdc1ec82a309920a7c34087550de2092200cc02d0006006400388af0056005c30b857b10ca0bec13c87bb0036009c35982970ae61ffc1518365055e0d3427d8506804f28bc115802d1486152c021808500162b2433182190b9e177c457800300562c0c01e8627008e001c00b8c1b096a00645a18a03009e055462c801b194e249407582fb04f22f7465e8ab5079a05b461181f9130a03f437e8027005a000c01580070f7600bc1a684fb05ed00be30b88af000600ac2bd802d0ee60b2c4718007108e316400c8a2f1486152c581803d0bbe2d0c501804f002e306c5ee83cd02da308c0fc89850036329c265822b008602140058ac90cc608642e78627008e12d46718cbd119e0a4c3758bc91509009e4f5861710fe219442b8895194e00b400c8b4318b215ec00387bb19c62f742a58a43197a0d340208cdb049e335c6628cb105ba009c0bb839111c62f24542401990ca12ac45d88a6802f185c2bd84d70f7621fc024845d002e03ac04f80190ff100ae00188af000e22cc024802b1166219c0038049005a1eec30b845d1346005c2bd80eb0aa2006412e402b916a00ac45988670956185c355803308b200c4453402b8046006c456402390ce131c25584d70f7621fc30b81110d6609544c68843136625f43fc83230a5a224c24880390de219fc395401b916e036c1418429065a03ac00e88990fde0bac189830b057213b43e681c30826008a00cc889069a074400d4003800e22dc00188b501b6006407b809505ed00665ee8a2f045600b4521854b0086021456486630432173c457800516862b4c2ef8007116e000c45a8b03007a280c240800b008e006406d832d094e32a41418c2f0c2e338c65e88b31832219c1be8c59032e249437c802b0d66095442185f711c62f240078bd111322f941758ab70156308c4c28c3701fa00bc4b88c4313ae21a2015ccbd116e129c517822b005a290c2a58043010a2b2433182190b9e2d0c569800b008e00f4501801906fa065c49286f9000e22bc5ee88ad156a0f340ac80eb003a05b425e8c23162e0d740cd4003800e0a0c45b8429115e001430b886500a20bec02c802b0d660a5c40c85730dee029c1ec82a3099212ec169829f053a1ffc39f8403082a10043e488d1000612442768869100a11bc10982b10ffa09bc031882507a203fc04e89290d02049c38687308057016460d8051005a22bc0028b430bbe28bc521854b160600f4501804f077e132c617822b0086021456486630432173c569800b008e006436c86170af621940038283116e10a46718bdd197a22b455a83cd01d605b461181a1186e118402a84fb012602543a9801501ee22641d68ca700ea03f4476802b00060d3423787c105920b1462c820913f20c94051806d004e0a82015c4cb19c62f7401581d7025a1a42015c92d01760e4465388cf19b632c4015405980a200b445780051686177c5178a430a962c0c01e8a03009e0efc2658c2f0456010c0428ac90cc608642e78ad30016011c00c86d90c2e15ec43280070506338c5ee8cbd116e131c4c58c59115a2ad41e6898502b203ac0b6846100aa13ec04980950ea6005407b8899075a329c03a800f072203f447680b90dfa1adc35a8bc9011e06ec5428b1703a230942e880670335015617b800680a32194003802d145e08ac521854b008602140058ac90cc608642e788af000a2d0c5698047185e177c30b8ce317ba32f445b88b3183212d45e48c59141e2c0c2bd898b007a22b455a83cd140605640758bd302da0df405080ab18462614230805102ee2794065839109f60dc435b88e3194e215454280fd0cb2193432b86910dfa0c0c526819b112622540744051960630bc016854b148632f45178b17004e) (q (ReplayFast.packedGroup 5 0x335c4168971186e2a4441a80b5115a2ad40ac8220801b001c45b832d000622c445780d108560f8c4e38177018200dc11b4001915e22dc0038003116210ac00488b5065a03443de817703960654009802d00062c64564854b115e002445a800f11662c0c00a8a2f14860b7c00e8b4304b6001c45888b702ee2f241968001116205dc45b88af039619244e38011005d00065ee8835197a129c62c8ca90456010c04288ff0016006c22981410bb230641ac8165124a1be40e58049095610ac088898d064614b400086f110c2003455981b913a62262006cbc9116e129c65e812f06fe168c4c280fd0072015c66b882d12e21bac00684ef08cd004e45681b9011e03ac4e983c3009a025404c81c301921704235833b07c2043c06f4011849a012a007c007116e000c1b788b0801331640168ac905be22bc517822b0a96290c0218085000623fc58c88b10016001c65e88b7001e30bc00d8005168605dc0e580b300322f740238009116e001c00188b1115e00141418177003221940e5869d06de00ac04a808310ea077c008841501fe06ec064809907a20f845284009916630640128bc9115a2ad41e68a0f02b206e404780eb04422a5c581837d001201f404a83710132070c1bf80270d2226140418ca7186e24943a1892d01921bf41e883e101a6005a007c8af001e008c4598871098e1aac0038003116205dc45b81cb0c9201dc068842b032a00b427c861f112e01243dc863f134615ac2b88551030e146c47c81e3090614dc009877512a1008e003800f056a0bda00fc96705760baa007c8af0062003c0018a2f005a152c521804304562d0c09d808511fe2b4c0188bc904ee22cc43884c70bb2306400388af116205dc45b838f039631640688ac908562c6465e84ab0092007c4598007009221c400188b102ee22dc45780d10856072c0ca816300660cb41a288990055007e5ee8051141e22b455a83cd01d605640dc822102060dfc581801f009a02541ac80230b461bac3a9898512e20324230892d00521bf40ff833b0e92329c2c08034801f22cc43884c7000622c40038177116e034421581cb032a12ac423884913460ecc45681b9011e1adc11388550aa2003c47c4035905a00e466b8056806722bc45b83e3116621c4458817701a210ac0e58195071e00bc0648081051e024c08380eb007e29c402f81448063001c00188b102ee22dc45781cb0c9209e417d82bb05e900be45888af039605dc45b83e302c6081c07f805280571ecc0dc89cd115a115c40c85730ffe12240a140218d8a0e2200ec04306bd005e019803d005e0bbc0188cd707320702001c8af000e000c45b83d7067a) (ReplayFast.packedGroup 3 0x10602022424940018002001c00188b7067a064a000c8b7000e000c458842b115e034400488b5065a0004002828301b605dc0e5838f06de006443a869d048622cc20e80ff066e127c05881bb017e22b435b828b097e21241524001915e000c016854b148628bc56482df0012006c00086ab116a003c27c88b300822f2445881cb000e012430f885502c2076c184800d17ba283c1158043010a23fc005845304ee1ebc3d880210bb2306445b84a719523164068842b197a05dc15a81950c92007c34586930d2a1a6446188e3124a208409e86f90fe2261407e803900ae))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x808440400900000204000a000000004000000088024000810000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x808440400900000204000a000000004000000088024000810000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x808440400900000204000a000000004000000088024000810000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 59, 74, 77, 87, 91, 122, 157, 159, 174, 181, 204, 207, 218, 226, 230, 235, 243] 0x808440400900000204000a000000004000000088024000810000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j17.mp hpred)
  · change Q7.OrbitH7.ext p d 90 ≠ false
    have hv : Q7.OrbitH7.ext p d 90 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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
    exact (j16.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
