import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b6334658c3)) (.fork (leaf 0x1b21642b855) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1322240c809)) (.fork (leaf 0x110197) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1ee3a473867)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12de54278))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xc8589310)) (leaf 0x17e2c4578ab)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1c23646a859)) (.fork (leaf 0x1d21a433829) (leaf 0x13583a))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1ea3545a895)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1922a444809) (leaf 0x145683504))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xe2dbe24e)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ea3746a855)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1622bc1882f)) (.fork (leaf 0x1be27c4b81f) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1e23b4668ad)) (.fork (leaf 0xfa1ec3986b) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xd65a5348)) (leaf 0x1822c456891)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1be36c6b89f)) (.fork (leaf 0xde1ac2782f) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xb8569236)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x16224446889) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xee5d53a8)) (leaf 0x1161bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(prev h 6 7 (by decide))⟩,(up h 87 [88, 85, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 14 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 10 7 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 2 3 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 17 6 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x10615d) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x820c417811) (leaf 0x4207c0e81b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xfe1dc39857) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x122894)) (leaf 0x3b8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1c23746d8cd)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ee3cc738e3)) (leaf 0x1ce2bc548a7))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x15e2444788b) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xae15429813) (leaf 0xe7dc8250)) (leaf 0x1822f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1b235c4b857)) (.fork (leaf 0x1ce19c31827) (leaf 0x10d613424))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xee1cc2b853)) (.fork (leaf 0x1822844f891) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x142854))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xdcdb2362)) (leaf 0x16a2cc52835)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1e639471863)) (.fork (leaf 0x1e61d439863) (leaf 0x126645488))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xc157b2f4)) (leaf 0x1622b45282d))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x6704e)) (.fork (leaf 0x1aa25449815) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x12d82a)) (leaf 0x1ca33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(bitC h 45 0 2 (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 15 7 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 12 6 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 33 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(prev h 4 7 (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ba344668c5)) (.fork (leaf 0x1b21642b819) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x7a0d40e815)) (.fork (leaf 0x17a2844e895) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1ea1d439835) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x121812)) (leaf 0x15e2ac5382f)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xde1ac3182b) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x17a2ec5a8b3)) (leaf 0x1ca2d4548a5))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x19a2b44688b) (leaf 0x148689510))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1288a0)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1be3646b8c7)) (.fork (leaf 0xe61ac31823) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1e23bc738af)) (.fork (leaf 0x104a07) (leaf 0x13d673282))) (.fork (.fork (leaf 0xb212423809) (leaf 0x12581a)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x2023846f8d1)) (.fork (leaf 0x1021c434851) (leaf 0x13a844))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xbd5732e4)) (leaf 0x10d1ab))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x85)) (.fork (leaf 0x16625c49883) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xf25dd256)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(prev h 3 6 (by decide))⟩,(bitC h 20 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 18 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1e234466851)) (.fork (leaf 0xfe17c2781f) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1621041882d) (leaf 0xee19c1b827)) (.fork (leaf 0x1be2844f88f) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1f23a4738a9)) (.fork (leaf 0xee19c2b837) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x102145) (leaf 0x123896)) (leaf 0x1822c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1fa3746d89d)) (.fork (leaf 0xe21bc35867) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xb4561234)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x2023e47a8e9)) (.fork (leaf 0x11018f) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xeb5cf252)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x110619268))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x2023f44087d)) (.fork (leaf 0x14227448821) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x14624c41803) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xdfdb836e)) (leaf 0x17a2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1e61ec39853) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xc4d82302)) (leaf 0x17a2b44682d))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x640a813024043084)) (.fork (leaf 0x115195) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x12e8ac)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(pinD h 10 1 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(inc h 1 2 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 16 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 13 5 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 5 7 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1a23346588d)) (.fork (leaf 0xf21642b849) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x13a2340e80d)) (.fork (leaf 0x1722644a889) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1ee39c71867)) (.fork (leaf 0xf21d439835) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xca58d240)) (leaf 0x17e2c45788f)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1b23544c859)) (.fork (leaf 0xda1ac3184b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1de39c578a7)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1962ac45883) (leaf 0x146685508))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xe3dc037e)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1c61ac33863) (leaf 0x10960b414))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1da3946686d)) (.fork (leaf 0xfe1ec3983b) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xd85a9248)) (leaf 0x1e22c456831)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x10d1df)) (.fork (leaf 0xfe1bc2782f) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xba56d236)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x2023fc70881)) (.fork (leaf 0x1a22c448889) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xf05d9256)) (leaf 0x1c632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 7 4 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 14 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 11 4 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 2 7 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 18 3 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1a233464851)) (.fork (leaf 0xbe15c2781f) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x14227c1081f)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1d239c728a9)) (.fork (leaf 0xee1cc2b837) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0xd1d9c336)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xe21b43582d) (leaf 0x1378be))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xb255d2b8)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xe95cb252)) (leaf 0x1fa2f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ee37c6b897)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x10e615428))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xde1ac33863)) (.fork (leaf 0x1c22844e899) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1ea3cc59873)) (.fork (leaf 0x20220430841) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0xdedb624c)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1e61dc39863) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xc357f23c)) (leaf 0x1da2c45682d))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x79072)) (.fork (leaf 0x1aa2d44e895) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xf85e925a)) (leaf 0x1ae31c61847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(prev h 9 5 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(prev h 0 5 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 16 3 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(inc h 13 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 5 4 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 20 5 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1da3746688d)) (.fork (leaf 0xc21742a81d) (leaf 0x130830))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17a2744a81d) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xf21dc39867) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x9611421803) (leaf 0xce595242)) (leaf 0x17e2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xf61ac2582b) (leaf 0x1368bc))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ee39c6b8c7)) (leaf 0x10e1a5))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x19a2b44e88d) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xe6dc6250)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1b235c63897)) (.fork (leaf 0x10a163) (leaf 0x10c611266))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0xee19c2b847)) (.fork (leaf 0x1c22844f89d) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x114a27)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xd212422809) (leaf 0xdbdb035e)) (leaf 0x3643c85b0b416628849032)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ce394718a3)) (.fork (leaf 0x1e61dc3a873) (leaf 0x125643484))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xbf57723a)) (leaf 0x17a2b45582d))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x4f01e)) (.fork (leaf 0x1aa2644a893) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xf45e1258)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 8 5 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(bitC h 17 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 15 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 12 4 (by decide))⟩,(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 4 3 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 19 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1ea3646a895)) (.fork (leaf 0x1021842e851) (leaf 0x106605262))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x7e0ec1782b)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1d239464869)) (.fork (leaf 0x1021e43a859) (leaf 0x140850))) (.fork (.fork (leaf 0xae12423843) (leaf 0xd55a3246)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ba3344e85d)) (.fork (leaf 0xde1ac3384f) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xb6565234)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x14224447889) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xed5d3254)) (leaf 0x17e2ec4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1b235c6a859)) (.fork (leaf 0x1d21c434867) (leaf 0x11161b268))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1da3345688d)) (.fork (leaf 0x1c629451883) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x15224444809) (leaf 0x144681286))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xe0dba372)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12be50278))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xc6d8623e)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x12620c09803)) (.fork (leaf 0x1ae27c4b893) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xfbdf025c)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 10 5 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(inc h 1 6 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(inc h 17 4 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(prev h 13 7 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 6 4 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 21 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1a2334658c5)) (.fork (leaf 0xc21642b819) (leaf 0x12f82e))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x19222424809)) (.fork (leaf 0x1422644b889) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1d239c53867)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x120890)) (leaf 0x1622bc5582f)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1b235464859)) (.fork (leaf 0xf61bc3686b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1da394568a5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x15623c45883) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xe35bf24e)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xd619c31843) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x760d419813) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1be27c4781f) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1fa3b4728ad)) (.fork (leaf 0xfa1ec3583b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x124898)) (leaf 0x1e22c456891)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1be36c4f85f)) (.fork (leaf 0xfe1bc3384f) (leaf 0x1398c2))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xb956b236)) (leaf 0x1762b45582b))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x2023fc7e881)) (.fork (leaf 0x16228448889) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x12b826)) (leaf 0x2023045e8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 87 [88, 85, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 14 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 2 5 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xc217c2b81f) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1f23a4738e5)) (.fork (leaf 0xee1cc33857) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xd159b244)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0xb155b2b4)) (leaf 0x1ce2bc53827))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x15e27c4788b) (leaf 0x14c691520))) (.fork (.fork (leaf 0xe615429813) (leaf 0x129822)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1be35c63897)) (.fork (leaf 0x1ce1dc33827) (leaf 0x10de14426))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1b235c2c857)) (.fork (leaf 0x14227c48821) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1ee3d479873)) (.fork (leaf 0x2022043e841) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x12681c)) (leaf 0x17a2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1e639c718a3)) (.fork (leaf 0xf61dc39853) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x11e88c)) (leaf 0x17a2c45682d))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x73066)) (.fork (leaf 0x1aa2744c895) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xf75e725a)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 9 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(prev h 0 3 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 20 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1da374688cd)) (.fork (leaf 0xf21642a849) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x13a2540e815)) (.fork (leaf 0x17a2844e81d) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ee39c53867)) (.fork (leaf 0xfa1d42a835) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xcd593242)) (leaf 0x15e2ac4782f)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xf61bc3582b) (leaf 0x115623444))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1da394668c5)) (leaf 0x1ca2b452825))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f23d4728b5)) (.fork (leaf 0x19a2744888d) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xe65c5250)) (leaf 0x17a2ec5a83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1be3646b897)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0xbe15c27847)) (.fork (leaf 0x14227c4e891) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1de39c5786f)) (.fork (leaf 0x1021f43685d) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xa212422809) (leaf 0xdb5af24a)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x1e639c728e3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x124e42274))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x11d80a)) (leaf 0x17a2c4568ab))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x87)) (.fork (leaf 0x13a2644a893) (leaf 0x1498e2))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x12c8a8)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 8 3 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 15 4 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 12 3 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 86 [85, 88, 94] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ba3646a895)) (.fork (leaf 0x1021842f821) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x7a0ec1682b)) (.fork (leaf 0x17e2844f81f) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1d239c54869)) (.fork (leaf 0x106a0b) (leaf 0x13866927e))) (.fork (.fork (leaf 0x109145) (leaf 0xd4da2246)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ba3546685d)) (.fork (leaf 0xe21bc3582f) (leaf 0x138840))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0xb5563234)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x10ea1b)) (.fork (leaf 0x11518f) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x12a8a4)) (leaf 0x17e2ec5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x17a2b44e88d)) (.fork (leaf 0x15629451883) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x18628c41803) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xe05b9370)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1e61cc31853) (leaf 0x13c848))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x11f88e)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ae2644b893) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xfb5ef25c)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(inc h 10 4 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(inc h 1 4 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(conC h 6 (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(prev h 13 6 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 21 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x19a32c6288d)) (.fork (leaf 0xf21642b819) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1b22844c889) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1ce38c53867)) (.fork (leaf 0xfa1d439835) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xcb58f240)) (leaf 0x17e2c45782f)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x10e1d9)) (.fork (leaf 0xf61b43582b) (leaf 0x114621440))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x17a2ec568ab)) (.fork (leaf 0x16a2b4548a5) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ea3cc72875)) (.fork (leaf 0x19a2444688b) (leaf 0x1448d8))) (.fork (.fork (leaf 0xc214427849) (leaf 0xe45c1380)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xe619c31823) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x760dc19823) (leaf 0xf61cc1d833)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xf61cc3583b) (leaf 0x13be704de))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xd95ab248)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x116a2b)) (.fork (leaf 0x1021c436851) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xbc5712e0)) (leaf 0x3543a85d0ac1562884502a))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x20238460881)) (.fork (leaf 0x12e25449883) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xf15db256)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 7 6 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(bitC h 43 1 0 (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 14 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 11 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(prev h 3 4 (by decide))⟩,(low h 85 [86, 81, 93, 69, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 18 5 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1c234466851)) (.fork (leaf 0xfe17c2b81f) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x15a29416825)) (.fork (leaf 0x1be2844f897) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1e23a4738a9)) (.fork (leaf 0xfe1dc33857) (leaf 0x13766727e))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0xd2d9e33a)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ba36c6689d)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0xb355f2bc)) (leaf 0x1722a452889))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x2023e47b8e9)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xea5cd252)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1be35c4b857)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x2023c440871)) (.fork (leaf 0x1822844e891) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ee3cc59873)) (.fork (leaf 0x14622c41803) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xdf5b736c)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1e61ec39863) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xc3d802fe)) (leaf 0x17a2b45282d))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x610a212422843084)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xf95eb25a)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(prev h 9 7 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(prev h 0 7 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 16 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(prev h 13 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 5 5 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 20 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1ba1742a81d) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xf21dc39837) (leaf 0x13466127c))) (.fork (.fork (leaf 0xc611421803) (leaf 0xcf597242)) (leaf 0x3b85f0b015e2984702e)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x11762726c))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1d239c728e3)) (leaf 0x15e2a4538a3))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x19a2744680d) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xae15429843) (leaf 0xe75c7250)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1ee3646b897)) (.fork (leaf 0x1ce1bc33863) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x720d412815) (leaf 0xb215c2a853)) (.fork (leaf 0x1822844f899) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x2023c4778e9)) (.fork (leaf 0x1021fc3b83f) (leaf 0x13f677282))) (.fork (.fork (leaf 0xd214424809) (leaf 0xdc5b1360)) (leaf 0x17a2d4598a5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1e6394718c3)) (.fork (leaf 0x1e61ec3a873) (leaf 0x125e44486))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xc05792f0)) (leaf 0x15a2ac4682d))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x5702e)) (.fork (leaf 0x1aa2744a893) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xf55e3258)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 8 7 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 15 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 12 5 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(prev h 4 5 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 19 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1b23544a855)) (.fork (leaf 0x1021842c821) (leaf 0x106e0640a))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1be2fc4f897) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1021e42c839) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xd5da4246)) (leaf 0x1e22c457831)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1c237c6d89f)) (.fork (leaf 0xfe1bc3584f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x11b806)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1a224447889) (leaf 0x1478de))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xeddd43a6)) (leaf 0x17e2bc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1b235c4c859)) (.fork (leaf 0x1d21e434867) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x17a2d44e895)) (.fork (leaf 0x1c62ac51883) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x15226444809) (leaf 0x144e82502))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x12789e)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xc758730c)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x18620c21803)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xfc5f125c)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 10 6 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(prev h 17 5 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 6 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 21 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1b63346588b)) (.fork (leaf 0xc21642b849) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x15222414809)) (.fork (leaf 0x13225c4a889) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1d239c63867)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13d84a))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x120810)) (leaf 0x1622bc5588f)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1f23646a8c9)) (.fork (leaf 0xde1b435863) (leaf 0x1358ba))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1be35c4f897)) (.fork (leaf 0x15a2a4528a3) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1f23d4798b5)) (.fork (leaf 0x11e23445883) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xe2dbe37a)) (leaf 0x3e85f0bc1762c85503a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ea3544a855)) (.fork (leaf 0xe61ac33863) (leaf 0x1328b4))) (.fork (.fork (leaf 0x760d419823) (leaf 0x720dc1a833)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xfa1ec3983b) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x124818)) (leaf 0x1822c456831)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1de1bc3584f) (leaf 0x139842))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xb8d6a236)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1a224446889) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xeedd63aa)) (leaf 0x2023045f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 14 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 2 4 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(prev h 17 7 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xc217c2b84f) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e23a4738e5)) (.fork (leaf 0xfe1dc39837) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xd0d9a244)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1c23746d89d)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x11862926c))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0xb0d5a2b2)) (leaf 0x1ce2bc538a3))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x15e27c4888f) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xe615429843) (leaf 0xe7dc838e)) (leaf 0x1822f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x1ce1dc37867) (leaf 0x10de14266))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1b23542c855)) (.fork (leaf 0x1c22844f891) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x2022043f87d) (leaf 0x1428d4))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xdd5b324a)) (leaf 0x17a2d452895)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1e639c718c3)) (.fork (leaf 0x1e61d439853) (leaf 0x126e46274))) (.fork (.fork (leaf 0x17a1041e82d) (leaf 0x11e80c)) (leaf 0x1da2f4588ad))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x6a054)) (.fork (leaf 0x16a2744c895) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x12d8aa)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 9 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(prev h 0 2 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 15 7 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 12 7 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 94] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1a23346288d)) (.fork (leaf 0xc21642a849) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x820c41782d) (leaf 0xba1540e815)) (.fork (leaf 0x17a2844e88d) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1ee39c63867)) (.fork (leaf 0xf21d42a835) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x121892)) (leaf 0x17e2bc5588f)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xf61bc3584b) (leaf 0x11562326a))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ea3cc5a8b3)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f23d4728d5)) (.fork (leaf 0x15a2744888d) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xc214427811) (leaf 0xe5dc4250)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1c61cc35863) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x20230440841)) (.fork (leaf 0x14227c4e899) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1021f43a86d) (leaf 0x13de74282))) (.fork (.fork (leaf 0xd212423809) (leaf 0x12589a)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x2023846f8a1)) (.fork (leaf 0x1021c428831) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xbdd742e6)) (leaf 0x10f1ab))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x149862))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x12c828)) (leaf 0x19a31461845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 15 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(prev h 3 7 (by decide))⟩,(bitC h 20 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 98 [97, 102, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1a233448851)) (.fork (leaf 0x10aa13) (leaf 0x105603262))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x620bc1682b)) (.fork (leaf 0x1be2fc5089f) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1d239c64869)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x105145) (leaf 0xd45a1246)) (leaf 0x1e22c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ba3546689d)) (.fork (leaf 0xe21bc3584f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xb4d62234)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x2023e47a8d9)) (.fork (leaf 0x11318f) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x12a824)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x110619430))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x2023fc4087f)) (.fork (leaf 0x14e29451883) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x18624c41803) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xe05b924c)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1e61ec39833) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x11f80e)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x13e2644b893) (leaf 0x160eba296))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xfadee25c)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(inc h 10 3 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(inc h 1 3 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 13 6 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 21 3 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1da334658c5)) (.fork (leaf 0x1b21642b849) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1b22644a889) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1ce38c63867)) (.fork (leaf 0xfa1d439855) (leaf 0x13065927a))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xcad8e240)) (leaf 0x1de2fc588af)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0xf61b43584b) (leaf 0x11462126a))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1622bc568ab)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x144858))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xe45c124e)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xe619c31843) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xe60d419813) (leaf 0xee1cc1b833)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1da3945686d)) (.fork (leaf 0xfe1ec3583b) (leaf 0x13be70280))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xd8daa248)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1141df)) (.fork (leaf 0x1021c436869) (leaf 0x12263d272))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xbbd702de)) (leaf 0x1762bc5582b))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x2023fc60881)) (.fork (leaf 0x340580a012223846010) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xf0dda256)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 7 5 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 14 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(inc h 11 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 3 3 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 18 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1c234466891)) (.fork (leaf 0x1be17c2b84f) (leaf 0x103e00260))) (.fork (.fork (leaf 0x820c416829) (leaf 0x7a0d416825)) (.fork (leaf 0x14227c4b88f) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1d239c72869)) (.fork (leaf 0x1ee1dc39837) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0xd259d338)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xfa1b43582d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0xb2d5e2ba)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xe9dcc252)) (leaf 0x17a2b44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ee37c6b857)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x134838))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xf61cc35863)) (.fork (leaf 0x1422744c821) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ee3cc71873)) (.fork (leaf 0x12622c41803) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x10114b) (leaf 0xdf5b724c)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1e61dc39853) (leaf 0x128649276))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xc357f2fc)) (leaf 0x17a2b45288d))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x2102202402803004)) (.fork (leaf 0x1aa2744a815) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xf8dea25a)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(prev h 9 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(prev h 0 6 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 16 4 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(inc h 13 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(prev h 5 4 (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 20 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xfa1742a81d) (leaf 0x1308b0))) (.fork (.fork (leaf 0x820c417829) (leaf 0xbe15c0f817)) (.fork (leaf 0x17a2744681d) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xf21dc39857) (leaf 0x133e604be))) (.fork (.fork (leaf 0xa611421803) (leaf 0xced96242)) (leaf 0x3b85f0af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ba36c668cb)) (leaf 0x1161a5))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x15a2744680d) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xe6dc638a)) (leaf 0x17a2ec5683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1b235c63857)) (.fork (leaf 0xd219c23827) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0xde1ac2784b)) (.fork (leaf 0x14227c4e821) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1161ef)) (.fork (leaf 0x1021fc3d85f) (leaf 0x13ee764ea))) (.fork (.fork (leaf 0xb214424809) (leaf 0xdc5b124a)) (leaf 0x10f1b3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1ce39471863)) (.fork (leaf 0xf61d439853) (leaf 0x125e44274))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xbfd782ee)) (leaf 0x1da2b45588d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x5602c)) (.fork (leaf 0x16a2744a893) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xf4de2258)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 8 6 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(bitC h 17 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 15 5 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 40 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 12 5 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(prev h 4 4 (by decide))⟩,(up h 86 [85, 70, 118] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(inc h 19 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ea3646a855)) (.fork (leaf 0x1021842c851) (leaf 0x106e06262))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0xde1ac1782b)) (.fork (leaf 0x1be27c4b88f) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1d239454869)) (.fork (leaf 0x1021e43a839) (leaf 0x1408d0))) (.fork (.fork (leaf 0xce12423843) (leaf 0xd55a3344)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xde1ac3382f) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xb6d66234)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x2023fc7b8df)) (.fork (leaf 0x16224447889) (leaf 0x14785e))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xeddd4254)) (leaf 0x1fe2fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1b235c64859)) (.fork (leaf 0xf21a433849) (leaf 0x11161b434))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1662ac51883) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x19224444809) (leaf 0x144e82286))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x12781e)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1de3a473867)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12c651278))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xc758723e)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x14620c11803)) (.fork (leaf 0x32c3585b09e12e24843016) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xfbdf03de)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 10 5 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(inc h 1 7 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 17 5 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 6 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 75 [73, 79, 67, 91, 107, 11] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 21 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1da344668cb)) (.fork (leaf 0x1b21842c857) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1422644a889) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1de39c71867)) (.fork (leaf 0xf21d439855) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xc9d8c240)) (leaf 0x17e2c4578a7)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1f23646a859)) (.fork (leaf 0xf61b435863) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x19623c45883) (leaf 0x146685286))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xe35bf37c)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xd619c31823) (leaf 0x10960b264))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0xea1cc1a833)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1da394668ad)) (.fork (leaf 0xfe1ec3986b) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xd7da8248)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0xde19c2782f) (leaf 0x12163b272))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xb9d6c236)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x2023fc78881)) (.fork (leaf 0x1a228448889) (leaf 0x148860))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x12b8a6)) (leaf 0x19631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 7 3 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 14 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 11 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 2 6 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1e2344668c9)) (.fork (leaf 0xfe17c2b84f) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1422741081d)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1d239c728c9)) (.fork (leaf 0xee1cc33837) (leaf 0x13666527e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xd1d9c244)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13783e))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xb1d5c2b6)) (leaf 0x15229c52889))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x15e27c4780f) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1298a2)) (leaf 0x1fa2f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1be35c63857)) (.fork (leaf 0x1ce19c23827) (leaf 0x10e615266))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x20238440861)) (.fork (leaf 0x1822844e899) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1ea3cc71873)) (.fork (leaf 0x2022043c841) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x12689c)) (leaf 0x16a2944a835)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1e61ec3b873) (leaf 0x13b846))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xc2d7e23c)) (leaf 0x1622b44682d))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x7506a)) (.fork (leaf 0x1aa2d44c895) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xf7de825a)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 9 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(prev h 0 4 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 5 3 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 20 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ba3346288d)) (.fork (leaf 0x1b21642a849) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0xea1541a815)) (.fork (leaf 0x13a2544681d) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ea1d42a835) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xcdd94242)) (leaf 0x1de2bc5582f)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xf61ac3184b) (leaf 0x13683c))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ea3946a8c5)) (leaf 0x3482d0560a814a28842024))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x19a2b44888d) (leaf 0x14968b288))) (.fork (.fork (leaf 0xe214427811) (leaf 0xe65c5388)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1be3646b857)) (.fork (leaf 0x103163) (leaf 0x1338b6))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0xde19c27847)) (.fork (leaf 0x1822844f89d) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3dc3f8780ef1d43385706e)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13e675282))) (.fork (.fork (leaf 0xb212422809) (leaf 0xdbdb024a)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1ce394718c3)) (.fork (leaf 0xf61dc3a873) (leaf 0x125643274))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x11d88a)) (leaf 0x1da2f4568ab))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x4e01c)) (.fork (leaf 0x16a2644a893) (leaf 0x159eac292))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xf3de0258)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [42, 26, 122] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 8 4 (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 82 [81, 84, 86, 90, 66, 18] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 15 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 119 [120, 117, 127, 103, 87, 55] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 12 4 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 86 [85, 94, 118] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 19 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1b235462895)) (.fork (leaf 0x1021842e859) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0xda1ac1682b)) (.fork (leaf 0x1be2844f81f) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1e23a472869)) (.fork (leaf 0x1021e43b839) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xd4da2342)) (leaf 0x1822c457831)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1fa3746a89d)) (.fork (leaf 0xfe1bc35867) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xb5d64234)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x110a1f)) (.fork (leaf 0x12223c46889) (leaf 0x15069928c))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xecdd2254)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1b235c6a899)) (.fork (leaf 0xe21a433849) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ba3344e88d)) (.fork (leaf 0x16629451883) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x13224444809) (leaf 0x1438d6))) (.fork (.fork (leaf 0xde13c25847) (leaf 0xe0dba24c)) (leaf 0x17e2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1e61cc31833) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xc658523e)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x11620c05803)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xfb5ef3dc)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 10 4 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(inc h 1 5 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 17 3 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(inc h 13 7 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 6 3 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 21 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1da3346588d)) (.fork (leaf 0x1b21e42c857) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xde13c1780f)) (.fork (leaf 0x1b22e44c889) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1ee3bc73867)) (.fork (leaf 0xea1cc2a835) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xcbd9031e)) (leaf 0x1622bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1be3746d8cb)) (.fork (leaf 0xf61bc35863) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x19a2744688b) (leaf 0x148689288))) (.fork (.fork (leaf 0xe214427849) (leaf 0x128820)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xe61ac31843) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1722d41c835)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1da3345686d)) (.fork (leaf 0x102a03) (leaf 0x1418d2))) (.fork (.fork (leaf 0xa212423809) (leaf 0xd9dac248)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x2023846f8d9)) (.fork (leaf 0x1021c436831) (leaf 0x12363f272))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xbcd722e2)) (leaf 0x3543a8570ac1562884502a))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x5)) (.fork (leaf 0x16625449883) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xf1ddc256)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(prev h 7 7 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 11 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(prev h 3 5 (by decide))⟩,(low h 85 [86, 87, 81, 69, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 18 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1e234466891)) (.fork (leaf 0x1be17c2b81f) (leaf 0x131832))) (.fork (.fork (leaf 0x820c416811) (leaf 0x7e0dc17827)) (.fork (leaf 0x17e2844f88f) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1f23a4738c9)) (.fork (leaf 0xfe1dc2b837) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x123816)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ba36c6685d)) (.fork (leaf 0x10616d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x11a804)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x2023e47b8d9)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x14685c))) (.fork (.fork (leaf 0xea15429845) (leaf 0xeadce252)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x398370680ce18823026) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x2023e440879)) (.fork (leaf 0x1c22844e891) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1e638c59873)) (.fork (leaf 0x18622c41803) (leaf 0x14267d284))) (.fork (.fork (leaf 0xde14427847) (leaf 0xdfdb824c)) (leaf 0x17e2f45d8ab)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xf61cc29833) (leaf 0x12964b276))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xc4581300)) (leaf 0x15a2944682d))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x2402803004003004)) (.fork (leaf 0x10e195) (leaf 0x14b866))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x12e82c)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 16 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 13 5 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(prev h 5 6 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1620c417829) (leaf 0xee15c1b817)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xf21dc2b837) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x122814)) (leaf 0x3b85f0b015e2a84702e)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1c23746d8d5)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ea3cc728e3)) (leaf 0x1ce2a4538a3))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1f23dc798e7)) (.fork (leaf 0x19a2b44680d) (leaf 0x14585a))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xe75c738c)) (leaf 0x17a2ec4e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1ee3646b857)) (.fork (leaf 0x1ce1dc33863) (leaf 0x10d613266))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0xea1cc2a853)) (.fork (leaf 0x14227c4c821) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x2023c4768e9)) (.fork (leaf 0x1021fc2f83f) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xd216424809) (leaf 0xdcdb224a)) (leaf 0x16a2cc52895)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1e6394718a3)) (.fork (leaf 0xea1cc31853) (leaf 0x126645274))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xc0d7a2f2)) (leaf 0x17a2c4568a5))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x5d03a)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14a864))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xf5de4258)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 15 6 (by decide))⟩,(up h 94 [93, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 12 6 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(prev h 4 6 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 19 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ba35462855)) (.fork (leaf 0x10218428821) (leaf 0x107607262))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1622b41882d)) (.fork (leaf 0x17e27c4b81f) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1e23b4728ad)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xd5da4346)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xfe1bc3582f) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xb7d68236)) (leaf 0x15e2b45582b))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x2023fc778bf)) (.fork (leaf 0x14224446889) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xb215422815) (leaf 0xee5d5254)) (leaf 0x37c3f8600bf16c2b84f03e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1d21a433849) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1ba3544e895)) (.fork (leaf 0x1c62cc51883) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1f23d4798e5)) (.fork (leaf 0x19226444809) (leaf 0x145683286))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xe25bd24e)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12d653278))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xc7d8830e)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x12222408809)) (.fork (leaf 0x10d197) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xfc5f13e0)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 10 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(inc h 2 2 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 17 6 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 14 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 6 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 21 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x27a226ac9d701260b5407944d391c6239418e44d1934e27a2267c62313ad133645d88bf13e9132e4398877064112d631389d6895f1a8c4728680895b27743928a890e3d126622189e508a6267424644958246049418f44938a5213e2246c7db124e23c2245c3a9074e0c6a23dc28f14620a2a23bc3a507460c6a236ce7f1d1d0ede1db8cce88cf0edc666444d876e332a225c3b7199110fe1db8cc686ab0d545ef443d86aa2f7221dc35517b510e61aa8bd8886f0d545eb418183022f4221ac181179d10c60c08bcc885f06045e5442d83022f221afc35f176110861af8bae883f0d7c5d6441786be2eaa207c35f175110360058ba086eb0dd45a6440986ea2d2a203c375169110161ba8b4687d30d6c59f41f183e22ca21f3c1f1164d0da61b48b1687cb0da458a436b86d62c221abc36b160d0d4e57c835306ae2baa1f1c35315cd060e4e9818280b7274c02d43e193b202ac214811487bf277425c84c313ca0f76350872287b7278425c834906fd0f663ec892711e50f1e19485df0ba50f0608c89d88777339c674834b869627821dbccc3000233121d6c20313b90e2e4ec81150066046a1bec39d07f60ce41f94377963e2c8404c4371965e02b4598435f974a0cac5d34181978a2f1c0bfc17f0d4a06044f2417f82fe27721aecbb3145a2ed21accbe117c606be0d781bd13b61afc4ee435597a60cbc5ea435197222e3c5b28a2716cd0d3e5bd80fd16f9002e5a9800b06b60dd45c5834f167a2d345af800b06ea07c45c5834f171a2dcc5ba8b6516ce2d6c5a5837716710d3e5be8b7b165e2874598400b86fa0e2c1ba8b4f06b62d041b88b2d06d22c741af835106aa0d641ae834f00163a347458aac8017002c55d434f869e2b221aec35d15a50d661ac8ae086ab0d54578435186a22c021afc35f161d0e2e5a98b6286fb0dd41ad81f116ee2de45b28b6716a62d7c5a68b3f06ef2c9c58f8a1516410d4e1a98ad506462b5a1a9c35315b10dd65a1832d16890d6e0f88371165507c61ba837706b60d5c1a98afb15fa2bd45748aeb15ca2b640f88ad686ef0dac585437586d22c621b8c37106d60d7c586437186d22c6a1b5cb0300062c121b4cb1106522c4a1afc35106b62bfa1a8c35506a22bba1aac35906aa2b7a1acc35d06b22b421aec35d06be3a2c7448aaa86bf002c55c435d869e2b1a1adc35106ae2bb21a8c35506a22b721aac35906aa2b3a1acc35906b63a247438aa886b7002c55b4359869e2b121abc35106a62b6a1a8c35506a22b321aac35506ae3a1c7428aa686af002c55a4355869e2b0a1a9c35115960d4c1aa8e831d022a8a1aac00b15610d4e1a78abe86a30d441a98e851d062a921a9c00b15650d46560834f93a62af2005c9cf155d00260048a7300150d360048a7100150cd60048a6f00150cce0048a6d00150cc60048a670015001e0048a53001500160028a05000d0cbe0028a03000d0cb60028a01000d000e00289ff000d000600089fd00050cae00089fb00050ca600089f900050c8e00089f700050c864ea89d113e10c7e4e989cf13dd0c764e889d513d90c6e4e789d313d50c664dd800a862f26cc00543139362002a188c8d300150c3e3fe8006861b1fec003430b8ff2001a184c7f7000d0bde3fa800685e71fcc00342ef8fe2001a176c7ef000d0b8e3f6800685c31fac00342dd8f8a002a16bc6b5000d0aee3598006856f1abc00342b58d5a001a156c6ab000d0a8e33b80028543182c003429d8c0e001a141c605000d09f6301800684bb173c001425b8b8e001a12ac5c5000d094e2e18006845716fc00341f98b76001a0fbc5b7000d07c62c1800283df001c2c0800483d7001c2bf800483d3001c2be800483b7001c2bd800483ab001c2bc80048393001c2bb80048383000c2ba80008367000c2b98000834b000c2b880008343000c2b780008337000c2b680008333000c2b58000832f00242b4800a832b00242b3800a832700242b2800a832300242b1800a831f157c004418d8aba00220c5c55b001106262aa800882df154c004416d8a7600220b5c537001105a6266800882cf132c0044165887e00220afc435001105661af800482ab0d74002415386b600120a8c3590009053e1ab8004829b0d54002414b86a600120a4c351000905061a78004826f0d34002413586460002089c3210001043e18f8000821b0c7400041098636000207fc319000103ee187800881eb066c00240eb832e0012074c1950009039e0c9800481c3063c00240c1831a001205fc18b000902f60c480048177055400040b982a6000205bc151000102d60a680008167052c00040b182920002057c0c10009026e05e8004812f02ec002409581720012042c0b7000901fe05a800480fb02cc002407b8162001203cc0af000901de03f800080e701f4000407180f60002037c079000101b6039800480d701c4002406980de0012033c06d00090196035800480c701a4002406180ce0012029c065000900ce031800480630184002402f80660002016c02d000100ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x344429e853f188608e42dc8695189e30bc7268bb304c609946348c3917720ac415582cf05360a64625842f1906329c63689f318ca10e463e8c7917ce324c6478bf5194a328c6058cb31962307c6608cbf186a0edc2338c4719ca31846798c751a02322c6878ca11a4232bc69a8cbd1a9611346708cf119fe343468e8d311a8e357c2d485c1118218dc3188d7716f62dfc5c9840f176e10b421b8be517e6302460e8c33188a31746388c87193a32b465d844b19ba33bc67e8d0b1a3234b46a185c70c6617346ad831d1aea17746c38d4f1ac6355c1fc8d6f1ad6362c6c18d7f1b36365c6c98dab1b4e368c6dc8db71b6a37146e18dc11ba2373c6e68ddd1bb637646f68de90a69159e2b3831c8b8f39542998e568b83275c45688968b532004449457393ce114c033802b004a166c4ee411988a6018c013802513b2046450c811c8acf276c35c89e50d46275c31085730ca6172c2e0455993ca12e42504453806e114a295c87d10f60c82229c42b13ae22b444b42bb915a225a104ca2f041109e601c89db006e275c03180670076000c014802b004a009c13c8567023a0aec4f489470ab2171c29e89e1070e148c1c189e512aa0d2c34789d7115a276c4f485590b5227944a383210b0608fc2878453124214ac1cf84fe8b8f277401580250ace019c2cd89e688a727a422985290a01114e22989e68b53275c32986208ad70e0c4f042bb8b8e009c012806304f2159c08e802b006e275c4568039005200ec4ed80670ad627841c38523070627944aa834b0b521a8417b82bb125a25344a789e7093a238448b85cb0c4116a6015856700ce00942e383870a4627944f0838312aa00dc01d802700c609e408e89d7115a00a401c89db0ad6000c2e78941129a253c4f3849d097a23842d4832113ca0d2c4eb88ad0bd6275c456856b0b9618822f5c921125e17ac32b86590b7e27d22f5c9d70ad618822e7c9e7007200a40138025006e275c01d802b0006159c2e389e100ce148c1c189db0ad622b42d483210966173c46a89e48b7f230c2df45e7983e30d22f0cc6b053631b22e7c03913b6009401580670ace148c4f289e10706255401d8027006e275c45685830ba20e1c1a58921005215ac0318279023a173c1a689851371173e4eb85cb0b9d1746396882712c1173e4eb89db0ad622b431045a98aba16a44eb45cd8d72138a2e5c6570cb2161a2e4c9d70c5a18922e3c0250056019c2b389dd0b36279a08ec11d13b117164f384430b8712e424d42a384ba0a8c18e45c1923e245c17783208b7f1eec4e14567806e275c215856687bf13041ef449b8936279a2dec27d053a19322ddce37066638e22d6c6a1064114d66fe8df91c1e382c70f8e1b1c5638a471a8e331c7e38f47248e451ca6394472d85348ad71e5c3d585410ac9159e45688968acb2924161454f9b1610046c645099c02380c499893506410ab63cb82f90a8109ee08f89d884f300e44ed89470056159403380250a4616b42848027006e275c45685670072276c01d800300520c8c13d8027004a018c2b285af0056019c29189e50b5a0e1c284803713ae22b42b3803913b600ec00183230f2e1aec2bf87b10a7a153c156829d06421a542b589e9047e143c1328279073e13fa13dc58104f609c416187ab0a7a153c310869504ca0a742dc89e90a1d15663cb85588b7327944ed85178a2e235434783210b061f6447b456b86960c8c00887870eae158c269856a8b6f0e7c27f45b58d721be22d7c9d9143204622a7c8ad0bc614fa284c027006e275c456803913b600ec01485090b5e153a2c9cd5d1ae514d619a8e591cd6164c29a454f93ae09ec2a782c28b67371c1988dc88b6339642c945af806e00ec01c853913b516b64f380250056019c2b2859b13b916ae52f85008b530a74310459b93c213041c14335866a398a2c9c3351cc11626492892313e910ae21589e089e31ae435184f08b0f268c4cf89f48b0b24744f2457b8af619322c1c309061a206a29fc5db0a7d16061628a45058115fe4eb87970c4115f617082e3103515ee53d864e855b276c37b82ad0de90aee15d89da85ef279448c8aa112390a8615082f7064115962b2857a85770aec15b86f28af7286c4ec45798a1e0c2e11f84fe85ef0bdc185881a8aef1d2c34045758a1e13fa17bc2a105ed15ce4ed87270d061bf22b8c9dd0982136a2b7c7290e5a27d22b6c23f0a090cd672e83351cbd15ae40087cd0f9515a64ee871d0daa1c6a2b3c03713ae026401c89db007600a401388ad0ab615743d582390585142628489d68acb00dc4eb88ad118a225a2b1c7570eaa0c722afce23129e38922aec61f13ad156e4eb87970c3d154e12882c08a1322b42a987970a11083610689dc8ab31eac12382c28aab1c6c545871c8aa7275c162854f8f56187a2a0c7ab09bd14fe4ed853d0d0e1a3418e832110021f3440e453d93b61bd454586f285ef0bdc190429f98d60a7c636453b82fa12ec107453993ae1e5c28445378fba262447745359cea39a473e8e731cf611b2291c9e1070e295c1c14387870e2782286c301059513f627e89e88a13275c456861e89e727740be84bb075913c619587510d0e1a02277c17d08d113b64f48751131e25ca273c171051d139616a8247058d138e4ee86a30e35137e11c82ca89bb0ffc1fd831e89b7081c4ee44d792f2) (ReplayFast.packedGroup 6 0x193c4ec45618012158220fca9b1041101e4a3851111dd0106020859f13b50dae20f840717322e6c5c88b8f06a219fc2038b9906a22e3c5c88b9b0cb62df45c08b6b16a60daa33fc9d702562dec5c08b6b16a60daa203c4070cfe1a142038b5306d62db45aa84050c160ddc1f283570c460f8c5718a0915c91a162038b6716d62d4c1b5467f96ca2dac5a9836a8cfb08e433dc2fb059914ae6c5852b1b1907760ee89da8cf30d8c1b2831a86bb279429889e502fa0d7233bc9dd036e05dc1d6457f93ae16642bf467591222a6c44b467398321cbc60d466f8012152c2b0453b80da018429d411b823627621eec9dd0e4e0f721c1c9e106fe0e0c19e866d80d60c7a311c62315ed18363068e528cd318347284407880e2e1a1bbc3771645182e3058b328ccf02ac18282848cc71c744ee46619b1621e46c6465d915a16a444988030639192e1b388928c8f1cec11a8321000a0c7a321cca905fe329a31fcc7b18ae317a31ec9d701de2884076463b80020e7430144c38986278231cc34908e518d60be84708c6714c405182848417082c4ee462f930e260c4fa462b8a620a12313c293051918960d682d3059117562c8881c84b30b64161425784b2095c18d458b835a0b0a206c9db02c60b940ee43e78456096c40d43858b4e0d7e1c289e086bb131c2ea435b8646162a0b1c1630d2a276a08fc9d90782286c08f435587fa0fe44f941819a720e6c69d400b86ba18941aa818106d22f0c1af800b16a60f9c5ad840d06a22dba005c40d06a20d6c5b98b8900162e8a312c35917d90d766018c010c4a2fbc1ae8bf08c4b0da45df8435087a10861ac8bea86d31084312840717120da41ad8b748c4b2e7c2038b8516f62df45ce8b9114522e3a203c36916e22d4c1b5c35316ad0da61a983e716b90d4e20386250c4e0da41b5862306a5189e1bb8b248c4b182c59a462393c2189431189d915ea169c579462593ba2bd402c8af28c472bcc02b8af48c3732d40038cb68c2f33d40028cf68c27340c1b38d048c2336ec2158dbc8c1f38944a48e228c1b393c2888e4c881339bc1a68e7086eb39dc0048e7886b70f9c5b083750c160d6c59e43e7881218341bb83e68c1b2ce4305cb2f015a2cc2304cb8f172219c433583208c0f022c0404207900622b42c7881c8407277410180bf040d1816456859910022072301c34306c60c92300c5ad13d117fe2ee85d288f3380423c8e028bfb23cc54b88f48bf708dc4f945f58a6217b42f8c3710bdf028c18f45ed82ea0fa227fc4ff13d117ae1f5814907e117561a484688ba31bdc4ed45cf809e0dfa288c98d0a2227a22e6c9d90c960a0c2e0c655064116e611d823d063516b64c488d512f515ce31289d68adb285c1344569852a058413545678a260a64133455f82f60a1229fc23d0101056e14a823b02b609aa29ac0cb019a0c6a291c451089e0c6a284c4a9095627ca247c9e108560e22229c82910660c821b3c9e706ce2782141c9d90c960a0c32443e9852a0a321b8c2850516030418bc297063d0c4e04980ee859f19b433789f4856324a44928923124e0c84333866913e90aae700892b1c050a9638d89dc84f3279c2518a5b0939015e02b89e083e314a42b6411998d60a94636403b8bba187a01cc7430e9227d201bc9dd13c2166c260857106fe080c0a0802b817e0c7a012c279004a27a42a689e68053200418e402593ce00dc4eb803913b604642b9806518322fbc0148be100c62e3c206835f004e2d440128af306a60dac1b481f107d20dd45af8b6516e60ddc5928b3b08122d6c5b78b89173a10845e1818106aa2fb4600803b15ca0f8c57b835707ca2c8c59b840716ae2dac5c38b99083e2f0421a843d17d62ff460b8c2b06e22ccc2028b5516d22e0c5ca8417177a10c421d8be917f230546138c4108a636ec13c80671a72000c00e802b1a060c8c2a5854d0a8a278469283870a46166c1c189e5180a123c26184b3115a0d2c6078dd31c2a308c61e8c550b520aac3cb87a30f52150415887bd12821b5c371872307be12b444988970d4618c4403880b117a230c18e86250b0e27d412e85d512ee0c8418983170ffd0ac60328c1900722fbc0148be100c62e3c206835f004e2d440128af306a60dac1b481f107d20dd45af803716ca2dcc4eb8377164a2cec2048b5b16de2e245ce8421178606041aa8bed180200ec57283e315ee0d5c1f28b23166e101c5ab8b6b170e2e6420f8bc1086a10f45f58bfd182e30ac08c8371166610145aa8b6917062e5420b8bbd086210ec5f48bf9182a309c620802b00ce114c13c89db0ae6166c6028c0f184630f462a83231a0600740018d391b76152c2a685451a4a148c4f08383098612cc1c389e50696123c6e98e1505561e8c3cb87a9115a16a42a087bd112e22f446182b1059e1a8446a853513ca160c2e885088a6b0c8432985d50c490b3e4eb87a90f4627942b482f70c62160c31285d5059d0ac64f284d3063a1ae435187230562245a284c58712410b3e1908931125a27d2158c72d0b0d0aae4eb88ad0b52279472089db19ea157431086570ca619641558941129a161c2df89f50562224c12e8807101625dc189831705ee1ffc2d642b193ca134c2b342ab8b6616ec4f289d7115a188432985090cae32dc2ae8099193236c471783bb180a37bc7378e671b3e39dc4ed855f17de))) (q (ReplayFast.packedGroup 6 0x249c49483208ba717cc2e947818892110c3bfc98b0cfd1dde27087768efb0a3450f828e8413277410484da8ef7143c3bbc5110cfd0c4e4eb82e5062515e62bc89e88ee3084410a84dc8edf05dc359476d8422085418f476b85f20b640cf82cc8a7f02a4043853e8ed329dc4eb8041115e03bc049476791ba237c18e40f79b2e153a078c9d701ee284c078471793ca14c40bd84688c17381430546fd9bc237ca225cdd71b66112a37dcd8f1b411be66b38d808def359c6bd46f59a7e354a379cd151a51186e68a8d2e8c27186c30946eb98e2321a374cc71191915462a88c5a8c8f311c62d4643988e318221bc43718690d661ac8c108c2f2fd4608443f86b2302a217cbf518150f961f286fd1ad10f961dd86fb1aa90eee1dd86431a810eee1dd86171a550eee1dd83e5085e10fc66c43bb8776345a1f2c60f07ca1be464f460f8c1a1bdc644460d8aee1bd463945778aa21bcc62e45518aa21bac6244551886e1ba461b4437885a10dc610442d86b210b46064359881e0d645fb40818652032c044824f010111b639a822d0c8d10ce36388d906561a8c345857681af10cc06b405f8866017a0c2c551030901762a8805c86a70d4c38b437786a62e041bb860f172d103e1a9840f08da2e0a2ddc5bb0c191c26384860c8e2716ec38947658e121c4a3b1cdfd1c211d7e6ff8e0e8eb737f470747599bba37b23a5cddd1bd51d266d584668e8b36246ce47439b0e36723a0cd891b351cce6c38d9a8e6335746ba47299a6a352a392cd371a991c8e21d8d20876f324c1db4721992a0eda38fcc6718f91c766348c7e8e3730fc629400b801630b238cc00b18551c5e5c0840e86a71c5c1a98b588e2f2d545b643759cce0dd221ece6506e910d67338e6a88433994735436986d230521f1c3691825002e1b4800b182d0dae1f18bf886d31c5c210843d086a0dac1b48bc08e2f0f8c5ff471587c62fea1bace6906e90cd672d83348c1b392c30647139c921832334ce470cd11c4672286688b7738842dd47099c3e16ea311ce1d0c451c1670d86228c17386430546119c2e182a233cdb908cd11366db844c8b6736d42d986111b8116ce2d98dcc8dfb354437dcd3d0c87349c30bc3bb1a2510ee671843a8873337c21c443199b610c2309ccd7085d0eee21f86130c2e33541dd8cea8c2f185c67c46138c26341a1dbcca5076d105e6518416880b3284202461b993a0f9221fc6f9087e186c64d86431955186e30d8cb88df3321437bcc6f0deb3164379cc450dd730cc374cc1d086f3024216c35917e5103e5ca837686b3183c1ac8437085a2edc5c9840e86b30d645f2460f96fe11b65aa8b6886af2b941ab440995c60d5a1bac46d06ea102473a437586ea39f2236c46d0c1e1024739460f86ea39ea2ddc5bb1c6a183c71545bb8b7638fa311c6231c66183c71446238b7638f2305c60b1c62183c713460b8b7638ea233c4670c223712233c5b31ba1113622686111b8511362d98dce8897112c3088dbe889716cc6e5443b8876112c1dd8cf28897185c680443b8c26343a21cc43908760eec678443b8c2e33fa21cc6131a1910c62188439077633ba21cc61719f910c63098d0a885f10bc21883bb19d910c630b8cfa885f184c68443b7876e10bc3218cb2885f186c660441788ce105c3218cb0882f186c65f4405889a10143218cae880b186c65e43e588960f943218cac87cb186c65d43e387c610ec1b58bbb08610f8e1ac8be886ef0ddc21c842f082e2ee21bbc35917cd0d5e202860b06ee0f941ab83e30c45112622488db13c91b9e71684c31c5d1b8e46f868b0ea20c520abc32b036e05dc0ab45d9835a09622e9c3290bb2174a370c329010e0202301c0010c05029619480c5014a02022ffc3290bfd16fe19485fe8adb0a540b0856d0ad116b619480a9010114fe194853e87d316b44f442cf82e20fa2158c923124a0b3c158403b8076275a004c0090b7d1b7e4d389e5135213ba2a0c7970a811b7616a84de895f0cac257441f86120c3420f85828db71cd41168b91171e197c32d8647027a275a36bc3f114b20fca303c0cf0652029c1d082450c0d16be3a683c683c30fd450d83ee83bf276c0ef8a2b03c104762d7811c8b7b16f44ec44f191ca13c2061c32d01851b5638f89dc8a0314044f444f989f227a2281c50313d111a623489e48da71c8c4ee46d18dfa276a367c0010f950cce19989608d9b24644f246cb92422792362c91b13c91afe00287fe8d6f245c4f24557923e27921a6c34d0aad03ce07989d68c3f187c4eb46b58c42275a0c1c17f03050c9600083248d670cac0ab444186621102358c32f0d6d1abe194808081db03b44eb40f781ee275a077c0ef13ad03c607889d6806b0c8c01a4361800a0d82356c46b13c911ce23989e488e311c44f2446f88de2792102c20513b907960f289da8d57077c4ed4075800601d2340c1e113b5078e0f189da8947128c4f3449d893a279a250c4a113cd127e24f89e6862b0cac3404007800e0c521c0c38113c1129625289e68d531be44ed46a78de6276a352c6fb13b51a7637a89da8d370d344dc4389871227821bfc37f13c11a664bc89e88d2f00244e1469592e227a2346c97b13d11a164bb89e88cff25cc4f44117822e276208ac11513b113ee27d89e88c9b19344ec46518652174a327c65113b1192632489d88b3f) (q (ReplayFast.packedGroup 6 0xf5c50983d0936305dc142459b80aa166a4d7c8af112526b61a58349135327943658a890d8925d64ee8975133727844ee804b098215ac03685709333262446a898c932f1e5c0ae89da93271e442f4861e9323123c44b498d91e22a1447b47e78fce1b3a4c3c0b10ef9260e46e879a930301544ec48f991fa23e24bcc15d05ca098a4bbc8ad112525d602a80368f3720043cd4971845e08cc1aa487f863a1d9c43f496f8162055a4b5c3050759259e35d86a48a73275c2cc853892c323544d3897c92bf02ac08b495b92b60e2c4aec5eb063d256e4ec81230142046a249c9e904a2124a4accc19183608b411a831e92af10a405583ea8b83194c2e048b984c6039c1334127824e04a44f9415982b20c7a3ebc7b10fad016602c89e090af153433f4837813602141304811835607723a4c351081e220c5bd43cf879a29741e746e78a1e0f3a21fc7670f3510de3738c0513ae215c5b3843f13ba179c451843686d71b9c60389dd13b62fc410c836b181e308a204c40910211c2620487088e2b20dc3a4444b917220dc225460b8812182a308c4090c2116ce41b85b28c271b9c38a460d9072184a218c83908610d5e37383570c1a323221cc83908711c8e41c872287c71b9c1f149558dce0daa1acc3570dce0d621b4c6e706d10f961ab88390dce0f946bd45518dce0d5c2a845778dce0d5c2bb43bb86ae1b9c41c83bb1aa5253e1ab86e7087d183e37383570c1d25361ab86e70c1a321a4a0c6e706ae10da216c6e706ae10b2207c6e706ae103a1a8c6e706ae0d4238dc00b0e351d9620487648b7710242dd471388121c4a311c4090c451c1620487048eb322e43ac474b91721d2a226c8370899119e41b8dad08cd24ee45c8dd8926f22e46ed493582f61aca499c2fb0db901960ee806503c506e60da81b9063524c60be828c925f070c0e2831a894b128451e84a4925b178463c45cd93b2076c2d185cc924b10ac46089e106920faa490c9db0da22a142e8491f98d60aa4636430b93d214a4185491d9722196c5c743539ac6153c1a9491b8a6205f4143491982c61a4c135491791aa1e0c47a47198ece1c6418e490d8376242e17c82c892131f6c19049078f4a1a72482ce01111a380a47dc2fb01920b1a475c3570dce10b42f384370ce6301a474c49d14d2127a473c2d9035a0b2a472c80311c7229444948e1811a0a5c13548db93ba0be40be820a91b30be416548d39a4a3524468cd2d119f344468c48cd9a8a344437948b7866a1c442d888b6919724ac24089e4919310ac1bf48c78982279a45ac7970126275a3eac34b091d1c664c487d511dd002e3738719118e301446288b50015231e1f1800a918b08645f748b993ce374c2248dd48dcf2ecc0b18bb488131b9c4f3435786ae215c4eb859d081120de6d88daf106e22e44eb48b79cda0dd245ac36b06d1129e0d684b9094d22c62d287be914f275c06682d9007a03ba451c67317e1227e4f28349111f12e42344045808a009401a488d927624e4190488b8832106c4f94889915e224a443c42b11820fd21adc5a506b522161a083fb03c1220e5c8812b171d220602889e090ff1f44477487d809e00f401a487b93ae19542ca87f910f329f435a46598cae19644fa47f98ff2275a2c0c1bb0602160243ac9db128e1a4c29e42f3903e0bcc40e487393ba01444ee84c702fa06e41d64871868a0c922aac55513b902764ee87270d42198a041c09d010521be1c8831e90db149c282408981120292411c2f910452196393832090c337d470342279832089c60d43778ce6301c21743539ad635fc6c9435186a60d441bb485b808216640774857881201041ab48559a3234b239fcc190e7e306a429ce011276380a428c0f300c603ba10ccc190432306a426cd8b08223632425cde31be921264ec80ab0229211e210843c908b306439d8c1a90870934127831a907b090c122831a9077306439a8c1a907333443f08cd2906f36bc20e8db0906b1a4429b46838d060c520a1c691125223b209ecb91171e04f40a1831e90670c5418e482b93b20c0408a48279ade20966c18d968107020c357482383760b02410c4b90949154e17d855290331a2c18e48159bf2382a408c7650e0a0cd438884210b6210f2405c15f01e51ae635c86bd063920266258c5e8fff164418e425b93ae165440f825304b629f42b947fd8bb6194215bc8ef056e23da3fdc2c1146a0b1a2c6c58d06b51fe62ca86550ae517de4ec86530bee19323fbc9e9048e143c27d47f18fe2279a3fac599128e20723f9c9e70376126a3f8c1bb0982126a3e9c7970fa51fbe298817d0ccd094e12d82530d691fb64eb86530bc6133a3f5c7830f5d1fa640a881111ed08ae47a87830456095435347e3851228bc14547df863a1f241ad47d78f1e1f4e35d8786828f1d5c3e087bf0ac505160a3814513e51f362c7835a8f970a540b8877c8f931b24363831c8f8f06a418d4649815a02ac32447c593ea162449f88f28f870be416647c18d861b0418e47bf8b220d6a189c03d06251ef618d85b903391eee0bc86b2833b05740ce86b28f730a5c05182888f6f275c3c886530bc622b426747b593ae179432984ce8f5f23dc47a87d90d220c823d1c8f5061223ba3cfc8d711b20c723cdc7d10d9d1e5629485330d29086e10d822109b91e2612681568f0b0c6c2dc81568f07) (ReplayFast.packedGroup 6 0x13f45358578959302a41f5476185de1d8447843b987720fd2207c40f06a224745be46bd90061af254cc1bb0f85155e2c28a990aad2b1e16982470b1520464ed803d10212b161a4853112ad2b0e0558a5c9583101463a8c8a957f0e7418d4abd81d60c7a55dc0b9050929761f58a5d07d9137e16984de95272a4c34a4ab986a616ca55bc16303b9101641c84048c1b20e430644179072105a390c8390e410ede41c83b6877720e41dd4a9395261a3232cc97f0cb1157e126855e956b144434643398a62028c1f742c1873a0ce41924131884a04c409040bf817e02f40f1423585f20b02119c03f046a08ca559c54d104506ae4ec80ab03551e8e215888700fe27ba16bc2170f460b5c190407380e201cc1424ab182fa11d2557c07100ee0faa556c0570b4a0eb203fc3f500fe0faa555c2d30f852aa64eb88b30b32187a370cd3311a5029e12583a9014e1b82553c9d900aa047a54ec5111316098a465c47f11960c7a224c44913cd288e2d287cc9047243451188228e8f30643a38c1a8d9b178463a46b793ca1adc54e86cc90df34e469d818110dd28de4c489609043279c4108a370b8929e636886a594f21a9206ac78b0f3227d202ec05d01a92a9600283208faf1d3c3eb4aa385f60a2c0608284911f279444784b9152f03842394a91897211d2547c56312c12a2e17d8284911f223c4f249fb813e27ea4ddc9e502fa26ea544c299052627ca13dc09f04f5139606484e4950b1d4c1e344e585f61392541c7510ea60c72229cd3908a634ea540c9e1098e01541bf4a7f93ba0be40dd84f294fb1df414a85f094eb275c50b8a750f6920e664c82e7192d0da641c83691482303a1b4c369184d290660c8c1b180e29046024a7b8ece20ca539c6930fba23b64768a9d11dd29c6288898907a5199632f866506410bae175849a89b3144426c869894df08ec223893494db024c172826314860982018c05300620792533c4c30972155a532c13702920f5219dc33b064913be4f2852709dd1636401858c9043110c4104a618362031a10bc8f1152a23d2109c217042627ca52fc31f062e024403cc085012e01e40614a5997e2185c4ed8c23184a08643e7cc05085d15962b282c48d9f1f3c3674a5793b6058411681e28f8708e43e14a5585aa14d4161405993b61c9c34786a480af016402b89d894a7024c1314a1793ae17943298572921326243c1891713321a3c484422584d2285c135421d843a089426e4a518cb62722527c8c111210f5e1ea8a1707ad0d3628a834c949b0b0c51282c88e3b1c7462b8c629493153429184f8948f262c4774a458d6a0a7430f4a3985aa285612382cc932b094447d493788560fac1a189e091b306ec46c483196f62d4c1a847599a7220c469d474b8b1227d44ca88f088cf119c3ac443188ce1d2a202c40508610f8e1f18c2690730da46144759926e1d6221dc9371bd110e621c88390876348a4f8c4391a3d1eae21c8d1c889b36a422642eb8986279a173c2e713b60bac3d589d6806f266c01b469183aa1a4221fc1b3087d25be2158a38916322cc50a487d819a27c205bc0b712dd1af635e88b08b9b07542e640c7818e21f2508c74d0bbe19424b9c9e9131223544b9463593ca149c31a447d86c6284223cce011c0611e423e47bb888e1eea252c4a513cd28ee25f83030cdd11ae4f2814102aa11aa30bc6130c2d28e64548896946b215c4f3411b93b2027c08d4a2d934e1a32514c9db0b32251c29e4a27888a111c18d4a218e9e19fa50ec9e90a4613ea50dc2d10a1128562f48a14943326244f44a158fba26744274a1388862792508c44510e128366d3844c9417014401a46918f061a444784a0985f205dc147447b85f611ea502c2d504cd280e06780d1063528063ee87f48e2b1c543a549ff872a0e644f945a7885a25042f382191809016602c85a713b909ee4ec811b141a09ea03cc07900fa099a49dcd930b6724ec6d185b293fb22943254229983208a460d409b825e196c4ec4097812e02bc1334085810a026c13349fb8042006417d837090cb275c2678a750ae51cae39588649083008400c83170146030a41fc83f108223ba37dc021003e2e445c7813d025e275c48e89d8873334e41cc8d3a872b34ec69c839513c10e661cc89e088971bec22549f992ee00a6401802893ef27a427d8a610a0126fe4ee81bb137d04ae095866b13ad27c64bb89d68e931d245a9835116fa2dec48e80c916ca103a3a4c9d716ce2d4c3a441ab93b20bec08d41a7834e06ac18d49ef82a60c7a04ac263012a09a24dccc5f18e9241e4ed8599120d11be4f284bb08de29644dc49ed93ae2d9c3a4429f807e08540f3411982320a7c4f94317852a0c5a4f5c50f0a0911c6234814b08e1278e45288e50b520c724efc2c914460b024eac9e511aa1e0c2ab49d3918219d24e8c2390acd0d7e4f0835f14aa15aa2bdc57b13b1273e4eb87a5139127364d383e893970bec14c851f01560a2a23ec47d13e527264eb88ad0b321ad22afc5310abd271e0ae81e68467276c16c86aa81db019c03580ec845f08bc11989f2938b0314063831a938724dc6f349c1815626d24dfc4c107591e4e3c989430d3526f62d488931006158a4ddc9e5097611a24dcc9e5097611c223fc47f1256279208ac1151442045a3ddc1b70f7526de0b188ec936b0fc452a83ee9367)))) (q (q (ReplayFast.packedGroup 6 0x2dc409e4337809204cc1e04325866e0c92555c19f155525364a6860c972b05841364b939a62351a5c6c091018529263ce878d0b1122de38a8d97116d026e4ec809b149126ae142807d05191a5e4d58696971731d43744b8998ae0c223edc4cb0f061f6c190440584a2155c1908005170d0d5e1ab84049327264c4eb4b878ada143c52f4b8585a6091c1644b018fba155c58046e38d461b8a5c1c7331b061c546cb8a0d081337bc4f28ddf055610225c0c557099622c25bfc5e70c852de617d82510ff51bae2a885e10dd50a962d282a496c737d47058e07108f1c1430888468fcb270c6f18df91bea382c70387050b611f6e3f287db0d7d281e02081dc904f292c4138a0c8d03078c503868086d70dac5734a5994b22b9a57ecd4515f92d7668c8b6296b32d641fa4a6394c622c25a5c5e716ba306a334cb91171e2d2c09e45b18b76184419a8669086a16c41ba4b7782c623d25bac30105992dce197886e969b2d344ec4b5d97e22d744ed4b5596aa18325b8c0050cc9045608a89d896df2d944eb8bf113b627645bd891d0b4d2db621d8df885a30b441664b55967a1baa41ccb6517e22d542f3800510712dae2e0857a96d3277460382190aed096629a825896c734b45a844df85f6137a5b0c5e118e92d7e01e831a8403301c1008c0496bb179c2d386db18312d6e6478416919738044658e0296b301fc4f7c06d13dd2d5e6118ae696ab2d944eb8bf113b6179c2d3883b0c112d4e2368c1a95930ea4564429181460a425a8cd4315f92d3e4f4898f0ea619fa5a6c30507c12d2e1978664969310bc2f342498492092c18d4b4785ea001a5a2c07d015e26d25a1c8a511252d060b081e4945735ac6bf4933819224ca143ca43050d199e11d81770ccd09961328a2b04cd2cfe2f38c4c967b179c323482d89ba17ba3accd391a761d6441689f4967719a42d84b399a3634b259bcd4315fa35aa1c8cd39072234ea466c8cd15f92cd62c3897c8cc7168c3314b339832306c4ac832d0e692cc66bf893a8bdf0fd41f8833d0bdd2cbe6458404965b179c6268c5e82b30fd403f8158965702ac5514b299b061d1407b8715116f28343ad89c31bf2382c38288b680b7015c02d481586860c92307c60f0c1910263ad89c3102a1022593ce01140a380a592c7270d1e1aa2569cd6d1afe153c6c94a1195a60c6a08ac0ab0229168606482d50cf916362d0858c8bf317e45084b239a220eea590c6f30de91a5e3d98696963f0d2c17b4b1d8f9617c258dc0050b81027e04f831e9633164c3998714961f301458789dc962f17ac1b84b0f929e2c3a55bc027156d0a2618b8288962b08e448648478b7619a44234b13909a0c7c205cd8b08163632588c24916092c3e2f388a30b4d23366928d1b1a5a2332586c7db0f8d2c2e299852907d12c26544877c8e6b1cd439d8320960f057453742a798d60a9c63641d783ae2fc2582c15d0d652c0e19683209603132c42745bf90ca15cc2cec59d03b9010e05685be804b00940214ae585a20bc41644847866a16c44234ad38916180a388c7110b6123ae45488c1113120e65728ad28b4f2b945a985a6886f2d4c57284368b8f2b945a988ea8813171c20446f59a9e1bd21abcb5315ca0d5a398cd4f0e61164e6a7859286b32d4c1ac43e59a9e2d4c572883907c915465a98ae50aa115de5a98ae50aed253e5a9894e8c1f2d4c572860e929b2d4c572894c92832d4c5728940885b2d4c216435196a60d422f3cae50bcd1c6e572871a80172b940058c3f18a90cd62e383348b63171c2d84afd9a9e355a574cae518752b9e5728c389497353c6ac4043808600d2281c9e90a06292c27d46298b8218a22abc9e50d4224a42ab4a49813e045a1ddcae51a9e2d4c69283ba916f171c38988b6940b232c196888c8313144404983ce82cf14c415e82bf13c22ba44f384b90572032c0668a4915ce126c33c827906920acc576871712920d2446a817b15221acc495816702c62bf447985111316024c3f08a05079e062420c8a8895ff024c54e4afd95221acc57dc92b02c6085a574cae913cd2be629889ba95ef2b945a9894f0bce23144a04af58c8e1ba63748404944327a44c58a2095e710ac46083ec949327a4292839f14912bc6073877c95df1a1454f869495db109c2b04aeb82fa1df2574c447088a14d2573c8e313ce0d9c2e1459b98ca18fa10ec59b13c1086e10d821d06a929de3e487b10f0d12d62678a7709690aa64f486990d36161a153c2a9054e0c7a572cc2f048230c2496cc5718c624b2571cd39105234ea570c133022d2b7e4e18df885df13741e842e185c20bbc34647c7924e23da0d8c1b10f8d2b76454884e95b71bac306408181520e840404ad985f6280c3fd40e181c203d43be4ad7862e0c7c048826a95ab249c4c6430d87e6287c1fa42e385c60c344d44ad396a619cc4ed89590df6169a568cc430bc2312c4dc430f85f606b416c80c90a9a0b32176c2ed061e26a2567c2e511c12b362be89a89597252424f4a8b862e1df2535c3670fe227824f6cb5313b22dec48e842c851f0c5c147440f96a6103c4f64309989a317c36642e185c20c244d445b78a5216da3b0c0ab151515e63d58d3085df07ac4f281db05de1e0c4d442ef800a0bbc3b0824113ce143c4c688f111ee276c0b18949035a0b4c1348065062d13f6294839f0a1e) (q (ReplayFast.packedGroup 6 0x1f7440e43a58a4609e21d1c86f065a114a1bac83d14a90d5e4ec8b7b16950cd619a8374862b14a42458504854b315c1ab42819b261132136c39f0fed06c649e892311ed010e4f38043098227820abc15d02ad021e4ee87b10549010e4f089db1742279c4ee8043091a021c4ce89e5114a1f7411f840513ca06c424c84e513a627620d8c23f14b606c42278451092211dc52a89d908660c520d8c50f0a060e8c1d281b10a1e140c1d1823f0a02024c172828108660c544ec847702ba09b45884281847e189452a82811621101629483c7073e113c228849114aa10cc4f185df0b5e2e7c427426d84ee09b218ac8a50bf22304014889a810f278411f89db00860b944f3848d13ca277445284c31742296c2ab85a313122354049850f078e29b44bc844f0922120c0b18405042e27643d889bd0b5223944be88ff062a021c2e98523007a10322d1c9e7047e13f22c2c9f11a6115766a3882688ef143c11f8a6108ee029450e4557847e0b945638625035a0334065852314220574588809304de09aa271cb7308a512664528a36891b279c25c89e0887b148c5084421815a2972206c9db05ca277420686ab042e123439a86630f050c563e48832810f0ca404387c9063a058c18a4405818e029c18d41a983522c121f3c79f0f360c72021c9d7008625da103c949040d0c2e2f28877109d07c60d48b068087275c02189dd114a279c26188031002278425c89e503e222c4531843313260c742ca85af015a10841cf8529136907c64f389e109722794400880313ae010c4ee88a50fba130c5d0830b13ce2e844ed81f1089e1144248823f175d07c6287839f03e10c2e4ec83c708921244241830b131208fc27e430b87ce213c3fc850f16020e7c2008529061626d44de8897015a230c45e88870bfe0d2c18e840514ed10864f284cb10b2217435b44058d4629242c243e793ba27643d889e51002200c4ed80990bca17743e4831d0d46138c36985a30f06085c0b182d314ae078c032846d09ba143c0518297106e030a1e3c50f06e70e7c0f8436f85a6098a116cd1b1a222e5a0a1cae91705010e4f3804314b62782021c9e713ba22942618ba113b608b40218a690906224c224899d0fba27943488451089e275c53189db114a200c40089e102860e7c2e689d910f6094429489b5015a02a429183e7101e23bc2fb87eb078e1d743da422d97e225541b4800b180a303c5b2840f085e2b9c628871d1906344421a8d9f13b606b470a89d7114a310c5638b8518962894632863f13b22dec5b78b5b123a2d843d58b2f1a3234cc37087250e620dbc6418bf112aa0da46028c0f081e10bc5738c511886312c632863f16b61eac005871d086a2d845978d191a661c94370873113b62b1c0d68b85144a276448e8b7b05fe367c70a89dd0986278469284b91a5a27946f78ddf05562ecc2248483080a35dc29485e115c62ddc6c1874501ee1c54506875b138610246fc8e431c1613d438285bb084210f459d86111c0e37d46f185b315a6315c3238b2315b6306460d86f3045a1bd41b98d3886df22644758d7713c2349425c8d2d13ca37bc6ef82ab176614a42f08ae316ee360c3a280f70e2a28343ad89c3081237e47218e0b09ea1c142dd8c570842191c21e8adb16761bcc3088e071bea378c2d98ad316461bd460c8c1b1a720604116836e87cf275c2f489db035a285c2ae832105ce126455b82c28287275c4528b8104a22b6443d89d88087275c53188b1035a22943ee849d1292081c2ab89e502860e7c44989e5133a1f7440085f713c214a424989b51506010a0a1c7dd133a050c4eb85e9114a132c2ca83e70ae517de18e879f0d1623ba2e6c1ad158e28945c24557897227821b7c36f0f450dce1b7837316b110164f289d913b60b4c3ee88c10bee17342ab8783080a201c479816300c92ece12385290a1e0e7c28249f78a2226244fb47db848e15d22abc9d913ca23042ab85cd0fb51ade35086b6975f0b4c5d74bb1884210f2564c52915912ebe501867a96eb280c5ba4575873e15d25d6c5e117e225541b48c43189e315c6318c79181e276c20b8ad105a62b9c21783510e9219f45bd4665972219945c74bab86a210ba5d4cd31174f351c5744b5d96ba35aa485c19f12152e96287809304cd2e8e56d861a9743279c2a64b9f815a10044da4b9d9bca37d470687050b760cd41ba8b3b0c2238246ef86fc946f26f451b4b9b9a222e5a5a9c02506352b8e60289dd17e2276c5a88b9715c60e445a94b2996ee2ca25b0cc431896190c5b04b999b0a365a118cc190462306a5cbc61b15fa34943794b53966615dc56d45b19c0e16c2525cc430aee178456d472196a63062367c8010d9d10e63908438876f0edc21c47238e421c8a21ac3b70e450cd619a843488430cd4210473194961cc25bbca4b1ae12ba65258d6e87c70f8c574436986d22ba220bcc91082d2b9e6128ae68b7f16fc4eb47a391821e8a592cb2513b50c3e128830e95f32be44f24aef95de27a227ec4fd13d116de2db89e8846708cc4ed498193c210ac46089810ad5288e3648a228d2307a43484937918224da21fc1a1087d1dde224877688ab112422a44b5896a275a062c8030f99029e06280a685830c9c16040b7817202da375c163126918365bb893484971bac30640878496021c13140a5810e02925b8cb91171e) (ReplayFast.packedGroup 6 0x169c4ed4baf869216fa539c1eb03d2220c33289d8947f0c742d287de85870b9c3c882c287c70f8c60c836912aa2fc45f78a3f1835295e5118bc2841308244ee4a0b805229ca0dbc1b713b926e611c8bae9283250452b497b8022282a116c22d13c1235e3cb8bc48bd7269c2f547e791ae1f9a45ac78f11691fd626387f490bb26e44f047db90ba277234bc7db13d115d62ba89e882af08ec0ab45ab92a61a5a27cc9e90b5613e2363c97b13d112be1b38bb681871b1c257408f811e030a44dc42b1135029611e80a494c30d945304ba997521aaa1bbc37714b12f661288ae4945b28b44f44bd7803a00641134bd58046007c11345bf8a620fb2267c4cf05ce16fa5e9c04101dd2cd6288898b012625e2317c62f166918b631684b497a30e24030837e979f2a243be494591aa262c3f5469b928a261434d4b0f92a20cca281c9e913ce140c33f89e50892170a55dc8d5145902ee05d8aba8cb3261432c4a97961e2a5a1c8c39113d12af61058a33157926c617c89b0870f27841c38a0f07112f360b1815d0a791ea628189e88d371ea434d4bcb93c2068c1b384c109352f261738797058d2f1e03381e4869b12ac1a64bc585ce2c5210fcb6713ae2dec4ec85e70b8e306460d873f043e2dc2343c74f13161a6226dc04b09b5074e4ed8687120d07460e981d101dd0cee193833a97871f3402b89bf13c11b3e4ee81bb09820be4104c2090416012c3674a338416014c1d64205946608125e0c7910d6a133c2ca85e30f052efe120874f0ad12ef6215867481db278402580ed0d491aae3558a589777276c35d80589773262433f411793b210a408b48f58d26262c47a41b9863606e4028820e976f0d2c1bf4bb581220992245c23905a615b21f5c0170022122c29483ea97672784215848f141e0e1a551caa3063d2ea65ab867314b12d26227845109ee096254bcc0513ba276c5f78673169111a654b846894a70b54287824714a52e86123850f11711f9e3e887e6973f1af4278831c9713275c456887a970b278425c834506fd2e0e3308d628dfb27941a4888e895f1d54257460b8dfa182a5c0c099012614e25b9c36513c122d617388b504c527160b8820b01d61df208fca450e5501364ec89c50636013408f402b80da00aa5acc38d151122c6049897911610dbe0b1836e96970fec19e888696231a4c52348b18cf222c2583c98b12c12c064a484a0940327740d184c114012b8e4eb82e5007e18f255bc9dd0982015442e4a0b8372282a355c61313ba301c60786aa956305fc1424aa9803e006405084dd07e122a64eb85e91152133a1dcc3ab0771087e397821f13b929ce3df831c83c30e741a381e081870ffc0508123018529a602b83da94c715343424a57881e184c6078b57171128de4f28347088a2be2512c599128e1bfa3a6c74d0ca125665b3824a929b37bc4808df08f3712a424f46d198ae2532340c68113b51a964f0838114b60e1a06ac9db0ade1aec36880d50d491b464ed86bb0ade1b42357c08b0d5d089e60c8c1b12b2276c33989dd044e1e6a2f5c533015617aa1e0c9d900aa0c1421483c0943b27a44d38694942313744d94a01842a012c10448fb85aa08e447d43e59886315c2f083e4939b103c3098c0f16ae10bc2f38b61188615dc2f086e88b2f165c490403b93fa00ea4dcc42907b524c64f48989126126762b187948c5705f431549938bba2aa24c7c7b10fa524c63b3867e91ff2294014889291df2d1414541418ad605041bf489b86960dfa2eac8d513c90e462b1867e84a7164c399403b8722275c45985990f2e00ec2ea839113ae1e5c45989470fba166440d8253148a00ec44d8449088627943c185fd0d1227e244dc89b0a9917564f4879f13c50e461c889e913121754224867f114a26f2367c171063d17561c889470fba22942ea86cf06b90e461c8854c91d70b945f74393862e0e4c54448b783461db410748b194c20c6a1c8c8a5072227a44c488b1089226f433f48b1928e22943ee85d50d9e0d721c8c89b089e11441c8489b89821fca367c9e90fba18044b9899911aa23f4367856291331a2401446b78f821ada43bc68f125217f21c8c1bb0a6a0be451c422d96a208b41c88181054e2b6a42ec3050ced1b4606a86d090b322cc500483782c61e12419c99d128e29ca413c52f15d91fe64c7850280f30c5c03c831e89a7134c3ca47f58a620d2455847e58f2e1e1a3cfc9470d12237c29b41b7836e0c6c02884f28f37087c18f46e19a321b846998ae90e4a360c3988745116d1d764e689e88bab200c2ea473593e62a2416f8266890312041d140e981d209820dfc8c10ce906de0df81b68d6f1a2434e46ab86ee23145ab455793b201541828556888304a4220469f9c2a1c12341c05106bd198e347892911e5195601487f4811b1a3c2e04079811a01e2290c52113e518fe4f28525113d17fe17281d904c517e62908aec8bef02a44da44c388121eac26145e58a4e05f414245d38a4e24c22d7cc4b13722cba1bbc61716ae0ddc573427b93b2048c13d45a3826e05341c0455d8d3e1a0a2abc9d908520452226cd7715a603dc2d9844d0fc906de0db831a8a071a14550867e8a0331d420b44e58f562ea2261cd310ab912664eb85950caa1ad2206c40f0819124617386b4891b130c4f344778846084a219cd470e61103630b8b56880b))) (q (q (ReplayFast.packedGroup 6 0x5be46483891596127c02b87a302a60e3c1c6813507da174c05680b9016a193c3be8627179e0a64284816f1776098c2e0809313ad0ee64ee86ab17ba1b2c628892d15a22c7438e8417059e0084205843917da2d2c09a85d3016a0ed46b185930e661c542048a0d1b2e360c5748b931a221eaa1dac3b50766098a076c68f16e1017662b8b7b06a2184c1b4800b0bc21c7c6218c4f1c2a279c017867513b234946cf80d3085613e46bb82b9055e0acc15f8d1100ba0d9c3a688e3017202d46b1897714fa153c4eb8b6700360604049813d04c60d641dc8ba901da10da02ec42b17a217c453e831700ba02f43da4437886e06123dac09304d500be33a842b005e148c4f346358cea18d4215802f0a46279a31ac4f90cea10ac3da877301a6279415e82b9055e0acc1fa8bdd0eee18d400d8bd10e9a279c05a88b513dd1ed63b9867501a6279415c82af056604d427a8bdd0ba61ea419580b50176144458c8263015a275c04c86510cb918d61fd84dd14fa0c5c1e1c0bd04d20f0c13542b793ae22cc3ee87b509320adc19045d388560c6c017c02f1825034e0b389d712ee279c25c80d3057a0afc1b3849a81a7034c27c83490cea10ac22f8aaf1822279a069c0d306ce059c4bb89d681a7034c25c89e681a7305415e82bf09350176464802d020e07ec02d805d01a513be5e8831e82b30564239414b93ba279431a84ef0296174a392c7251a4a34c2617c8ad112530b602a8c2b89820dfa612c327184930a64f384c1141d0fae21480ab06860faa613c40f085d2ff60be8bfc8247308411340a182460284090496b93ba05f44b547cf8f9e20e2612c023003a2842611c7d9124e2a1a366c6cd165d308609b814f07e9307e6078b5693670d544d94ab58126099c5d28ab4943b235450e4aef931614c44f288d517fd13ae29984eb15dd18864eb85c10c41307617882fd13e5305e22488d5092508de11b872f13b52fee0f8831a87e3318c63c40af93d209445fd407d80fa02bc1f84c1589f2279433a842b13c20d242988aaf1822279a609c02d06fd30464f08447144e19e401683da978f306460d87370e7a27d25dbc8f3176e23da4f7c30d07fe137401886a513de2f1a606c42307f20c325f5cc09064117e63a385f896330ae41578535016a2bfa279c523078d130e5f589d688af310c2f0860e830f289c01684f281b32e3c33280d9181106166ef8c4d0b361c8c26187291631035e0c3818501ae115c22a80150022034a05fc0e7017e1df2545ca3315151ede3db89449817161c4fa897f12f91b2e4ee89e109820af4159804b146619dc3a689dd13c2130400c801d00961b3c015835e88bb1124246845d0d951186224817f08c21b124f5c42713e5149629289ea936f058c4db8a9f11e5302646a87d907b21f1c0b18a9c96d702b45b54c0386862972600c3c70cfd09b613689e897ff14cc294869897870a5c3be44c39c822f0c261420b82ee1dbc0e6820a97d725143298be8932f279c4cb84c102ee283a2e1c80306b513e62e189e917d60afc15c852909f1170e5ff89d717d60afc60089e717d60afc15e88ad13c2192c2e14c0193ca235445689bd078e28725ffc0c913a627622f2c04b042a083a2e9c17d1466174c2f2807d02e5039e07380eb03c52fa63c88be897fb2ff44ee469d8d3a276a514c9dd156e2c0a0edc1eb03b61fac4a48278932f09e44f38b0309821acc55b85f302c6265c0e68a2897fb131c1d64bfb93d2149c27c419d82ee0672192c32706492fe655b8a0297ef0c7401487e697eb1f641904beb97d6274c4ec4beb93ce112406480d1019e275c2918a2713d227945f58a1d0eae27e25f9c76d13b52bde5bd89d915ee263c5b74bed93c23494437872897272784692886f17252fae4f4875514392a1e47b8a8711e51bfe34986fe97c322b45f0474b82c61d2a2a8c5510bc21ba2273c29509cd2bd64708af489b314cc26c4abd957a1df23a6c113005e0c6a316c9d70f22176c3a6862d0ce92fa62f184b497cf178c1904ae193b61f04483c9470d26241a023c9d9008e2b82326c0ad0b821932578c17115e1086e10d820889b7277410a84da83a7276c36081d28d3b166434e4b1b96360c7a5f2c34317652bde60389dd13ae2d9448e8af690eb276c3c7887497c70cfc247439b80920e6c2b542db85b60b32546ca8d0d4d156622488d50ab101ce03982ca8dc3358c2a786e097c300a444a434d88360d323b8c9dd0ee208322e6c54d0b992f7e4f38367094212e44f04bdd93d22354510482f93b6166443a46c3833200a43614739905e1ce45874b0393ce19e43f8497592ea2782507c9e70cf2126a106c9dd0416283c10645f98e7e2c0c11345498a9217e21f7c34107f60fba0b9cabd02e60c7a08ac2fb02292f6e3b38a209743252413c44c3882e130a177c8b905dd2aa60498ba095470e7c33f4a7189ba29c2109c515042517ae29985eb15522a8a5e2c0ab051d2a064f0842906922a02202c8a508092f0e62b8308976f058c57f4287850e0a125c6c2d5107a0b2a53dc5b30a9e364a411c84310451efe049826315fe143c34646c38d861efa499c0a3171923ee47d8a3d1265038e5b380e316c928561698a148be70c1402a820e8a4307040d2816314f5146e28d85208baf175c2f98650952f27941a4871691c3103c54b45c784720b5447045a78b8e) (ReplayFast.packedGroup 6 0x275c43d84c317822a544eb898b0f2223c435a81630b3900be4eb848d13ce251c2cc84c113ba22b43d886bb0afe156c1ee85c101323022000c7d10006279c24184c1000206cc0e0848d01a62794014898300b606cc0e0802910fa260c3e8800108920ae415789470c0a00bc4eb405b80be21f44ee8449057a0abc06480cb163214d444989d90a4606c405a88a111561a343d8867f03c624442c3877900b5017e4fc89d680b71cdc369402f81022c645db852311fa1a32006c2b3015602ec50140038cea00bc06789d90196275c03b807100de0ca406989e5085613e415e82b9055e0acc0768675005e033c4ec80cb13ae01dc03880150026003422480d3085613e415c82af05661ec404681690e9e1dcc001853312da0a2c14280d701820602001c10f00ae27644eb89e51252249c2e0864f022613a422a80d708b2017c001804b09ce06043be8183062d000e02b892913ae276449385c10c9e016c001878304fa12d2089c9e51252275c4ec89270b822c5c001878304fa12d2087c9ad07e60fec1ff8113063e2f441b38976811b00bc33a80cb13ae10ac04684af12ed023615986750572034c01780710196275c06789d908920ca445e88c313ca023433a80d313ae22f446189e51252249c52488ad1306188453b858f0ac502364d48533133e2ac417b8951011a043c3aa89f881db277414c80ed0032007451984db009608244ed802b0f2e0e041a58947115a260c60487c100b903b621580ed09d200cc4ae40ed889210ac58b853309ba0fcc19e80ed00621b1a14cc9c513b9060e26e833d07e506060fd818282d319d406789d9118622f406589d700e20ca406982b9056605a41a5810f13ca1e34524879d1352161c299895115620bda0b4c675085613e43ca8aae821f260c53b408d8f1a1e744fa4033814613a427a88ee806314444c583170066297a017c02f067a0d2c22480d3057a0ae415782b3057e00c44a4894713ce127c1b3874d06f202e405a8451075a01941ad851113160df2018c02f067a0d2c22480d3057a0ae415782b300620d9c3a68379017202d41d689e708a212241ad851113162a74134809517020ee2018c02f021e112406989e513ce00c44f3802f067a043c1a584490572034450185230172260c0b786950cea10ac06489d7115a0cac15c82b30eae158c0148bc50b1e0e6c40f403193b200c44c48299065602343ab89e2811b11242288bb88063279c017810f06960af415f8169019a2c6429a89830a460cac05c8031011a140a018c9e7005e043c29a80b9057e0af424f833d05720abc15989db095212ac0184169857a0afc24f89e7005e0cf4087834b01a60ae415782b313ae05a43cb89db095212ac018879713b61e443c6879d13ca19d421582bd05720acc0bf88bd1186292423082f70a66161c4a8848b133617c20b4cb65081e184c1b4800b057e13e44eb88ad123a358c15e849f1c2a279c688854f005e0cf408780d313ca0aac6f78ddf1aee0ae415782b30932130c6218c4f0e3a367c2d48d2502d2275c6cf8b65081e184c1b4800b1886313c38e8e1513ce153c6ef80b908a2390462b877d1786178414a8a8b18c631e43918bed0b261ccc38a8409141a365c6c18ae917261eac20b8ad114b226f44c7416994060c6c5bd8323005a0d642b1835f17522bdc4968b610e46105c3d587251a62164c39987150eb605a462b85e10c8e1ba468c86e111a634b47208ae909d213846c18d97141a270c6fc8e0b0e0a16ec5d88b3b0c22381c6fa8de30b660d4c5a881810be20c5c019416982d20eb43d887d313b612ac41383930ef90df6134809506f90ee6032837d81ce0c7a1adc98313ca279c15e82b9055e0acc1c886c90b1a0adc4eb88ad14ae163c4ec816f0d3226a43b98a450f050ade06489d90d7a281c1ad42998fba23dc58686750a6a275c15b88bd118629220b7c5330ec103b65e18abc811b0af415987570ef2158c5568a0a80631df4413831707260d7c0168031016a0c6a02ec9d713b61a74046857e806702f4134402f98ae00bc299844909d21a1c621871b0bc21c7c3a4861306d2313c06989e50c02358c27c8a1f0cea10ac6bb82b9055e0acc15f8d9f006600bc299844909d21a1c27c8a1f0cea10ac15c82af056603244eb80ed143e10ac05c827714061d3409a837d061a0ffc02e804907860c7a076c77d052a05bc19580ed009213741f984eb0eae27e20b7c42b14061d341be8bd1051d00ce5bd8033005e14cc22484e9026a13ac3638b190eae1d544fc89d680670c341fd811302de0ffc692854f0c2621bc26e8bd1009600cc1b38c05171e303c4bb8ba91a22385421b416f91921d3405a87bf01d9044e00d829507860a3a076c9d70cea23241b3897680bb10ac1bf402f89f20ae4017876112ae02e409a8a02805f38544f3802f1c8219d44ec8d9f16f60d4430983690016034c4f28ddf09f235dc15c82af05660afc62b83b9005e034c4f28bdd00ba0014011801d13b21ec470a89e7005e18d433a8b7b05660afc215856109f20af415c82af02de008401185e118ae0d4430983691886313c6318c7900161c7c688872317da13e42058e411b3e11240698ddf1aee0afc1b3874d0226238c1958d6312ee164c4eb8b670e662c6433f87150eae10245068d971b062ba45c987ab082e2b4452c8ba9128e1af41ac80ed10fd)) (q (ReplayFast.packedGroup 6 0x3012043c03300861d2402d8001057e0af413c894900ee318c06989e5115a16a45ee85e118f2344415c80870b1e16642b18bf114b21e1c56887b1082e27645be87ab0192033c4cb87cf00e1021e02d8087130a00cc45680d313ca235402180010cea10ac27c82bd05720acc15f864b137a0bac3ca86950f0e0c643d889d9019202ac35a8a5d15620ac458f40bb98c631e4391408d8fe2055c0b48678810f00cc456805b01a627944de87a880ef184c1b48c51189e29645d48c430f2e1aec2cc86ff181e1d3c3c3870d180901c67208d111c2a034c4f28d9f055637bc6ef84f91aee1b84374864717ba310a02fc563131d016e00082bf04d9010e4ee8001057e1fc41b3897700670afc000826d057e0af427c8d7701a627940008b6713ae03244ec8b7b0cea34944f380431b3e017c6b180930a9e2354207861306d2002c45e88c301960ae415782b31c2a09e44a4805b0a2225fc4c2898b15fe17fc45c8c4302c62fbc62783770e3a00cc1b38a5b0cf2192c4448d11016201c43ee87e1115e22b40c489d680e3198c4db80d90746248c2d380d5030a28cc1cf8a7080b7385415f82bd09f235dc06989e500022d9c4eb80c913b219d469289e70086367c02f8d630a9e103c30983690016032c21582b9056600cc1b38a5b0cf2344402d88d50d7a0f1c3638391087e1f4447e898c80b7277460386ab00b60a6433b8c5117de012c1b6871d085e003469c821f030900ce62b8001057e0af413c89491c2a13e46bb80d313ca2d9c4eb80c913b22dec0218d9f00be103c309836900160ae4157849b0fe212344ee8c050f621f5c35d8c0f18860f745d483c70bc2313c4968ad11c821c7c20b84390066036457a406f91c2191a02fc8d5131230043ab875511fd010e06989e500be2c2c4fe898911aa000415e82b9057e126c45288e50b520e441cf80430796141202fc9db13ce275c0658001057a0ae415982bf04f201bc4ed82bf0002279c15e8279095612a427c89d701960334069867508560ae403889db057e00046888e1509f2153c6b18b67081e184c1b4800b14b2314438e8bf113ae03246928d9f01a635dc15c83c700be122c0ce815d180a2b3c217886f06ae0612038ca0f0a6a12f41a1839d0c060c3460683fd077a0efc18a805f0e6901be4ee8b030982082a02fcbdd13c9016e0ab89dc8067358c69289f10e4a34c42c988d3005f377c0374001800227a429482b9057e15d2006c529073e20b2001c343026a0c32000c0010006123406989e505720abc46389dd001a251c35d802f0ee61dd42b183dd0b1a1af44ec80c90a7227245c0829d17d500be0018449118e277400686bb128e279c06989e50cea0ae4157802f001a000c22488c713ba034c4f286bb128e1d243098369001630146078ba918a21c7424689e71c2a000427c8d7705720abc33a82bf019203340658d9f13b22dec29188c30f621af43f28787177234941ee839116ce1e643c58d6301b225fc47087590a9e34440c2402f93ae14e401788ad0f2e16643e9809913b21a6c4e48a450f661eb460480d1019e0c44158872b0a4628940b1868f153a0c8439c82a8801b11244f3800d019a032c2918a210892000c24689e7001a033406585230002231c241805b17720af427c82b3055e0ae405f89db13ba034c4f286750856024c0198449000612344f3800d019a032c2918001118e120c02d82af0572024c2b389db057e0d3425984bd09f206641c8877b16321cd41a18135181900ce3e4803303360cac06186a30a420dbc29a806509b204d4416403393ba03244ec87b1057a0ae415782b30f920c74014803280b7277406489d90f620af415c82af05661d5c3aa87790ac600a44f180338b4a021c15b86d502fe02d4119877d0a6a097c18b8135184900363a48003118e30145f8842f13ce13e430983690016303c5d48c510e3a24b470a89dd18ae034c4f282ab1bde377c6bb803313b22df406880cf1072367c29183091c82105c21c800d1886178432386e913e2016c3ab875513c63444370405b8e92184c1b480030892231c6028c0f175231444968c5713ba2fc4217803316fa20e4184841713b200342f08c430c8e1ba44f8800b0e3a10e44f380d1019e148c7208d9f09f2034c4f28e15055637bc6ef8d7717723444370400d89f202ac33a842b0e9e2bbc601800c8067275c45680030892279c24180d313ca0af41578675117a230c019898b0e9e2e243db805b0f2624f432b862e8067275c3a480030892231c6028613181e2ea44ee800118ae19d46218ad10bc200cc374864716de191402f899d0d92200c3e640339b3e1d2430983690016000c4638c05181e2ea4628871d125a0af415f8bad087234944f38e1501a627946ef84f91aee27c43928d3111a61cc40198b7b01a2033c2918e4100be14cc300806e80671d2430983690016000c22488c7180a303c5d48c510e3a24b415e82bf175a10e44f887250cea349469888d30e62367c4eb891d16ca279c24184f905660abc15c80bf17e238540008c5701a627941558def1bbe35dc03884e909ea00cc437807708562f5c416407788ae23345bb8d830e8a1c543ad844d0dea344437940719b3e27941558def1bbe390459488cd08ae2f5c58987330e2a10245068d971b062ba46b1898911ca0e42037cd630a9e050a02fc1050cea003409a893680b7) (ReplayFast.packedGroup 6 0x4164ee830102090ad601482b489db0ca43e044db80020b3226cc349085212c21c9c393072e0c5a1c9cb59072512be46a89e9073e12ba269c3cb125912c64f086790b9e0c6a257c8d513ce08244f440af93d21534057448997aa0e8a104c527047e082223fc7a5105d11866138b3c88b3315c2f0845598be14021a8c35116ae2b9c5208baa889b0b5c6078ae7017e2fc45d5440d93b62fbc339840c84670edc59f8bf10ce608cc5f7408d8e360232184c3c307961c744968308830306044f4443f91aa302a21bc9a70bd50d6616b8358885f3524574441d9a922dda20bcd490e61103e6a38b76881727c4392440993e234ca201c7ab0e490fce3d58d3287d731dc59743e387c6313a1eec3e318a1002e1f1800a86d30da462743cb86d231421e1c36900150efe2d386428773169c32343b78b4e31321d6c40f0c2d0e6e207861286a30d4430b438f928215420b9c17313b906160c28216854b2504152437d8d761eb43c5878681cb03944f34377815611ea0b4c16913b90dbe55d89e886d728744f4435b977227a21abc68713d10d4e5f489d6822b04544ec434d85d20d3218cc19b0d8508ee54989e882230bfc05681110c9d04d609a89d6833b08ec0ce404385aa153454c804313c10c5640087e686232d3c27688fe811b1c74046430996b60eda046c08d076d0a76214829c85d7315c2f0871e85af0d4430942c59062184a15fcc570bc20fc215ec343119106260c489da85732ffc29885d4856f058c47642b5915a224a159ca7913b503ce4eb841d01e50ac661689e0855f024c4bc42ad897e1582154c55513b50a7e4ec805516990a764ec80ab05f62cac4ad42858c162cea13ec9d901920bec13d420593ba131c0be81c1060a01541024269873e284212ec5e115b5095e4c588d5128a0c8454a86908493275c2cc8a44848b3804701893908fe306460d8bd70bf22c9c4ed873b046708644ee421f852e0ffc499420b93ca28dc5fd411d93c20e3c1c4406180c201ac08e42098a1e07fe2a684430a09079e57e8d250de5078e4f381c50b8907064ee8055098e25aa0d8c03b13b9062654686a8830b1a244c681838fa20c720c0c5591771043e221854d021d05fe4eb85e30a7105a602a857082af284c31f410f848e043a0a5c9e5144e227a0a1c0930acd04d643c8572823f2f944f04113928e21da087c39f0a4904164ee8055137d03b610283ac81cf1c9468887aa81cb12cc3cd40c7824a012409040a181422fc43cb80c7017e184c1a8840f16f62d9447d89e6818f02845f8879717de278417380e513ce247417380a117de2fc437886d90f4a1e5c0638b7b0dca306c5ab83510c260d645b280e7123a0b9c0508bef17e21bc436c87a50f2e031c5bd86e518362d5c1a8861306b22d9430e80ed0856225a076c9e106c60d0c26080d7070e2f440ff81fb162a152c2a2823901b1039e4f084c1033e0b9c17c82ad0472235c06f85350a9615140ae878902ee121c24b81e7053e07d406c835e81cb1aac1a8840f0e922dec5b280c300aa10a44f384c101ae09141218535063619e401e897a81b31df418b80d3871e2d62063c19f13c20154180842901a6031c456864a81a729341628243140603644f340c7818e2a044f289e1085201544f3854d0982035c11c80c314060cac0ae88ad01a6026413185110b52170c18e825d0f51034e2b98637112d031e4f08429060201540cf80c9018e2e341a18c2b13cd0316092803f01f1030e0cf850c814f200c51140a193ce030c1b580d306ee029c4aa80c513c213044ed81a306a22dec02a8429081e2d9430e82e701920c04050864b06fd03166028c0f16ae03b460c8c1b046e276c118835116f627844f4840f16ca187430c80e50b521f24073835116f602ac19e8429081e2d9406481ad0ee6168417d82390a9615144e589f3024e100c0908baf07da015c4f280c509a5039e1a88b7b081e2d9407340ed86a22dec20788fb16c9039e5eb8227062e023a072c7570ca2190444b40a186a22dec21480550142276c2078b65067a1db4055812101ca2d0424a40d793c20d0c06b40c386ee0d445bd840f16ca1e5c47d89e68143103c5b2835101422dea053c0d306ee279c06189e106a22dec1f589e713b615342078b6513ce0d445bd8a61014e1e4406482570bb1029e4f38a61014e092428788b081b30d0c26080d786c60dfa061c54d0185034e4608377081e2d9430e889681870ddc2078b6506a22dec4aa87970192160405fc9dd180a19cc60f40bb8f2e320c046c92d16b5021e08f85d080ef2794221814a80b712c425b89f2806722b4449402f93b6058407382688003016c06989e511aa00cc00082b9057e22b42d4802f13ee23941c882bf078d01c616b82b517ea23da017c001057e0f1c3a4861306d2002c019804300b6000415f82bd04f2252403b871d1a22178462b80bb01a6279400080330086016c4f382bf057a09e44a48bdd0bc239046b1874900ee344470a88d51b3e13e46bb82b9055e318c63c808701a62794000803300860afc15e8bdd0bc239046b18d111c2a1d246cf84f91aee30bc35d8a6b13b62fc452c8d25180a122c5688bad085e1eac39280711a62164c2f3802f10760e8c6a34087810e1dcc3cb89db17e229642458ad1082e1eac39280710b2600bc0468c1917ae073456b8021172502362f3842f011a))))) (q (q (q (ReplayFast.packedGroup 6 0x19da338c7330e2107de2bc8d77085e34643988d2d0e2a19c456f8a0d104a07dc07b471d80861c744f345b195be382c382874112761c546f1843b1bea16c2264c4c90e851d1621480ab018d1d0e1818aec86ab0d5444583d48e271c4c1d6471f95062c1a38ec251156510565ea86028827104c20a89f28e231c54388471b8fb619e44ba46af8a9e1d045cc84310d5d1a76292869c8e27231460f425586a2231412a46718ec619c2388c8250d5d1b066f185a68d5f1d6c506852515be1a7619a8e0b0ca119de38a8a0d0eb62b7c338c5251c162ec4328c70509ed10ee21d875e8baf10ec6fd45d193861d7a2d3c9c31bf516566c1874287870f0c38f45478e361c7a2a1c3c30e39002e005871c8a731c6c38e45259c821d9228ece410e2513de720871089c3390c3b244c39c861c4225bc0990ca105660ac89e480d301a44ee4493896e1d12156c30705590efe25e854687272ff44ee40d381a60e4a11fc23f13d10ede33b89d8874f169c4ec404586ca01121acc23d0ba10d5e47489e685b7096c1df426d8ea6175a12dc3ad076d020e041831a84ab0d645ab421b917614920edc5930e81074e4a584a083071a746b5417f93ae1654338404393ce060c021844313d21d3c3c0404383a6076c02180930e9e060c224898b1546096c4f289e70376278426080010076251c58887e104aa1f5c17c882717ba138427b82db04360f42021c1d3030611244c581db04b6010c0bf89e484b7279c4f2854d17b9076e0ed8bdd13c90956000829e83b7076c4f3854d1556276a0edc00113c1074e4f3823f13d1060e0c1835d13c1060e4f382550976074c0ed8749037612bc12d82550306059c4f3874903760be451c425b86ae240447a8949094509564f28bdd0e920f1a0e9c74904d9060e0ed81d313ce1d245e5803313ad05fe4eb8183128e16640bf89cf0fd61b0412a851c83b7076c1ae89e083b7096c0ed89db13c2279c3a481bb074e093c1268c28874f279c3a481bb0d5e2e845c484c284b727a43a48493073d076e4ed83a70e92279c5e581db0aae27820edc9d7115a278446a898b13b21d244f381bb00022e842a181db04b614e21d3c9d90e92279c4ed81bb13d2124c1d3819d13711d263a4835d13c11d264f3854d17b91d16296866e8bb72d9c1d641f7909a1a72021c1f700850bae00582ea82b30c7c1a0815888831094220459d8cf22f422b8c3050b390ab629782ac8a7304ac12b40698982276402a8429060a080c2b8850d00d220b20c1c9d70a7222b418c85db030619520e9c9d70a72251c2ed81d28c371cfc3a3861a8e7722f4450889481ef35dc07b473996a22ae207bc0f707c2360a398cd770e66153a1f0c3e108391cae05183ff136919c633881348de3317c1db86f1167d0a6e636829b18d51c9601180210c0507260e481d508a507be0f581ef08a51c3e00c801b0c05010e02189e113ce1c3c5ee89e48e1f27a43a78bdd0f020d7230dcaa5044d182e6888b9b0c3610722d9c60b0b651bfe1cf84dd13691bc65ea8b7084bb2d9c6138b3d04b91abe000876a8087279c37889db0f1e251c34986af13ae010a378c1a313ae2784378451d8f1e251c37f45058a3a1412386c88d0f5d1bd650282168de734b435346f185f20b64000825105991ba6565894483ef07dc5ee89e48dcf2dfc32246db8fda2b2c3f541f793ce15344f080010dce0e7c45689e50a52094460b857315561e444ed8599128e1a4c2b386db03ee2f9c31446e793c20a7c00046e183ce35aa2aacc0f0aa91b6e0ea81e90fd5074e45689db15c2074c3e886548dab1d3c4f4464798ae191a369c7e1150d1b2e27c82cc8d871d3c58346af93b61c3c4b346ab967e11622a3c547104d1a9e5a8841c8d472e9c68885788d3b180c5a8469b8b0a10ba34cc73f0c110d4e68c83528c8f2cfc3234455967e2dfa0fccc4b08a907de0fc81f70d4d184619786028ba71bec30143538812174a095c12b06a5173e21580570b9d0d5e4f488d506ad13f659d8e150c2108fe11f84fc8d2307540f481ef04ad1a1e6418000859f14cc16785f08cef11342d3cc0513ba2dec4eb8b65123a253c2d3465798ae17845aa442f91a210ba327c5e10b5d191e62f86458bc22b022cbcc430ac101664ed894700b21cac2cb83208c87024c373464197b627a226cc9e10972136231fc367115e224a03ac215009601d21f9cd1907e518d64498367104227822a1c9d906022a9a16dc54305b518be441824a8c4f346c30d461d87422afa30cc367112916b611e85ac81d303d4074461787722cf437d87208c271dfc4f442c7859628f4163409f813e0a3a2d3cb3f183630644ec8b7b0db6169a305cd7715a5180e43789e08bff0f8420b45eb875a02fc5f845e7869214c42148ac28bb319cc5d58b3c8bab0a5c5da444d980a11322e9c42f07c33494696438b93b202ac1c5404f93b2013c1f045d181520e8435745cf867a1a92022c1c50089170e45688948b4f2cfc45183b68b4b2fe414f405393ba06ec46d805314fd167605587ef1486246a1d6c3ad16ae2b9c5208c2681db03b44ee4575967a2e2a2b9c511131613fa2b3c7d915a9086e10d89dc8ac32dfc2f08ac08ab727645bd891d129d15565ab88c506a11546025835e84370ffc1fd821a8a4f22f4292c8a11139148659e88c50771145e2888517122d14364ec830512bd) (q (ReplayFast.packedGroup 6 0x279c087409d8c422d941cd8c430aea3444641843513ae0da410489e70b9a276404e80a10176100c3728c1b18961bb436c88ad13ca251c2cc891d0c4a0bfc5bd81ad05a623544f085371ac6164c0ec8b15180907664a7856107b207540f483df122e25a444b864b0aba127c32e81d9096e2a721ecc9d71a4a344468c8d2d13ca23544a383d90a6e377c2bc89e10a1e367c45682ab1bde38542e08865013222e41d18b5113a610ea310c50f0b6d16c63508b1513b910ee6bb873101ee2ae438a8a0d087616c204ec50f13ae22b44f289470b3208244f385cd13b2189417f82d30c3e0264132826303b21adc4eb8599115a187c04c89c913ce06b46048621112e192c318849f1216123404e46b7873e09cc27f465593b61e5c45689470b321adc32a42e393b6251c4eb8599010e1f6417141b193ae276c3cb88590da206c44f046d193b6251c4eb85990f56226429e420993ce08243b5460993ae22b44ed8249093227943c189470b322b341524209841215344f345b195be378c70588470aa727946f782ab10c10eee5f789db1a222c8c5908bd50e7e0e8a1b9c0190f710a963e589da8413377c6888b650736310c2ba836917de0eb449687231896276c4a389d71b3e279c45682090f2e27241248e150b52278469283bb123a274c24c865b1aee241410f83730a9e186c27189e51bde1ca44848d630b26017c4ee8c070982309c3048579174e209450685b11afe35ac5a88d2d1a320a945bd82fb0376181c21480550e350eee4f0879880bf1af402f420993c21f346888b650736310c1b4892d19062d6c4eb8d250af224742ba87230806276c45689e71b3e377c4a3810f0a9e0e7c4f2855316f61b441dd88d71a321e3424c89c9049234b432d8909043e358c271835316a21d046b58715173228341048ab913a635da368c9d713b6279c2a98b7b073e14a46888b650736310c1b48bef075a24b46418b5b1a4a15e448e85750e46100c4568d9f189627746028673184e158468c878d1a5a274c398872b0e2a1b441f5866d01ee283410447cd8f32279a2a9c3c708a2113c303892f0aa51f2e310868f0a79154e50185528f33276417d83c70c0e113c228879909e51f264568a6b10391f06173879714991ee601087b9145e2c723dbcb6516f6156c29045bb8bc2315c6218b6513ae2dec4f683b91746310c5a88b9b0e4a07bc2dd47b385f208e43e54699940616020f5cb6507761bec6218b6517de0eb462589db0ac21a640f5861a8d33310c5b28bef075a312c4ed89d707761a642b047af8df60b6a3d6c5310f711e7617c85f48ec327841a4896f071108b66928d11070234646968b7d18862d9411687610df60ee23b0cc4316ca0eb46258c5f1a2227844eb83d116a20ee40f7879c8def0b4c0cf81e489231a6c24842918a6208e417c817d052e0a422ddc5f90cad0eee6218bef05b617845604065964216ca017c09513ae00bc0328b1b099d0a165b2839b188615d41b482bf0e460eb4625845901ce164c692857918ae317c6138ac10f3634642ca8d2d0e2a1d6c4128a0d15be382c20a8d6b1afe24ec6f18df51c0e188c2dd8335050a112c37b8adb077510566218b5117361c94113865687d72d445cd872503de17e452543d19a4a0fac42a822c87772c8420a83ba81230e7c04883ff07a119b66bb8d111a4a27842d98ab9164229d4271438198862df41c0460998861822061c2d3018518265bf877e87030d446258c5f05362b020a4c1490701174e5258b208b9326040a0866c809f0344027457f98ae17842308b8a8aeb0da42a140e181c20c7a25bc0990b9212da2b5c69b0aea2e9a248cd19104a34b45068b5114561d82097cb9716a204bc3048a4a825f344468c8d2d025d01864ec804900c215aa19bc19b03321972099c9d70b3215fc24882c88237046c19b831e822f27640248133022d04be5cd8b510ba61b4208dc9d9025e046a3d5c99313ad18466928d2d0c210b8e171881a8c130cbc0f786088f3b1e74271478f98862e6c5a8872503de1e3a3d1c23905f618923cec1e90c111e6e5d3842f0e4a1c3c1538ac08f33280c0274461980a11844ee478b96ca1e2c4eb43bb96ca275c4ec8b7b07751d863a0893b0e2a1d82308cc4316ca275c5a8822d03de01bc30486fb0c211e4e17d8239003e00844fd8a31013d1e3e59986568ab72d942ad89d68cd72e445c786fb0cd6138a1b8ca5d067a0dc23c6c8cf0bfd15d662187250e1e07bc1538b330ae91e2e4ec8b7b123a01ba3bfc5e10a0111864ed8bef0ce611823bcc3990e4a1c3c3bc47619bc61d823bccc1d0be9128e5b289d709462cf21b9c50f0a9a110c1b94775904a283423386f7089635fc49d876c877724741dd476d9bca175c34e82ab1bbe37c43ac8b9c8c2f178462b8c4316ca275c32b8adb094720ec1dc861703d6182202dc50900b6128a3b5c9e90a9a091c28785b68ecb0b4c11c82fb03e2280c16342099c2a279c3288de30412175c4f28def0eb20aac5b147618bae1a7621d869c8dcf191437388a305b51d662e88763055637c2328cde30bae194415585d10eb119464f28df1021e1d8c6fa85251c1a194225ac6530969162e169858a8bd70e6c2f5475f941a119c21d8b6d0eb3149470586518ca20cd23a6c3dd12591d266fa83351c1a1942338cd770a9e19c23a1c4f706691c4668c873101ee) (ReplayFast.packedGroup 6 0x178c06880bb0ca6170c3d084cf118622f43a541878f4627620acc2e109ad04d65c489e5055627a43488def13ae153c6bb88ad1316377c12b878308a6085c21981630e6619dc4128ba71ac617a42678add0b960bb2095cb891316275c3f5811901a2170a08cc8bd11862e2434889d7115a262c61187eb0b8202ec13681350f421e9c2c78589042e04ac54340e593ae026404e89e7035a009c4f4898b0bce12e44ec8b8901ca046421585c306ce034437441198bce27644f384b90a620d244eb8a5d0152046425c83650cf2289c0bd8ba108ea24ac30641199596126c3f58c1102b103964eb8027013202744f485e713b22e2462b8d2513ce12e429883491b3e06b470a88ad1316377c6418d1116ca0e6c6f881870856109c21185c306ce0344072835715962414255870d02321ab41e1817d02ea10d460285eb074e1d3462f8b5b0d9a100c2bc8d190f1a34b438881f716a2358c41a8452830f179c4ec89e7097214c41a481ad13ae297405480a1093630443fd82c304fe1fb43568acb0e19028629883650cf205ec0a5409993c2009c05089d713d2277404c898b06de27940e089d911820aea050c9e1004e27a40c389e511aa262c4eb81ab004e27a40c389e50d22275c4ee809905f2231c14c83a3190634445b2839b180e1c4c1e58543086a1d345ad8403055637bc6ef821913ce38546cf81bd01562adc02a842901ae028450182e711b102864eb8d2501ae15e4501843310560484338865b01422e9a0decd9f190634445b2839b13ba301c38983cb0a8610d43a68b5b0806156c3238d251a3215e42ff81d48357276c3d289d7115a276c3498947139e09241154187804e27a40c381ab13c1061e4ee82f913ae0264013823505922784173853113ba05f44eb8099115a27a44c581c10692131c4ec8b890fda06f44ee89d701320be40be820d07260d2429881cf13ce09e41ab818706f62aba0dec9db0d26251c4f3891703b226ea0d5c53113ba05f44eb8099115a262c0e089d9171206ac4eb89dd013207044ec8b8905f221cc1a4817d115a262c3b885a913ce07744018a83037a121c4a48af911aa03443f541bd86ce14c45ef8559144e2a8c2fb41ab93b61e9434989470492245c1ae81bd03550776456889283b31ab40dec4490e1902565a884890129067e3758216813306f40cf809883ab1bcc33841ab93ca0d2426386ac812324ec5c1809082ff21ec4f3890d0376130417386da82b30b0c05dc0bb13ad055e17c8aea82571f4440c40bb8bc612d2050c8a91ac501a62408b50804f009c4f0405b8a0e14640ff402793ce07542a689d7115a009c4c58069013a06b42d480a115ca04ac02d88d5017627645c4815710062a0c0688945127a203c09a897d1286172a0abc9d7115a224a068c9d7115a09b43298029026a1a2c407880d148d02ee294839f035a0bec4e08b79149a034406783bf07f20ff450d83a480b70e7c4f2844310da0d2405d81590a163034213805a825722b42d4898b0a9a0cdc3258a830b8a25844f240a193ae1534034809d035a22b43a7800115de028445686c30c6a2792050c39f00ee2764562842905f6255c05589e5035621241c58ab1086e04ac0bf8379014101de3a789d70f2222b42d4862d14ed01a64ee84c1131615344eb88ad0b5201a44ee804280d3243417c81bb05ce01a419b871f00ed01a61cf852900d21cac5c487ed02ae235412b80050ace2fcc367415793ca05f40ab41598a521cac4f2815709720d240ba817b02b22b242ce41d593ce08fa097c07f141903ae60e82d113e502ee2838504814327944a289d5091a2b2a04ec47f13b5026648389da812b2d944eb8b51173619ac1254027804e279c2a640918df229ea03fc54f173100be169802e80db344468c8d2d18862d9409789d6805f000454c402793ce08240d6802713ce0824036832f005e0e7c29489e100020d642798045177a20b2017c9d3005e2762036c02713ce275c104806d078e113c228852905a6122c4dc89d913c20004555835913ba13cc022800d170e1bfc215800516d501b64e989d9005f0b4c27c867a805b275c4ec891d16f62d946258255076d009e013850f0b6d009e4eb88ad041202844f2850f013a2fc44f38ac70c4a17344ec81ad05a6320c46a89e1078e13a427a802f03aa07a419789290b62009c4e989d8804f153c03f832f08a213a44f0850f02c60894131808b0cf2148c016802703ba0794241835f00da09c437f407f842e01fc4c4896511e6192c5de88970d8a299c3f08b4b06960244277402f878e08244f385cd13b2275c4f08ddf1a22320c5b2839b18860da404e8bf1125a2d6c69285791b3e02844f282ab1bde15d421a8403123a2dec16d89ed158e189417f81ad1c2a0b4c0178161074610cc04a8d770a9e1ccc38a875b0bc22b0468c8d2d16a203dc5068adf1c16211c2a98de30b662c8456d861716d101fe49e89431aee13d42748ddf13b2275c4f089e511aa22b46cf82ab1bde24745bd8d1118862d943c18217131225944bf88930c962ef444b8d63101e2b2c45e88c30402117426089f50cb20d2c4ee86b500fe1c8416e857718da0a1204ac9d313b100be22884f509d227644eb89e1115a143c1128263012a0264045802f0cf2148c241802d004e079407580bb13a6276205dc35f00da0c7c37f80051696193204ec09d0143))) (q (q (ReplayFast.packedGroup 6 0x1cc6418b6507360254621836917de24b45ad8b7b13ae27b40f58d111a3210242ba8435080617fc398802700a627946f782ab1c2a34946cf81351a2202540038c8316f6275c5f78b6513da07ac68c8d251a5a276c015802713ca38546f7867300e60e6c6218369125a2d6c2048575086a100c2ff873113b222b44a3859903760be446b81330a7a092432d868f08a6087c5a88657020504d6602806d018603dc2d9875e820719b407b80ba80a7344404a800719062dec4eb8bef16ca27b40f58d1900e60e6c6218369125a2d6c20489db005619cc4ec891d00a612e400389db0d7a275c03888ad128e166417c88d702fa14f430f82a50932058c34786890542107c3ec857d05e61eec18e86bf0f920d9c1948829088a0d7c0fa81b880a730145258b9b01ee15d421a84030bfe1cc46cf8a0d08ce009c6928053018702545b2800717de2dec4ed867313ae276448e8c83149617846218c570775014e70a85b3018500ae4ee805313ca301c0398c8316ca0e6c04a8c4306d2001c5f7892d16b62dec4eb89ed03d6344468c84090aea10d420185ff0e62276448e89db115a009c46b824909321e0c6cf8d251a5a0fac07b8a0d08ce385401540c39bbe1942029c9dd012a301c0398c8316ca0e6c6218369000e2fbc4968b5b16f6275c4f681eb1a2234642048575086a100c2ff873113b2247445689db004e235c14882490c36292c5cd80f713ba12ec02982911196275c45689db11ae12641248d9f0cda283423380c30f06385401540c39be238543af407393ce34446418b65073602546218369000e2fbc1d6892d16b634942bc80270aea10d42018c4b00e627946f782ab13a61d746cf8d6318ae164c62f822d0f3635ac70a8ddf0d5d01ce03982fb0156181c4f08349085212e42af84b10cf211141608bd10be901ce4e989d880e3251c3e8860480cb2a7c34240319a22186c09a402b855635dc4f48ddf0ba2149419a84f70e0a382c2d38de315721f744cc400793c2377c01389e913ae22b40038d2513a62df44ec8d9f13ce02541698c831a222d941cd8c430aea10d41b48c57057e17845ad84030af2225c32584291c2a00ac0d684df05a629342a5854509721d941a28b851322040c069847a805727946f782ab11aa28b43ae85111ac617542b685930c062e9c3578d6b16a234b468c8ac118be312c2f58255098201542e48b8e800f344404a85e11906310c5b280310bd6312c62b8c5f158234641cd8369125a2d6c2048d9f1bbe009c4f380650bce37bc03882ab05a606b452684df1c2a15d421a84030bfe1cc438a875b0a4a0cd427b87051c162b7c50680f705f6272c2a585451a4a1844696834f16a234e4392870f13fe034c06c8007043e00aa038c06513ca179a032c09500ca0aac6888b6516f6275c4ec891d188600c42f58c4b13ba320c602855b0dce34641cd8369125a2d6c0138d250af234b43c780f70aea10d420185ff0e62367c50684670bc2315c3c58adb1bbe17446ef89e911aa0aac6bb8d9f1a223854292833509ee1c147058adf0b4e37bc6f18ab90b6618044c487dd11c62c844808d3b100e23da032cd1116ca2dec4eb89d9123a025462180310bd6312c4ee8c83180a156c3738d1907360da44968b5b004e34942bc8d2d0f1e03dc2ba8435080617fc3988d9f141a119c6f889e71bbe178462b878b15b60f84169856d1c2a19c4328885300c900c64f381ad05a600c452680c30156152c2a280550852130406b8a03141206740698497043900c601389e9012a01cc4f288d5055637bc70a8d9f13ce0b4c6418d1116ca0e6c6218575086a0da44eb89d916f600b448e859b1a4a2d6c2bc8403035615142a58c570f66178417c8c5f158234643c687311a5a377c38a875b0a4a0cd427b87051c162b7c50680f707a22d443db83b91a721c9438781c90c060e8c6038bf101b20cb4494868f0e4e1a844a3803100e21ac20d5c2d3121501ce1a489e7098206b44eb88ad05a60be40be890b03e214c42f280730a8a152c33c80d91321061e38781c9164d05fe1a48bd0826b138c2e9412b96da1a72032c3a300c9046617d89dd156e0154501812081cb16944ee40d193d2262c3d440bb85561d7a04cc25b18bd025601389e913ae262c45680950132237419b876715061ff43428869112d0266013809513ae02ec4eb8099013a279c04a89d30f46276205dc9e9131628d419b823b0ea21d4c54180291306218c448409593ae009c4f4809511be235446e89e50a6227841a480bb100600a454187fd177a108205dc8ad11250256013809513d2275c456898b0b5202ec4018a83146902ee4eb88ad112502564f089d70132027401389e913ce06b404a844911aa27942f383490a6212e44ec87170936283c1b383a1015224942e1409593ae026404e89e7030e009c4f4898b01ca27946cf89d7013202744f381ad1c2a22b46418d1116ca0e6c69280bb004e27a44eb8d25013202745c4891d131603944f282ab0d2237bc6cf89e7035a38544568ddf06ce0d8c2e18119128e2e845f8809515b2293405c82e702de1fb426b82e104ad02566888c8316ca0e6c1d684d316b615e4184840314b6315c5bd825b18be1b3468c878d1a5a1c445a880951a721c9422983a3180a0db4196817105f222da05dc17f180a17ac3a6830916b6100c2bc812b1292250c49e8a95026a) (ReplayFast.packedGroup 6 0xdc4260805501da09dc10c8d631a222d941cd8c070e260f2c2a1874d0e46310c62584590806164c62b8c5f0bc237bc1558d9f00b22fc46138b3d17160d4c70a8ddf0ce1030e28680c30baa04b410940c38c9625d204dc9dd012a0c1400189d7115a02ac27389db0f2e27244f084c10852015404d89dd060a196c31b821f037618644ba409b8a1a026c3258382817727a44de836a812b34445b2839b13ba301c38983cb0a861d343918c57004e000c4eb88ad13d2014c46a80731ac60aac6cf89d916f6156c05d891d13a6086411989e11a4a35dc021845918be153c62184030bc214842c98b8b0e6634641a98d2d104a283423380951bde1d6c0618bf10f2e01641248e15052e138c39c812a818737bc62b80271a222d9422b8b9715722db4705851d066a13dc31185531bbe378a05dc02713ae27646928d1113ba000c4e980430bc2315c5b2839b180e1c4c5bd855b123a08cc62f8c430a422e2c68c8d2d0e9a11644f083cb0a861c8c20185790f1a1cc46bb8d9f115a276c5f781b10f2e27241248e151ac6196c2a78353043e186c271845716a22c846b58774812b275c01389e90006274c6bb88ad00a623540398d1113ba010c6cf89e105560d240238ddf1c2a01a2039c9e900db26f41ad40698a9e17845c58d251ac61244301848a80bb06644ce405993ae000c456802713d216643cb894704922e0424c851704c9014e4ee800300a6010a015cd770a9e20943998a0d08ce37c44f2867100563804701885300d22ae2029c9e113ca014c6888b650736277460387130796150c621892d0e46312c22c840318ae317c2f0817d13ae000c01389e9140208144ec8b7b0ab624742908b8b1a3210242ff805913ca014c10289d313b101663d6835d1196112402c835b1ac60d4c0138d9f1bbe37c470a867080b322b44de405393c227944ee817d020a000c4eb89db00e227644ed894713ae1e5c4f289dd02fa12ec45681bb05f214c41c98a33051a26ac0288173000a11c402e84ed144d00ae6f185d70d3a1d6415585251be21d22003c2ff124201643858707000a15f42c185f505ed000e4f389e1004e025400380030056320c62180730bce014c4f28e15055637bc6cf8d1116ca0e6c2ba843506d22fbc4968b5b0806315c1c08d19081217fc11683e11bbe19c2029c9d713ca276c70a82ab1bde0bec2f08d9f147a22b46888b65073615d421a836917de0eb44968b5b0806312c0298d250a8215e462b80fd18be087c5608d190f1a34b439880bb0f66180c5a8840f00d902ee23083d115b6040a036cddf0ce100ae0398c8316ca0e6c04a8c4306d2001c5f7892d16b6275c4f68b7b03d634444ec8d250af215d421a84031a3217fc39889db005624743398d9f004e02ec0398027012a001c4ec802b0a9e320c5b2839b18860da45f7892d16b6275c4f68b7b03d6344469285790aea10d42018d190bfe1cc448e89db0ce6367c6bb88ad0b320d240368073004e0254003802b0a9e320c5b2839b18860da45f7892d16b6275c4f68b7b03d634440018d250af215d421a84031a3217fc39889db0ce6367c2a585451aee385414882f90a6212e45b2839b18860da44968b5b1a4a15e44eb89d9123a27b42dd85ed02ae195c1f0860301a62c846b687751ac627f43b0406d980a292c036860b01ee283423380470cda030c70a8d6d0eda1dd42258d63142e138c1f240bb93ca37bc70a85bb019e01cc6418b65073602546218369000e2fbc4968b5b13ae27b45bd81eb1a22276469285790aea10d42018d190bfe1cc448e8d9f004e35dc45689db0b76195c07b80bb157219b45858372819f03dc60280bb018616ca023c53101460ffc018caf30ce900ae0018a3d000e276c01589dd00aa0c0421484c113ae2adc05580d701ca280c08c854114a100ae04a80271906001c4ed8bef00e627645bd89d71a4a2d94603891d1a22309c0f58d191a5a0fac6cf839b18860da44968b5b0af203dc5068575086a100c2ff873108ce00ac4f282ab1bde107470a8ddf0ce100ae4ee89d7123a301c6cf8d77115a16645b282911bbe385432885b31572285c018400393ce27846888c8316ca0e6c04a8c4306d2001c5f783ad125a2d6c0018d250af2276c01380cf13ca38541558def1b3e011c5be867300e615d421a84031896275c01588d7180a309c2cb8ddf0f1a01b4388402b800600ac17d80ab019e367c214804700e635dc2a78d1119062d941cd809518860da40038bef125a2d6c69285790aea10d420189db128e275c2cc853d0d1e22b4124845308661ccc4e481170c3e009c4f489e51c2a23546f7807118ae0dc41c0822d0a66346407b82e301761ae42ee8ab8819f00ac03985e6808f27846888c8316ca0e6c04a8c4306d2001c5f783ad125a2d6c01389d71a4a15e46cf89db000619cc01580730aea10d42018c4b05f6179c4f28def05563854067802713d2001c03980030056179c4f288d513ae10a44ed80550982235c06b8609008e1a62067cc05184e165c68c878d1a5a014c5e480fd043e377c20a871080a7276c4e486370ce9011e05b816e80072784039800713ae00ac4ed89dd03761f044e480530b02033c4ee805503760c042608203085202ac51480e5008e000c26e405393ba16041808107021618dc4f089bf0b86130453580d701721a62015c9e713c2001c4ed802b0ce6)) (q (ReplayFast.packedGroup 6 0x2b4579867481d735dc2bc854f10aa030c6ef80db030e065a02dc1ad04a20e7c221854d025a016c0ca84a7095203ac284420394e61c82057c9e9088602ba0f2c21310762cb20dbc2510a520e7c2b98c17042d06561a48c0c80a7189c09980bb00a505a64098b0e8263279425c8638825f09b45cf4107914a177c4274053825e014a076cd770d4e03b40298a0d004903866bb854f1661034650680538e2a041a021c751040500d64f380d10086014c4f089db128e1a4c06889e50a6202040be82f913ce12ec10289d903761c741ae8077029601444398449019a083c01a81d90e5e01042da405385b2014c17c81bb0dba033410540538196014a04cc715174e065c0128855141a2b0408380991c02380c42989390cc9037e04989b30a260d5206dcd7704a60d4c0ca409b8c4e026a068c71d13d2235406883111ac503464f08d9f041202042a78d7705561c744f486911bbe08145bd82d702d2010c6418d11086a0be44ec89e7037608cc16c80d1045e2fc41a883cb125a2d6c20182530e2a06dc06d871d13d223544c589e7037637bc0be80df049a111c3598afb0fe9037e6f789e70e3a27a44c5804301be090442b40df810219e40dd82f900ca05f44738633019a14d4513861d064a03843fa40db820e283401282390086320c5bd82d717e20d441e5892d16b60d4c10c89d913ce239c06f8b8f16e2036c0f240df82622d9c06f8d250af22e9c0f283a2836f0b6458a89e681a31c740218c83040a27645bd8d1104120204119821913ce13046cf854f1aee0aac4f488d51316377c16b8169086a0be40dd8c070372045c4968b5b0806094c38a81b7180e06e44968b5b055627a446a86911bbe251c47a892b045a090406841b797e22eac3238353004a28340838def10e6289c115892b042e058c3c48679036e187411a41e584222bc40f2422f93d223541174235960220543f088f684670aac4f488d50d22377c16b89db17de251c1a888f5079624b44958b5b047208b4117c4f103b108b66cf854f1aee0b5c0b484350806094c38a89e709820be40dd8299074608ac6f78107141a00945d38d250af108ae17c8873043b289c3fa420393d2080c3a988fe84272dec1a886f113b1082638e89e913160dba102c9e7008623ea101c7f913d107664f4898b0d261af44a381d910fd08065d38d250af107de24b847083c3078418d41f585a606b426d862483d702ec38a8b37025e041a0f4c72908061c940f785f90d55079e1c581dc820f2b7c2e8810680db27a459c8adb00da320a0cbc54f1aee1a9c0128a0d08ce2cdc0cb41dd815610a41b841d98ea6184a0cac7150329075611c8b08832b1d6c01280fd141a065419a41979afe24ec0cb4107820a041c3a1419796da1d8c07e8197066900264d18008832f13dc0858ddf109506560e784f68327112446a87f6805f0be4312802f13c103ae0c98197032a2f6400080ea839f2b7c082400b837a002a0e4c3e3001507061ee800a837b04641ee41b9822e0f720d8c4550c8906ae392870f054d04ae412807f0cc204aa0b8c17109ce0a1c12082b882e722fc2d5416998ae17841e1402785f6009a09ac343108504ce31386e0825b13140964131885a315c0278647071e320c0218c04825b0bf42a4412b9ac62cda05dc54f0175048622a877e823710ac2e4411987361c4c2f54117889a0b5c2aa410b9c1a1a7a083ce0b0a390416705869e8207385427040fd9c2a149207bce150e1103b6219859481cb164c2ca40cf88661cca061c4170e6502ee20b8740814f096c2cd40a1967e166a04dc1e7083902560f38d6c810f2f4c4eb406180c2278203bc0a113c901ce37b89da80d325fc4d0897c80cb05f426385e480c7306460d82310bf5017e4f4897f13421a3202ec0190f25016626386de80a7093c46c404f84aa17aa024c151079d00ae4f4898b0ece135a013c04f13b100966bb854f1049000e11c8002800f27a403286948007279c4f0802b000e009c4f4800313ae014c0128053004e27a44eb88ad112e21ac0328694804b179c4f288d5085222b42d481ad00020bec303805900020b4c0d6867d0a9615144e5860705f602ac02e864b14ba0dc4145834300920094098829302420c6c117850900c6271a02cc0ab085222b432587950cba29741b8832b06862d4a029c9d70006009c4f488ad137900b629884b906922f44416402b80a6275c00189d916f6001c01389e9115a34445b2839b18ae016403b85a91886017c69285e106d215d40168bf107e2317c22c89ed09461c8c201857917161e3401389e90006275c02980770bc22e2c6888d191a4a15e400382d31aee15b4015802713d2000c4eb805300ee344405388ad0b52158c4b98d9f1c2a235415580070ef617546ef8068805727a46928d2d13c2029c45685a90ac6367c4f28349008e377c3018b5107c200ac4f08ddf13ca0d2402384b91be2367c19480a1177a38545e88072805724c470a802a80e7232c338405993a62762003c9d7004e27a40018053115a276c2cc8797128e1aec03882491392021c02f89e1000200143ec89d90852195417d875702361f4c00d800680a727844ee809b034602541828003004e275c45680530176010c0558a01085201540b483710a3e14bc06189d7004e27a400188ad00a6235403980bb13ba010c04a83050fde02ac04d8a010852) (ReplayFast.packedGroup 6 0x78e64188fb16f60b5c1b482bf16b634442bc416993d234944a381a118ae002c16a88d50486310c4ee8c050d7a0f8c15f8675118622f40d883910ac61aec4c2897f15fe2cd4003837d0ade058c2c385890f8a05a435441b3955a0c620d8c5e11886320c47d8b5b16f606c434d41a193d2002c04982d511aa27840ad8243036606844c187d1128e198c1d181e3065623fa0f1cd63174e078c5f78b3502ba061447e87be83c7002c2f08c570656310c4aa8369057e078c280880913f2176a0f1cd251a2215e20f0c35110122e2c1dc89f916cd066e2f08c5718860b5c1b482bf0335026e56b8317130d014e04d805283b3232c09d847881a335dc012854f04a60342060c1c30016090c16a89db02ba2c1413787b4817b030405e8224837b030405e8260836f002c00141b1822e16ba0d2c13513b503c6033806b01e1062e264818b147503ae6928d1101d500ae1a889dd180a19cc015419f915a03ca0cdc35103f101ce01f821500e5066659b80e0830f00fc01e84dd03c104d60058243055d020e41e8082825f14d407c41298252106407c412d8a8a0d32090c23911b1042e62182d706d211344968c0513ba276c5f786731756048204ccbf10132276a07bc09305d2145413340bb974e2cdc05d807f01ed0416692869a8187234406140af980a02bc4ee40f78e2a28343ad8adf020603da048c09101c103de08284c3066900d62b786a8804f276401a8027026a255a06dc9db127e1cb435440af93b62fbc2ec409995821ebc04c8ac0813b032417d8744813306c410182da80b70ea429f4047820a042c1558df1109500d64ec80c9053a2762015cbab0361002e005802b006a19d4023874f10d6001a023c035001600ac36189e5021e279a021c9d313b100d64f3800b13a623ec4ec4033918219d2015c23f13cd002e019800b13d2235451089e7005623ec4ec402b93ce23ec0158033001627a446a8533047500ae4f0803513ba344404080330556002c4f488d51906016c5bd844d180a011c5f88bab037224b45ad82eb086a100c11c8ddf0086358c4f381ad1316153c6cf802b0646200c39d80990c3a224c33a868d1156230c4cf8bc70c8e036c6f7894d144e067a04cc02b064606640cd803513ba344404080330556002c4f488d51906016c5bd844d180a011c5f88bab037224b45ad82eb086a100c11c8ddf1b3e153c0218d631aee094c38a869113ce06b462b898b0e5602641a980db004a37bc50683490972289c2e880fd066a13dc08286c1127635fc099809d124e24ac3328a9102f619e418d84a108fa0cec3f08227040e256204eca270972085c0b189350cf2027418d409998ae1b3432381e5044e2d9c5a58be08057153c019800b0086358c6bb8d11006a30141758c83086a2dec0dc892d16b6100c1298ddf13ba011c5f88c5713d223544c58d9f00562a8c34687510ea600a41f3889311fa244c69288ad0fd237bc2bc85e116ce34ec04c402b8e56344401a8c050066002c1758c83086a2dec0dc844d125a2d6c20189dd008e2fc45d5805b1bbe27a446a898b0556153c6cf80af034a1a2c3a886e30056085c4a680db0c8e306c39082270e021c0c5a58282815f27a446a898b0556153c6cf87a90d1a19d43a98b4b07ce089c48986470141010e4f4804312e502866f780da813b11f458086d2808f27a4349894709e21af4023405b8066002c4f489e7006a27744ed8693128e13c402386bd11f62762023c9e911aa262c3d4868d0ea62a0c1f387d111f1002e4f0804713ce002c18789d905b20e7c2a682510a5202040008675177a2d2c049850f09e6011400683171729011e4f38047001606b42a68b49078d011e11f89e680170e7c01989e70a9a09442948573006a27744ed8693128e23b40058875101a205c449400b806a277401989db1b3e35dc15582510a520e7c4f3854d182e30145f789550ce6307c4198d63013a2d9c6138573128e1a4c47687d1037a0284688800b0e46011c0db8ddf0a9e320c5ad840304a61c54057805b129a315c323875b06a600945068adf020a03dc19a84fd1c0e212c49d8d7f026604b41cf852913c204bc3958d2509c62d72096c9d916fa18ba057c6bd13b20b544ca405b950625f2023c23f13cd00ce4f089e5025a279c040807700b602bc4c5803311be1d4433f40339a4a00cc4f285e713ce020403b89d909720d2429884490262223c02381068067344401a8c0513ca179c5bd844d038206e4096892d0e46315c0198bf11756279c040807700b602bc6f88d9f13ba184c5108753190600a447f8b5b1126358c20180eb115a1b345b381e4820f19d45de8197091d00ce4f285e713b200d44ee86bd13ce02bc0408531069201dc096805b030e2ef402381d90892223c0988d11180a2dec22681c10fae320c21a81b9125a2d6c20181071ac619cc25c8df11b3e3494075864700662a6c0cb8990806727744f284b9069230140ec844900662244098888f16ce123c4a781550279065e0aa84ee830f262c46f87510cfd04b601a8c0513ca179c5bd844d038206e44ec89e7069202bc2988df1010234446cf89dd13b62fbc33986bd0fae2eac0508c830e462d6c201812d13ce279425c834900ee14c4128839f088615340ff81e30e2e10f41de88870ce904b632381071ac634940754107928e1a4c4c587dd0f3e1c640838a850802)))) (q (q (ReplayFast.packedGroup 6 0x16844e989d8802725fc4f4400f93ce000c007841b083208a460d8c190446004c4f981b705aa024c4e840138a960c0c25f882713c1003e11c801313ca026c001809317ae2f5426e80c513d2003c16a821913b6306c60c8223045200e4007800317ae2f5426e821913b619cc60d8c19044608a41ce861d0a6a00da01cc3d307aa144428985150fc2027c2fc8a65064e14d401c82f903760b344e9854b061a27cc21189e080730b540dd89d906022dd4303804d0a96049a01bc1b701260b540dd82f902861f0c2a2854b13e600dc09d8840806f19d4215888116e600da009c00f17ae026c5ea84dd000608644ed86730ae208e417c82910a6229fc3ce862b0c36015c1a080ad0026220430e401393b2024c1ea8887064e167c29a86530cbe1352007c21913b629040db8c4303920f8c04d8d63000634440498bd717aa137406282d5048a367c00787470486251c06080a10bf2004c6f784bb068205e43dd81570a62097c0248474802706dc04d80c100060b54049821913b62f5c3a38243128e02842fc8725048a2f5426e80c51a22358c5208c4307c607246cf8ddf057e00e43918b5b13c2039c100855713a60342007c1b701820b546ef8243001e004c2248a27017202d43df89e51bde05bc4d382bf007227643918b5b01ce01b406840c58a1e0e7c1e940c1848627a42a6850f08a20e7c27d40a18fb230244f28179088e1eec2378a05136d027e46a8ad48137000c1148c19013e15142a5809b13c2130417c89fd0cea10ac0a081ed010e075204dc2191832027c4ed809b13d22f5c113898904720be41678a6304821e741b98b0b13c9027e10c89db05aa2c5401d89e0813706ec2a682470136091c2a681bb089e114452a803b13c1026e04d803b13c1026e4ef81f313fa1fca043c9e1067a0e345d94083884627aa039c9e108520ac2037c5350c3a020a030c7ff147d01666f78df1129a12bc2fe403581ae0c6a017cb8b0d35009e07d816b031a27ca00bc035002e27944f381f113b5005e4f38017002600d44ed81a70d0e320c02c800305b2090c0ae8093026a018429980270a66002c4ed8c830486122c09a8513025a057416c80170026069c05c816f13b2044c017807305f2062c24b848715ae0364340833d08ee0e1a013c0c10ede009c08983ab13b203140ee406193d2000c46a89db0016090c0ae82d90f7d009e64180030016090c0ae82d9044a005c00981a70ede06a40898277004d01664ed824d000627a459a836e806b000c16a8243190627a4049803913ba279c0e1894706561a1c01a87570ee600a44d7885b179a2bfc53789e511aa044c1b7868d13b214cc17d842903cd00d616a824313d200e44f38c83000e0164641803913ce003c0098a27097201bc00589e9007227744f381c31906001c537816303e205ec25c8013001e289c04982d502b614cc4a386bb0d0e0dac4d289a108e2018445088ab0ed200d2030c17b0972090c32581bf112e276421582fb00c2027a037c5e7152e044c4ec405993ca1ea40898aff13b202c40b7403993c2279c00181b704860be434381b505aa0b340bb8c8313d213042a2854b0126056c01c88ad00b216a41b388030ac6001c44b8533051a034c1af8bb300960cf404d4059915a224a01cc1b705aa320c049815b128e130412182f90d0e06d41668177002e003c009832b007206fc4ec827b156e17cc02a86bb0e5e05a401480590b2219d41e089af0236074424b8837031101664f481b5001e004c1958c830ece0c745fb898313ca0d2c5138a6f03e201640b182b30ee61a5201ccc83007627a404989471ac6090c17c8687036a0b54166854b0a8a13040bb800f00261df414f829701a606cc5de8675118622f40508757000e14cc0a587a900de267c4c28b35153a083455e816300720cf40c48bb30c7e021a050c9e9065606dc12182f9036a0b5416685450a9605dc3be80d3052e0a7c2a78c4316ce0e6c1b482bf1a4a056c4a38d9f1bbe13042f08c570a8e005c007801300521d9c18e889311121f444c180f310a20d2c3ea88cb0d4a125c03b8101033a1e14688866316f62fbc4db872316e20d440cd842d03c2240c0f480a082d327a40df89d900aa13043ab86750782001c1b5811b092a14cc0fb411393a619d44f489dd11aa044c6cf89dd13c200044f4800b188630141f182bf055634942f08c570a8e0b546ef832b0eae1dcc4f189bd13f2358c3b48b670bd62024280843901ce34442bc81690556377c0e1806d128e03445e68a6f1bdd05a64ed8bf103e2309c6f780da82271dec03781a481b715ac068406f917a230c35d89e911aa002c04982d50486001c3bd867f06fa267c09a8263130a10fc2c481630ade254449f80db0666204c479406d834227a462b800b01260b5469288d513c2056c121832b1886251c60481691ac626240898537114a2dc41d1806d0016090c04982d513d223544a3853702c6098c1e28515076a24644f0815b002e003c463803b13a618044fe8675104614cc215854b0bde034c2a8406d93ba301435e83e3063a0afc1c885e11886320c47d8b5b16f611344048ac10b0a1a9c036806f015e2d9c37786ed0bba18a20b4c1a113d2002c04982d51a4a23540ad81c30486310c0b4817705f21df414b8603174e078c4f088c702ee34944f481b30722267459a866717de2dec0cd8d110af1) (q (ReplayFast.packedGroup 6 0x3201cc1431115009e0028545097208e400789dd0ce6276c0d6800b05a6306c60c809302861f7401c804900420e3419f846d07120c2c4054005800608e4013804d001e277460d8c190e6e1cf403680048093089c02e89d313b100164f3800f13ba19cc4ed82311836306411b80690a260124002852f11150016024853300d2144400789dd0ce6276c0d68bd717aa137401389e9009a235403d809305a60f543f0807d000a249c0ac87c7044e23c4232845f08c625240b186b3102201bc07f84a480fb01ec0498bd717aa137402480690a26003c4ee867313b604b4013800b048a377c41d884506422ccc1968a650a62315c6f7852f061a029421280628013254c004404980d2144c288800f13ba19cc4ed812d17ae2f5426e802713d2013400588d500f6024c16982311836306411b807d001e277433989db025a2f5c5ea84dd00f608c460d8c19046e021400789dd0ce6276c0348513025a01ec1188c1b183208dc024808313c102161eb80df0a960c5c00789dd0ce6276c0d68bd717aa1374013800b048a377c03d8c1b183208dc010809f1bde315c2d080a480fb08940b1807d0a26003c4ee867313b604b41188c1b183208dc20c888b0a9630740fa89e080fb0f543f088f1124e2ccc610808313c101a600789dd0ce6276c0968bd717aa1374013807b0126002c02682d31836306411b813504ce0f4c13182ef083222bc0e680690a962a22034c00f13ba19cc4ed81ad1836306439b82370e7a01a409681ad13d20b4c1918011019a09642d48563012d01a603489e911aa27a45ea8bd7137a225c4f0842b0f2a20b2034c37501fe043424e4049984201f4113402780f6002c026800f13ba19cc4ed82d30462306c60c8737046e1cf45ea8bd7048e143c5298ba50092071c20d8419115e279c042800b048e0b4c5d28043062a15340c9850f048e2b1c50a8027112613fc40189bd112e2a3c034898509990216134851b13c22d145de812280f70e7c1ce8085009a01ec00789dd0ce6279c4f488d513b6002c11c8ddf048a2f5c59a815d03e21a346f78c570a66171c4f080a505f60772042c5350c3a306c60c800f13ba1cf411b87370ce6276c169804d13ce06b40968097012608e41ce807b17ae2f5426e808513d208e4096809300160b4c20c83ab115e04d41338535013226f433a84eb02862a2421589e1183a12f43374099883208e4096858b0a962a22042c9e911aa002c01e88a701f222b44de858b0596152c04285110a261a340318127028a14cc0b2813b13b2089c4f08675067a173c0888af2810b2f5c5ea84dd0126306c60c823704ce0f3c0428227026e09cc544827102be0fb204bc9e911aa08e4049800b0f521dec34a898504ce268c21f8331012d01ee60c800f13ba306c39e873700db27a41b7898511aa017c2668674809b000c049809913ce026c11c839d001e277433989db025a002c4f282d31832013402e89d900da072c2e3406d80da0f3c289807b03e214d203dcbd717aa137407c807b0276018c4f086750a5a0d24579404d809a000c4f3809b04720e8400789dd0ce6276c00589e50142032409681ad01260b4c5ea814303e214c42d081870a9604a403140a193ca089c1a080050136000c0498bd717aa137404c89e70472003c4ee867313b604b400582d3107627640a181f10a62187445388ad0b82224c33a89e106ce10ac57984b9132229a4088838d0926018a04dc04d0006279c1228ddf001e277404c800b1be2279404d867313b604b45eb8bd509ba024c1e98513044e0f540a680a1018a315c052cd111482310c1f1892d0bc219cc4ed8a41188607243918d6317e22f545bd8117175620246928bed0a0215e46cf80da81432f5c5ea84dd110a14b422080628137003c4ee80030ce6276c0058c190136072c2e3409b801e27744f289e70ce6276c0f8800f13ba19cc4ed89e50006013404c89e701262f5c5ea84dd07a6144c09682d31836306411b809b0a6a0d1c19c409b97ae2f5426e823101f201ec36b808313c102664f389e5009a043c00789dd0ce6276c0d680030016310c6f882d30462306c60c8237148208e405086fb123e026404d81ad01260b4c13282250a26073444588890a960d9c1ab40a193ca01340878239001e277433989db035a2f5c5ea84dd0006002c62180931be20b4c1188c1b183208dc520822708da0d0453985e10132028460d8c19001e277433989db047206b416982370135028613285130756222c2a5852d059a063c1fa409f8682106420d8a890a5a0fd421389e0813334446cf83e30392358c5f880c901c6059c5bd8119184e0b6c0538c8301321404391840b01d5026e00184190836002c04bc143183a2a242a582cc809b003c4ee823913ce19cc4ed8003025a06b400582d3028600e40498043012e000c00789dd009a279c33989db13ca07c401e861c812f04a44e989d880870324021406d875e04244bc8085025d01364f2804d00ba274c4ec404d800608e4005800f13ba19cc4ed82d3028608c460d8c19046e279c0d6804d1116152c01b404d801e277460d8c19046e19cc4ed80030472002c169814313ce27940f8812d035a089c0498231006e152c031841307aa0c9c29a89d313b202945af81288093143c049864307a6053c04b8226807319cc4ed82d31836306411b8063183a152c3658624806f) (ReplayFast.packedGroup 6 0x315c0db8c430bc2151c68889e713a635dc00a89db17de00ec4aa8d6306d2153c15f872317da094c0dd809d05f22dec0cd8579174e009409783490a762ef4352401580062784035803f00ea0e5c4f381b705ca024c08080150472009c007803880d7000c4f0804b13ce130469281b70036007409e870f0032315c62185e10a8e3444092806b13b22dec16b8369057e1c8c5f680dd1b3e068c4e98d7706be27f46b1854f04a604fc1b388ad112504fe5b3804f101214042bc8ba7004a04bc03282f881bb000c0bf8b6701ba006c00c8c57036e310c2f085471a2204945bd82d706d20afc3918bed13c2279c4ed803b1ac61c3c6928bef033615e45d3812b06a22764035804b098204fc42a835f06b204a400b867882ff000c4f089e713b600ec6b1870f1a2234940928b7b036e2fbc0cd8579174e0d4400d801d027a10b407288550032315c62185e10a8e0b5c1b482bf0e462fb409589d9027f358c5d38b3700fe367c4e980e1141a119c6ef80108203000c16f8221027e04020bdc2f9059d01b6001831b0c3a0222023c04700d905e602384d080bb011c02e40d1808e0342034c04700d1010e0238042802f011c00b4053808e014a004c047001103b602380ec80bf011c02f4007808e001a0b8c0470c8105be02381808183011c060416d808e0daa0b5c04706b505a60238bdc81ff011c07f4167808e25ca05cc0470171029e02380a682cb011c3634161808e140a0afc04714590566023875c82a7011c3d4414f808e28820a6c047137a27a2052c0470149028602380a0813f011c04f409b808e026a0a4c0470eee27a20a3c0470c0104ee02383e880c7011c0314099808e026204bc047012d022e023808a810b011c0424013808e004a041c047010501f6023807c8267011c50c407b808e01ea089c0470d19043e023867e80f3011c03c410b8daa011a048cb21012100f601e800281cb310c62b85e102250316621813302762cda04ac093072a0e64392870f021d024604a8090805f34946218c05039235dc08580af0872039c072829b005d016e0de805a808f279c06240118d821d640238010828b11cc2348141832e0e22015c02b13b504ee0d5860e826f104405185be80db2864036413586a204a2097cddf141a10c407ecdef13ca377c15580fc812335fc04840e38d4e038a095cd630a9e076a094cc570c9d049e62b8005167a17845c541139012044a091c093052a22e448c84068237278418b80d317c503e645788ad01f1044e5c58005167904462d183cd02a60522087c31701ee1cd2086c9db17de255405f89dd0ce6301461384550afd04264ec8b7d11062732081c33d0f2a2972080c293168d03f63ad81cf002102ee5d380bb03d50176049805d13d103261ca87788023004406480fc81ff08ec3df89e881f7076400140f98626275a079c529057227a2075c4430f0227a200bc01713c1038e095802481bf090c4d840db8016274206cc00b091500ae5f7802a8023004419a40cb980e06dc62183e28017002c001401189ee0044261406980d227a2021c04313d102ee00880ba801300244f440c98022040a062c011047d03064db89e881732cd44f440a7977e27a2052c99913d102864c189e8813f051c4f4409b8a6e27a204ccaa113d1025e46e89e88117258c4f440858eae27a2041c8d513d101f64c289e880f7262c4f440798eaa27a2037c39b057e0da40db8c4280db27a43ab87a8802300444f3405b81d211d201bcbef06a2310c6028bab08aa2e2c62b80ae80230044001401580022782008c0110a9a0f1a008c0110386071422784f50a4614d404585ac80230b5403682470a9a00dc2948011002a016c22885230a6a278451c804515522e9413886fe80b715341e340158196016a008c54d002a004427940378a9a00da036c00b000501a64a3853680cf0b1c4ef81c30a69018e2b189e880bb0b940b08bbf0ef629b2026c9e1097205fa024c72b052e14cc55a404381560c140db82e501260c5c047831f02c205c42888260804f152c156842b0ce9003e033806b01f1003611c828e800b000c4f389e10472003c4ee867313b6001401380050cea10ac4608bd517ae0032013c30f13b100160248005001e277433989db035a27a44c4868d183218044f2800b012601342a5854505a601742ac81cd04d6098c0b68063004e010c1da8194804f003c4ee8673000a012460c89db009a15142a5800b13d206b44c4868d0c02279404982d3114a01742ac81cd04d6098c0b68063076a0f24013819480bb0d9c5a1404d93d2276c0d689890c021a344f284490972126c45283671125012602489e90a9a14cc34b4049800a2624002804906ce238a024c049001e277400285330ce6276c5ea8bd7019a010c5de882d076604d430e4049809208e400789dd0ce6276c00582d30462306c60c8237009a08e4005800f13ba19cc4ed82d30462306c60c82370a9600e2026c1f505fa00e2024c00f13ba001445282390ce6276c0d6883b108a013426589a713ca009c0fa85a105fe276446087dd109e01242de80210e41013660d8c19001e27740028239001614cc33989db035a0b4c1188237108a2f545eb804d0a8a152c0a184dd00c6020c2f783b307620ed403c8163039a0cf41c685590dea0d82026c00f13ba0014452867313b606b41698bd517ae15945de89bd0a06))) (q (q (ReplayFast.packedGroup 6 0x125410f831f05f6031a009c00913c2001c2f3886b0ce900260018015180a0bac0858c4307c60afc2f08c57007a276c5f78955017e2024280843913ba19cc00489d911062df401b840b0d7601e40428ddf13ce00a44a38013008e163418c859113c2349402b8b25080a358c2f3869b0a5604ac02883631b3e27e4688871516ce010c03f802f0df200ec591405190ba2762023c08500f200a400489d913c2004c2f380630142219c448402f9bbe0a040088d9f1275004e00489d900f2004c01e89db13c210a40428029013e015c0018114802700544ee89e5021600f44ed8673001217845be8037180a310c1f182bf18ae2fbc4aa80bf101214043e880a1062a011c6928d630d3600bc0128d9f025d0026001801513ba00f44ed8079010a090416a802900c21af44a380970fa202842938009010a01e44f1800313c2005460282eb0216310c1f182bf0bc2315c01e89db17de255405f88090a0210e40738d2513ba021403c802900c21f4404b82d50482377c6b181231b3e293c4fc8d7700622d9c2a782530c06043438a869b004a283400880e1166e344442a400993ca0024009808b11fa0612009c0ff02ca058c060801300fa248c06a4047828e23f40524041804a283409780110062060c070403d80f20214014803d008222bc44940418006377c6cf804713a635dc0288d630a9e005460282eb0216310c1f182bf0bc2315c042807913f22d9c08c88090a0210e407382530e2a34944f0824105ca15b404980ef0d0e04a434d8025141a04bc008803101c2180c59b8d1110a900f6001804713ce274c6bb80511ac6153c00a8c0505d6042c62183e3057e178462b808513ba01e44fc8b6702322024280843901ce094c692802904820b942b68d9f008200fc01e8d11147e13742bc80a1177a0d2c186861d03e2005c097879b00490146042807913c5013e4f084b90692123a024c53116162792023c079010a278c00189d913ce011c4f281f113c229844f289e10972090405584290a620d24036861d07ee11141b183ff0289011e0018015180a0bac0858c4307c60afc2f08c5716fa045c40485010872344420182e50126029c6b189e11a4a15e4024812b13ba020c0428079005227644f38d9f048210a4023804f0006011c0858c4318ae00546028b7d022e20241728093014e358c4f08d251a2217841f182bf0a0215e40248083010a01e401489d9110609044ee802500fe05e40b9815f056a017c10d80ff00fa2d9c31e8bc703ae010a027c12f0bce12e40bc815f056a1f9c55a85110c7a2b8c02083170fbe015c088404980062e9c301827c808f021403c8029135d010e0018b7d02122154062403b802e181c26c4015802a274c001855713c100566ef8d9f13c200ec00189e10aae349400a81b700d601d4041804300aa01445bd81251ac6013c00b82d50f66187418f82390091010e00189e100d601d45de8083002a06dc18b89e709823444621809d01ae16e402183a106b202a404486870fc62dec2998b0b0a5e147c16b81651ac60da428882bf012a2d6c1004043800600540db806b062e02744f389e109822ef406b85b901ee3494688804306ce27f433c89771ac605dc00b8b670efa01bc182830705ea2d6c5bd857901b9010e001809d00d601d400a81b7062e27844f384c11a4a34446218675057a16e418d80f7065605dc00b877d060a0c1c17a8b7b05ae0da415f8b5b0af2011c06e403b804a283401d8431008604ac4528125029a01c201dcddf1b3e005407e801102fa038401c80730006278402883490a6205f44f384c1036e024c00a8a2702961fd4041892b00b627844f38051144e1fd40db857116f605f469280151a22310c01d8d6300320a5c07a83170c06054459b863b10aa1ef418d8bef002e04d202dc9db05ca068c0f887bd0c3a19e4438872b064a2c043f0831f11ee144402d407380e627841a489e7098219d45de88c90d4a0d940aa821c80e703f400a8317003101c61ae844902d5010e00189e1002a315c0db8c430bc2151c68889e70086008c010833d17da10d43918017057e020433c836900e60b12021c00318ae06dc62185e10a8e010c00181b7062e34944f08c57188617842a381010f661ca418f8723011e0afc5bd82d706d1010e21a840316b60afc1b4895505ae2fbc0218b7a809f06dc62182d706d20afc6888b5b0af2000c0db8c4305ae0da415f8b5b1a220d4c5d3812903de045c1a88669180e2fc402787b10d761af45b387e500e2018a092c167114a0532080c00307320e54049868705aa06ec3d987c3004e036c2a2831f13e604e410f40dd8006310c16b8369057e2d6c1a98ba7025227fc1a888eb02850276035801513c2279c260832306ca19d444d80a100c6001c0bd823880eb00544f089e713ca0d7451b817d088e00e433c831b00a22ef41ed406b93ce2784260801500d6278419e83fb0e4a349468881b718862ef418683a100ea0e7402a805116f60c6c16b832b002e0da415f8b5b0af2011c5d3407593c20cf439289e709823494688837f01ae0d9c4fe836512ee358c5b38ba700de15e45ad8017063501ae4f2835d146e05f42988447007211ac33c86830635011e6b1804711fd00c61a4853107fe028c01840398a620e8411e80a907de0a2200cc23902ad005600189e10aae000c6cf89e100963494387801b0032) (ReplayFast.packedGroup 6 0x8e40a18ddf001a00440c8851501c2025459b400993ce315c00180010016310c47d8b7b05ae0da429c80090bc2320c1f88b5b0872278469280e7098212e425e89e51a22006c6cf80168037000c16a800b0472050c0498d3b0e4a1c3c04a8807100a0c5c28882b704d5005e00180011906002c2f08c4311f62dec22688091582215416b836907e22d6c2c28def13ca377c15580ed017605646b140158a960bf441340099a22200c4008a9b06ce0022006c0031bbe1c5416a800b0472050c01280148013000c69280011906002c62189e711f62dec16b8369057e2d6c29c843501ce367c2a78ddf04720024001800113ce23ec4ec8033001900266b180090006279c47d89d313b100266bb82530e2a005c5f78351025221540828025141a04bc00880e1166e1c9438780090be9005e00180010016377c4f38d9f1aee153c62188fb16f60b5c1b48539190610d415f8b5b01ce094c38a8d250af20b5411c814318ae04b400b80030002279c09680d9035a27846cf808104720b5417c8121004e033433a820b0106006c2998013174e009409780650236055a00dc00313c2002c11c82d502262ad405c80d3023e14d200bcc05089a06c4094802510aa0056506812f002203240cc400d800634940008c830016310c4f388fb16f60b5c1b482bf16b615e429c843501ce01246cf80931bbe08e416a8021001a006c00f8023052a1ecc05e8569119609ac53e89db0056058c004894710aa0164076400d800604cc3ee89e70042005c00184010fba01244f3800b012608e416a800d002a048c2b489da802f213c0248017021e005415184dd013601a44a489db035a04b401f8acb03be152c4b84017800600044f088fb13b2112404c8131113e279422d80168043000c09980490002278447d89d90276044c4f28449069204c437e80178062041a00ac0031aee34940008c830016310c4f388fb16f60b5c1b482bf16b615e429c843501ce315c02489e11b3e153c0498ddf0bc208e416a80050026033c38a801505f20bf4602844d025221540718a0d025e00441a4809115b6195c0578bab025a2fc4034891901a6264200ac0030a9e34940008c830016310c4f388fb16f60b5c1b482bf16b615e429c843501ce35dc0248013019e27846cf808113b208e416a82c7177a19d406680150006002c11c82d50c3a0ed4059815d016a058c4ed81d301350056443882d005a0d0c0978535125e038c42a8129089a0d4405b85e517dd004e11c87250e1e00242f8400d90be2784224809902621bf444f89e508b62ef409b81408013000c16a800b0472050c17e82f1012a14544ff400793c212cc08e40018012000400389e5010605a400182d501261dec45c8238800f00344ec89d3000600044f081750036279c009809305aa056c01c8679177a000c4f080010026002400689d9002a27743d882d50a620d244f38a69000605d425c8007002e020c487891500ba0aa200bc0030126223c356814901d1004e4f080010a620d2400489e700f6054c075888e800300344ec89e1001200544ee89e700021b2400386750a6610ac0098169029e05c44f28449065212e4018834900ee0512009c00100260024003800d13b2279c33a842b0a6606bc4f0813302ce05ac4fe816f02c22794224848500620d240a240139ac6003400a89dd0d7630145bd811717e22eac69280e50026344442a40139bbe00544ee80010d76367c00689d913a635dc6928bf116f6066c6028bab022e03942c2854f038206e4496843901ce030c38a89e10d360102000c0030012002c04982d501b608e4000839507321c94387831714be03dc2888c1d01e617c2000c015180a00345bd8117038206e40058c43125a178462b88090a0210e407380091a4a004c0008003002a30140068b7b022e07040dc89dd13b2002c621892d0bc2315c40485010872039c00487b10f0e34944f08ddf13ce007401080291196020419e8a1f1b3e00bc25c801713c20cf401085e1002a30140068b7b022e06e4621892d1012140469289e7006e00240b38d630d4500de03b803b1ac62e9c6888578802f0094506803702ce358c0958d110e2a00440708b3710aa049c0948b8b1756005c0578bf10cf21b942568bbd14d100de001808113c2377c4f38df100ee034401d8d628003010c0b380011ac62e9c68885788003000c00a89dd001a276400585e100120b5400289e10f6200043c38b7b1a4a377c4f3816d02ce00946b1812b0102028c2188d9f063e2834097801101c22cdc01e86791a2207c401b8854802700344ec89d313c2011c4f0800d002a00246cf8c0516f6045c0e081b90016310c49685e118ae2024280843901ce34946ef82ab02ce358c00983491bde03445d38d110af1011e4f285310692297421586748087000c4f2800d13b200544ee800905aa27843d880010f0e279c0188081063e01dc01ec00313c20d2425c80ad13b2013421586490af60e1430a80f0807700240b58bbd08920512017c021003a232c0148015180a00345bd8117038206e4496843901ce00246928ddf13ca37bc0b38d631a2213940684029801a274c4ec40138026020c004879480272ef452e400d85f6278400989e5001205b401780290156020c21481030006006c00582d5047202f4006402f93c20002014c0030012004c4f2816d0156020c4f084290206)) (q (ReplayFast.packedGroup 5 0x279c04182ab11f62ad46cf89d9052a0a5c6ef8a4f0006000400585e11886315c2a38c8311f62dec16b8369057e2d6c21c8bed1a4a180c0688ba71a2215e2002c003000200244f388fb13b2293c0038009000a224c6cf8295002627840018d770002002c2f08c4318ae151c64189e711f62dec16b8369057e2d6c21c80810a9e19e468888a5115a100c6928d6316ce15e45d382530022009442a812f025207c420640078006002400089e711f6276400288931b3e002c2f08c4318ae151c6418b7b05ae0da415f8b5b08720a5c14a854f001e2244527842b13c22fb4003827514ba0d241a180170a6a04a406f844c800f000c000800b052e17846218c570a8e320c4f388fb16f60b5c1b482bf16b610e414a89d917da2784215854f04720b54003800313c20004641800b1886279c47d8b7b05ae0da415f8b5b0a9e00740268017025211341a882f90982012c45b8bee800f0c5c26e85ef067a001c1ce8af304e2019c2a5854503aa034c043804f089a04a400b400f8006002400089e711f6276400288931b3e002c2f08c4318ae151c6418b7b05ae0da415f8b5b087222242a7809305aa04842268129081600540078891149e013c00b4015800627844f3800104720b541638271001223ec4ec8295062e137419e8af31121001600180010012001400a800b0bc2310c62b854713ce23ec5bd82d706d20afc6418b5b087208e416a809304ce1444041815f0a9e367c4498019019a048422681290816005a00cc00300020024002801513ce23ec5bd823900160b5411280811886320c00c8129089a0d4417c889117de1df4215815d03fa07ec01a40198006002400088fb1126367c00585e11886315c2a38b7b05ae0da415f8c8316b610e411c82d50126099c288808302be153c20580179aee34942c280c3025e22940128d630d350056001800b05aa08e40418ab50126099c288822502c6240410b400580060004005823905aa08940408c570012310c64189e500320ddc60289d916f60f8c08b82bf02522d6c00d89e113ce224c00b8005000608e44f2837713b20d2400582d50126099c00483af077a221c4484005803e000c000823900160b5411281630102279403b84b9000a25242528a27128e03e44ed4005907e358c16382f1002a367c6f8804500060004641800b18860f8c046840b04720b540498ddf01ee00140cf88ad01f203ec6888bef07e60974029401f8296289c058801e802f000c4f28081019a289c00b401f8c760c6a00dc23913ca0ddc4ec844913ce278400bc00313ca0204004807709720d2437e8131149e22442158a5d01460502008c003004a283423382d50016) (ReplayFast.packedGroup 2 0x6002400089e711f6276400289dd05aa002c527854f1886320c6038b7b022e04a469280cb057e2d6c2f08c570a8e10e42058d770b0a030c6cf8b150a8a238c6b1842f001a344442a400580060004005800904720b5400285330a6201244f28def1ac6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40004200804600000400000040000000000001004a0100008a0000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40004200804600000400000040000000000001004a0100008a0000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40004200804600000400000040000000000001004a0100008a0000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 55, 59, 76, 85, 87, 90, 100, 154, 182, 205, 206, 210, 219, 229, 234, 250] 0x40004200804600000400000040000000000001004a0100008a0000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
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
    exact (j12.mp hpred)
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
    exact (j9.mp hpred)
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
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 105 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
