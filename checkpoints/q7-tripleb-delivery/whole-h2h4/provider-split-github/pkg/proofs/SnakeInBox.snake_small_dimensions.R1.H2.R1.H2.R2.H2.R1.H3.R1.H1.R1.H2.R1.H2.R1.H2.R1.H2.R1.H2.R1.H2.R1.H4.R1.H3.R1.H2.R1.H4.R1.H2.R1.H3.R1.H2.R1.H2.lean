import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x2023045f8b1)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1ee3cc71873)) (.fork (leaf 0x19e2bc4888f) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1da1b43284d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1da3345688d)) (.fork (leaf 0x15e2a4538a3) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x19e32c6384f)) (.fork (leaf 0x1ca1b432825) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x11620c05803)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1e63ac718c3)) (.fork (leaf 0xfa1ec3983b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xc214426849) (leaf 0xc3d802fe)) (leaf 0x1e22c457891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x19e3346588b)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1aa2744a815) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11f637270))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xb355f2bc)) (leaf 0x3b05e0b015a2a84602c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1e6354698c3)) (.fork (leaf 0x1d21e434867) (leaf 0x107607262))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xf61ac1d82b)) (.fork (leaf 0x14227c4e899) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1e23b4758cd)) (.fork (leaf 0x12622c41803) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x123816)) (leaf 0x17e2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 5 5 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 0 7 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ae324638c3)) (.fork (leaf 0xfa1742a81d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1f23d4798b5)) (.fork (leaf 0x13625449883) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1f23646a899)) (.fork (leaf 0x10116f) (leaf 0x11762744c))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1a233c668cb)) (leaf 0x1d62ec568ab)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1c2344678c9)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xba1540e815)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1da3ac6586b)) (.fork (leaf 0x104a07) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xcb58f240)) (leaf 0x1e62ec59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1da3346584d)) (.fork (leaf 0xd219431845) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1be36c6789f)) (.fork (leaf 0x1ea1d432835) (leaf 0x126e46274))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xbc5712e0)) (leaf 0x1de2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1d61ac2582b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xca12422843) (leaf 0xda1ac2684b)) (.fork (leaf 0x16629451883) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1e23bc678af)) (.fork (leaf 0x15623c45883) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xdb5af24a)) (leaf 0x1822f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 7 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(prev h 3 4 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 12 3 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1aa324628c3)) (.fork (leaf 0xfa1742d84d) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1a224447889) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1c23646b899)) (.fork (leaf 0x1de1bc35867) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1622bc568ab)) (leaf 0x15e2b4558a3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1422744681d) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ca31452865)) (.fork (leaf 0xf61cc3585b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xb615429843) (leaf 0xc758730c)) (leaf 0x1622b448831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1d636c678cb)) (.fork (leaf 0xe619431843) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x104139) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1422644b889) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ba3544e85d)) (.fork (leaf 0xf21d432855) (leaf 0x12363f272))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x11b806)) (leaf 0x1de2fc588af)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1e635c69853)) (.fork (leaf 0x1d61b435863) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xa611421803) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1c22844e899) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1da3ac5686d)) (.fork (leaf 0x19224444809) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x124818)) (leaf 0x1822f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 6 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1b232462889)) (.fork (leaf 0x1be17c2d81f) (leaf 0x129822))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1aa2644a893) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1e61ec39853) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1da3ac728e3)) (leaf 0x1d62ec558a3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xd219c32849) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xda19416825)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x2022043f879) (leaf 0x13866927e))) (.fork (.fork (leaf 0xea15429815) (leaf 0xcf597242)) (leaf 0x1722d454839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ba3344684d)) (.fork (leaf 0xea1b434865) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x6b056)) (.fork (leaf 0x1b62744d88b) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x2023846e8d1)) (.fork (leaf 0xfe1dc33837) (leaf 0x13c848))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xc05792f0)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1b235c63897)) (.fork (leaf 0xfa1b43582d) (leaf 0x1348b8))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xea1cc32863)) (.fork (leaf 0x16a2b4528a3) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x19a2b44888d) (leaf 0x143856))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x12681c)) (leaf 0x1822fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1a631461883)) (.fork (leaf 0xc21742d81d) (leaf 0x12789e))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1e638c698b3)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xe21bc3382f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1be35c4f897)) (leaf 0x1d22a453889)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x12222408809)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1ea3a4728a5)) (.fork (leaf 0xfe1ec3985b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x11f88e)) (leaf 0x1622b454831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1b63346588b)) (.fork (leaf 0xce19431823) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1ae27c4c897) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1c23746689d)) (.fork (leaf 0xea1cc32855) (leaf 0x12163b272))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xb5563234)) (leaf 0x3b05e0b015a2a85208c)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1b635c69893)) (.fork (leaf 0xf21a432829) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x7a0ec1a833)) (.fork (leaf 0x14227c4e821) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1da3ac728ad)) (.fork (leaf 0x18624c41803) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd55a3246)) (leaf 0x1762cc4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 1 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 10 5 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x19231c62889)) (.fork (leaf 0xc217c2781f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16626c49883) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1b634c4d85b)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13783e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1b235c6a8d3)) (leaf 0x1762bc5588b)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1c234467851)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x13e25c0f817)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1d638c5586b)) (.fork (leaf 0x1021fc3b86f) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xcd593242)) (leaf 0x1ea2d452895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1da3446684d)) (.fork (leaf 0xea19431845) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x4e01c)) (.fork (leaf 0x1b627c4e89b) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xfe1dc39867) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x11d80a)) (leaf 0x3b8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfa1b435865) (leaf 0x10de14426))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xea1cc2a853)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1fe3bc678af)) (.fork (leaf 0x15a2744688b) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xdc5b1360)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 8 3 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 12 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ca354628c3)) (.fork (leaf 0x1ba1742d81d) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1a228448889) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1f23646b859)) (.fork (leaf 0xde19c2782f) (leaf 0x13683c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1f63cc5d8b3)) (leaf 0x15e2b45582b)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1c2344678cd)) (.fork (leaf 0xd219c23827) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17a2744a81d) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1de3b4758e3)) (.fork (leaf 0xf61ac2d83b) (leaf 0x13466127c))) (.fork (.fork (leaf 0xe615429843) (leaf 0x120890)) (leaf 0x1e62ec5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1d636c658c3)) (.fork (leaf 0xd619c31823) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1722644a889) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1c237c6b8cf)) (.fork (leaf 0xfa1d432835) (leaf 0x125643274))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xb956b236)) (leaf 0x1de2bc5588f)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ba3646a855)) (.fork (leaf 0x1d61bc3584b) (leaf 0x133836))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xea1942a845)) (.fork (leaf 0x14227448821) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1da3945686d)) (.fork (leaf 0x11e23445883) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xd8daa248)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(inc h 2 5 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1021842f821) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16a25449815) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1388c0))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xb155b2b4)) (leaf 0x1da2f45682d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1ae35469853)) (.fork (leaf 0xe21a433829) (leaf 0x105e04262))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xde19c17827)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x2022043c861) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xd159b244)) (leaf 0x17e2f45d8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1be344678cb)) (.fork (leaf 0xea1a432825) (leaf 0x12e82c))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x2402803004003004)) (.fork (leaf 0x17627c4d88b) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1d6394718c3)) (.fork (leaf 0x1021e43a839) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xc214427849) (leaf 0x11e88c)) (leaf 0x1822c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1da1c43684d) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023f44087d)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0x1ea3cc71873)) (.fork (leaf 0x13e2444788b) (leaf 0x144e82502))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xdf5b736c)) (leaf 0x1fe2fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(prev h 0 3 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 9 4 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 103 [104, 101, 111] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x202304588a1)) (.fork (leaf 0xc21742d855) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1f63cc69873)) (.fork (leaf 0x19e27c4788b) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xe21bc3584f) (leaf 0x1358ba))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1de33c5788f)) (leaf 0x1622a453889)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1de37c6784f)) (.fork (leaf 0x1ca19422825) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x14620c11803)) (.fork (leaf 0x1ba2744d88d) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1e63ac71863)) (.fork (leaf 0xfa1ec3583b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xc4d82302)) (leaf 0x1822c4568a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1d6334658c3)) (.fork (leaf 0xe619c32863) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x13e2644b893) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1fa3746d89d)) (.fork (leaf 0xf21d439865) (leaf 0x139842))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xb4561234)) (leaf 0x3b05e0b015a2a85202c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b635c698c3)) (.fork (leaf 0x1d21a433829) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1622bc1882f)) (.fork (leaf 0x1822844f89d) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x18622c41803) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xd45a1246)) (leaf 0x17e2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 5 7 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 1 2 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 10 3 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ae33c638c3)) (.fork (leaf 0xc217c2d84f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x13625c49883) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1021c437869) (leaf 0x11862926c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1de3ac678cb)) (leaf 0x1762bc558a3)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1a233c64851)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xea1541a815)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1021f43a83d) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x121812)) (leaf 0x16a2cc52835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1a23346284d)) (.fork (leaf 0xda19431825) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x7)) (.fork (leaf 0x13e2744d88b) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1be35c6789f)) (.fork (leaf 0xf21dc39837) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xbd5732e4)) (leaf 0x3b85f0b015e2984702e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xe21b435865) (leaf 0x10d613424))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1a233c2884f)) (.fork (leaf 0x16629c51883) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1fe3bc758af)) (.fork (leaf 0x13a2444688b) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xdbdb035e)) (leaf 0x1822f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(prev h 3 6 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(prev h 12 4 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1aa334628c3)) (.fork (leaf 0x1ba1742d84d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1a224446889) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b235c64859)) (.fork (leaf 0xfe1bc3384f) (leaf 0x11562326a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1de3ac578ab)) (leaf 0x15e2b45588b)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xee1bc34867) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1d239464869)) (.fork (leaf 0xf61cc2d83b) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xb615429813) (leaf 0xc8589310)) (leaf 0x1762d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1d633c6588b)) (.fork (leaf 0xe61ac33863) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1b22644b889) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xf21d42a835) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xb8569236)) (leaf 0x1de2c45788f)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1e636c69893)) (.fork (leaf 0x1d61bc35863) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xba15426845)) (.fork (leaf 0x1822844e891) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x19226444809) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xd7da8248)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 2 3 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 11 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1b234464889)) (.fork (leaf 0x10aa13) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1aa2744a893) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1e61cc29833) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1f63cc758e3)) (leaf 0x1da2c45688d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1d21a433865) (leaf 0x1318b2))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xea1941a825)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x2022043e879) (leaf 0x140850))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x122894)) (leaf 0x1722d44c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1ca1b434865) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x2102202402803004)) (.fork (leaf 0x17627c4d893) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1021e43b869) (leaf 0x12be50278))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xc157b2f4)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ee37c6b897)) (.fork (leaf 0xe21b43284d) (leaf 0x110619268))) (.fork (.fork (leaf 0xce12423843) (leaf 0x2023c440871)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x15a2744680d) (leaf 0x144681286))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xdedb624c)) (leaf 0x1822fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 13 3 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1c631c61883)) (.fork (leaf 0xfa1742d855) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1e638c59873)) (.fork (leaf 0x14224447889) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1b235c6a899)) (.fork (leaf 0xde1ac3384f) (leaf 0x11462126a))) (.fork (.fork (leaf 0xd214424809) (leaf 0x17a2d4568a5)) (leaf 0x1722c454889)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x390360680ca18822024) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x15222414809)) (.fork (leaf 0x1ba2744d81d) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1da39462865)) (.fork (leaf 0xfe1ec3583b) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xc6d8623e)) (leaf 0x1822c456831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1b633c658c3)) (.fork (leaf 0xd619431843) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1ae27c4b817) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ba3546689d)) (.fork (leaf 0x1ea1d439865) (leaf 0x12263d272))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xb6565234)) (leaf 0x1622bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1e635c698c3)) (.fork (leaf 0x1d21a432829) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x10210418821) (leaf 0x7e0ec1b833)) (.fork (leaf 0x14227c48821) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x13224444809) (leaf 0x1418d2))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xd5da4346)) (leaf 0x1f62ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 6 4 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(inc h 1 6 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 10 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1b232463889)) (.fork (leaf 0xbe16c2781f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x13a2644a893) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1e61ec3b873) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ea3cc6a8d3)) (leaf 0x1d62bc5588b)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e234467851)) (.fork (leaf 0xe21a433865) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x14227c1081f)) (.fork (leaf 0x17e2844f81f) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1021fc3783f) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xce595242)) (leaf 0x1822e45a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x19a3144684d)) (.fork (leaf 0x1ca19431845) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x5b036)) (.fork (leaf 0x1b62744d893) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x1fe37c6789f)) (.fork (leaf 0xee1cc33837) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xbf57723a)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xda1ac3282d) (leaf 0x10e615428))) (.fork (.fork (leaf 0xca15424845) (leaf 0x20238440861)) (.fork (leaf 0x16a2a4528a3) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x2023c4778d1)) (.fork (leaf 0x19a2b44688b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xdcdb2362)) (leaf 0x1fa2f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 4 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(prev h 12 6 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ca354648c5)) (.fork (leaf 0xba1542681d) (leaf 0x1288a0))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1f23d4798e5)) (.fork (leaf 0x340580a012223846010) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1c23646a899)) (.fork (leaf 0xfe1bc2782f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1ea3946a8c5)) (leaf 0x1d62b4558a3)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1a233c66891)) (.fork (leaf 0xee1bc33847) (leaf 0x130830))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x420740c815)) (.fork (leaf 0x1ba2744681d) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xca58d240)) (leaf 0x1e62d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x19a32c6284d)) (.fork (leaf 0xe619c31823) (leaf 0x12c828))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1b22844c889) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xea1942a835) (leaf 0x125e44274))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xba56d236)) (leaf 0x17e2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1b23544a855)) (.fork (leaf 0x1d61ac3182b) (leaf 0x10c611266))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xa213c2684b)) (.fork (leaf 0x1c22844e821) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e23bc758cf)) (.fork (leaf 0x19623445883) (leaf 0x1428d4))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xd9dac248)) (leaf 0x1fa2f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(inc h 2 7 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 11 7 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1b633c668cb)) (.fork (leaf 0x1021842c821) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xb255d2b8)) (leaf 0x3b05e0b015a2904602c)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xf21a433849) (leaf 0x106605262))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x7a0ec1682b)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x20220438841) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xd259d338)) (leaf 0x17a2ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1de37c688cf)) (.fork (leaf 0xea1b432825) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1e6394718c3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12de54278))) (.fork (.fork (leaf 0xc214427811) (leaf 0xc357f23c)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xfa1b43282d) (leaf 0x11161b268))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1f63dc79873)) (.fork (leaf 0x15e27c4888f) (leaf 0x145683504))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xdfdb836e)) (leaf 0x1fe2fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 0 5 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(prev h 9 6 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 5 4 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 13 5 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2023045c8b1)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ee3cc59873)) (.fork (leaf 0x15e27c4788b) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xe21bc35867) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xd212423809) (leaf 0x17e2bc4f88f)) (leaf 0x15229c52889)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1be33c6584f)) (.fork (leaf 0x1ca1d432845) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x12620c09803)) (.fork (leaf 0x1ba2844e89b) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1e63ac718a3)) (.fork (leaf 0xfa1ec3585b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xe214426849) (leaf 0xc4581300)) (leaf 0x1622bc48831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1b6334658c3)) (.fork (leaf 0xd619c32863) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1aa2d44a815) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x11a804)) (leaf 0x3b0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1e635469893)) (.fork (leaf 0x1d21a433849) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1622b41882d)) (.fork (leaf 0x14227c4e891) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1e23b4758ad)) (.fork (leaf 0x14622c41803) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x123896)) (leaf 0x1f62fc5d8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 5 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ae33c648c7)) (.fork (leaf 0xfa1742681d) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x16625449883) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1b23544c859)) (.fork (leaf 0x10a16f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1da3ac668cb)) (leaf 0x1d62b45588b)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e2344678c9)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x13a2540e815)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1021f43d86d) (leaf 0x13666527e))) (.fork (.fork (leaf 0xb215429815) (leaf 0xcbd9031e)) (leaf 0x17a2d459835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x19a32c4684d)) (.fork (leaf 0xea1b432863) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x85)) (.fork (leaf 0x13e2744d893) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xf21dc39867) (leaf 0x13b846))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xbcd722e2)) (leaf 0x3b85f0af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x10d613266))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xbe16c2784b)) (.fork (leaf 0x15629c51883) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xdbdb024a)) (leaf 0x1822f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(prev h 7 7 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(prev h 3 5 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 12 4 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ca324628c3)) (.fork (leaf 0xba16c2681d) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x16224446889) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1c23646b859)) (.fork (leaf 0xde1ac2782f) (leaf 0x114e22442))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1da3ac568ab)) (leaf 0x1762bc568ab)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xba1340e80d)) (.fork (leaf 0x17a2844e81d) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xf61cc3583b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xc7d8830e)) (leaf 0x1e22c456831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1b633c6588b)) (.fork (leaf 0xe619431823) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1f63cc758db)) (.fork (leaf 0x1722644b889) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fa3746689d)) (.fork (leaf 0xf21d432835) (leaf 0x13a844))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xb7d68236)) (leaf 0x17e2c45782f)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1e636c698c3)) (.fork (leaf 0x1d61b43582b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x20230440841)) (.fork (leaf 0x1422744c821) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1e23b4728ad)) (.fork (leaf 0x15226444809) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x124898)) (leaf 0x1822f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 6 6 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(inc h 2 2 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1d232462889)) (.fork (leaf 0xfe17c2781f) (leaf 0x1298a2))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x16a2744a893) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1e61cc31853) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1ea3cc728e3)) (leaf 0x1d62ec5588b)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ae354698c3)) (.fork (leaf 0xd219c32829) (leaf 0x131832))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x15a29416825)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x2022043f841) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x122814)) (leaf 0x1f22e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1da3344684d)) (.fork (leaf 0xda1a432825) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x79072)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x2023846e8a1)) (.fork (leaf 0x1ee1dc33837) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xc0d7a2f2)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ee3646b897)) (.fork (leaf 0xda1ac2682d) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xee1cc33863)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x12689c)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1c631461883)) (.fork (leaf 0xba16c2a84d) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1e638c69873)) (.fork (leaf 0x19e2bc4780f) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfe1bc35867) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x14227c4e89b)) (leaf 0x1622a452889)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12f82e))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x1322240c809)) (.fork (leaf 0x17a2744d81d) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1ea3b472865)) (.fork (leaf 0xfe1ec3585b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xe214426811) (leaf 0xc658523e)) (leaf 0x1822c456891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1d63346588b)) (.fork (leaf 0xe61ac32863) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xea1cc32835) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xb5d64234)) (leaf 0x17e2c4578a7)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b635c69853)) (.fork (leaf 0x1d21a432849) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xea1cc1a833)) (.fork (leaf 0x14227c4c821) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x18628c41803) (leaf 0x141852))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xd5da4246)) (leaf 0x1762ac4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 6 3 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 1 5 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 10 6 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1a232463889)) (.fork (leaf 0xfe17c2d84f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1f636c6585b)) (.fork (leaf 0x1e61d439853) (leaf 0x1378be))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ba36c6a8d3)) (leaf 0x1d62ec578ab)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e234467891)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1422741081d)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1021fc3785f) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xea15429845) (leaf 0xcdd94242)) (leaf 0x3d05e0b816a2c852094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1da3346284d)) (.fork (leaf 0xca18c22825) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x4f01e)) (.fork (leaf 0x1762744d893) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1be35c4f85f)) (.fork (leaf 0xfe1dc39837) (leaf 0x12964b276))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x11d88a)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xda1ac3284d) (leaf 0x10e615266))) (.fork (.fork (leaf 0xca13424845) (leaf 0xf61cc2d853)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1de33c5786f)) (.fork (leaf 0x19a2744688b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0xdcdb224a)) (leaf 0x1fa2f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 8 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(inc h 12 6 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1aa334648c5)) (.fork (leaf 0xfa1742a84d) (leaf 0x128820))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1a22c448889) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1b235c4c859)) (.fork (leaf 0x1de1bc3382f) (leaf 0x1368bc))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ba354668c5)) (leaf 0x1762b4558a3)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e2344678cd)) (.fork (leaf 0xee1bc33863) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1f61ec3583b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xe615429813) (leaf 0xc9d8c240)) (leaf 0x1e62d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1d636c6588b)) (.fork (leaf 0xe619c31843) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x2023f4768dd)) (.fork (leaf 0x1722844c889) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xfa1d42a835) (leaf 0x125643484))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xb9d6c236)) (leaf 0x17e2bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1b235462855)) (.fork (leaf 0x1d61bc3582b) (leaf 0x1338b6))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xde19c27847)) (.fork (leaf 0x1822844e821) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x13623445883) (leaf 0x142854))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xd95ab248)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(inc h 2 6 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 11 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x19e334658c3)) (.fork (leaf 0x1021842c851) (leaf 0xeadce252))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ea3545a875)) (.fork (leaf 0x1aa2744c895) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x11de34270))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xb1d5c2b6)) (leaf 0x1da2b44682d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1b6354698c3)) (.fork (leaf 0x1d21c434867) (leaf 0x105e04406))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xee19c1b827)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x2602c03803105c0b014010) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x2022043c841) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xd1d9c244)) (leaf 0x17e2f45d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1a233c6584f)) (.fork (leaf 0xd219422825) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x640a813024043084)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1d6394718a3)) (.fork (leaf 0x1021e434839) (leaf 0x12d653278))) (.fork (.fork (leaf 0xe214427849) (leaf 0xc2d7e23c)) (leaf 0x1e22c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xfa1b43284d) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1f63dc798b3)) (.fork (leaf 0x19e2444788b) (leaf 0x145683286))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xdfdb824c)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 0 4 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 8, 56, 88] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 9 5 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 5 3 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xc21742d84d) (leaf 0x12781e))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1f63cc59873)) (.fork (leaf 0x19e2bc4788b) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1c23646b8d5)) (.fork (leaf 0xe21bc3384f) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ba3544e895)) (leaf 0x1722a453889)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1be33c4784f)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x18620c21803)) (.fork (leaf 0x13a26c4681d) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1da39471865)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x13065927a))) (.fork (.fork (leaf 0xc214426811) (leaf 0x11f80e)) (leaf 0x1e22c4568a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1d636c668cb)) (.fork (leaf 0xce19431843) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1ae2644b893) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1c23746a89d)) (.fork (leaf 0xfa1d439865) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xb4d62234)) (leaf 0x2f0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xf21a432849) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x720dc1a833)) (.fork (leaf 0x1c22844f89d) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1da3ac728cd)) (.fork (leaf 0x14624c41803) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd4da2246)) (leaf 0x17e2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 1 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 10 4 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ae33c63847)) (.fork (leaf 0xc217c2d81f) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x16625c49883) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1021c437851) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1f63ac6d8cb)) (leaf 0x1d62bc558a3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1c234467891)) (.fork (leaf 0x398370680ce18823026) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1d638c6586b)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xba15429845) (leaf 0x121892)) (leaf 0x1722d452895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ba3446684d)) (.fork (leaf 0x1ca1b432863) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x87)) (.fork (leaf 0x17627c4e89b) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1be35c6785f)) (.fork (leaf 0xf21dc33837) (leaf 0x128649276))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xbdd742e6)) (leaf 0x3b85f0b015e2a84702e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xe21b43584d) (leaf 0x10de14266))) (.fork (.fork (leaf 0xca15422843) (leaf 0xba16c2a853)) (.fork (leaf 0x1c629c51883) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1de3ac678af)) (.fork (leaf 0x15a2444688b) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xdc5b124a)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(prev h 3 7 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ca334628c3)) (.fork (leaf 0xfa1742d81d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16228448889) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1f23646b899)) (.fork (leaf 0xfe1bc3382f) (leaf 0x115623444))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ea3cc5a8b3)) (leaf 0x1d62bc568ab)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1a233c668c9)) (.fork (leaf 0xde1a433827) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xda1341680d)) (.fork (leaf 0x13a2544681d) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1d239454869)) (.fork (leaf 0x1f61ec3985b) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x120810)) (leaf 0x1762d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1d633c6584b)) (.fork (leaf 0xd619c31843) (leaf 0xf15db256))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1422644a889) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1c237c6d89f)) (.fork (leaf 0xfa1d432855) (leaf 0x124e42274))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xb8d6a236)) (leaf 0x17e2bc5588f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1d61ec3786b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xda19426845)) (.fork (leaf 0x1c22844e891) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1da394668ad)) (.fork (leaf 0x1922a444809) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xd85a9248)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(inc h 2 4 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1d234464889)) (.fork (leaf 0x1021842f851) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1c23746d89d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x138840))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xb0d5a2b2)) (leaf 0x1da2c45682d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1ae35469893)) (.fork (leaf 0xe21a433849) (leaf 0x105603262))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x7e0dc17827)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x2022043e841) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xd0d9a244)) (leaf 0x1f22e45a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1a233c658c7)) (.fork (leaf 0xea1a432845) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x610a212422843084)) (.fork (leaf 0x1b627c4d893) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1021e43a869) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x11e80c)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ee35c63897)) (.fork (leaf 0xe21b43282d) (leaf 0x110619430))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x2023e440879)) (.fork (leaf 0x16a2b4548a5) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1ee3d479873)) (.fork (leaf 0x19a2744680d) (leaf 0x144e82286))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xdf5b724c)) (leaf 0x17e2ec5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(prev h 0 2 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 103 [104, 101, 99] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xba16c2a81d) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x16224447889) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1b235c6a859)) (.fork (leaf 0xde1ac3382f) (leaf 0x114621440))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1da394568a5)) (leaf 0x1d22c454889)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x19222424809)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x15e0c41782b) (leaf 0x1ea39452865)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xc758723e)) (leaf 0x1e22c456891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1d633c658c3)) (.fork (leaf 0xd619431823) (leaf 0x12b826))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x13225c4a889) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1fa3746a89d)) (.fork (leaf 0xea1cc2a835) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xb6d66234)) (leaf 0x17e2c45788f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1e635c69893)) (.fork (leaf 0x1d61bc3686b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1722d41c835)) (.fork (leaf 0x1822844f821) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1da3ac668ad)) (.fork (leaf 0x15224444809) (leaf 0x13d673282))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xd65a5348)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 87] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 6 5 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 1 7 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 10 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1a232462889)) (.fork (leaf 0xfe17c2d81f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x16a2644a893) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1e61dc39853) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1ee3cc6b8d3)) (leaf 0x1d62bc5582b)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1a233c48851)) (.fork (leaf 0xf21a433865) (leaf 0x103e00260))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x7a0d416825)) (.fork (leaf 0x17e27c4d81f) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1d632c5586b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xced96242)) (leaf 0x1f22e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1da3746684d)) (.fork (leaf 0x1ca19431825) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x6a054)) (.fork (leaf 0x1762744d88b) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1ee1dc39837) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xbfd782ee)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xfa1b43584d) (leaf 0x134838))) (.fork (.fork (leaf 0xca15426845) (leaf 0xd219c32863)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x2023c4768d1)) (.fork (leaf 0x15a2744888d) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xdd5b324a)) (leaf 0x17a2b44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 4 4 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 12 7 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ca354668c5)) (.fork (leaf 0x1ba1742a84d) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1f23d4798d5)) (.fork (leaf 0x12e25449883) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1b235464859)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x11762726c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1be35c678c7)) (leaf 0x1762b45588b)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1a233c66851)) (.fork (leaf 0xde19c23827) (leaf 0x1308b0))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x7a0d40e815)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1f63b47586b)) (.fork (leaf 0x102a03) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xcad8e240)) (leaf 0x1e62ec598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ba3346584d)) (.fork (leaf 0x1c61cc33863) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1b22e44c889) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1ea1d432855) (leaf 0x126645274))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xbbd702de)) (leaf 0x1de2fc5782f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1d61ec3582b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xba16c2684b)) (.fork (leaf 0x14e29451883) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1e23bc758af)) (.fork (leaf 0x13623c45883) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x12581a)) (leaf 0x17a2ec5683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(prev h 3 3 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1d633c668cb)) (.fork (leaf 0x10218428821) (leaf 0x12a824))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1aa2d44e895) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xb2d5e2ba)) (leaf 0x3b05e0ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1b635469893)) (.fork (leaf 0xf21a433829) (leaf 0x106e06262))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1e23b4758e5)) (.fork (leaf 0x20220430841) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xd2d9e33a)) (leaf 0x1f62f45d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1be3446788f)) (.fork (leaf 0x1ca1d436865) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1e6394718a3)) (.fork (leaf 0xfa1ec3985b) (leaf 0x13d84a))) (.fork (.fork (leaf 0xe214427811) (leaf 0xc357f2fc)) (leaf 0x1822c457891)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xda1942682d) (leaf 0x11161b434))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1ca2b452825) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x19e27c4888f) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xe05b924c)) (leaf 0x17e2bc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 0 6 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 9 7 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 5 4 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a84585869e88ff1fbc1f2447b8e7e2c4439e4475947a28fc53f446f904a2222236c48d15b2123a230ca73038a1182235ca7112022cbc47d446991162c8444444618a9614fa22ec8d30431116e2cc859d089f273c38b844d93ce20fc4da444184a615f2049c09314d910fe15a827a887b1f6c390843b8be6273c39f44398912124405084b1043510de122879b0de21ba221ac1390941108e539879b083328b4508440d94d20a1c03c80c4880b1e143c583b088030914378871d0dd10f960df827a87c7292451389db14b90f863f087e914fd0f765348085050e03121ecc89d112e087a1e8c6a514d10f3e4aa895d14fd0ec648483b0877724ec4998a7e8773104c1fc83b7873a0e7c10b43b1921a087a1d7c6a914d10eb6536856d0122088a1d5c0ed01de086a1d3cacf0f550e8645988b704310e6e536822d157608a21ccc41314d10dfe0488a6c86fb0de41bdc3950722085a1bcc31d05a50d861b7837504350d767788f0085970b2c6a8435b8596353a1acc2cb1a990d461658d4a869f0b2c6a4426184c231a21a5c26118cd0d261308c6486730984631433784c2318214ac29518b50c3e14a8c58861b0a5462b430b852a3152184c29518a50a6e14d8c3c860f0a6c61d4305853630e2181c29b186d0c0614d8c3485ff002c61642bf857e2f6a17ec2bf17b10bee15f8bd685e70afc5ea416f82de2eea150c2a117550b861508ba885530aa45ce428185522e6a132cb8d04ca0a045bf42d984ca2dea16bca2d0c7e1eaa16ac8b514e10b4e20583f885a329a401f80c0859b1dbc37b8744859735140008d468057037c01580e4859326044c18218858f1d1c3a28873067617d401f8a68858b294c4d842c383061d1a02dc33d00b60d12160c74515fa1d0a155cbb3176a022a14dcc31048a30ca14acc4f18a204ee09d8a6c851730fc5598c4084f331ac38c8c6c84c331741258c5e84af307460d8bf115562fca005cbdf00160a3c15f8c1704ae2f2c5ed8beb00160afc0b78c1704ae30645ff8c0117e22fcc5f38bd905822f2212bcc0917822aa45e1400b85860b1415f8bdd051e2f3c1558bbf05422ec414d826104f20a2c14a825700163bfc77e8b408017002c5a7425784ae2d7214ac29516cd0a2e1458b7484f309e45c2426184c22e5214dc29b17450b165ef8bee85870afc147816f180630145f88bf317be2fac5ed8bcd05832eec5d98aa3176909961328b6904422daa132c26516d90afe5e8824717a50a3e0b782ab177905be15f82c1051e0a041328b8f17222e245be8b7f16f22db40b78b6a85830aa45cf42bf85422eb2155c2ab05520a6c5d042ab85422eba154cb9700062e62150cba504862e9a14dc261051e2e4a130c27904c22e0a13cc28b04f22dca145c29505162d9214ac29505363bf477d8b3e8537002c5a6429584ae2d6a147c26105022e02130c27904c22dc213cc28b04f22d8a145c28b051e3bec77c8b3c851f002c5a5428b84ae2d62140c26104ca2dba130c27904c22d8213cc27905023be477b8b3a8503002c5a4427984ae2d5a132c26116be099413c8ef51de62cda13cc00b1689099612b8b5284c309841328ef71dea2ce2132c00b168d09865aa825794ca2d42005ca61168500260048afb001509560048af90015094e0048af7001509460048af50015093e0048aed0015001e0048ad3001500160028a8f000d092e0028a8d000d091e0028a8b000d000e0028a89000d00060008a87000509160008a850005090e0008a83000508860008a810005087e5338a6314f5086e5328a6114f108665318a6714ed085e5308a6514e908564f7800a842327b400541f392e6002a0f7c971001507a641a800683cb20bc00341e1905a001a0efc82b000d0776404800283b3201400541bd8e1e001a0ddc70d000d06e63858006836f1c2400341b58e0e001a0d9c705000d06c63728002835f1b8400141ad8cb6001a0d3c655000d065e32880068327189c00141918c46000a0c0c61b000d05fe30c800682f3185c00341758c26001a0b9c611000d05c62ed800282df1764001416d800e175c002415d800e174c0024157800e17440024149800e173c0024147800e173400241458006172c00041438006172400041418006171c000413f80061714000413d8006170c00041198006170400041138b4a0022088c5790011043e293800881ef10fc00440e1887a002206ec43b00110356187800481a30c3400240cf86160012066c309000902fe1828004817b0c0c00240bb8602001205cc2ff000902d617e800481630b5c00040ad85aa0002055c2d3000102a61658008814f0b1c00440a582920012051c145000902860a18004813f0504002409d827e001204dc13d000902660898000812f04440004095815a0012044c0ab0009021e054800480e3029c002406f814a0012036c0a3000901a6050800480cf027c0024065813a0012031c09b00090186034800480bf019c002405d80ca001202dc06300090166030800480af017c002404d80ba0012020c05b000900ae02c80048053015c0024027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x17465368a410ba11bee11086168b1309142c445bb896616ea351c00105ca111c16d44cb849e24744ba443592b6259c1ff4135848a057c09a81148013002426543e5948210d4536405d850e0f92020c05d008203a22d3ca690d462c1c1d7453f84e62afc13b44ef8822095427785830b4d052e12584b3025e0684090814a8a7729cc29f8aeb0a7515e62bc80e6815f091c05745378a6e29ca37ac001101d1bbe1298a448ddb09542d340c5818a29a2350c6a114d11a7e34f8a688dd31a8c53446e7920229c2372c90314e11b8e00082da8c3b000c30e46e1849e25d236fc24502291b5612180728193032453446cf818229a2366c0c314d1031e0638a68805b08840164311800a0c42365c24b029501ae001806a859f09143744227844e29b2114c22914d908961128a6c800f001c167422b845629b2363c25514b91b1647f8a708d7b23e453846bb942629ca35cca1714e51ade5078a728d6b2864539462b942a29ca2d7ca1114e514e629c8a72897b090c31544b7801216ba182c4b7097a29f217dc717139e1d0a154c30505f6309460e8c1b0d6a0bec61282571836307461386c9181230345fb8bdf05511ad653480f485f70bec35a86b705f62f7c1548bf917c20bcc31d82ab05c20a0432982d916ee2a545bc46b785f62fcc5fb8bdf05511ad65f88bf717be0aa2359c1bf0d570abc13e45ab9c0e16ac70446a9993a1ddc64f458d801216342d746a7923a248453f469d80be086a34dc9b9164626c2329c653171513e627c8ec48d3313e476142fb85f6304a155c2ab176d18ee31d8bc48d2f00ec030833e8d2b0c7419089e7136118c60e486308d27082455a820c8d2336d41bb8db68c63090c1ca86308d1f381c4878e08817f0cf405f833e8d1b001410d468b9a560a54694468999fe336c67146879b6a227c6db468594e6268c4d28a108ccb03045344663827212a21ccc34515260d02168c39905a119861db85428cbf29b411582230952019c2e5465d9392188a32dc59504f919665138a2114fd195e51882ef09110fde1fe8adf07ed19564f385cd1361178e177855d091114c6485890714fd0bfe17584b109190ace536822f04550a6e38e872304310a561598a6c851f14c4539428b8e621ccc10c42618442178a0b7c72d0e4e0862005c28b0caa098414a82a1189a0a6c0058bdf02de2f9c17f825717f5002e17f8257051e2ffc60a800b185d195613c8c76851732246438655051631e232ac2a118920c3c1a5830784f231d2150c3070caa0bec60a82a1051e300232acc2b05f630446048c29183a2ab460d42fb85422ff45ef82a984ca2f8a150c26502de2fa2132c2fb0caa195c15082a90ca6099232bc2ab1771195631d8bc68ca72e1c3058b888ca334dc0038d388c9f35c40028d728c9b35fc1908d80886338dc2188e388c873a642808e9a85fb3b8412a8ee2857f3ba40048eea851f05bc5f682bf0c760a3c5e5416f85fa190c155816e8c8718ec5e4464194e2358c4138d648447088c536463d888610e231dcbc101262f0a31ccc1b183a1b64369821e8c6301f40394629843e091c10d46278bde1d1a312c00106361892310c8a10c41189617282da8c4726e459289b28c43229c10f461f92ee186e4e489b68c33104c25d46178cca17a42f14615918618d431546138276024c11144bb90a2215c1fc41b39cf612ec73e41818ece06cc0c0821e83671d8c0d987668c230e3c1c2821a8b9329b409885c88c1f29cc5078b2d142d08b61168a6c8c1b26cc58a89ba8a7b14f453945ff885a0fea2fbc1c10386085a2efc34500b6124424480d10bbd17861d580390185177e050821a8bbb16641fd45db8172086a2eccaa50415175e118811f041917561d5821b0072032a2e9c1d302d2166415782708aab155411a82088ba304dc11144e789ce0e0c1a245cf838601ca2e6c84f10aa08622e5c4b10966086a2e4c2310455171e1118229013a1716119821a8b87273c4e882ef067917063ed87df14d2107404280c08b7f247c491821e8b7b081c54f820a8b77048423645b989562ae425245b791b237722dac6db0dba29fa22ec8d508b916ce42182188b6319a449845ad8ed62c0c3b445ab9236245410f45a9908a26044d945a58aba0f022d1c8fd14e116866518cb88b3f33bc11b8cf0835f240c58488fc832306440d7821883bb29c441281dd1201166e15a80e88b131bcc37445818eaa1d643a042519d560944756457f959a09ca2bec2af01d1130e15684c288ff1f6c156847e8af70ae40744579954e038a2bbca13163228622bac3fb15ce0fda2b7c717136d15ae6ec8dec8acb1c5c4f3883f0a211536721824f1c89151e4f389bc8a6b3b2c29a4545856a038a2a0cae90a7d13c62788ed48a6b13c47694533888a1182298c541159614da297c275159209c2295c7db0e4206e63a081b90e7d14a63908a551371149e331862a8a4b208c48045238a9e14f2230ca730ada1182290c3c515b20f1a28fc9e71369147638987f10ee21daa288c9b7166a26d2283c7710eea29fa25ace7b096a39f227ec74f0eae1d0227ccebf0abe3b0227bc893160a2242279c91714fd13c676782531da1137e4e7883f0e4226d2266c7a10f3e0862249c8cf0925132e5288a5e8907120c53444c594e2256c48044c383ae09c224fc7171379124e4668218890b226444d8a7e8907) (ReplayFast.packedGroup 6 0x69e35e880d0dca069c10f48718ee21d9a437c0930445215e18f831b10691106042885684cb13ec13242ab8aa21102132c5570dd9095e1328257055521b601f85f30d9d21ae18f831b106521a66ca8da890cf031402b86ce834b32740d28c9e90cb20143a048638ff612420d7c1af14e121862b9856d1039217e2528adb0951217648686490d89200e401874290af04941024815930220522dfce070b7e3822421c9e3001120e64e789b2902b205437a42b7854a0adc3fd429385260a344e782cc906f0cac1928216906b074c0ea82169067071c0e482169063023c057482f911a2c7c447482d851a053c13a4565939e1592415cddd1bc920a66a982f11aa91fee25787fa90431b940d386bc903f0a441418a7c8dd71bac167481d8c562cd435d4817856a037a409cdff1c2501d603a86d49023384c711418182ae051c0b98180901f0594138480d94e2208c37281e91125202e1ec821f1013208c4494807881e0fe20bac73f02ea1d12402c9c3139a29fa17dc2fb10072c343a048019cc639cc74147ff87aa086a3fdc4ad14f90ff61fe8ae307f11fce6668ce28fc71f7c58f860113ce223a3efc60113ce22323eec63709791426256850909511f6653883b1043e208c37247d18c6612f23e6c271157a09da3e5c54f0a711f0e32584bc8a0b141427147bf85060a8c13b47b78fb61eda10ac2af01bd084645688a914fd07be0f78a7f042208544da47bd8faa1ede38987ce8f5b1e843d685ed099917ae2f582608f670ab413e47af911222340ef81808f5b1c7c38d82188bdb17b413047ab8892111c10b445f930a117c53947a78e561e4e4f389b08f230cfc56b83428f1f276402d45f78faa1c843e7455f8abe15243154115842e17dc08a42bb8e4227244de42a7854e0aec53e478d824a13fc17785e315de121a3c5c2e30dc51e26534829900f21b3a3c1c0350efd04ce09986de8f0302141e0477f85de13fc19e477d8e42273c311477b8a92150a3bcc2ad051a053c13e465d8e421972385ca73145225dc2d747098cea12f2383c32f0662085a1f1c8250de909564a082550fd20f8a064ca6901922a84366412b8436172c09584a6821329a408486a581020312345cdbb1ba1194e6c88da48ca336446d5464d8ca21932327ccf51a11190e67a8d0e866f0cdc66f46419992337a31dccc919c90c261848cb88c5331f464a434f98fa323a185c2e10d1636f2170c2e10c9e369a170c62905c20c2c1a78d5a8c5319046c942e18bea0b843848d208beb17843838d0a8bc3149c3528cf68a4f0cdc3298ce0866f0cdc3218cca866f0c2431d8cba861309e419b8ca484f309e41848c9084f30c0413c8c7e89f3007400d85e114d101ce121807b03aa01ca1c2c38f114a22bc1c2862886bb233c31982430f3a192c293426584ca1c2a155c265181a0aac2fa8c2286030994180835d181d094612884f88edb39dc744476b9cf23a1a3b2ce771d0d1d6e72c8e688eb3396473347579c4e0d623aace031c311cf67028e168e77380c70b47399bb237ba39bcdb11b8d1cd66d98dc68e6736cc6e4473186923672165cd1505951c9e68b82ca8e4b33ac680471d99da340a387ccc119a9002e0058cb08e1b002c657470b981a0c02132c70b04ca2f92385cbe117f10afe76c82be86973b5c15f430f9db23b72183ced71db90a861508c9885b30a8464b400b8542002c64d42a985b23202150c70b060e0d2c18782a90542312a385c2d919091a6616c8c82857f3b6c15f44f19d9a13c227ccebb09f1153675b869884a33a54128435b9d220d6a1acce3506b10d467198350886338c42a684311c7915362a68e488d17368c327c6411b1d0d266b083488673357c19c430d9aba0c32326cd59061519061a7864d0c9e355c3208d668c9f193c6ba464d8c9a360a165cd2705950c0e692830285e7348c17946519a3e0b821a7c709069e194468e868b1a5919463288d3a8e13341c383ccf30d4b3374329ccc70c8732dc31dcca1066f3234184c27918f50c0661082aa84f317d413c83370612310c60f830084f309e463745f598160d765f08bf485032de414042fd96ee0a0215fc35d057e0bf477342bf857e3bba1aec35d0bea0bf477245f5857e3bb2128c2511d52190c750425184a23aca1adc35b1d4e190c74f435b84a23ac21acc359086239021acc54d1c990d461a884311c7d0d462a68e4a86930d241a886411add0d463278d7c869319346c5433986720d243208d6c8693193c6bd43398c9a3622186c30d067219046b543398c9e35e2186c64d1b0d0c2e185830d0c8235a2186c64f1aed0c2e3268d8485970b2c185868b1a690c2e3288d4286070d6c181868b1a650c0e3288d4085e70d64179868b1a610bce3288d3e85c30d44170868b1a5d0b863288d3c85b30b641a482a9188e0c3216cc27918e50aae155833906160c0c62242ab84f231c2140c2f30c760aac170828105b2194a2edc5f5007e29a220ace2d082a38aa16dc96714e1030e000834500b6176c16d40c194d200f406180c106762a74308461780ae03bc02f80ff14d20cfc20a86a48b9f0a6c2e682190c0a185a2e3c5c714d9058612180910b9d0456122816102660452382c255148e2972381c2450892046c08a46278ee6189a37fc243012201ca32bc9c90dfe1d1230aca2b0cad176612186148baf08c408f85d90bad))) (q (ReplayFast.packedGroup 6 0x20a41a48d9e92970ce46cd492d867236621a8ce2506a10b0e2ed82c28fdf15cc536429f853e1fbc534489782822782178c1451302173417886f49063008441848878cce252a43fc4eb112d1f0e2cc828702ca1eca31bc8b10c6e1f0a192c3250722221a3c0c55d0f0100264f28008908715b44c4484194da15cc4964815853221023cac84510291cc627585010e42188a384c7970c6e1c22331c56d0cc50c9e193887e8c07180c4e244c1914a18444578730836739ec73e81b30981106e4b1884284cb106c132471b8172034425142cf8f2a1bc438d82ce8c531a6431446a58d4a29a2520c08f01c928ee40c88ea944b14045124a11942229b251cc2af14d928de3ce879b10b3216c42c821888b328b4315445788ae116410b4a358f3216ba43fc45710fd28ce7118350884729cc4c184229463058c029c053005928be144827f14f928962568490944725dc51486b4943b181c3d74a1580d2025450a4a198be6176c19e4a178bd225c240ec81d14e5285653681bf14da0abc1cd4a138ee61da2508c2af07351b1e51b86c68dd71bb443145438e021baa229c1d70a8511462288453042d17962f282608b37013c2cd4a0f885a100a505c2af085a0392073c0e51532039a20ac4150eb1281e6c68d94940b0e241c68a7c92db039454d80e880c7018c03382088863383c4b68e1f0861280e02a8544940301c404a820880db01b4043820893fb008400c8a6d055e171a406c773101927e670383db1c1127de60e8c1b01f527d651a86c6902337fc4088350871b36d41c68db6871336dc1c48db4909336d45728db68b6721242d949f392c22236304888c9013256c40449f192c21b4e49e893081eb03d43698a6893df12cc098885e93db0abc07249e982aa056410b49e187421f72083c7fb020e04342e549db819e086a4eccce319f123e62f988f8841f1574042820e91c329a45f988e090030d6c4b58800919300dc0d1c1a3030d00263fe800890630eac41845c58462171205ec4a1017a12a229dca730ada071429d48c5918a232410c49d782d60034191803313a50c16019833c81e703c40798305075521d627488748aab06fc2aa49d3805a085a38ac6070e2a27462f482608983130453e49c58e2a1bea3d8ccef0f6233c234bc0bf0d2e086a4e0c96b1cc50f1656a83c4937f143c25046818a1e12a233fc6810cfe08624dbc2ed136d26f604986bc936f0f2455083c28097012c2bc49af8072239a0dac1b50ed126ae17785de844f29b41158aa7044d26965348039083a031a4cbc9cf1379265601c833e9327255c536406581c6019406f49919b4236fc6e086871b1a194a4c6c40f072e0ff23e1c6770f852626539857314e2231c31549858d9e01b436648718fea21c2282c4e50a0925f617784eb067925ee102809f041125d6174834492e703c40798a7c92e31bf44e4873e92df1fdc3de495389d6178a4a4c4b105d6121a470c3011175237e2a585428eaf0dec40347318496087a387c94912a629fa20ac4150ead10c620a84308d33237c34c464d90521932186c82906190ce6414833885c320a439842d991be0b62154c8df05510a8646f82a08503237c414828105c10cde46f8281066d149e46f82810a4d0c2e14088df10520c2c6e845f591be0a042fa45e18502237c2f08d088613237c140830884f3237c14082788603237c140830084af237c140825685fb002c387425185fa09421adc2fd06b51d6e470875a8eb323843ac4351882a0d421acc4151c520d624b6c8e11ca925ae4708e5692cf19ac33782188b17254c36342bd8ae2142c21782bd0b1612da4aec66b0cde0b224abc1370dbd2556157805c92a3134c280851092971f5c49249418436172c176848a927f057c0b18216925f086c2e582eb091524b609c822a925705a40b5821692531cbc32a49218b3e33f23dac6270bde1dcc49047b18f6a1ec410f492780a2085a492c7f70e561f3a491c8c111860862490cb0f0e81247e6da83851b6d24765348413123700cc367491780661e4248ac37500720d0a487c59d14aa14fa482c31b063e085a481c0850aba0efa480ca550f4d23fe20785208d9330743648c1a91fb16641bc48fb8bd223e63f3873e91e70abc13b48f18502237c13c86a90b4123be1b8837314f923b642988e992b624c2473ca690d9a2a7c063485d90ba29c22fcc5f90bce0982472c07f04660832420c125108111062ae8440908300f427f8186907720ec420821891c70a1c2ca853e91a7271c4dd470d85b6256c2ba400b91be1c344718c8b034a234c00548e385b2002a0d2c1a518f12386727845f1ca1237e61f812718810bf64f38ea285030a042ed82fc91a70aa4150482d856a20b2466c06500c60312018c1590061232e28684e287530ed41d486ce808f011c017802c8a37146c28789b4917f08640b7867b8cf6180c13048bb983a03d460d48b98cee19ec10c42fb8e2e0bea018c051006122ae10c829b0de205d2018c0310059011601780450059229e28784e2913b059444dc2b50a5d22664eb86fd08f5225e280829b0a21223e2f989cf053606e2443c2e710fd22164f38609111121fe17c86e290fb00d401640d581aa0f6c10d45438ada150a039c09100e521ee3b786f7059a2c043a34075811a01d243ac4e514f9203e156880e90e7109c40f4843947e210a406c76f043d) (q (ReplayFast.packedGroup 6 0x24c09d8a130a3a0ec43708a3f0d891bce047821a8dc3141c43246df823a1b7a2e7c2af04e110ee2668924882320fc4cb42358442173a102c2110dc106460c881bf14d9064626d84d703220a7c3ed8272832329c459385030a162ccc0c884cf09aa123424b84af092a1c5c26c8a6d044e08bc11984110876049c5a2419188c22ccc38b88b5099e136426d84d7139225dc514839315ce0ecc1da8a1912e21cfc3a081270de61dc43ba8205040e27840c88a2913921c1423a8a6d049e08d45174191903a1ad452a89ad138a0f8c0c841b98e2e135426784d9148612340dc8495092e12bc2818a6d166e089a0dcc5f3139e06e2521c7171392290a593c46109b2135c593485d94e2259442e4b4589121572593ca71116a2c9c20583f89657102c4d54b2794a6214447449e182322782586c76f0dee1d1a3f1c17f0fc5118653684d709aa1182585c7730bde1d02203c427080e0fea40cc2b50cb51ebe30382608ec70a8c13e43e390320f8a0ddc8b1164d06d60dd81b48ae715cc2b686b4849333bc1248cf083631cac30487f712ca1d8c3d781b10b9917962fd828b0bca08623e5ca7307261f2a334c1310d950f464d389ad0b5d093652988510cd1010e1268b2b07a100be01780428a9b229410f45358a9a14d2478c5d905911a2e5858bdf11e10e5e1cb868a8e730e5c39c456b872e15aa19bcbdf16160cda293cbdf1616149a2facbdf161617d22f0cbdf16161782184cbdf16160c2213ccbdf04f1095e5ef82568b432c2c2d042fd96160bf2005cb0b0016330466b44f1961a13c229acb0d0a692d0e1cb8dd496832c2c65f4b3f961632f259ec3971bad2cee0478224967315842a585ae81a30d1402d80d10b892cde119822f0823142c2e5841100b52cce26b8b32938f1cac4e38a5512ee20fc2a34b3394ee29b2593c851164d2cb64b286051111010e021802c9657107c19e4035806a2aaa594c965110904a609486de964f24f452c867311d10c2e52c86730f9d0a06585839717be0a043458b0f06152c9641a87789647167c66c4b2194e622f438547678c12279c3b346438c860bca58ec11704352c6e3cf898314f52c5e08e8a9e962b18ac5998a7a93b7022402f89da8be317c410f4b1389fe0cea588ca73117a1162587c8491b412c3676387ef1d910e5e6e583971b991a26674868895ff10b4157821500a2085c41a85d0849b0f4457f83ae84930934124821a8237046c0994b0b9966073465a492194da336c6738920961329cc2a483930a712c1e20983f8960b04f43038ade96070b94246c491156a1232580c5c50d252bf62098ae295f716742ca86b49003384c4004af5938239ca429c84d10a60862182c41d0609175e20e8af4841b175c1064af98c9e193257bc2ef06892bd601c834695e319c44298714841b171410d808304192bb6177848695d70abc3e64ae9916a29c2572c42d07f52b8e21683fe95c3086446286f495bf17344174ad991a2231c20583fe91c31714116430197be0c044704a9b999e338c54d4ad58c12259444a484b925a36b2400ca3310012116422884b04312b4e0928a6e8d93048c10343018602095c3648c08884b0e1427b4409884a10241fd4029809a00a41a042ff85d60bfc55a84908823101c2084ad184360bb421c46119b6a18446db4acf85e633e46864acb9b6a13046db49f193e21ada414c93d10512b261578ac5837e09ea1e4c11b091101c61e08071079120a631f88ea8e0704dc38142f390520bca326c8290c990c0e41483028e4f20a439342cb90520b2a140c82905010c2e414830a957b15740928ab7890e2bbc24449f1962e1ad2334c66913e12ace2b086b495631eac2e5846c955f0e4c20584ba955b0ab41384aab809e00b2554c2850f652a9e534894d0be61a8235dca73145a22d435d441994e622f420c481780aa205a552c125050a20cc03e82049547231c35b4aa1824612cc2474a9f8aba08124c3c501130e117c2444a138c02284a50ec85314392a766da88af1b6d2a6e2cf8cf890bb21743ec4a999046203254bc6010ee61d9a54ac005043d2a4e52b8a918f3225ba547c07f0195027653682af04520274111420b8462082a050c0a109211d0e3b78742951b29b404782af0afa25fe04382288b1325fc2c449fd811e27f24dfc139137d2a2e11a822f14f92a2600b8011076d2a1e09387e10ee20b0a542c08f12d906460c886a0950729b41188131044d2a063cd879d043106060c087e294f729cc46886b6816710b4028802d0166038a414cd1b053e3462150c829054229e464942a1854232aa53ccc9d193e2b1464545eb8cde17aa53bc28502b61aca53ac5990ae929be042829914d70814101cac70405299e534828713090f1e05a80bb078d299617a86e294c7209c17c888894c318d425e4a5f843617140418a5d80da280403180ae94b726ec58989b0949716640b2827c9493102c177805a8aff15fc13a47b3837e1eca522c6670f9d24464f3849e89e724442794a438ede1be43a24827904e29c2468c8d114e11bee09f86fa93c3173438a4411882229f24e2c28704e51bee14d86fa93130f1c55283c88e3b1c7466d8ce692d724e445e893092c7165c539475b8cea19e41644759823a04d21acc3590eb50c361ac875885e70bcc18642d985b232aa414c2a119591d6e4b5875a869325ac73243398672) (ReplayFast.packedGroup 6 0x12f25d3c9c91365205e2168816974b14745364b5581222d525d1c64709792e8604986b101bd2e7e205897c8b63250c46385b0973b161c2c78a7c94f70e4c53d46ef8cb21bba5cdc8b514e12e6614381bf11e52e5e495851c8b070ca42c14b958b960bdc2554b9394d225342f9869e9723048c259848a971f0b242c44939907a24e252ec5bd14b9160e289844309d60332187c7f70f6d0a762748583053a0c3a35ac5f30e81028605084888ab716bc35a81cd108113be2ad84ee971b0dfc1114b8b899a16ba5c4c56704552e1e17c83e493ab15ac39d494f93aa253a332c37307310db617b836f06d90cce19983350cc91066539879914ae106252ec5c514ba086a522c7db14891a0609c8680819b05942cc84e2816b033405a84a288b329cc3cc84589447288c539429794fa2a2c14b82088ddf1bbc53f4b8594da0ae45c24a5d80fe29722fcc5f904312e16536856d170704e411149d9999a27641794b818c521aa45994b7f904e1af2542c0ed150904be09784b310bd16f611881230b79165e2cb8a5514e52df60768a40886b104c4828434898f33e418140ff983a306c07f84c6958b117c4d844c793ee131c562428b94aa26044c1828a96470c045914b799402086a5b7cdc30e71234e41f88d296bb1a1c6c64b3d839a09ea591c6291665261e4c389b08fbf0dec3ef49bb9376144439682c889ab0a144198272861f156426a42bf861e0afa58fc84714b226d2579c705043d168e3628b1f0b4503f607e8006958b2d7460e4347807a0d1a2f5c6070bd50d467078350941f0ab4562480b929636b23e5c3d91016180441745b5983a16d460d434b8c0222bc4174307860e0d2a291c7cb15e6148a29ccaf30a7125e618a8a0e87c725e41f14aa584ae0d3a54ecdc3167d275e1c987df88160fe23d8c0910da9148e1c985228f2b153c04282088dcf2b1c5a18a9d0ca61ec457c45e5829e1f7a2f0c8250f2914ee7008e128a4f11142a5853a865733142938af9164617820edc1db0655171e48686e687032a2c1c38380875b008404785c6865729b415c83ac823319bc08c85e481670cac0594759802a003455247278892071c3ac400f8022003c4eb43398e4e0ce2165c2cb06710b8639382e089e30b2c170430f89e20c3a183c4f1060d1ce659e873896832cf46f54b3f967a37a216cc2d916810a861508b408607344c1814b1b99522cfa21dca5508752b9e5b78a72917f216445f48b3907e2b9a126c8bd049906e63cc81b887c722cc1f149e1827a278258acb1b14e52c1658a8a72953704645824a778b3229da549c67d15251bee08c86fa912f046444b42f182860bc2418c01f10611fae221815309da229a3e1c1bf0f851c463f58b788a871c442a142c3824e0b0a192c44706491e5646087948c9f2a6c536464d8c9e1932400cdff10012dee0eb8b66927324e4474428b851621144da40e592e60392025c0ef009527d61468b668dff01e437f48119be220421cbc653072e379a01ac31f0069058603e8160929f253c4fa4151829e2aa20a6c151029a085a2f0c5e10c9900d60a88034898f1324263821a96f3253c36340678446019c1154b7799f2190a54dccdb15350e061c085c496eb37c46fd4b7387260b4a32dc1d7055e196a228c54b08a214e2562c28515892bae336867104310ff6207837b07f918ee0df8aea8b43168431d4b71862a17fa327c3370b3e193a5b7ca810d7516c6529884712be16c25b6c651158d2d0e6e08b4296d729cc1648b5896d3117c2228b5896cf27a4355434788260d1a5b2c40b07fd272e10b883512ad162e52389cb0fd6162a5b1c90510f920b6180882d17e12d864b0888496bf307407f8c1a91a725dc469411b829a046a5aecc1b1033040440c4b5b94c208625acca7314aa094a4c8c9910c992d5e4f4827296ab0ae406f42419b4236a211eccef19e21ec4120823d0d192d4e52c8b5190a22cc21a4c3491ce52d3e6da88a91b6d2646509864e8a9b36d46db8a9d0a9921265a1884913212d366d48ac69697154c257848a9693042c0834031865600c25a3c50109192d166888302966f00f42304b33994e2cfa598c9b5166226c2593c36f12e9126e157827a892b126c24a848c95cf0c842304ac79b7e2d0a548ca73145a1e742d7435f86aa0d7c1cc438187022a2a0e8c34f0b41073e0e781d1042d0c461b7831094732b1c1124a358b42333a4c3c9871369284e2d08640935b14044da49979b7e2d0c6f242f39a1a0bca492c21b06c20c42432c5a1199e338a40cc10314f920262ac8a7c8beb17d432647df850a072c40c4709915e1f7a15dca5512ee0aea382c8a510111b8630282608b131c84208451d850e1aca26bc64b0e11135620b86ec899f194c1cb446188260cf2129ca73145a28d20bac12702e9043e26b810f14e613540e587ca8373073451c8270821f06e438b810f12ba135c26c8673080e19ac285850309aa133c26d8a6d14aa27ac3e481bf0d660a245178a8b0ace089c09d8497091a0aec2c485cc8373136c26b852f14da0aba0c8ca551521043e08784db09ae14bc1578a6c821f11840c8893d083e136426b810f11a20fe2087c461166629b40df87db0322253426784d9083e0d14087893d1432253c4a381b914e229b40df850f0a161c8426c84db09ae27ac2ee84070d660b6c1448a2f1516094c2b38a11044e)))) (q (q (ReplayFast.packedGroup 6 0x73432d859502b205541db86ff08a1169603e85a4905b0a8405882a90d32322c4168c788b230c742c884e2923729a4042841d050e246a381c8350e06085a5ffc79f0fee29125fec59913892b2e14f87d504ed03d660e8c1b13ee03d45654237846e29b22c6c3290bfd10ce157850d086615c42c643c989fe0bbc1e4840b17c20dec41847b1906a1ec25fdca73116a11625fcc9c9058114de22a85369797102c5e54bf78dfe24125fac7db18f2053c5078a6c846b2604164898304691afe30486be971b1fbc5c64ae588260c545724b6193021952547c14f087d22764bb862290b7166444e472d81da2a3a33dc72d10b619ea5abc85116c1077e42881de8d6f322c3548ae88a5b24845a241bd8fde14b435b41b7837a06dc3b44aad850a2d5a46ac93f1559131604984c481bf2fd45d880de8a17140c2858a7c8c8b23543224bd98032008452f491397b21ffa39ac9131c0d0bde17b84b109551cce3998735161e36b21a7c301069d1afe4b286be97eb015421680de83bf2d844f381df13e51b4e45886d295d3324c5994ab3920a104c1fc479595d215ca104c08504121e545594bef8aba16f2366c21f07b222bc48c469d8d9a02fc34e4bed888a114a5f5ca7714d90a8e15182b114f92fa60df828704ed121612a848497cf0bfc2e2498f93ce21444da4317862e263a5a8c9e716a12f963b9861c97c7339c67e46b5939e1ad25dbc7f50ffa29fa500c83f1b1926564ca85c493fb27f4536484594aa29ca0b9c17311250c2e390830a90571a3c415453794e615b429b43c3908a26ca057ca0101060f0c0574b9f86de2e7a373c8510dcd190e19b859f0c851e9e3d38a729227244c704420b8246082a5daca21147a20725d4c2c91361263e27588ca90770b0c19e477f89d6229a374c98f131112fe28084eb1371016602c834287af15842a485ae875f107401e877e868315441eb83be83470d1420f81a280870ebc02141a38682176c1cc86e8821f13ac08784e2807700ec0d1412994da04e432f4117822e04a2130c85b04c112e608e895681e703cc25c84bf12e5150610c883b0a812e8609884a886d736a4563836b1b6d2e7e17483429547140c25684aa909b29cc2548a710fde2a8a237c84d08dd2e3e093812508f52cbe22184db09552b86207886c913317cc44c45f18be2044a029c03300a5238e0e588e29587214438b89e7130d1a764c2869d0f2128e614886ec8adf14042b7496b8432209457047a792ee1e9a2d1c5a314e1200e4f38a9682271c5c4068802822316ac00187fe814f029c088811314f9229617684b10919225641a89f48f4f28ac2d7415182a229b20d0c2c914e5033618e80cc830f0c7458341518b320542090c1a10242061a373ca590f4d151e4288546898724fc26145fb8bce17ec13046bd90821af2111ca3904450cfe444889504c20ddc19f436b958e1b9c4528db486cf0dac1b380de8a7b2e64560895487c7213c1f1453994e614e429e496192c225aa4a7c2b900aa067a49cc31d173d0ebe2ed83ae88830a6422048e5808a085a322c62f0c8a12f246fc153114d17b60df828711c9081e2ae820685b32a8456b8b9081630b6464e82a1055231e45618c9e815702c405545b38b6617b2443c83f17691ca652a8b8e8087010c5344309838a237a113c3091751014e0088052814b29b40988227014a217a35cc309176d11462288a72823304fc08c46a38f32221a112c14504490c3e333830e8bd722c449c45418e5217aa291c52314e514de53985410a6d16be53986b9165e16ba2bbc57714e50c4e18986a2916f0a545d047ed8fda253a37fc1c30dfd162e513858a8a4f149c53944d7916e135a3ffc7ff1c0d2f8620587828c371c5c30d4aed91aa1f4230ac5610c2a2bbc5764bdf807e1b3a5eec5cb09552f6e4e787170a212e8e0928bda8c5b18b45d14bdb89fe178a277c28909dd2f6612585aa97af27ac4dc4b8b971629ca5eac2ef0b492f4e534886714b92f4614f87db04ed2f3e4f38410910f295444344ab89562aec253441b8ff2106a47cc9cf0be614aa112c29b139e23e204ac09500d208924fcc23103421b2a0a5c23102951ffe70489f90ffd11a64118469111622941a248078b32201a5e6c8c71d16234447e49898fb6286439f433f8bb60cfa4bac2e912ea033c4c44bcb870225d23c0c2ef0f012f260408b498b961232083c2e3078104160838b49020a172a4b8c7e712e123e637888f8978f10b402a8064978b03b43524bc3881e01ec1e042078106081a16fc2df14c902ae17380ab018508ee1d5823b12e52f062078ae295ef247410b48e191c229b248cc4eb15ed1a8e17c86a283d3117c31241e183c207a444548398e4220e2099c1bf02be047409941d1991631e435481d09227244c48c8a7e977f1f9c5864bbd817225d25cacb9504350b7616e8a649777086c1758438977329a401c80ef0d992ede5d482f2976b0b244e78910937b26f4074446f92b611ba5d9ca6d057221021c0c23104660e041c1838b04352ec63058888878701bc1e1437f86fe1b52418c0710bbd08fe4188239047e29f24b5c83d12d50f16534841d1309014e49f8052878702541e2809500de0f0a2f6c219117217b25d7c321108e15d25d6ca69103e03225d5c2ef079519a62e5821b0b8a19a25d4c3010d32324c599864e90f71c4c43d47978f2e) (q (ReplayFast.packedGroup 6 0x1a3410b4549885a3682229c3930a92114a617c017002a24143ef4c2d958e1ec2615c67314ae2f9a614c721139e29544da412f825e2e523c5c31b0f151cd639a85aa8f7b36543de4c278d5228d260fca35183d1e1e51a85a08ca7194432947358f0e1cd2612cda116991ef63bc87bc93bb27744e189b4866f03d435483369847023c07680e8984329b42e28840875b29b400c83ac811b007400d83ab01192f9e4638be69757117c39784dd1361134622f84d10a02188a51dc55d175523064608a2914752e0e53682b91705305e2e58ae09437305c50d471b80ca1c6a4c8ca6d19b6167c4c849d98b3e276260fcce31803167c567496d94da023c4b64bff904e13da568c50d183d25fe5508ad0839f29cc0e7852292db25fc4b6487b8faa21ea140c34f14262be46d084cf01ea0a025fbca930f7d2fd60b288a697cf250c34b4a6f94de29c2560c27b158209da5d6ca6912e62eb21b6c51900aa10b41b64a65842e0dec53246f394da1bcc4704bd996de2c3c39c4bc584360d845254ba589662e92525c41314952e9609884a2860b0bbc18f83049703085c3d5811d0bc51b2670387ff074608c611886c896c315cc4f747bd953a1ef4587cb0f1b512d06216804a8d7b171447080930d792cfe029821696670dbc61240eb80a203aa591c16b008d2c6e11985cb17cd20262a9880895c3110c246430186022ccc58d8a79069d08060fe82010d9d2aae49f82870f65013601c804d067529be4ad8172949700e43c849f1810a2b82264c487099228ba179c5a1159e0bcc426c59f109926f6154865f18f22fc414c8a8e834b2ccc0d28256926b24d449849b38cd61a824c6c14f141d25ae2ae8a6e9297143425545c794e219242e346a78d4e2032496c699124122663f3889891d30d3c509484d99b2284a423c48f15ae122a416ca6d19b6167c67184c68cc704e4331884c84af095c5998b1b14f22a9240ac30b0d6d1f4e63c86a9164514b617e852c85971a2c34c871d12420b2a3decdc5167d1ec66e28b408e73371439c477f9b862d02399c94b0e651de64a58dae8e9324b4399430399f60c0a179ccfb05e502c60588cd08e5b02c4669400b8162002a150c2a119a11a661508cd28d170a8400546418d161902314c68b199d0c0618086288cbf0c0434c425784ae18a2321c15d0cbd089e1138642815702b4055470393d21c0a37fc00d0f611bee429896a8d671c4c3f887d30f9d19de4de8a708c8b007c5ec44b98cee19120e0c1c1097115be5e28a688633231c4c640538632014a184c4eb0add04f62228308823304f408c44d986421362191c9f114e50896191816b005d05060a082248d2f20f4474465f901a1bdc3a4465b8ac22182327c9e713e514b638e852c88230e4449541d1907e24020c3c75b032100d601a8d8d0aca16640e880351b1a15940c38ba502d605a41bd41d18cbe00d46c6841103a2117c389879914ae260c4c089cf0cfe1ef43af8b1f02ca0c743bf41d1806a36340e8856502b62e920e8cc8b016231e415486b71842197c5498c0904ae074432d83390c9e0c0a32fcb9914d90b2e5a282ca8a5b14b416545e594da0e441ca837b0f5620d409b865e882300d46c684110bc919e64e7843a88231c4c4f38a550821179601a8d8d0aca14f4536443b94a6211c4d94195863a177201ac035054202c464582a918f2053c2f28a73032a167452a889a832b02c4150869906022fcc64582a904ae302463c85e514e62fd415a828d032a02c464582a10d32095c1548c7908a2104c1808bf3181200f40e6886b10660c3c416845b09fe0b9419e419594962a3c389866717fe0c3c33c843b0f422d8201ac00b0d2e33145368c2309e20b846828be30faa334c0ca8a550f3200d412b830118120c3c5f9469799a21c7449082e08cf3215437d44518066058c1dcc31f15550c2e12b8698832b29cc0df82870b2a1de412b830118122fcc22886b30d6e1fdc1548c79180205640aa830b077105461bd8780806b29b434c82870d6e2e0463c8151185213fc0a7844f102a065401e814f050e048440a851d082600d4396869707d60c6c5aa870282a3053c01e87130f320c3c4b781510cf219d422782c908261cc434a81210d39196e6698bf688a329cc0df82870b2a196c6138163076e1bfc2284bf7999e1a2232eca5512ee197237dc6050df51de634c8b810d6e1de463c43b987720edc5fb4c29985231e453b4be394da336c2cf8be298532e0412b830118121a8c5f94c2782be1eca612c2eb0731308e66d8a6d0016167c3924c218016334c38e4c1f88860bda60cc5610a9615da60bc8b514e11c6e026821a816b1c6c05a833a89b327ac26c85108a4b14945384161872a058206fc2b901bd1a36216868c937b24340cb85a281ab03541df41a788260c741fd417382e6069a071c0e305b626f260ac2ef0609304e17280c28dab0c741dc468d80aa2d522bdc9f716be1a3431c408d809215ea03bc077011a0e540ea86d4896f15c425b4c118042006414385c500fe06fc3494637950218da607c2af15093036406874692c319f452b8960981700fc01e873e8a6f14dc5394c0782461714107417382e62222424c849158d30160df8a6c953f021454f404d809a017c2bc4c03875615f25a1c9810c450b4e009800d06f60b4a329cac716862c3c3294781883a1e02600c29914e6) (ReplayFast.packedGroup 6 0x3363bf80cd0f61038e5b78bd9019b1a1c50340ab862202561e683d314f90206177841d13a101564e489cf0a0220c2025c8e300830104538808109ae04cc4af867d009622c404a805500950256539841914ae258422f8a6d17f61fbc275831d082626fc413885116d626a44d18605067d01562258054811b1ec420a89c08103012c040811b14d902060998a71009601042c188b116d229b4046805582ca1642025c041026629c4458885114b2012c20c8a731302108c33f895b126224ec4998bfb0f321c844ee86b308e9012e536854b0266075c2b6804114e222c45b4859508a219840af81c080830f6c0998a930082143c22184eb01990106099804108be1b9a020ca6d02721c8402083db0f3204cc53888c714ae0a3c42880550ac22184040845100e6295c2af813905de107402582b505de057c135893f06f624145d9806700b6030c04f8ab080970254077804a812b11440398139056a0bbc20e8bc9012a074c09a811700ce11e410d84a5177a0fc41e34095883a0dec10b88ff0662025405581231561015609983db14ae1c8453682b5051e010402a8501131d0206280847d08e2146c32d405585de124425880a1075610740258bc908720f041f48b7c8097012402d83ed0af1010604080e30a2604cc53883db0886231c53682ad027205942108433129e015402581ab00820b6c21480930ff602f202aca8505ee015409785cb04361fbc2b384ab0352209c4b94081826629b4156808101ca0fa45be40e587b604cc53880e3118e256c2218a6d055a1084040859907e20fa45fa84e501ca1db42e540e5857a04e42878681017a159c072408194da038c1ed87990266295c1568a7112b6231c615840f088604e421081650b320af404084b3095a12c425780f301ce16642878165009215140cf83ed03561482073c21b01ce21cc3524081857a143c09c883d09561a0433180bd104e1fbc2b380930abe0204078852107da268c06f476d809230e23afcdf10e391d7639e853b0e0f0c344b146798eca1d72290c8a70806109c43a40e387b61e640998a570e42273c33c8b1f0b52260c33f875f0bed0206372882101c61c1c040876c87b729cc2ca8a73088a072c584408181020f6c290476d8c1622441ec824b04360f544db43078eda0c1a4e0c81312c520064008534934b12842b887fa9327368439b8b5d0e911c7638f8dfb082a1c744b1c76514661d761288af5057e3a0c3ae485f90261e2e20a8a330ed71d9457a830784a23a0c183875d86b614d23aac9c10ed51c967008e148e3f37fc3aa471d9bfe3852345c68b0e491a16345871c8017002c38e42fd85fa1c72128ceb504a114d675a85348c87113c2b289628117022c25e4259950a096204dc4b3108e026c42f46298036301a30ac00d16c505b60098756815f05b4321406380c601b4057458584ae309a2abc66d15d913e638b8bce86db0c541b6431788860c5a276ca2b0c2910862c28420897319bc38f433187221e2a196c32d1645088e1118a6c85731e7425c41c188920702029c00d00a5046642a811884a70c04314411b8236110c2cc8331002a13b205ecb250951023628784430e421f5409c82b914e629543cc8a7117f622d451682530fde0f941e88685017a2674340882709660eac12c85cb0006023402480930af20b6c23582cd076109665be8c2305b62ec2099ca6d02720ae45558a7314aa1e645388c5517f622d412987ef026625742fb875d188a155c0498222826729b40398aab14e629c462a88b516d2103c09980ef09f2269412f825904ba0ed4559811d132504ce5558a7314da29c462a88b516d229545fd807308a20bbc15c81bf0266315c6104073872a01ca62bc90514c9196e254865b108d31562288ad498a7110c5bfc50f18a52b5639381509557165456a839d073e2aac536417580062eec497850102e92b5609e8a6c91bf279c56a470781de012407141cf863e073a097c519025d13b6276870711bd039e076808101ce01a447f4b658ad61cf2310c6210a0d1e1661e8ac6851f0a3c538844516250a3e5388a6d162616545b2865d14e22c4c2b6828f073e0e7455547358b561e1439a4b658f8629b2592c7ef16fe12aa072c09301c927461b088ef01020d020edca6d0272076a08dc1d30892046a44bc4470f5620d45c647eb862a2d922abc66b112d0a066048237050103d607a827889d319045bb43318b321fac1988b24884313a42ab842114711c7e38f89d0988f2b1c623884898a713ac0664c518dae1872587cc3b16991ec63bf8b0f0f611b6660e86d91835313e39589e71661147e395851e98930c6c6244c4d8a9631045dd4c479812311a0e7cc2f039d312e6d0880b183d312601e84ff05ca1182229c59508a53116390895d188920de41b88e4988f03d42fa4c4593060b242e689d09887365c6d488489883152c550423799e208dc6774c3f804600843084c3d828e05242a64c3b8032006c30840bd8c56110c3f780bc987315e415e80f2983f2a745ae87bc962729cc3cc8c1e95bb191c3178796913b295444e4985930a0d821d7c03d083a0bbc1d78add162525ce4b980e28b23143c2758590876f0edc09e4453888a114a475ca2d116a23aa61bc239000d069664981a4983f29543d3437599b6307c5364061862a0dd4525405980c2016261ac2ad04f930ce51a882c9863))) (q (ReplayFast.packedGroup 6 0x37745f8865f198a0a840c78d050a5a24845a289930ad603444f382ef0aba33346458c790d52159438b834f05e6102c53682b3037e0c344288a530a22261c56285010246047424889050962170c52483451356297c1238a71053e1c1417a430d9bba312c6d086a91a0a3a2c66289911886379416842f5901a0b0a168ce1b1cb612d42298e6b03310ace1ca85a484031c7c6ee81990f1637944098ac71876244a068ca6914da037453887db0e260c7417784eb0816110c570855d040219cc52b8c2b0f9e26ac06881bf052a023c1cd420189d6110c2f1811d06fa0c74177840b14321f6c5c7855d037e05ac4e784e314aa170c4d58495061e009454640dd94d229c418e82ef09d6102c27782b3068a29242ae844315c218f44188083072a0e441df892b01ba0802159c4eb05de110c57085e3023a0acc15bc8c715e2250c52988870cda1a5a159c4ef063a0df4203816b04030adc29741e99c361e2a0cec73d061a0d44094419b9bba01aa0cccdf10e3e37ec392878a831f197c35b41679cd606cc33c404b8e5a2482020c04114da012c0a78a0e826b0ad45e341299cd6396c25a876a821719444248de481e710ac2c784b680cf15ac035404b809629cc03384430216117c0798a71116a108c54885cd13ce296a086c80b01c5042e0208a6d055a2b540b1805c81e7010453682ad0b3a2fa2073c55d05b1037e3f386b4815b16642ce8a5a80cf01040338a6d055a017204ac66d0da501d633886d2801328fc004406f843613d404a406b9b4237c42258a7080cf10e4033806b0622012c5398a2d14e229b45298abf02c6146445a83db00c204a4421879d0f2a26042b887ef062a0bdc09c842302be059c037825b07e6042c49f8c3100ea03cc42e824b178901be0258a7114e622d45298423145a29b40208abf02c614641ed80610252210c3ce88590f2a260454085670ae20c54209815f02ce1efc29f829111de1e4401f89e712a20e641728135186101ae0258a73062210e453888b500ce02b44288a6d145a01ac0258a73062210e453888b500ce02b44bb816710a229b409c8abf021a01bc4f5895101be096c1fa83ef07e6039c428804b14e6059c4f58951033229c445a8413015a2604529842314da28b43f78843093a1e745408625127e2d5412680f311722174302824b04c200fc34e40e7963608aa06fc04117d229b2037ca710872019c086804b14e622d420980ad13020594529816710a227744ad8a6d027228b455f81290fde15c44218a81031e096c2c383ef00de02f425383c70126209c48689071216037c4cc89e301e2039c53f83e10dee101426b418f94da010455f8be8821b06fc53640ad809629cc529842302ce0594548865480cf0c440338061062a104c020804b14e210e45368a73116a28b40b18abf02be043409c851907b604a417b8571015a096c2c3810b127e30c40d588e1081a024c0828965017902b628c81390f7e02b429f410d8622019c0308315082629c421c8041009629b453988b5145a058c55f81390a320f6c09487ef0f2a2bec48787bf0159042e2c3841314da0be418984ab07ce01ba056c3fb08120a441b1842880cf0c44209804b14e210e45368a73116a28b455f847d166a26044c1813900ce0674035832110aa17345258a8104860e2c1c3862b10c224fc1f284a9015a12bc25d826905662e72033c04b14e210e45368a7308fa04e44c18981166a22d45168163157e057c252826900ce29c4536843480cf042c42a85cd1502090c3158861127e019c2e585b905ea3082085c04b14e611f40b384a504d229b44bb8abf02161fbc420812913d6254458d410b833a012c5398439145a29c445a881d040211f44c08a81094a161c2c7825b04d229b409c8413157e042c1f3806f017a129c049882701bd042e0258a73087228b453888b5103a0804252826914da04e408582eb05ca24fc03a85cb04360b44253410b809629cc0b38439145a29c445a881d0402254423e8981150212941348a6d12ee0c440f480750b961232035c9e70336063c0ce801b0032012c53981390826057c0b3895109822a6c035838f05b625945258b55120901ae4f380390826181c54d8889071e209c19d806b09561284086810b095a12bc23b85710ff6207c5ce86ec898329cc4c08b3502be2a04164862b04860f9449f8905015a304a21ac37b00e610d206fcb2d01bd01be53685cb020a2df40d580c5119a01bc11642d18496209c0b941e9957e057c49f890503d2298c1cc88270c0a20844498259098108060258a7308fa260454084a504b625dc209816713321e8c3d288fb0e7e302c53382d10402172c0ff884689af1d042f387d8894b29b40208abf17d111f60258a71087229cc45a816702ca11f40208a6d157e16745f4447d88462a4432a447986920c1a1e3c4a70952209c1e3447192ee1e9c51b8ba6889736546258da90e3e1c7420a8de50eca2b1c1288c3b187a0afc48988008873057c0b181508867188c1eb80548853269425544198a6a0afa1edca73039a20d45c3881c878f1fbc372433f98f22a941a78c0903562fca188c16500961594539428f8fde21ba0d5c35d046903c652680f0826b22e4302826082673a2c1ad40f390b203ca097c859053603ca08dc6a9142503ce45c85f881e324ec3f486c681cf14c43f084050e89039653889090a49) (q (ReplayFast.packedGroup 6 0x5a41be409184fa09fc14482bd088603743fd84e3021e0b64247850b05ca079c2b38a1113fa02445dd8225042d06764bb85cd1392244206dc97701b505be2cc816b0a5d03760b481c081b3396c0ce40d781a229a406e81cb01ae29c4529885112b60f8c5a8809502dd035e06e81cb12ee279c06b859d01b5035e06e81cb12ee083470d80d113ce3a2c5f8865f198a0a840c78d050a5a24845a289931b42333464586a90aca186c6c6832101ae212c203857514e237c463c842f0d1e30141a78a6d05e60abc07182770e7609fc144834901b203346f388131bf628cc21883590365072e53480dd0396167410380d1117a24f442889e715e2296c164866d1262256c53842079cd6072c2ca8e1b096a03742ce855d1cb63a2c5f8865f198a0a840c78d050a5a24845a2899301a236846668c8b0d5215946c6878d109631e45388df1069e1a3c17980e30e7610543b28251057e14d41ad8e8315ea28cc40983490199072e06e80d114d2072c49e88bd10a2294c4f38af114b60b24336893112b629c20e5ce6b01ba2fc40688da10aca3634662818f199a1aa46828c8b0aba1e3463c834f05e6197c1508921168a212c296899301c61c5c4f381cb069203320e5c40b05de386c25a855d1cb63a2c5388df10d1e1cec409878b03962abc22283930a221dec1fb8501144a15a42b18427145e1bac1528276839f08cc10340dd89de166418e840b14da05840df82af057a174c2e780dd158205ac495827f06f6115c1718403084e05dc0e740d9998a0d3c4c88cdb14da368414084cf01b236d4188c3810735073e2ae84eb10c5056e205831d0b321574275844305de043c4d5816b02d22854041837b07950346068838b13ce056c3958b53062229cc2ca8a73039e275a1c5c31114e6164c0e5854f072614e2188c0d10622056c52a8c4f109e215426683210e5622744f38b5312ee29c40ca898b0b5d0e1e33387f7070d06562ca89d6820713343db4101983a306c0ca81010206204c519816686230c440bb80d08623166418843878c921b0435f43499b42331462186a913210c1e2188349096a0c1a188c31102b6034452a897711fa2344536831d08161cac4f38a6914ee272424f8855109e2e2c27582ef0dd10d462d587350df22fe20adc15b14e6072c2ca8522841b16544f38aaf0c35056e0ad817701a106565af86d9122505de4f3897710a2294c4e4849e82b703441a8815b01ae167453689e711a625dc142840b037e0584564872f02b205544f486230d2a13fc1bd82e312ea0cf43c781770419036e4e487171371035e06d886b06361f345568631072a035c1fb40db88160fec16983f907222ab441989e9038e185406d852e82b7102c18e859902b6065447e852f0722036c43e84d486a336846628bf1031e33346828c8b18f20d3c35482f306a215946c68d951b52279c06889c90e2e25dc4dc859d0c360c847458ddd0cbe0a844908b45189614b44c9856b14d229b40df82af17a209dc5218b0b070e37944c88848870f37c453885ab10261c7c70d8a3306b20a2413f840b07f610bc20389d71bf610c40d9ce6b036611e21a8ca6d08160c7406ec1bf0b32173c0b0841107f1035621385dc81a303441c3835081a30e2c06880d50f421e7c06e8a690326214c53487130fb6110c4a981270c4e13ac177855d08160c744c48a190e8e1dbc4e783450bbe091c538821f13ce1c1206ec38b01a20354534819301a203543898a690fb60bbc205855d09d60c7422185e314320b64093811d171e1d1c3b7831d09d6102c17785990aea0df453882db044213344d089cf104a03721c5c55d0f190b4630384b883271c4c3cf87a116321f2432a89e105910376212834481ab15743c680dd13ce0bbc068855d14d2159438b82d110a2294c5788511058a261c562850113fe28241648123023a124412181930816241452485df010603542d142d185a2165406e859d1c3637745f8865f198a0a840c789211a0a2d1466686a9191631e41a782f30a5a264c2b585651b1a3a2c0cd42d19bba36846628bf1031e33343548d05191631e41a782f301ba26446218de514da197c1508921168a312c745852d132615ac16840dd8b3203720cdce5b1cd612d40cd40d181a20e1c0688350870f1654539435194e6072c2ae83930a710c4618e8b7281a30c441a880d10b2e1c5c177855d070e1b9c4c7845f06750e1e6ee831106a20344536859f19162fc43548cc519b6190c6c6855d0f1a31e41a78a13031e33342d08b770cbe0a84490882d0d0a0b844c9856b1c3612d42cb86431b1a3a2c72d85951cd6066a1a8cbf10cbe3314150818f124234145a280d10622167434286431b1a0b8438b86a913ce0bbc2ae8ccd19161e3463c834f05e60d444c78851158a0cea1a8cddd132615ac2ce86430b2a386c25a8d8d1d16396c735819a8677102c1f983f500a90c462cc80d085eb06fc1c48c3b145e297a068c55d0f1a37745f8865f198a0a840c789210d0a03442b28d8d05c2333453482f5105a264c2b58a6d0b3e336c52a830f0d5236846458c79069e16845098b77189636546d48c471bca15945368a550fb61cac4f382ef0aba102c0b083110ce61b9c57888511586263c4c182c9024e0474280845d14e224141a287050c5a286460643119c363a2c72d84b5061a39ac0cc430d872604f217ac55d0f1a) (ReplayFast.packedGroup 6 0xb60018a69060601b421682b301b2064c3ed8a6d04ce09b4016804708be25744f082c90bb2024c1b3839b00560bdc2e2404794d20c0c00182b301b201b43ed8a6d005a02542cb8731041900b613781c104da097c18a89e7061e0bbc2ae840b0c8a0c940b0845f1722085c2ef8051008e00b4280812880db0c0c0368e6b08be03642ca85870b1e34142ce8e8b181229a4354832b0d1e025470d82b31b1a2fc432f8cc5061a0a840c7892105c22d143a484b51812000c3488ccd1916396c0e28c791be22a941798d950ef22f6439d84150eca094415f853506b63a0c57a8a3310261dfc56389910ca10cae3548e6b00060acc6c68bf10cbe331418682a1031e24841708b450e9212d47458691199a03646458e5b14d2377417781c50aba15ac63c8aa505e636543de833b1c361d7c6f88de50e3e2b1c20a865102020caa19dc7170676263a036c30313ce03642ce8003056601b45348717012a12fc106ca6d037e10b418a82ef0aba102c3f58a49068a0ed400f820c80db03642c782b3000615744f38a6d037e01b2187c55d0b2e09b42c7806d885a0c54177840b0e2e12fc1a2837306e20c3c041834100d90c3e1b081230992082a186c2a10d090c0e2cc80d8839f15740e782a512810b5612882bf1be22002159c0d90c86166406c42a58aba2e441de82308233133c08c428188160aca06cc00301b229b4192816112560c5a13ec329046710b42ba420d84620d82103c1bf02c224ac2e741d18f6203e20ccc42d0ae903e638f878b033220ac409406d855e290407c8a2f00d9072e6f2899116d9036653680d9034714cc53941818e2e1f943b886b481b32fc46628cdb14da167c0c78ccd19c603645bb80d1037e000c2ae8759064a0602068cc8b01a1036653680d9061904a649785db171d03662b281cb1a0a1aa46628bf1031e333432f82a1124220b434283390e66000c6458d8d0d2236543bc81a303a237743de8129038a31e41a789910ca22b1c6f2831514a60bbc2ae87171d16263c5618501024629243ff80d88253000c3488d0514da3a2c72d8cc51916386c1038df113221c7c3288415158e37946fd8725146604a20e8c1d114d2025453841d18006074204aca530e2e279c428895b15e202545d4420797e20d3c31d8c7883a30c54216857483971c5c0018a6914aa1f6c0e281cb139e17cc35a85a9085a2ebc5ed88390b021d444ae87ad0f6d072e0e58003062a102c177855d14aa1c5c373898f08be1404524801f0bbd072e0018315081617fa06ccdf10a7637ec06c401f94da0abc0df801f004227f455d86f2838b15743c641b3953a217a0d1c69116dd067652a8193061d000e53680030a4d06061428b6681af2a0c06b417f9b422d144258c1f046e2b3a0adc4c7109a0c0a08ccde70eb9040e2ed893881af27f430840d198f21aa447440918ce6295c3db400381ae024439589e7152e29a406b80910232040c4c084cd12ba034416485d9012625dc22f8a6d000629c40df87bb1422067411985c50b960bfc27f81b2820729a406b80910232180452a872b13ce034453888b502b61e843cf84cd0206173456f882503020d2c0bf82f10d2a12fc3dc87c10345056e04880d70e56279c54b8a7101ae056c3dd819c82b7035c3dd8a690122035c3958a550c461fc4538841b01a21f1c2f789c3139a169c36b847502b629fa0ceca6d14d2024406b872b01a229dc3e38b0b0bde26843f185a682b7287c50d409181ae295453480d10122056c3d0879f0339056e52a872b12ee1a545148a71037616bc0ca40918122035c534815b038a064c53480d712ba29543db41c58122035c52a80d11202213c42a84cd038a056c06b872b14d20244480884f10aa13346628bf1031e33346d081d11b1a1b9c70d8a550c4612d47458e5b19b6338c536859f01a2322c63c86a9061e1edc4e189cd069e259c7358a130a862ddc2df8d951b52311c2298cc517e2063c666865f054224844168da1109629b42cf8cdb19c6322c1a78a1316ee033434283391326038c6048a6901a2035c0df8a550c1e1d743f78de713fa2a0c3088a71099e106c51e85b50be9071653888b516721e320adc0d70f8a02440ad845f03662e8a0adc15b0122035c0e88a550e56279c25f8695052a29b40e581c50ada11141d68c4d1491072e6628bf1031e333432f82a1124220b46d0809101ae07446c6884b14da167c66d8ce3191631e41a786a914262ddc3fb8d951b52311c06686850672264c071872b14aa188c4e689c30dce03443fc860f0fde386c60484b51d16396c536859f19b633145f88a69037e27f4541861114e21a3c51e8e6b0b6a1d742fa8396836739ac5368c7908a633145f8818f199a197c1508921105a36842b28d8d109629b42cf8cdb19c61aa4645834f14262ddc06b87f71b2a36a462380cd0d0a0ce44c980e3096a3a2c72d8a5501a229a45388df10d1e06ec38f88131c361c1a0adc0d101ae295453888b516721e32081c79f0f4217842a0409194d2035c048810314d2034406b89e714aa16240ad410394aa26044d3895d0e2a040a048ca6901ae034418e82d509d629b43ed82af037e1fdc3e387c513c2024422f82c9048618d425e8aa7012603741cd8b1b044a185c10b80e905ca00a2048ca6901a2035c53881bb14da29543e2831d0b32101c16a84eb055e06fc59c809102d6))))) (q (q (q (ReplayFast.packedGroup 6 0x190461a822b183a306c2c785870129018e205828105de15741a4802d0e4e24140348281005a29a41a4805500b61c9c482808305021c9c482840b05de157415a8063165620c41f4806f06f5020e0ca8e1b16fe3a2c390855d05b229c46ee82b50fb631e46c68e5b17e21cc4280898112ba260c7358a6d037e04e4041822102c60ee402284cd0592124c2ed801f0de618b429581751529020e32f8cc5061a0a84180892105c2333441687490ad6336c6718a6d0b3e241425a82ef1812085c1bd8a6506261bcc0358b5f09d101a6595883101060dec1df808900d2166a04ac567103101f6221845f0dcd01be027806480c72dfc42885010a3d016e52a8055805a01544c68a6c80ab00b402a80630b1e161c02d845f00fa0c7c0b18045012a0f7c1f38a6d003e06fc56485cb04fe07e42ae82ef054a25fc03783ca812b00b403e8163063e01540708063008a013c02d845f14e21a3c6f880951c3639ac25a885b1d1616545f8865f198a0c341a48d8d1a0a13c41508c7912422d143a482b51cb601945368cdb037e09a203ec02d0e4e018c07a83e700fa34145f8865f198a0a8463c8921168a0d246c6842d1b42212c03183eb07ce0b6c02d845f00aa29c434788b5012a386c73584b5005a216c745859501c20c342788749056a302472d862505ba209c5368cdb037e04e40ad82d51b2a038c61d8b5f1b5209e4563811b019a046203ec833042e01f41bf40f5812a00b439380f506f601f40e4837e81eb00b439389050681016e02a8a710d1e37c404a8e1b005a216c74580630b0e163c2ca80e117e2197c662830d0692363468284f1054231e44908b450e92302472d823700b6058c21f827f046210b42138da119b6212c0ad80e31b2a1cec6d4841502ce28cc40980cd01ea072a118c02d00b6058c18f805501c2018c022804f14e208dc3478df1012a386c73584b510b63a2c2ca8bf10cbe331418683491b1a341427882a118f224845a28749056a396c0328a6d19b6056c6ca877917b21cec20a876504a20afc29a835b1d062bd45198813019a157420583ff076a08c412040f581ea2b1a02dc05b04b61eaa02dc05501c229c411b868f1be2025470d802d10b63a2c03185870b1e16545f8865f198a0c341a48d8d1a0a13c41508c7912422d143a48e5b00b60c7c0b18045087e09fc187842d084e36844258a6d19b6007c0ad8d9501c636a439d841502ce0a94519861105090c3e016805b02c60c7c02a80e100c601140278a71046e1a3c6f880951c3639ac25a885b1d1616545f8865f198a0c341a48d8d1a0a13c41508c7912422d143a482b51cb601945368cdb04d10a16616881284d3056c6ca877917b21cec20a876504a20afc29a835b1d062bd45198813019a0a94120c61104362b1c1b6824080b7038411b8095005a1c9c03185870b1e216c15a834904b6241410b82e504d20f7c1f384270c4a0b7414287190c461404246805b096612643794285887e09fc3fd848d0a021c5c3114269805a1c9c482834084b729b40b04095805a216c5348055012a29c2031c02d1136018c016885b00aa29a404a8a70846f06fc53640ff86f6102c20140e1805a167406c8a5300c7058c617832b127d015601682b506921574177838b0502102c02a8727120a0c0c0318aef0f56058c0278045061e1c5c2688345090e048c0f1833b0435018e016872700aa0a044828303032a12d47358e1b0692216c745838b17e2197c662830d1b1a341427882a112422d143a48ddd0ad60bbc2ae8c091cb60b640708163127e096c134837b18ae0c94031821b00d62d7c11b40e18aba0b64016872700aa0a0448283030b0e163c0ca8e6b1c36102c1a4885b1d160e2c1778ddd056a36345f880ff03c60efc1e083e706f6013c022830f0a8a086c59580e107a613d45178ac914d903fe25a865f198a0c3468284f1054224845a287490ad60bbc2ae82b51812396c2f1848b09ea03fc11b806b064a0a145e385ca8677033c1df41e383ea078a02ac02d10b60e2c428805508be279c52d405585021c9c482840b05de157419d81630e320dec02a898e86771574177833b1135078e0f1827a8717167406c8a5302c6057c617821705030bbc14043738886254a111c7ef04450d262b2802d08862dfa08dccc514da336c2cf811a8683102c1bd83fe83f307d40fc884686570584536430f80ca0f9c03843039136058c3ef42f395162e24517411b82362be2159c31505650b5635e8a6c85670c941698216850b1c9c41b425f865216642ba41e98b3a294c0f4425789d6305a11bccc518f20c046668279198a1aa4179420195120e7c26141d183a21e1410041cb998a2124354899082b73314604815a80af015c3c841c1850a2a3a0adc257199a338c11b8ace82530dec51d40d98b3a226a023c42d0fd500b606c802d0b2a29ca016c1c501b229a400182b3005a16742cc8595096a36345f8865f198a0c34150818f12420b846668c8b1cb631e4354819d069e1684682815b05e61d246ca877917b2011c0948a70808f36346ca8599033a34143548e8b0b2a16743488e5b198a3774177855d0f7a39ac0238e1b03961d7a094c24d033a34143548e8b0d2233144c88651158e0342023c71713ce214402340d18d1e39ac70d86910efe1cf420a876505a901b65368cdb0b3e03445bb402d805a29c2023cac50675) (q (ReplayFast.packedGroup 6 0x17cc4e780ae81c325340704193885a22da0c0c5f30fce273c38b80ae82ff1cac3cc8a550fae25743e7845f087a037c4e781270ea230a41458baf0486233c3e8826f116e255c49340958e561a6c4f289df14d21f5c0c0843d012a17cc38787a9136504b6489881280fb04b403e40f99be229c43bf80f8820337c40808a7082eb0a24179416787220c9a0adc6c306ee2f920a0c6f10c4d0386070821e823f29a43f3863f129a22d45c980e10cee087a08cc84b1bba36543de8118823737ec18341199b520742070c63f0762038207ac6030431038640d88ea812b05044e783c281072dd4392407d823e27e2038c389071a01c4517820a80e30e3461f82f480df00b42938a6c80b71c844e68a4f0c450116235828f035d00b602d8a69008a00b4629819c80c716541db405b80b629c434780451be229a40168063088e11145f8865f198a0c341a48d8d1a0a13c4629824d1c363a2c25a8e5b054201bc0168063088e167453681bf11aa0582037c23714da336c5f1806f0b3e2d14666874919c639ac5678d950ef22f6439d84150eca094415f853506b63a0c57a8a33102603340b0805514da0ab411b801f00e22b1c6d48da1041a1c5c268407194e222d461f8c3d0c223084125885c80df0c0463c81c080c729b40b0802d14d2011402d8c5300c629b40378e5b049a386c6f88a710d1e2fc432f8cc5061a0d246c68d0509e20a845f18b450e92167c66d898d18f20c046668ce3159e36543bc8bd90e7610540df82ad027222d44b28e8b0e4e12d4735876504a20afc29a835b1d062bd45198813019a0bbc038801106620c9462b88271b422c3c16a40719a0a2fc432f8cc50542011402d802d14d2314c0318be3168a29b42cf8cdb131a31e41808ccd19c62b3c1a48d8d1be229c4347824d1c36396c73584b51d1601bc18684f10e9236543bc8bd90e7610543b28251057e14d41ad8e8315ea28cc40987bd019a1c9c48281bf055a04e445a88d5127e015410b858f0b0e11fc13d81cf04fe079c420822b045a159c0498a050b462b1c2db88dd1b52120c6d085db146101be2a5859504022fb2034c4ff05fd018e5f8865f198a0c341a48d8d1a0a13c4534804500b600b412682a10b3a29c46f8868f14da336c5f1859f131a2d1463c8749060233346718acf1b2a1de45ec873b00c629a4016804500b61c9c18d824d0605018e6ca877914da06fc538868f1be216746298e8b0e4e12d472d88d5001a0edc73581e910260334152807705661844612405b94d200b4022805b18a6067202dcdf1050200b41a48d8d17e2197c662830d0542071463c830112420b84666855d1bba12d472d8d05168a1d242b58c531d16016c536859f055a06fc2298cdb19c62b3c3de871f00c6111c49f805511aa01a41f986c91c36204c20a8a330eaa094415f853506b63a0c7358af480d32bbc20582ef0aba2f540f184870e2e1342031cddd069236345f8865f198a0c3415081c518f20c0449082e11a0a2d143a4856b14da167c666802d008a016c66d8ce3159e114c6298e8b05021c9c48282ef00c60c941c886e3104e066c5ab8e1a80c7157416c8bf1198a071463c83011a0a37741a48d8d14da3334016805b19b6338c22981bf055a314c74582811be212d472d893f00aa235403483f31c3639ac03140698aba0b6420582ef00e22f540f1892e80c7197c662830d054224841708b450e9215ac3ff873b082a1d9412882bf0a6a0d6c7418af51466204c3de817f159e0db4124405b805a0e2a02ac727127e2414472404f8e76396c25a854d036501160e28045063e013a022c0450886016c22f805515de11145348063005a013c0b1802f032600b453888b5069229b40df80550e620ad43078b3910823084175848703ce1aac2c785871795013e534806300aa0114221802d14da04e402d845f088a0ad444b81930c1d01160168727008a24145368160808b29a40318055005a016c39087db14da06fc022898112ba0bbc034822102c6013c16484cd005e17643e7801f0b96024c45b848d142210bc21384f509f62a2a034ca69005a018c02a834900b601144ae80691b1a31e45388df10d1e06ec73582ef13062604536859f198a2fc41808ccd0cbe0a84490882d19b62dfc7458727096a396c037865f061a0a84180892105c21d246668ce31c36302461d8b5f0c822ddc6ca877917b21cec20a876504a20afc29a835b1d062bd45198813019a2b1c1a085491b5101be00f85cb091a140403787a1188a17343b0887e80df1574534802d00aa016c00f85cb0fb61c84022895d0f9e0bbc24581270ea60b02034ca6d037e1c9c2ca8b85076e2834049822111e101161a4802d00aa016c5368139037e0ad4398807d00b60154398802d00c629b409c81bf14e222d415a82e505d601a40418163008a1bcc610806e810700b4534805500b6018c5368139037e2dfc39382b5042e2e340c9860e80fb123425884b30de62922037cc1905b101a65368139037e1c9c15a85951882076c1db86f3127e0112031c05b005a0ad402a83491b1a2fc432f8cc5061a0a8463c830112420b846668c091cb637742ae82ef0502102c031845f0e6212d4393844508862bbc22387ab120a3a2c243893f008a0d14091807d1c3639ac5368cdb105a007c2cf81bf0272338c3a4821b06c215ac067838300d60efc5bb81f503da) (ReplayFast.packedGroup 6 0x16146718c01021a202c39d8d951b521054046876504a20afc29a835b1d062bd451988130f620cdc56340d1827629ca051c7170fce307460d857b0dba1b6c40282cc80af22d432a898100ed0156538802d00d6396c25a80e314e629b4085842d00aa015c3548bf118f20c046828c8b069e0dd432f892d168a36346ca877905961d245ec80a318121c5c745832508160abc18a8a690fce336c45a8423145a04d4121814315221e7403b845f103a21843f580d115fe27bc1d98653011e193408389aa826b279c38b82ef08160c5453485cd0caa26ec562817b0a021fac593834507660d5c050871a814729cc45a8423027629a202bc32505de102c5398a71005a29b408582af062a28b445a81390a320db402b802d14e210b402a8a73116a108c09d8a6880af1a3409a8717127e253c02c821b0146156c22f89e700ad04ee38b835d03561952085c42d00aa1592033c99300cd03d618f8be081c701ac0e2408d9096038c6ca873b06d60232073c475103901de49e895b10a22bac498407592b601d2035c02d00d629a431f8a7114e622d43f386fd0fda1c2c51189c9147e28f403b8a810e2e189c52187450762141c4a388c080ef1f9c0cd406b94e629c401688b50e161e742118beb0b9a29cc4bb89c90c1901961ae80f480ab110c18a859909d6232c0b581ca805b279c53682af02ce0bbc25a8a73005a396c2058ddd1a0a29c47358bf10cbe29a438b80551916063c032845f08862bbc2688ac509f21a54745885110aa213c49682cb1b1a0cf41a28e1b15022d141eb8749090e15ac0c18c79069e073c2168199164e0d5c1aa834d15b206f42518ba502761c6c21b835d0ca901965f8865f00aa063c34c868519161aa438b8a6d02ce29cc016840b1bba34145388a6900ee06ac60480bd1b1a13c4032810b1c360614745806b02ce0712035c33f146a1a245a287490ad601ac28080e706360c7c1408b8080d731e474586a90e2e29cc0168a690fce12d472d8ddd1cd62fc4166806a81cf31e470d86a905de12d4539802d1cb637747358bf114d228645df806b80d6039c35c418594e606e4016410b94d229cc0168a711306260438b89e705de102c463885115e22bac1648a810c5a090c057898f0a020714080831b063e2e02080ca19068a2efc08040af8e2e29a43f382ef08160c74275899d12322864057810186962bca032ca7314e2059c5368077017a3634534802d035630245f88055031e322c35487170fce0abc17784b51cb6102c6828315085a0c940bd8e1b16e2011c12f85870b1e0e540c2833f02021404524834506ae0d541a6806517b904066ee8bf10cbe1a6434284f1146a1a245a287490ad631e47458df114e239ac53482cd161616ac39d8cdb06ea10543de8d9502021d7c326810a830b1e0c381417b93021c5c57882c91502155c049821506ae24641a28501131d02f638b802d14d21f9c4f382ef081620fc2b2845b056e065418e84eb0ba61c343ef8b710f9608941238b4880ef059c536807700aa322c5f88a71055e13e438b869505de279c25f840b067a02f463c834f1bba341432f818f059636344968b450e9215ac25a8e5b1cd605ec0b38a6d14e606e4016417b9d16296c0e788511c3503f649b880480ef1c5c4f384bf09f20bbc2058695068a0abc539802d14e229a42168b2706ae0d541a68ad909560c8c25987ef0e3612841ae8077027610dc32a40bd82f60f240c28b3d07ad015638b89e714da059c1778a73005a102c6ee8d0514e22fc432f8a6918a6113c6c681af08be06ac0e887d30d321a14278892d1be22d143a4856b00ae36844258055017a01540b382ef0e2e314c0d7845f131e1404246801f0b9502f670d80fc80ab29cc538816714da1c5c629844f035e117c534802d03562604157805515e2263c1648a810a02155c524809307da00aa02bc13918a60c54216851900ae205c56c84ab01260d3405e8345110626b2083c57b0a020b3207ecc531d161c5c539802d14d21f9c17784b51cb6102c6ee8e6b0aba0a0439382d9120a1ffc39d84150eca094415f853506b63a0c57a8a3310262a7448f8bbf059a140450c405582ce29b415782ef14e600b420580190aba0a043938055120a00441c88c2f020e177c1a0805903fe07c40fd84f5084e2d2c07e8b9c83a3263453641af82ce314c2278d8d1d1629b409c86a90e2e29cc0168a690fce279c17784b51cb6102c6ee8d0514e239ac5f8865f14b61a5431184bf10a22154427833d068a27344e18e1b150206cc2d7835d119e28842768c090646060c3f78a3f18f21f4c2da8279125a0b2c61983750e9215ac03581af069a015c25141cf80d61aa41ba41cb862a166418b81c982d203fa02bc4b3062a10b409a83611406015c2e5416794e6059c4bb89c90e2e188a0dcc2af0b32102c10381bf072209dc0fd81fd020d059e2cc840b14e206e442d800312f2059c1ca892b062d06e618e8599081629cc53487a717d606e438c84d305de28644b8415b8bfa056a0b3c2e302cd01de1928315081629a42cc84eb08860c5c50c816902d624ac1bd807705a6231c2d8867b123220c416483610ac22d820e0c8d1118e23f20d9c71713ce12fc5398c530caa1e6c20085af0e9a0b0c27641af9d1639ac4f5851914b62804035419d8ee21dd435340e781ce15ea086cda10219066e3918a16832b))) (q (ReplayFast.packedGroup 6 0x1dcc3b787751bba049c05e823d036616d44c48c790fa61a2c6458253125a089c41682e100ce3a2c22189a10c7a028406b402f805a29c4539809108162dc420d8a690fae1e6452a8a6d055e2c4c17786a30bee1acc4f080af08be260c1648493048618cc3e8862d014e024c05e80cd008629cc5388a69005a1f5c52a8b130f321cac048840b16e217dc05789e11306124c164862d14da090c05e80d11d162fc432f87d3125a1a6434280cd1b1a0b8463c87d10126029c20d8da11be2386c1578cdb0d521a8c60484b51cb639ac28082cd161615342d58737009e29b4157802e809f322c1a78585105a212c5b780f9009e2b1c6ee8da9145a36544308227037e17240514043891a010c18d831f1701010e4f3840b05de29a4524870d1432010c2e586a101f607cc07488050c1611a408940d7884a091c54c40d193ce0bbc534831d09d626743868a19022613f423440cd93ce23e441f85f3139e0f6427e882e817b02f44f38a5514ee137a05ec0f5185e1c0a057c02d14e61e6452a86b30bee279c538841b08160bbc53487d70e5616bc34a873109f2289c51083f90e1a0d1402b88d114f608443a5874f11160b3c47b87d115bd02460168a6914e61e6404887f914aa19cc3598a7114da1cac351806b005a29a4539879901221fe452a86730d6629c4463872b0b5e2884428895b0a8e03f449840a7976a29ca035ca73118e29a4428895b13c224c41648937128a18b403589e710a229a415b840b05de0c7448c80af06a605ea035c9dd0cb2039a02bca730b5e1a5425f883b09d900be0df872700d60e6c0b181eb0d5500b6539802d0b3a015c017800314a603640af816314da01ae3ef8161120900be539802f0f361e742e6802d0b3a03345388a6d055e073413b89fb017a1c5c59a8a51148e22d453487e70f4a07ac50880930b4624240ce87470bd22b9c41286f511b500be0168a7314a616745388057017a29a40668a4714a22cd4053802f1cb628b445a8a6d10c21aec6828bf10cbe31e418082cb125a2d144c98e1b0d5212d43f38da11cd603440df806b01ae322c2b2834f1b1a0dd4425810d1b2a2d3407c40a794e61aec51e8a2d116a29b443082af0e2e279c31f87e70dfa290c3da8bf9037e0b5c1d383b10a0e08a40538959128e024c292846b101a21dc0d684ca819b29cc016859d166a279c53682af019a07343ce879b04ee173418482ef0aba06e40fb861b156d03366ee8d0517e2197c05e8c7906020b2c02b892d168a264c2b58a6d055e102c539802d0b3a294c6f88e1b0e2e294452386a9096a29a43f38da114e239ac1c581bf0372322c13b8e8b0aca0d3c0fd8d8d06ea2f546ca8119189623446d48e5b0e3e28ac3da835110c2204c06b8a33158e0d6406640a78e2e22644b881030c3500be53682af14a60bbc2058a690fce16747458bcd133e0c74275844306f2035415e85d305a628641c8837d08f624ac017812704ea138c24484ed08da140c43085cb092e029c59d406b85de102c0358a6881a329b415a81bf04ee07ac5d940cd9bba06e46f28e8b023502f6016859d0c7629b2055c9e70c122594411846906422212046c35d0b9a037a035c99f06e613ac18e8a19171d015e0168a7314a60c542ce8232803f006400f405585d202aa016c02d00aa000c539806f12ee272402b8a6d180a166440740578e2e188a02aca73005a01bc4bb8a6d00aa0abc21683150b32174c0b780fe80ab272438b8622805b29cc538802d00d629b40718055019a015c0a188b51522117c51680bd1b1a29a421180771c360d746048c8b1a0a2fc432f8c7906020b2c4968b451326336c25a8e5b0d1e39ac046845f0ba6269c070408d9d1637c4046405780aa03340718717191600b45388a6d1a0a2fc432f8c7906020b2c4968b451326336c53988b5084601ac25a8e5b0d1e39ac53485cd01a2363406f8c0900ae29cc538802d116a108c07180550b9a01ac53680d1145a110c2e980e080af3a2c02b8e1b1be20232070c4eb063a16644f3871714d21f9c31f840b05de2464386810f14321c240b58bbf06fa0ec449e8077020220a434f819703b9037e594882500c9034627c845f017903366828bf10cbe00b453880e318f20c04165892d168a01544c98a6919b629b453988b5084601ac25a8e5b145a1a3c735813918a63a2c0688c091be2037c0a18a910f3a01dc22f881d10c2386c51f8a3d0a12113c6c6808d14f203341ba8279183a306c4fb8b5f0146172c254851705de123427d88190aa22e42066cd0517e2197c180892d168a368442582cb132629b4538802d0d1e39ac0868d950e7636a420a876504a20afc29a835b1d062bd45198813019a042c56340df9be229c4539802d116a108c2e6810714d21f9c31f858b1726178414d888f01be27740bc81d901c2047c3688474820f36340168a7114e622d421185cd14d228b40688c091d1634145f8865f18f20c04165892d168a264c66d8a6d096a396c31f868f1cd60bbc08385cd14da22d403b8075130220942b981bf0df62e0c46d84c4820f386c0468a790e2e279c4dd8655158a140416485e90f5e2a6c5df810706ea09e460e86d90c721a0c1d881e511d5042e0df80d6820f368442584b51cb639ac0868d950e7636a420a876504a20afc29a835b1d062bd451988130f622b1c48f84b3091902366d08bf1069e) (q (ReplayFast.packedGroup 6 0x153410f805b000a10540378a3310262a746ee8a2d076a2fec0728861012602742e883ab180600941bd40d3973229b2012c0250195031e5cc8a6c8157018c5398a6d0cba2e62045c06301c601045398565160e0e444688a710e1a104c1fd82ef14da279c38b860910e20abc06980e7015603a440187730d5e1ab4358808b0a02170c1cc803f01e1022e0a3841313ce1c5c2888b0b02262154427803f150222ac04580c681d3010438b806314e6104c1778a710e1a038c58388d113ce182443880e9015629b410f8a730aca0034123809714e6279c5cc81870a5103c6457861c815729c453980090c12279c055882303c2254444586e508d6215442788a11146192c540865901e211d204bc501060a292404b87de81e71f9c0a0808c812f025c55840f18592291c2d740e994e629b432e8b9881cf0a7c3f38acb019200cc41a40e3808229b4539856513ce1c5c4288a5313ba26d456280a30a0205dc17780e306360fb402640e382ee140418282ef139a29c44ad88c710a2104c4f387170b8629241cc87050e12087c12385cb08da2a1c04b837b00e6085c371882702e613dc4548474814729cc52989e70e2e21444da89cd058a260c4c08a7112b6231c30489f3001222e40518871126204bc0f7879d014d01361828413055e01cc5be8217012e013455840a394a6279c38b8851136a2734162898313022774538895b118e077c30489f3001222e410f887109e624c432486c5147a07ba031c0a302d605a40318a6c814729b405140e18f3229544b7875b16b1028e2098a7114e6136c27084d309ba05a40b589e705de0df438681c110a2038415780730146013c41380e309ee09643f780e7070a175c10d40e789662e82070c04114e6214427084d313ce1c5c0ef8b570012193c30480e1104e1b3443880a7165e091c2428a490b95038e4638a6e814701cc05140e18f361e74429860908de16cc54088b912fa00fc3d74095882a204c519806f9cd612d40374083953a020a03acc2d00d6025403a40df94a611c206cc6370431035e5f98226815f336c53680af1801035637b874281a30a1c0df83dd00460eaa041c06b132e020a066c9ef1729020e0418074817b29cc0eb8536815f20546458c790d522a9443240a98e921aa461940a3866224aa050c5cd0575027e41a811680171cb4005407780ee1cb204ac81301061a3c04a40918e2e02445858501068901d620a8a3300df2bd43aa806f00ea106204acddd132d01ae6f8806a812317bc0ad40878a2a0ac4079400d801a05b203bc8150616069203ace83026501be745825080d71ce438f40678ad61c7a02dcb6f0e75016651a868880af2f7c534404f85d2315a011c0230c5100264b48008809327340784015802a1bfa023c3391325010e5a2852d1325000e0018a6d08a500be0968a32805b2b6c492402b90a201dc03a88c480530e844b38b5a800729cc0168a55005201bc539802d0cba00a45368161057a29a4539802d0056000c38982ad0fb604e418e840b00de29c42cc8165005e06fc3d981c112ee271c02381650272143c0248225033e115c3bb80590cae010a023c9c902ee244406a83f9109e21540ba84cd160a308417484e680870b8c08a402f94da054c2cc8aa8805700a40378a730b3205dc13e402994e200b458982ef005e29cc3cc8a690d4629b42ce80430836190c02b845f12ba26044c182af0d662784249821904da161c2c780a70fa2024c1cd802b0a022014246824f0ff602a411c89ed0afa172c1f58028805700ac6d0802f009e010c3218d8d14e600b43cc859d14e22c4c53486a31812106c02b845f12ba27844c18493014e011c425898104321f44049872b14da1acc0358e1b0c5a09b45f8865f0fa624b434c868505c23a2c25a87d71cb639ac1668b0b0a9a16ac39b8df116de1cec20a876504a20afc29a835b1d062bd45198813153a1dfc6ee8ac7145a36a44308d951706322c043404797e2197c3e9892d0d5231e41778a691866011c13c405797e2197c02787d3125a1a64342802f008600ac3218d8d05c200b45388a730836279c3548c791d16102c58982ef096a1e6453487d70e561a8c6048e5b19b629b42ce8e6b0d2a16bc39886230dce016c02b8a2d14420cf44e18e1b1bba16d4129882d00ce089c6458753036619ac2fb402b809e010c2058a71005a0bbc0178a730f3229a43eb872b0d4629b42ce8315085a0c9456c80a7012225743e782af0d6609b43fc817f012a14044028a19068a2efc1bb8a69005618043b98c50812b013c534809114e200b41928a73008629b4351842d005e09b40bf87d70f321cac2ce895d0f9e0abc1668b0b0055021e3548c7905de302466d8a6d17e229a411380478aba2e44051402b94d2117c18a842d15b2102c1778a6d13c205ec16480470fa218b40498193043e282c1cd802b06ce01441b28005010e04ac1bd409194e229cc0168799005e29a418a86a3085a2b64053804f008616742d780950f32167418a842d15b206f42058a6d04da099c4b6873109da2c9c524821b0262027c115404f94e200b458981c480871664017ca71005a2c4c1778a690fae29cc3cc8a550e561a8c60484b51cb639ac5f8865f0d5229b466d80911c36102c5b8841b13ce00bc335866f12ba1ca41eb85af0d2a1cc46c68057145a289c51084ed05a62924386833d068a) (ReplayFast.packedGroup 6 0x2470d8083082a30ec03789131021002602087170c12279c4388965001e1654539800905de104c2cc859d07ea231c4c7885108de170c031808a8017002c18a800f0b2a29cc20985ab008231e415486b70e2e1aa46ee80351b1a16642ce8c8b14da012c5a287490062396c03d8e1b1be2275420a806f1466204c3de8375069e279c5f9835d050e06fc00f8235004612fc5938bc480f7003c1f987808063003c2ca8a73062a10b456c8a6d055e01cc1778413122a1c5c2cc859d145625dc4e487a701be02645eb8573039a2bf405282f7172a17941d5808f01d500966c6800f0b2a29cc01a804118f20aa435b8c8b00962d143a487171bba16642ce80af0f7a2d940128a7312ee272431140259cb600c470d802480630fcc3c040259be20252005c041001e16742cc859514e6279c06d8e5b0b5636846458c7905521adc0058ddd1b1a29b40258031168a386c023884b1be2275420a806f1466204c54e8025123d01266d0804119161cb43548059168a212c00580471bba39ac00785990b2a16741ba803110d2386c0414031801e16642ca80410145003e5368049001e0c94018807311290126536800f009201ec1ce839f051a2dea03dc049027a29b2024ca6d037e29c44f3800f14e629b414688f314aa13fc3558155009229b4039404993ea241462482e5107e0d1c5d5889f0e1a2ffc198400f94da068c5368453001e29b403d400f80920c540558a71116a0104536800f0ede092c38b80b30a022ccc5e28c0f00b62fa414a876681670c5420986f70ede092c38b80d5059a0b0401f829f130a1e42024ca6d055e02ac53880c7009202f428089c9060a02cc039831b170102ce209800f0e2e170c3ab803f03a602ca05ec9e7001e1bdc3b7871701aa0b341608511007e0a7c1d486188093104c06382ef00821c5c007876f055e22d437b804914a6037c428895b131e277428080bd10ae0fb418d8acb058e030c02087170826003c3b786f7018e294c4c7850105de279c1578acb058e2c3442889b1130227744ad8049116a05743cc8a8113fe09c454d8a1d0c0e05c402688a90fea06dc0da88ed0ffa236437740c3814e030c026851c8187279c3b3888d11522eda05ec9e70e2e003c15780c714a6263c2098501060a02f445a842310a226c44c0802b158a27744ad804905de092c2e18399007e2c3414f87e11596073441a80a71622030c51f847502120eec2988204818f1c5c00782af127200fc58681bf159502ae007876f0e2e031c14989f10155031e0638501060a27243c0839507222e0203dc00f03021c5c149876f015600fc064840f10da01ec43d857f04961594270816b02d21374495837b05be0eaa069c315081e1bdc3b7824b0e2e035416682c1007e0a7c5cf83c51789031e0078a6d0e2e0abc16687d517d102f6207800f0e2e0fc41c885c3106a00fc059cacb161902ae4e782fa812f055c0a3831508262ccc1b78501012e1e42012c287037e008a007c0250826003c19085ff10a2003a04cc467060a1eaa04bc03f0225003e5368453001e0094572405189ea1992007ca71004a29cc18c800f0e2e294c02889cf08762f6c2d4898313be279404c809680a329cc38b800f14a629b40128413062a0c9402888350066170c4c7405194e61c5c529805113ce2b12028ca6d00a229ca04cca7304aa294c3cc867f014e1acc1e7893514fd025e5cc8a6c80a30bbc04c831500c2294c0438717131e14041828b3307320d7c1b88353069a03fc255812b0ff62fdc607402785061d8a007ca6d004a009c0078a6d004e075c01280ab0179003e22a856d0a1a069c1b48363001e128409b86d4804f29c401280b3159a07540e98097004a29cc18c81cd014e00945298443008214342078325004e20d4110832d110e01444e789e70e2e18244388009057212142f8882311bd0146607842d00a2033410e8214812f0ca420480870e2e103c1fe8a7500220cb40b5836906c60d4c04b89d3123200fc4e787410eee110c210894b0ff604142e58283186d02ce5398025081e1634055cad108860c9415780731256173c3558a9301662d046078217163a272a013c3291272246418b802706a6072204cc29104c900960128a6d0a39025e14f87d504e9022e2b289e70e2e22342888501139a08441cc4025804a29b42294063807e029c3ce88be804b018c5368a7313ce1c5c0128321063e0c6c30f85110a0201cc5c0405b81c229ca012ca7300c6038c20989e7160e009422f809906f600cc2e18529018d0096020806314e615946c68da118f20aa435b8c8b00961aa40458c09154a30cc4258035015222ec0718b0711a20bbc70d8cdb14da37c45388e6b0e2e02ac72d84b5004a30f440187730c02034c3cc87d514aa106c3f880a700ea21a41138bf3161617bc28089cd100a0e641088c50804b02ac72d804100c629cc2b28d8d1b4231e415486b71916012c354808b18122a94619884b006a02a453682af01c62c1c4688a710e1a386c66d8df1082616ac063879904d6097452a802514e6159412e826508260fec2178407001a2c1c70d8247012e091c5398a55096a396c45d88d1008215941778df114e2104c6c68e6b13ce368438b86a918f2322c288852910aa0b24323862f0f2e25745f98bb9044e172c434848d00ea13d46da8c3f06660cd41d180c9175a08ec2b382aa804b)))) (q (q (ReplayFast.packedGroup 6 0x32a020c5870081008e06c802281f3211458a40f580d62c82079c0d90aa903c606c8c1081db03642f640eb800a000a074c413010a04a2073c1bf14d902c606c8cc5054202c44de8c8a81cb20fc4e780a881c7202452e40e1810612aa06fc92b17f90366002800281af0014001404d809a29ca037c06f14e5002e0058a72808b011453940d582ee29ca069cbe714e5033611a8a728193197453940c789b229ca061cb4314e503065cd8a72817f093453940bd85e229ca059c92314e502be4808a72815b243c53940ab92ba29ca054c51114e5029e2b28a72814b28f453940a3930229ca050ca1f14e5027e4ff8a72813b1e84539409b92ee29ca04cc98314e5025e3cf8a72812b15744a04091850e01e4367408d92f62de2045c7170f25020e0028c110b9502060df8a8280f71334539401f85de104c01a8a6d0a7a19cc03d801f04ae05dc539407b81de26ba03bc12512d501be2ce8a55138901ae5298a7280cf104c10b8905006602fa032c189031a129a031c1bf14d90126143804902a1016e28082fe80b3188c2e5850113920bac246404d916a2172025c8c714e50126042802280871c6438982728083105c51c403594da0e4c2ca813c80632484021402f94e628a405082bb0f42230c1e8402d800a000a014c003157a001422082e71065009610c88b90dc1008e0e38b1680172954385400980fe03b40624005801e165453985990aca001453684ff18920c1402c400594e2002400283150826002c007859d0b32165453989e701b600240028a6d0e2e263c28082ef0091002e571800b001e16742ca8a6d181e2d042cc8a7313ce036c2e588b50e2e28b417783a50766012428084d1168626d442a8a8110c2026c01680cc8013002c002800f0b2a29cc020859d116a108c2cc80230a0210b403083150016003c53684130b1e161c177800900e601445e083b5074a2c9c182835f07320d043d58371069a08fc095402392ca279c45a8717168626d444088550b9a171c540864b01ca1f7440686af0ecd002630489e7001e16742ca8a73116a108c38b84130b3221444c780ad0b86260401f88b904c20362002cd8d0082322c63c82a90d522ba4005800f0b3a16540258a73006a00246048aa5015229b403988bb05de16644f380db116a108c66d8df1000a140418287ab0046003c2ce85990b2a29cc4f380db14da01cc0028501060a1eac1fa8a4900c5008e70d8023015e089c6828bf30f3211645ac895d114a26044cd848d0e2a12cc014809311ea23dc5d88c028047368463c82a90d522ba40258aa51866212c53989e701b612d472d8e6b10d201d461d8062800b37c46c68da10016003c2ce85950082322c63c82a90d522ba4025800918122a94619884b14e600d40548a6d055e22ec2cc89e701b612d472d88b50846336c38b8a2d1cd6263c5a18623136a386c42a85cd150218ac43080a7147e008c03a8869015e089c6828bf304da1f54014871112ba18b41668b0b012623d430988f7043e02740028c030c161da4310888a804736dc61e802310f221dc125854d0762191c23540098082003c2ce85990b2a29cc4f380db1cb6002c45a8423191631e415486a915d2012c01a8d8d011a016c0048bf31a0a386c1a78b4506ea02a46f88d8d1b4221a442584b5001e16742ca8a6d082639ac2cc8075187e0342011cdb5169e247c45683e10599002e01783af14e200bc018800b001e0bbc53680490a0202cc18a841300a2163c2c38c0f18120a1c0428903037e008c2ea83cd02222e7c5458025007e083c68287d5171d01260398c0f064a10b418a8413164e0c140268bc5042e1eac04f4031806200be538802f051a003c2ca85990b3a01240e2405980e61c0a024ca73162625dc3d381cd0f361e745368929093500be5388df1001629b40398d8d0082302440a8c8b18f22a9403b86a900b2003c2ca8a73006a02a42ce859913ce036c45d802f0a020c1402487ab0072018e2ae801f12fd0126020800f0b3a16642ca8a7313ce036c6c6800b181222ec40a8c8b18f22a9403b86a900b200d4054802f0a020c1453680730826170c18d8b80805f36846458c79154a01dc40a86a900b230cc4258cdb14da29cc4f380db096a396c38b8e6b131e188c4da8e1b1306215424985cd005e051c0ab8c3d022601d42f780d710d100be4c78e1b1b42322c63c8aa500ee205435480591866212c66d8a6d1cb6377401780af044e34145f987d50cd60b3456e85ab0a9a275454e8094805f368442584b51cb637747358c4b10d2019c0418415187600bc037400b94e2002c1d7800f0b2a29cc1778717007a0a3420985990b3a279c30484ff01b62cdc4598695158a20bc4c089830b760194060400b94e2003c2ca8a73001634140c886750b3a1c5c0c3879905de16641eb869508261cc432a8305048a0dec5e187ab0865002e20982ef14e2002c6c684b500920c54031809714da0342031c7e70121012661e8149008231e415486b70e2e003c2ca8a730b32167464589e701b6396c024834f01e62fca005c00f05de1c5c209858f0b0e002c1258063062a034c28085c3164e0e6401f8bc501022efc141856e80c73634007859514e600d40208c7905521adc645800b00962d143a4876f096a1c5c3548ddd1cd616642ce8da113ce212c06d85ad1cb61c040468bf3069e0dd4625886900d6) (q (ReplayFast.packedGroup 6 0x2141438693045e2fbc078836105de2a7c20e805100822454232847309f62c0417b8adb0a2a0152020ca6d000610745938994806b0be42238064804337c43088024803f000c2ac84fb0081006e0a2814300ae195200bc7ab009d004e0018013002e071c06f40118006004400b832f0ead00060018001003e006a00ec021003a0bac12b4015806a0052031c0350029000601a800080bf00d4422405b806a01aa02cc0350131015e01a80a2809b00d4053404b806a036a017c035005d012601a806e801700d4005403d806a032201dc035018100e601a80ac806f00d404e4033806a025a00cccc514da336c2cf8018802b29b402480370b96032400a845f0065005600180c9108a1cc402480370b9600e4001872100f2070c00a40398e4e11443d58b03042d00de0018039082603bc04280fa802b090c09c8845055a00545c680f90ca900ce2ae82d90092086c02d803b006e0254093811d007a000c04284130e4202e405d80e9063e00cc2e089170e7e10f41438056807b12ac536403b8e422114024803b007a0b642ae403d8436016402d80990a36173404a8243023a246c027403b80061c844f580e508262ae428b8845001e1f6c01e850115ae13ec39880c3018e146c04c80ab10aa1734059807b0f9e298414a8093009615844238127181600ec1a1404b8446207201ec04905fe086c550855c807729b40df8310806f00ec02480370b96117c536814b00d2086a01bc003006e00ec04c80490006029c27f84130096090c3c481a10b9a0b4201dc12500060a6401e88450e42188c280814f007500f60018049007a04942e5804d00fa29b2026c003108a1df420987210c461404024800f0b96086c4a482eb0ac222cc00489eb14da03f409c80b4809700f462481250532053409088c90b96086c17f844900cd006e01a801b0dcd012600180f114d900964058024808b167413b403f8e4e2cfa012c86900e9008e5368cdb13b100663f98018801f003c0128003010a1574011841d05de240c0248281120a00cc2e18717089e188c01f845f05b100fe001840f0092245c01989db01f5008e1438022801f00d42ce8003001e0a1c20780850aba008c05382ef00920a044828033077e245c065805f019e02340df8a6c804b00d404d89c900061c5c06486230b3a29b45cc401b8146026433f800080332ddc3548a12801326d45988ac5168d001663c82a90d6e1aa4645834f0f0e01b2000ca7110a229644ad804b000624c420f80010bd603643908009000a02140e68a6d0aba0bb4258890301760f4c1e68019053a110c15e8aa3052d00663be806301c90026428895b14b2012c49880011286107c0688a6c8003214452c8003000a025c04e8a6d00321c8404780090002004400b831b05ca01ec0a885fb0036009401f84610e62027c026824b01e2086a00dc08f0111002600180d70e4200640028a6d039a171403f80d7000a29b442880030032171439081cd0096256c02280d7000a29b452c80030032171404e81cd00960024156801b019a308405b82088013002453680f10005011615a8bb3008a04e41cd82d50de6024c412824b0d8a020403d407f81120a1c3fb869314ba1d9c03f8ab50eee19a2047c85101aa0bac00c802104ae023c22f80ae811f214406a8a5905d6006401085cb04ae016c28f408994da0abc06b800514da214400180190b8a1c8404e81cd0096256c022839b0126023c10d824b0b7a17242b087ef0aee1b140d080818bf60ec2022c78117de0fa45be821a8013214452c80030032172c0028a6d0272027407581cd12b6012c498841f010221444ad8a59009624c4001800514da04e404e8097039a107c3938009012200fc156841f0006012c4ad8721004a04fc41280a30df602f402288d707aa240a040c21b0b8a16f409186cb0ac2154c2ac81a9010229b403c82871601020604084490dbe062c032882705a9020610b8905044200cc48b81a111ce03dc153855a8013019c10b873104420682002c00514b2012c0048b3901360312004ca6d01b2000c14380850012080c54f406393d6117c2554009823a049c031872114b22144001828712b6012c498841f0142006400280f50102110c2758bbb10a22964001808903760a1c4ad804b1262107c00440a181120a040a8808505de12044e4890513122472040ca5900960204428895b126224ec499872113ba02844f18ac5015202fc258805a814329643598a7e81030284052862a80c7000c2ae802d15a629b2002ca59009600143158062800b1584002406394da1fbc0404005800600141438a6d00c6082a062c85114b2012c0018019156a2ce422f8a6d01da172c10d82ff00b613ac28f408994b2214400182870032256c0258931083e0a043c082ef010a15741c883f112061c8404480d3009200cc60a8917019613445c889da811324740628af70f56022408e8b91125d02fe00182870aba036400c81bf14b9006e001828701ce02fc00d803301fd006e042885112b629640258931083e03ea00cc0030202104c00e801b003217540424101850e000a07fc0d7010a2c5c0a840d181a229a2038c1bf01b201c2048c09114d1003e007800280eb00d403a40e181c2000a02dc9c900b501360268a70804b214c012404981b2012206dc0db14e500260048a68804f06fc01340fd8ada1e5453940fb850e) (ReplayFast.packedGroup 4 0xa1c682802d14da00540018007002606fc0588d05056200c44908b45004a0364536800100060ac40098085081e06fc1438263009e2c5c109804d0c62241400f8381122e1d5a012c049004900b613b80450b1e2f8c5a28047004b00344f38df114e201340258d8d1cb60092009c00114da000c0df80130b322ff40b584e10ead009e2cf8a6c802b0364662400d9b42001e18a8007009a0102003c00100060ca42cc800d0002000c536800705f20ca42cc8409010e03740df828701b2110c568821712560cb4282802701c5001e000800314da06fc2cc8287002a010c1948409010e0a7428684430956038455184af0ff604145a08a8b05461efc00387f70eee1d9a015c0010006201c1ca892a802b000c53687c300290096001800914da12d47358287010a03cc2ae8071004900560018a6d002a273c14381bf0e2e00e42264015802a29b400181bf050e0ab409c802d04f600d40018053050e146418a802d005500d607880610b96086c58085c5024601e43658035007d00ae536800316660bdc23187ab08ca01e4015404f800629b414381bf0d2500ae5358a6c8037000c03b8a6c8013386c000c05b000629b400089e7001e29c4428840f010a0a1c17787170116002400d8059010600ac433400194da000c000853c8083000c53680d9037e))) (q (ReplayFast.packedGroup 3 0x3425a8e6b01e206fc72d804d1b1a2fbc010400581b2005463c82a90d6e322c00c8005154a2fcc00b8c08803f009c00a8c7905520a8435b8921098e336c3f940178026001c4f3872100be1fdc5228387006e06c2008c01314da000c3e180628003000c00080d914da003c18e8599082606fc14380850aba0bbc0088bd30056043a007c00114da000c0078599002205845cb4013800629b429e801500263414011800314da005c64589e70d522ba41548955173231e42ce815902fa012c014401781b229b400181bf050e0ab402e816302be104c078808517de01cc00b85d4802729b40038003002a004c0df80b105fa) (q (ReplayFast.packedGroup 1 0x3c009800b006600ba000ca7101b2006c00880050026004402f801f0006110c00e8000800700540038c7905520a844908685008e000c06c8a6d0012) (ReplayFast.packedGroup 0 0x6000401e8012800700144f38002800b00ec00740038002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x840000080000040a00000000000000000a0086020000820000084000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x840000080000040a00000000000000000a0086020000820000084000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x840000080000040a00000000000000000a0086020000820000084000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 31, 53, 59, 77, 85, 86, 91, 101, 103, 173, 175, 182, 207, 230, 235] 0x840000080000040a00000000000000000a0086020000820000084000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
