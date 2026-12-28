import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfa1d439865) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xd212422809) (leaf 0x6a054)) (.fork (leaf 0x1822c4578a9) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1a233c6388f)) (.fork (leaf 0xde1b43582b) (leaf 0x12589a))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x19623c45883) (leaf 0x10de14266))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xde1ac33863)) (.fork (leaf 0x1f22e45b899) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1d232463889)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1de33c5786f)) (.fork (leaf 0x13e25c4781f) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ba36c6585b)) (.fork (leaf 0x102a03) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x7a0d416825)) (.fork (leaf 0x1ea2d459835) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1e234466851)) (.fork (leaf 0xfe1bc35867) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ee39c5b877)) (.fork (leaf 0x17a2c45688d) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x14224446889) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1be35c678c7)) (leaf 0x3e85f0bc1762c84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1aa33462845)) (.fork (leaf 0xe61ac31823) (leaf 0xc4581300))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1e23b4668ad)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1f23646b8d5)) (.fork (leaf 0xee1cc33857) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x19222424809)) (.fork (leaf 0x16e2d459893) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xe21b43582d) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1762bc568ab) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1e6394718c3)) (.fork (leaf 0x15e27c4888f) (leaf 0x1358ba))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1da394568a5)) (.fork (leaf 0x17e2ec5589b) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1a2334658c5)) (.fork (leaf 0xd219c32849) (leaf 0x123816))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1f63dc798d3)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1c23746d8cd)) (.fork (leaf 0x18622c41803) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1722dc1c837)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1b635c69893)) (.fork (leaf 0xee1cc31833) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x2023fc78881)) (.fork (leaf 0x1622bc4782f) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x139842))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x11a804)) (leaf 0x1822fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1aa324628c3)) (.fork (leaf 0xe619431843) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1722644b889) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ee3646b897)) (.fork (leaf 0xf21dc39867) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1822c4568a9) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1de37c6784f)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1622a452889) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3bc3f8700df1b43584f05e)) (.fork (leaf 0x19a2b44888d) (leaf 0x110619430))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1101b9) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x19e334658c3)) (.fork (leaf 0x1ce1bc33863) (leaf 0x122814))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ee3d479873)) (.fork (leaf 0x15629451883) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1b634c6585b)) (.fork (leaf 0x2022043e879) (leaf 0x131832))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xde1ac1782b)) (.fork (leaf 0x16a2944a835) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xde19c2782f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x16625449883) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1ea3cc728e3)) (leaf 0x1fa2f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 111 [112, 109, 107, 127, 79, 47] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(bitC h 27 1 1 (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ce35c638c3)) (.fork (leaf 0xea1a432825) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1e23bc738af)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1ee1dc33857) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x13e25c0f817)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1c234467891)) (.fork (leaf 0xe21b43282d) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1762bc5582b) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ca38c62865)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x1722dc5a8b3)) (leaf 0x1f62ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1da3344684d)) (.fork (leaf 0x1d21c434865) (leaf 0x124818))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1e638c69873)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x19226444809) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0xbe16c2784b)) (.fork (leaf 0x1722dc5a899) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1ba3646a895)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x5)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ee39c63867)) (.fork (leaf 0x115195) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0xb7d68236)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 2 2 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1a632c61883)) (.fork (leaf 0xe61ac32863) (leaf 0x11d88a))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1d239c728c9)) (.fork (leaf 0x111197) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1be3646b897)) (.fork (leaf 0x1ea1d439835) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x610a212422843084)) (.fork (leaf 0x1822c457831) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1a233c4784f)) (.fork (leaf 0xde1ac3182b) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x15229c52889) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1be35c6789f)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x134838))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x2023f44087d)) (.fork (leaf 0x1822e45a899) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b234464889)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x2023c4768d1)) (.fork (leaf 0x1822844f899) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1be36c6585b)) (.fork (leaf 0x1021fc3783f) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x620bc1682b)) (.fork (leaf 0x1722d452835) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fa3ec798db)) (.fork (leaf 0x17a2b45288d) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1a22c448889) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1ba36c6a8d3)) (leaf 0x1822f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ce33c648c7)) (.fork (leaf 0x10c163) (leaf 0xc658523e))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1da3945686d)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1f23646b899)) (.fork (leaf 0xfe1dc33857) (leaf 0x12f82e))) (.fork (.fork (leaf 0xda14426845) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1a233c66891)) (.fork (leaf 0x1da1b435865) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1762b45588b) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1e639c718a3)) (.fork (leaf 0x19e27c4788b) (leaf 0x11462126a))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1ee39c5b8a7)) (leaf 0x1762cc5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ba3346588d)) (.fork (leaf 0xe21a433829) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ba36c6685d)) (.fork (leaf 0x13224444809) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xbe15c27847)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1e636c69893)) (.fork (leaf 0x1e61cc31853) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x2023e478881)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1ce38c63867)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12263d272))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xb5d64234)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(bitC h 48 0 5 (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 1 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1aa334648c5)) (.fork (leaf 0xd619c31823) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1d239c64869)) (.fork (leaf 0x1b22644a889) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ae31c4b857)) (.fork (leaf 0xf21dc2b837) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x18620c21803)) (.fork (leaf 0x1e22c456891) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1d22c454889) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e639c728e3)) (.fork (leaf 0x11518d) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1f62f45d8ab) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1b6334658c3)) (.fork (leaf 0x1ce1bc33847) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1f63d479873)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1b632c4d85b)) (.fork (leaf 0x2022043c841) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x7a0ec1a833)) (.fork (leaf 0x16e2cc53897) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1e635469893)) (.fork (leaf 0x1021c437831) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x102145) (leaf 0x2023f47a8bd)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1a625c49883) (leaf 0x11e635270))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xb1d5c2b6)) (leaf 0x1171bd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 93 [94, 85, 125] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 0 4 (by decide))⟩,(bitC h 29 1 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1181c7)) (.fork (leaf 0x1ca1b432825) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1de39c678af)) (.fork (leaf 0x13e26c4b81f) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1b23544c859)) (.fork (leaf 0x1021e43a859) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1e62ec598a3) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1a233464851)) (.fork (leaf 0x10616d) (leaf 0x128820))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1da2b45582d) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ca31452865)) (.fork (leaf 0x12223c46889) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x1f63cc5d8b3)) (leaf 0x1f62ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1d21a432849) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x16e2bc548a7) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1c237c6789f)) (.fork (leaf 0x15623445883) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xee1cc2b853)) (.fork (leaf 0x1822e45b899) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1ea35462895)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12c828))) (.fork (.fork (leaf 0xb212423809) (leaf 0x4e01c)) (.fork (leaf 0x1822c4578ad) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ae27c4c897) (leaf 0x125e44274))) (.fork (.fork (leaf 0x10aa13) (leaf 0xb9d6c236)) (leaf 0x1fe2fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(bitC h 34 1 5 (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 2 6 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x19631c61883)) (.fork (leaf 0xe619c32863) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1e23a4738e5)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xea1cc32835) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xd216424809) (leaf 0x79072)) (.fork (leaf 0x1622bc54831) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1de37c688cf)) (.fork (leaf 0xda1ac2582b) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x19626c45883) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x2023c440871)) (.fork (leaf 0x1f22e45b839) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1b232462889)) (.fork (leaf 0x390360680ca18822024) (leaf 0x121892))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x2023c4778d1)) (.fork (leaf 0x1be27c4b81f) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x15a29416825)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xde1ac3382f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x2023e47a8b9)) (.fork (leaf 0x17a2c45682d) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1a224446889) (leaf 0x13783e))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1ee39c6b8c7)) (leaf 0x2f85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ce324638c3)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0x11f80e))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1da394668ad)) (.fork (leaf 0x1b627c4d893) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b235c6a859)) (.fork (leaf 0x1ee1dc39867) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xba1340e80d)) (.fork (leaf 0x1762d4598a3) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1c2344678cd)) (.fork (leaf 0xda1ac3284d) (leaf 0x12789e))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1181f5)) (.fork (leaf 0x15e2b45582b) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1e639471863)) (.fork (leaf 0x19e2bc4888f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x17e2dc578a7)) (leaf 0x1f62fc5d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1da334658c5)) (.fork (leaf 0x1d21a433865) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x18624c41803) (leaf 0x10960b264))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x20230440841)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1e635c69893)) (.fork (leaf 0x1e61dc39833) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x2023fc60881)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1aa2644a893) (leaf 0x12163b272))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xb4d62234)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(bitC h 57 1 5 (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 1 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ca334628c3)) (.fork (leaf 0xe61ac33863) (leaf 0x11e80c))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1422644a889) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1be35c69897)) (.fork (leaf 0xf21dc39837) (leaf 0x12e82c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x12620c09803)) (.fork (leaf 0x1622b454831) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x12689c))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1d22a452889) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x116a2b)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1ea3545a895)) (.fork (leaf 0x1f62f45d8b3) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x19e3346588b)) (.fork (leaf 0x1ce1dc37867) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1c629c51883) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1b634c4d85b)) (.fork (leaf 0x2022043c871) (leaf 0x105603262))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1622bc1882f)) (.fork (leaf 0x1722dc59897) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1b635469853)) (.fork (leaf 0x1021c43786d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1de3a4738a7)) (.fork (leaf 0x13625c49883) (leaf 0x1388c0))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xb0d5a2b2)) (leaf 0x10f1bd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 93 [94, 89, 125] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 91 [92, 89, 75] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 0 2 (by decide))⟩,(bitC h 29 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ce33c63847)) (.fork (leaf 0x1ca1d436865) (leaf 0x120810))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x14227c4d81f) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1f23646a899)) (.fork (leaf 0x106a0b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x4207c0e81b)) (.fork (leaf 0x1e62dc598a3) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1c2344668c9)) (.fork (leaf 0xda1942682d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1da2f4568ab) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x11318f) (leaf 0x13683c))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0x17e2ec5b8b3)) (leaf 0x1762ac4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xf21a432829) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x11e23445883) (leaf 0x133836))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x1a233c2884f)) (.fork (leaf 0x1722dc5a839) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1b235462895)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x7)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ce31c53867)) (.fork (leaf 0x16e2644b893) (leaf 0x125643274))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xb8d6a236)) (leaf 0x1fe2fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 2 4 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1c634c61883)) (.fork (leaf 0xd619431823) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1d239c72869)) (.fork (leaf 0x117197) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1b235c63897)) (.fork (leaf 0xfa1d432835) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xb613425843) (leaf 0x640a813024043084)) (.fork (leaf 0x1622bc48831) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1be33c6388f)) (.fork (leaf 0xd618c2582b) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1722a453889) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1fe37c6789f)) (.fork (leaf 0x19a2b44688b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x1da3345688d)) (.fork (leaf 0x1f22e45a899) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1d236464889)) (.fork (leaf 0xee1a433827) (leaf 0xced96242))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1822844f891) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1be36c4d85b)) (.fork (leaf 0x2022043f879) (leaf 0x103e00260))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xda1ac1682b)) (.fork (leaf 0x17a2d44a835) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ae35469853)) (.fork (leaf 0xde1ac2782f) (leaf 0x129822))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1da2f45682d) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1d239c718a7)) (.fork (leaf 0x12e25449883) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1f63cc6d8d3)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 90 [94, 74, 26] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1ae33c638c3)) (.fork (leaf 0xea1b434865) (leaf 0xc758723e))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1da3345686d)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1c23646a899)) (.fork (leaf 0xfe1dc2b837) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1762dc598a3) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1c2344678c9)) (.fork (leaf 0xfa1b43582d) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1762bc558a3) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1da39471865)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x17a2ec568ab)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ba3446688d)) (.fork (leaf 0xf21a433829) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1f63cc71873)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x19224444809) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xba16c2684b)) (.fork (leaf 0x1822e45b8b5) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1181d3)) (.fork (leaf 0x1e61cc29833) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023c460881)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1ee3bc73867)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x12363f272))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xb6d66234)) (leaf 0x1fe2fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(bitC h 40 1 5 (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 1 7 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ca354648c5)) (.fork (leaf 0xe619c31823) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1b22844c889) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfe1dc39857) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1322240c809)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xe21b435865) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ce394718a3)) (.fork (leaf 0x15e2444788b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1f62f45d83b) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1b633c658c3)) (.fork (leaf 0xe21a433865) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1ea3cc69873)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x12622c41803) (leaf 0x106e06262))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1b635c698c3)) (.fork (leaf 0x1e61d439863) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x105145) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x17e2c4578ab) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x10a131) (leaf 0x1ee3a473867)) (.fork (leaf 0x1a626c49883) (leaf 0x11f637270))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xb2d5e2ba)) (leaf 0x1822fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 4 (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(prev h 0 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1a232463889)) (.fork (leaf 0x1ca19422825) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1de39c5786f)) (.fork (leaf 0x17e27c4d81f) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1ba36c6985b)) (.fork (leaf 0x1021e434839) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x13e26c0f81b)) (.fork (leaf 0x16a2cc52895) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1c234466851)) (.fork (leaf 0xe21bc3584f) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1622b45288d) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x16224447889) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x1da394668c5)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xde1b435863) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x13623c45883) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xda1ac32863)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xf21d439865) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xa212422809) (leaf 0x5d03a)) (.fork (leaf 0x1e22c4578ad) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x16e27c4b893) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xbbd702de)) (leaf 0x2023045e8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(prev h 3 3 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1a631461883)) (.fork (leaf 0xd619c32863) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x720d419825) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfa1d439835) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xd214424809) (leaf 0x72064)) (.fork (leaf 0x1e22c4578a9) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1a233c6384f)) (.fork (leaf 0xda1ac3184b) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1be36c6789f)) (.fork (leaf 0x15626c45883) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xee1cc33863)) (.fork (leaf 0x1722dc4c839) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1a232462889)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x121812))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x114a27)) (.fork (leaf 0x17e27c4b81f) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1f63746d85b)) (.fork (leaf 0x104a07) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xda19416825)) (.fork (leaf 0x17a2e45a895) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1a233448851)) (.fork (leaf 0xde1ac3384f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x112a23)) (.fork (leaf 0x1da2f4588ad) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x16224446889) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1de39c678c7)) (leaf 0x3e85f0bc1762c85503a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x19e324638c3)) (.fork (leaf 0x1c61cc35863) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x17627c4d893) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1b235c6a899)) (.fork (leaf 0xee1cc33837) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1a233c668c9)) (.fork (leaf 0xfa1b435865) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x3e83f07c0f51e43905a074)) (.fork (leaf 0x15e2b45588b) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1e6394718a3)) (.fork (leaf 0x19e27c4888f) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x1ea3945a8a5)) (leaf 0x1f62fc5d8ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ba344668cb)) (.fork (leaf 0xd219c32829) (leaf 0x123896))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x14624c41803) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1e635c698c3)) (.fork (leaf 0x1e61dc39863) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xae12423843) (leaf 0x2023fc70881)) (.fork (leaf 0x15e2ac5388f) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1de39c71867)) (.fork (leaf 0x16a2644a893) (leaf 0x1398c2))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xb4561234)) (leaf 0x1822fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(low h 122 [121, 124, 126, 114, 90, 58] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 1 2 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1aa334628c3)) (.fork (leaf 0xe619431823) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1e23a473869)) (.fork (leaf 0x1b22644b889) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1b235c4b857)) (.fork (leaf 0xf21dc39857) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x11620c05803)) (.fork (leaf 0x1e22c4568a9) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1be33c4784f)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1722a452889) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1101df)) (.fork (leaf 0x19a2b44680d) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1de33c5788f)) (.fork (leaf 0x17e2f45d83b) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1b633c668cb)) (.fork (leaf 0x1ce19c31847) (leaf 0x122894))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1f63d4798e3)) (.fork (leaf 0x16629451883) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f636c6985b)) (.fork (leaf 0x2022043e841) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1622b41882d)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1b635469893)) (.fork (leaf 0x1de1bc3384f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1a625449883) (leaf 0x138840))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1ee3cc738e3)) (leaf 0x3783f0600bd1682b04e03c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ce35c678c7)) (.fork (leaf 0xea1b432845) (leaf 0xc8589310))) (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x1e23bc678af)) (.fork (leaf 0x11219b) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1b235464859)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xee15c1b817)) (.fork (leaf 0x1762dc59833) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1e234467891)) (.fork (leaf 0xfa1b43282d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1da2b4558a5) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1da3a4728a5)) (.fork (leaf 0x11018f) (leaf 0x115623444))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x17a2ec5a8b3)) (leaf 0x1f62ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xf21a432849) (leaf 0x124898))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1e634c59873)) (.fork (leaf 0x1161a5) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1922a444809) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xde1ac2784b)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xf15db256))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x85)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ee39c53867)) (.fork (leaf 0x13e2644b893) (leaf 0x124e42274))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xb8569236)) (leaf 0x17e2dc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 59] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(bitC h 12 1 2 (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 2 3 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1c632c61883)) (.fork (leaf 0xd619431843) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1d239c728a9)) (.fork (leaf 0x114197) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1be3646b857)) (.fork (leaf 0xf21d432835) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2402803004003004)) (.fork (leaf 0x1e22c457891) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x19e32c4784f)) (.fork (leaf 0xde1ac2582b) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1622a453889) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x19a2444688b) (leaf 0x1348b8))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x2023fc4087f)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1d234464889)) (.fork (leaf 0x1ce1bc34867) (leaf 0xce595242))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x2023c4748b1)) (.fork (leaf 0x1c22844f899) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1f637c6d85b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x7a0ec1682b)) (.fork (leaf 0x17a2d452895) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1ae35469893)) (.fork (leaf 0xfe1bc3582f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x17a2b44682d) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1d239c718c7)) (.fork (leaf 0x340580a012223846010) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1ea3cc6a8d3)) (leaf 0x1822f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1ce35c648c7)) (.fork (leaf 0xd219431825) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1c23646a8c9)) (.fork (leaf 0xfe1dc33837) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xda17426845) (leaf 0x7a0d40e815)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1a233c66851)) (.fork (leaf 0xfa1b43584d) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1762b45582b) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x19e2bc4788b) (leaf 0x114621440))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x1622bc568ab)) (leaf 0x1f62ec598ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1a23346288d)) (.fork (leaf 0xf21a433849) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1c23746a8cd)) (.fork (leaf 0x15224444809) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xee19c2b847)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3a43c86d0d61a630849052)) (.fork (leaf 0x1e61cc31833) (leaf 0x12b826))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x2023e460881)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1ce38c53867)) (.fork (leaf 0x1aa2d44a815) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xb6565234)) (leaf 0x17e2ec5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 105 [107, 109, 97, 121, 73, 41] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 1 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ca334648c5)) (.fork (leaf 0xe619c31843) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1d239c54869)) (.fork (leaf 0x1722844c889) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfe1dc39867) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x12222408809)) (.fork (leaf 0x1622b448831) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1d22e454889) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ce394718c3)) (.fork (leaf 0x13e2444788b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1b63346588b)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1ea3cc71873)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1f636c4d85b)) (.fork (leaf 0x20220438841) (leaf 0x106605262))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xea1cc1a833)) (.fork (leaf 0x16e2cc4b837) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1e635469853)) (.fork (leaf 0x1021c436851) (leaf 0x12a824))) (.fork (.fork (leaf 0x103145) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1622bc558a7) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x16626c49883) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xb255d2b8)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 0 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x19231c62889)) (.fork (leaf 0xea19422825) (leaf 0xca58d240))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1de39c6786f)) (.fork (leaf 0x13e26c4781f) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1be3746d85b)) (.fork (leaf 0x1021e434859) (leaf 0x130830))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1e62ec59893) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1c234466891)) (.fork (leaf 0xe21bc35867) (leaf 0x1288a0))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x17a2c4568a5) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x14224447889) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x1ba354668c5)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1d21a432829) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x19623445883) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x20238440861)) (.fork (leaf 0x1822e45b839) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xd212423809) (leaf 0x5602c)) (.fork (leaf 0x1622bc56891) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x126645274))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xba56d236)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 2 7 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1a631c61883)) (.fork (leaf 0xce19431823) (leaf 0x11d80a))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1f23a4738e5)) (.fork (leaf 0x110197) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1ea1d439865) (leaf 0x12d82a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2102202402803004)) (.fork (leaf 0x1822c457891) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1be3446788f)) (.fork (leaf 0xde1ac3184b) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1ce2bc53827) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1962ac45883) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x2023e440879)) (.fork (leaf 0x1822e45a8a9) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1d232462889)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xcd593242))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x2023c4778b1)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1be36c6985b)) (.fork (leaf 0x1021fc3b86f) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xea1941a825)) (.fork (leaf 0x17a2e45a835) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ae354698c3)) (.fork (leaf 0x1de1bc35867) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1da2c45682d) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x16228448889) (leaf 0x1378be))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1a233c668cb)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ae33c648c7)) (.fork (leaf 0x101163) (leaf 0x11f88e))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1da3946686d)) (.fork (leaf 0x17627c4d88b) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1c23646b899)) (.fork (leaf 0xee1cc2b837) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xba14426845) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1762d459893) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1e2344678cd)) (.fork (leaf 0xda1ac3282d) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1762b4558a3) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1e639c718c3)) (.fork (leaf 0x15e27c4788b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x1de39c578a7)) (leaf 0x1f62fc5d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x19a32c6288d)) (.fork (leaf 0xe21a433849) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ee3cc59873)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x18628c41803) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xda19426845)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1e636c698c3)) (.fork (leaf 0xe618c29833) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x2023f478881)) (.fork (leaf 0x15e29c4782f) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1aa2d44a893) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xb5563234)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(bitC h 48 0 0 (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 1 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ca354628c3)) (.fork (leaf 0xd619c31843) (leaf 0x11e88c))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1722644a889) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1be35c4b857)) (.fork (leaf 0xf21dc33857) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x14620c11803)) (.fork (leaf 0x1822c456891) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1722c454889) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x10f18d) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x17e2dc4f897)) (.fork (leaf 0x17a2ec5983b) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x19e3346584b)) (.fork (leaf 0xde19c23827) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1f63d4798b3)) (.fork (leaf 0x1c62cc51883) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f636c6585b)) (.fork (leaf 0x2022043c861) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x720dc1a833)) (.fork (leaf 0x17e2e45b897) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1e6354698c3)) (.fork (leaf 0x1021c437869) (leaf 0xeadce252))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x110a1f)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1de3a473867)) (.fork (leaf 0x16625c49883) (leaf 0x11de34270))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xb155b2b4)) (leaf 0x1161bd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(prev h 0 3 (by decide))⟩,(bitC h 29 1 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0xda19422825) (leaf 0x120890))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1be2844f81f) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1f23646a859)) (.fork (leaf 0x1021e43a869) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xba16c0e81b)) (.fork (leaf 0x1e62dc59893) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1e2344668c9)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x17a2b45582d) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1da39452865)) (.fork (leaf 0x11718f) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x1ee3cc5b8b3)) (leaf 0x1f62ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1d21e434865) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1c237c6b89f)) (.fork (leaf 0x13623445883) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xbe16c2b853)) (.fork (leaf 0x1822e45b8a9) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1ea3646a895)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xa212423809) (leaf 0x87)) (.fork (leaf 0x1622bc568a9) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x16e27c4c897) (leaf 0x125643484))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xb956b236)) (leaf 0x17e2dc5783f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 2 5 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1c61ac32863) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1e23a4738c9)) (.fork (leaf 0x13225c4a889) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b235c63857)) (.fork (leaf 0x1ea1d432835) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1e22c457831) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x19e31c4784f)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1d22a453889) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1be33c4f85f)) (.fork (leaf 0x19a2344580d) (leaf 0x110619268))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x3703e0600b91682a04c038) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xd219c23827) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1c22844f891) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f636c698cb)) (.fork (leaf 0x2022043f841) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1ea2f45a835) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1b6354698c3)) (.fork (leaf 0x1de1bc3584f) (leaf 0x1298a2))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x1fe3ec798db)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1d239c71867)) (.fork (leaf 0x13625449883) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1d239c728e3)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 92 [90, 96, 84, 76, 124, 28] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ce33c638c3)) (.fork (leaf 0xda1a432845) (leaf 0xc758730c))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1c23646a859)) (.fork (leaf 0xee19c2b837) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xbe15c0f817)) (.fork (leaf 0x1762dc59893) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1e2344678c9)) (.fork (leaf 0xda1ac2682d) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1762bc5588b) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ea39471865)) (.fork (leaf 0x19e2bc4780f) (leaf 0x114e22442))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x17e2ec578ab)) (leaf 0x1762cc4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1da3746688d)) (.fork (leaf 0xe21a432829) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f63cc69873)) (.fork (leaf 0x1ca2b452825) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ba3546685d)) (.fork (leaf 0x15226444809) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xda1ac2684b)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x20238460881)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1de39c53867)) (.fork (leaf 0x10f195) (leaf 0x13a844))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x11b806)) (leaf 0x17e2ec5783f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ca354668c5)) (.fork (leaf 0xe61ac31843) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1b22e44c889) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfe1dc39837) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x15222414809)) (.fork (leaf 0x16e2d4598a3) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xe21b43584d) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x15e2b4558a3) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1ce39471863)) (.fork (leaf 0x19e2444788b) (leaf 0x13583a))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x17a2d4568a5)) (.fork (leaf 0x17e2ec5989b) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1b633c6588b)) (.fork (leaf 0xf21a433865) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1c23746d8d5)) (.fork (leaf 0x14622c41803) (leaf 0x107607262))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xee1cc1b833)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1e61d439853) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x109145) (leaf 0x2023fc7e881)) (.fork (leaf 0x17e2c4578a7) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x10b131) (leaf 0x1d239c63867)) (.fork (leaf 0x1a62cc49883) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xb355f2bc)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 5 (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 0 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1b232463889)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1be27c4d81f) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1f63746d8cb)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x14227c1081f)) (.fork (leaf 0x16a2cc4a835) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1e234466891)) (.fork (leaf 0xe21bc3582f) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1622b45282d) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1a224447889) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1ea3946a8c5)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xde1b43584b) (leaf 0x12581a))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x15623c45883) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xea1cc32863)) (.fork (leaf 0x1722dc54839) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xf21d439835) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xb212422809) (leaf 0x6704e)) (.fork (leaf 0x1622bc56831) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13b846))) (.fork (.fork (leaf 0x10218428821) (leaf 0xbc5712e0)) (leaf 0x2023045c8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(prev h 3 4 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12ae13b81ed04d1127e34086e8891300245678a35155e2b7223ec8991786227223bca7d179a29e2239c9a713520b02238c8a911460b12236c1ff0306098a22fc91f08bd11ae4b2895f162111a61b4836b057d119e211890108bf248c162430f861e0afa22ec6811352196222dc6f3174e1bb2229c5eb15f2039c21dc10902160b0a218c81d141226fa217c8c711960b021b1c36506c60afa216c40f134a2c0a214c89b15fd108e58088fd051a2402209cf911f410cbe1978dec88230cbc6f54405865e37a2200c32f1bcd0ffe1978de481eb03d468243fd81ea340a1fdc0f51a010fde07a8cfe87e303d467e4301860233da1efc30119e90f761808cf287b30c0467843d5860233ba181c30319b10f1e1818cd6876b0c0c66a43b38606334a1d8c30319a10ebe1b38c7a87530d9c63c43a186ce31da1cfc36718e90e761968c5886670ccc624438d8666311a1a4c34918750dbe1a48c38860b30ac1b7830518390e261b78c18870f2bcc338438595ee16c21c1caf30b290b5e57882d685ab2bc416a4381956620cc4fb437f91a2236c1f283be86f71bcc5c986f086ef18ac56a87c686eb0d7c15f43738cf61bc21b8caff09860bc419d434b8dee199c36b43319bfe3804179c83505e62bfa197cde10002378a183c76d0ede1dc43b982c5117622fc588402f95fe01241a1802f01fd009e07d802702010c0e66682dd199d0c06675868719d90bfe66d8b4519b90bf66838d0902e705cc3528afa81eb33e41748cfa81db03b4652400b801632d465282fd00160d341b38cb501ea31ac63d8c8d001632dc64a8c9e85fb31fc59e8c8081eb32946308b3118c5002e1b880f506ce31f41a68c6f0696317c1998c4f06020bfc1818307065e0bf40058f9f1f3a2f7a005c00b17d90bf617e8bfa865f0cbc6024307860e304a181c30318450bfe17f8c3286030cc462040f586ce0d341968333069232446498c7f190231ec6358c6d18c2316c6248c3b01ea0c141808c1b183a305c605815d181103d661580f518490dc664a8ca286df0dbc60382c718110dbe1808c0a86cf31c41738c72869b0cb41a58c5c865b0d341b3832d060a0c046168c2f184e306c60e8c171816056c6044367869230f21a6c33318950d2e1a58349066230fa1a5c33318990d2661a8003186d0cce62182d118890cc617f832d18610bfe18182ff18410c0e183830318210c1e197830718050cbe19783311f3a3e6c5ee433180162faa197c2fd17f10cb617f8305183d0bfe18182ff181d0c0e183830318010c1e183832d1f363e645ed432d80162fa2183c2fd17ed0c1617f830118190bfe18182ff17fd0c0e18183051f323e5c5ec430580162f9a181c2fd17e90c0617f8bfd06020c0c7ca8f9317a90c0e0058be286030bf45f842ff85fe0c047cb8f9517ad0c060058be485ff2fcc17ecaf517dd002e5788be0801300245c5800a85f700245c4800a85f300245c3800a85ef00245c2800a85eb00245bd800a800f00245b2800a800b0014590800685d3001458f800685cf001458e80068007001458d80068003000458c800285bb000458b800285a3000458a8002858f00045898002858b2bdc5798b0c85872bd45788b0a85832bcc57b8b08857f2bc457a8b06857b002c57680088577002c5728008856f2b1400542b59496002a159ca4900150ac6523800a855f291400542ab909a001a154c84b000d0a5e4248006852b211c003428d908a001a145c841000d0a1641f800684ff20f400342739076001a125c809000508fe3ff800a847b1ff4005423b8d36001a11cc699000d08de34b8006846b1a5400342338d26001a118c68f000d08be3468006845b1a2c003422b8ca6000a114c6510005089630f80068443186400342118c2e001a107c613000d082e30880068413183c00342058bba000a101c5db0005077e2ec800283a7175400141cf8ba2000a0e5c5cf000507262e68002838f172400341b38b8a001a0d6c5c3000d06ae2df8006834b16f400341a38b72001a0d0c5870005067e2c18002831f160400141898afe000a0c0c57d000505de2bd800282bf15e4001415d8aee000a0adc5750005056600385730009055e003857100090556003856f0009054e003856d00090546003856b0009053e00385690009051e0018567000105160018565000105060018563000104be00185610001049e001855f0001048e001855d000104862a48008823f14f4004411d8a6e002208dc4d90011046626b8008822f1354004411387fe002207cc3fd001103de180800481d30bfc00240dd85fa0012067c2f90009028617b8004813f0bd4002409d858a000204dc2c10001026615e8000812f0aec0004095856a0022049c2b1001102460af8004811f0574002408382b6001203fc159000901b60ab800480d70554002406982a60012032c1510009018e050800480c30274002405f8136001202ec0990009016e04b800480b3024c0024057811e001202ac06b0001010e034800080730194002402f80c60012016c061000900ae02f80048053016c002402780ae0012012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xed64dd8b0287430b442f043498012152a020c0410b262bea056c3b5015a330c65d8cb902222be2056c3a115f2325464c834918fe02b4640473f83c21cf614d826e8327064c57d473b86320c8415f4733956a1cc430b4725818602fc15f471987a6258c1e1471795aa0efa389c2a7009603ea388cd3b0dfe34f2272c4e516051c2e20682be8e0f00242a54589858e21542d5858886e71bdc1b946e7925a24d4588468d8d1a30a22e1c5c31ec91b8e2e18f6287430e84657465d8cba3152328c65118c91b860b6817506e91b7e580881f12de23f236dc219168e0872369cb0107a61b3640f89048d9304dc048821a86a3394c1a88e548d8b36243ba8d8a8d7b3a844928ea28d7736243bd8d8a8d7321f443d8a2515f6010457c46b58e1a0754162800505851ace6e382a51b891aae6cb8d8916c2362a352ce531156395234dc92f16211a661df8b370791133e2678a3b15fd18fe238863f05891a5e062826e8d2b2a245428b108d270f145b683be8d23248448e8b108d1f2be40738b2501c50ea653d88c916010e76266816909350d9e2c68874869b09e41324341840207fc15f432d8d0a1ba2181c17104c90c0657d813b0506064a17fc34115fd04f61638588827704ec09e8afa81eb19f43b7876281db234c46782c081d703fc5978104819b394c1ac8e5480170bfc34780f506020ccc674830307520e74005832d069a0d9c6648cb9199631fc64a80eb18fe32e462880cd15f103ae62c8c6d01da31fc65c80eb18c103b663d8c6918f2323c64f80ed19610e761ce8c89192a32721d4cc950752327c659800b19951a3e17e8d1285ff349c692868f1a2a0bfc68b468f866633941ef83fd078f0bf46884333878e1a3c1d08cb306660ea4650468f998e0e846568ca5198a32ec59f8cb887430ccc64a8c9c86930c146424333860a0e74645430587421a3c348833306921a3418246918cba315a347c65118cd1a366128053184d1a2e6e980071ba91a2670680051c1d19d670d86751c360c7c70e467595fe215c70e46719dae0fd476a466f8cde2c0c79b8a271e6919be79a84a91e6d197e7c082fb1f050ebe7c480091f150ea61ce8c8f075e19441a68c6a873b0ea432f865d0739197e3288c688cbb314457c807918a5195e34287e50ecd19566c482591b15194e28084d714e91946630808d18c5193e34287e509b1193617382c28c970bac18c82c88c93234430646478cf61bba31fc81910f918f64b6896b162118ee3b8876f08e118de4598b108c6b2bfc44a889f0b4618cc16288af162118ce45688b1058918c6580861d1796240a30fcb0313822efc4e1461d91f62c0230dc6e9045a1bb230ccea11d4624dc580461794ea2f2c53e437586b60dd230aca8f1605033e1c880cf072d184e3698afa8c2303141f383c28c1f078c0f282be8c1b2a2c4cc8a7e8c1703141e1460983ca01ba230c46108c60b0a059c0af01660afa303c421083e0afa302c4a1095a2c3a2f8c8b911860b122f7cb01103e258c4688a8b0bd517b6132826f16c61f1a2f5c8fd1601177e4de8b028bbb091416145db94721ba22eccf19141a3c6a2ebc45f0726175649989390589174e10b8b2b0435174624b8b73092116be4b889811621014e02985af15fd14c62938530885b10b424845cf885a123a2e6c7190e2e2c4226bc8e909ad1726397872d0b8f216416045c58b061a1455a847313ed170e7af8f6115262c022e0c77d0eee2c422dbc4c30b6d16fe3c08b108b7b20a42a385bb941e2854588403380662be219fc33f15fd15d64c285748b7335046ab42499b1209246c545b785e20d1a2bec6830af916d640989028b6320641624595882a130c247458f920a2c02115ca3d0ae5073e0e7822b0581161e20a8585898a123a2c1c7f30bfa1cdc28445818a16086a2bfcab50cfa1d7c3b385fd047615f655a84730af727ec5e189fe8af31a9c2bbc6630cb115d63fc85568ae7123c5be84928a9f130c2a742f79e920bdc7a5457196ba09922b7cf191e36286450d82c48adb0b1440c89048ad71fcc3fb80fe8ad32cb407f456794f22ee453f45659cee3a2217acee105ea3b8a2accf6b0ab1158e40f8b028ac30d741df455f90520b122aec47110f5156e57f84cd067d14962928f748ab314947b944b78d3e1a0425b4557959e2b722aacaaf154e2c4214ac295055221ca2a9c26716b2098a2a8c27304fe21ca2a7c403091d15365688aaf0fe22b722a4c829052a151e4fc8bd313f913be11082c509de0a5c439453f88122c0a29ec7250cb1141e55f850689df0884277453b8d421f7429cc6f90de114de37c86fd1621119678c84651e3514d6520848e8a67227c5c9889c8a63079c27d452f90ea2f1c439452b92522c42292cf6f05f23dc2291c68513ed147e3f985088a2f1cec39c82c08a2b11cc53a4509956a141e342875e8a031cdc39a82c089f32ddc1e044f783f2098a27aca25145a2c0c204849089e71ba45d586ea89e322944538b1089df0a3416244ed85560b12273caff112e2f1c44a4495944a28b424a8b0289cb207c54589bc88cf119c58044e188e60e0226dc6b50d860dea26cc731156a1d7a26bc8e705810d0e1a18afe89ab0be429f413d827a19bc58144d3853e09b2268c40f070112562018494861f0c5418744c795222c0225ccab70ebd12de16e872b0cc21962258ca9114ed)) (q (ReplayFast.packedGroup 6 0x17dc3b8885d8ed22ea43b2479393361e4a41ec0b71079213e13b80b703c209ba426ca0914160b122f9c5f30bc1212e0f581e910451e4e40b8792909312445a884988e17102c3854847806a02d40b3803085df0bbc16448458fce1f1a20ecaf9050601d406f441b883a106c15f484383222d240c94841837a0704161483f818a0f941e5483d853209e40b2826e82f3022403a817890772bec141812b032520e64cc842d094a2c0a41bc03702fe00c241ac623074120b64b78b0090470c8c19282be901f258c580480d9342268c160477789e21ddc238480b934220264168786859f0b3c403cb0112c617aa3e0c25704250ffe1ff8e968f7f39f474b47bd9cfa3a423ddce591cdd1eb61988e428f5738b4721468b9c5a392233ac68b0ce91ea66c78da48f43363c6d546b58afa35e2359cd651af11a366b28d7e87e30fc46ab42fd85fa34ca344cd1b1a6519be17e8d2c8cbf346c696465d8b861f0475445c387fe1efc74943ff87fe1ef473f43ff87ba1eec73843dd873e1acc72d439f86621a24722433186620e7c1ee83ff1bed0cc61988e2e873f170c1cf87ad1b79170e2d987ab1b4d16ce2cc87a91b2116662be87a11af515f62be868d1acd15f61f8866f1ab10fc61ea83f11a850f5617e83d51a5d0bf61d882fd1a3915e638281cd0d6914f6356899d05ba1a04332853c8a870504093857c8a830b744d187390af10fe64ca859887132b5c2d942df87f20b7a0edc54303b50b662a082d8860b0c1465483890cbe33021d8c3050762197465542f785ee170a338c6710b85201678a8f2690073c5c79248019e2a3c923ffcef71e0d1ff676284108ff73a7475a47f99d3e3aca3fbce9d1d651fc673b8e8a8fdf393c73247ed9ca239923efce511ccd1f662008e38865f36c419747d79b660cba3eacd871b351f4e6c28d9a8f9f361c6ce47c99abe35c2005c00b1a9d1f160058d4c860b1f141828c868f8b320c64d43af9ef20eba1fecf77075d0f7e7bc8f7c878f3ddc7be40ad815a34da1c6c0ad1a69002e056800b1a710cce1c68d1e815b1f141e383fd07be02b41998ce68f8b0e3469147c3871a34821d7cf7b075d14967b685248b873d6c2e146e39eae1b8a17bcf3305ed19c679882f68ca33cb432844119da61042202ced108090bd676782f50ce23b6a17ac2f51dcd1f0674787bf9cf61ef673687bb9cae1ace7208689866238aa200cdfd08010fee6fd83fa87ef37e41fb46759bea0f72198c3ff0cea1a246f983311c051a263448e108ceb19d470f432f9b860cba1eccdc107b10ece6df83b28d1736ec1cf43ff8f5a0ffc3458db90d663722345c68b1bad1eb66d187ab9b1a1ea66bb87a19ac61a366aa866f9a7e0fc669583d585fa34621d8ccbf07110bf632f82fd07e20f5466f8cbd07610bf617e8d0a8cbf329c32ecc83192d0dbe60b836e882730541b743af88260ebc32f8f86875f0ebc7c744138826197432f8f848cbb0ebc7c642f785ee3d1c3378f3c85ef0bdc7a846518ca23d143378f3a8ca30bdc7a74411882219c476f441185ea3baa202c4050ce23b72202c2f51dd1100620084050662382a202c6891c31100633a8e2687f70fec20083311c1110063448e1687f719d471243f787ee0fec1988e0687f71a2470a43f78cea388a1eec3dd07ee0cc470243f78d12384a1eec6751c410cbe19783dd0d6637421eec68b1bbd0f6620883d90d66373a1ecc68b1bb90ece20283b30d6637321d9c68b1bb50e7e200839f0d66372a1cfc68b1bb10e361c683fb015a338c1ee438d85fa343a1c4c38907ee0f641d98ce087130bf4686436f873e194432e838d06de0e24346479f80822be2207c40f133e2c0a395cf3f099e3d0231bc9a30cca1cac32c46358eda2bfc3b887730ede18d441482c50b46226431986368f332bfc23882c510f609cc21443a98a0a143c1d4412585ba05ec0a481248f2b09d409c821a8d373a8475186190d351e4e000885d105e203a3c8c17106991e3e5808a8b0da5178616885e50bc1191e37b86468d270d841f2869280df0b4403a806e87d70fac49d83c48c970004325478d85a20294042806e8bb7012c02680530bb62bfa3c5c0c503ea0a6c0c1826e8aef0b742bb460985a20224037417985a218220a5c2dd02f2052c0924575801215d2268c40309a11536004854c8aaf00242ab434b86962bea22ec2dd08b91e261cb8b6b07310e561cd8b2f0729065e1328b4f04d1065657d81951682065a2b4c569020512de4d484b68a6714cc57f40a385ce028a36cc6d915f51e1e000880e8f0326fc581477b85f22b1a3aec005109d151644a8afe85f70bec2a240e381c62be2310c2e70c411d6e4818b008eb323fc580448993021222164c00105911d5e4808b008b97000c2e5447d88fa2bfa3aac89f15fd1d4644e8afe8e9f226457f444188822c0a3a6c2dd02491a76174869c8e970b4403740e781ce2be206fc0df15f103860708af881cb039457c4031858e00c2224c449160510fe21f8b02888b1114581444388862c0a223c4471605058617481608337066c57d4747832a2bea033c00300cd06460c88afa8e8b065c57d419983322bea32cc2dd0cb10ae600382b8867b0cf457f474393822c0a3a0c9c316051b5636a8afa8d9f1b3c57d46d78dae2bea368c6d115f5164e4e28b028a970bec56d4345868a2bfa19dc33b15fd) (q (ReplayFast.packedGroup 6 0x193a582c8310f0d2bf62668afe95ef04ac57ac283042921ae42c886a870328e41c04af3854a1d9a577c10d0571033e31784d6804f2ba401380cf05852bb657f86a51cb90a5e43e81b3052e0b12575cab514e92ba6084808102012b9e05b8a3e8fc71f8c4f341cd9a7634f40e681d505852b960c9806b0e8d01b610a806d04312b8e086810f161d050e09481430e9922ee3f588ba82df05bc0c94515956a14521d8ca4b07612b8631386a90b52225256fc2e905892646406886a9227208415a87868e571cac48947fd93221ff217ac99105e91f0e54287c28ceb263c33a4331950a263c1b783311c910fde4c783f68b672a141b785b31b550fee4c783fa8fb3263c3ec438d950a0e32199ca8506650bf61b78a8505f902b654280ac873f2a144c7836f073d1eb61b78a85131e1eb235aca8506de1ad22ccca8506de16622e1c36f131e2a142e143dd86de2a144c783dd1cdd19be1b78a850cdd2a261b78a850b6636921f8ca8506de0fc21eaca8506de0f521d8ca8506de0ec2182ca8506de0c122beca8506de15f46bf47c980161f221ffca85131e0dbc1ff46718e5619c217bc72b05ed194639586508fff2a243ff440593221012208c9911d8e104256eca891de52b6e5448ef490432084580414d829a1d32015c1930056066256cc183030a0afa56bc3e1077d2b1e57d827902e2064a51dca3b091d2b1641789a48eaf1d645dd87569587235c46c82c0957b2ad44f9ca8b13e52aee0558100957313340bf848e8627362412b8d8a861b0c3418982be955b1cc455b8a74832f09dc0cb4aab956a1a143b34aa9933221343a04aa5903a0b12551c29b015209a254fc36f150a0f5438885b8953b12bc0b88a9b89222e042494a9992f62572072c0790bd5038657c80e116560392122c077048a087254bc139007e12d40ce4a9586a2391c7148e3095271d845d8875e856b214442a82c085630ac415a89fe94db0c443e2c3cf09f313e41e1400b950a1f145498d29151e29b40054a93871a002a547c9dd1a292a26776840f1ddd2a1666d813b19b90dbe1b78af8931f263c5804a6d866602b2533c6250bfa0e82531c0a902de291a52fc6290b4e225252ec7111a2d296e57d8035094e296609c8192808b2c042f489390c3900ce0228033006129461eb83ca949b2bfc214861b08e104f631485a70279292e65d811119710a2e14589fe9493189431482c092ef25dc5804a47809a291601a8030948705f4520c29f0aa5289e51384a989522c0a176c2ed059108be11786ea80e301f4038428b851627da27ec51309fa13ea51fc27902e2099a519c171145b129c2484a1d8636284e1f08698941b1bdc33c86f2811f023c16149fd8dee19e41bd497388e225ca4fac471058a206c43e49f3933229e24f8cab5117d25c64b8887c932b22a44ca435386a60b0a1a5cafb0dee199c1a58b8d0db127b624e8b0e93d71bdc16249e78df21bb2408c8110f0d27966c4877f1b150c1664a83048827010406f436f882601041b749e188e221e24efce311c8d1c5669d87151a79277669d81c51a79275e75083ad1d45273657d82c3108200ec45949c78cf627fc11c86f0938b3bfc78749c38f060b124c2c32d0d0a26124e0cd3b0e1a34f24dfcd611ad126f633c86f1046e1da24ddc2f3073526e633c8767046e1bc24dbc50509f526d66c487831b15175675085d51d4526ce10782090ead26c611282110ead26be09c8446935b1d94117875e9357163c11085ea934b204c3c341f583ea07dc15f49a183d207ac15f499f932a2bec2538b03103e289c0d9499795fe1d3c5e08428932b16445168878932734ec3828d3c93233b244168eca931f37bc4108df0931708943b2465b8cb619624c2c1a50de125fe046839092c31db44b04977903221f414b858e92e70b1431f881912e32e3443d45358dee1bcc37581730a6925a63358a0b076922fe3b788be92cf179c1604965853e03ea4b0c7731621257e74c8eae838f071c0d586f280e301c43a5494f9d5e3b024a4c31b11d1251e14f817d04c524fe2618498927b013c42344f7853613da08cc119161d209e57f8471058a209c3aa493b973e184a494cf111e4124961f38698922719c432885250dc60f1c2ac83fc92231dc416242a185422c3a34fc69f0d460b02487cd691af921e643b8bbb10f124362f383a091d7131447549098ee217ec3b249078bbe08d42c9490584c62d2c134490390260b02480c58b027923fe11d82310ecd15b640f81b390ea06cc43e44679602119c22f85e90ad923f60b888fb894e174247bc4a7073923b6580881f154217aa475c17d091d23a60be84cd091d239e25e849d093118563428603157e1d7a287c50f0c292396062829b01f52206581884d1101236e5808aa10dbd02d605880b5057d235626784cd0a89230e0fe81fb104522fe33e876691771f3445cc6a10f8d22ce57d87471686066a2c2c1690b0922c626784c30a891df60c1818506e91dde238877d0eed22be0f981f1104522b651c832c913f1abc35682c0913b05b415f489b87ca02ac1e54899853209ba44bc6a90d4e0b0244ac58d027905e61af80b102f1058e09581630e99223e58085e71542222a2bbc6a70aed222e580881f100d2226162847110521d52440cb030b261d0440d887f8cd60b12436c99b133a0b02435c8150f0d218e252884890c3) (ReplayFast.packedGroup 6 0x163a52fc85b14bd308639d8131088d307e2578492983b04ec09c85de983705ec0bf846898330f341e146158fe61852181c27503da0c0a1d6c081075905be57d803502dd0b8e1d3893305c5305e0298102982b010401f887a8f130ecc6c98da8875b0eb43c44a858f3e21ea4c7c13b03251976096844086df1c1437542f597620bd4542898f06de197475f43b397620eca33acbb10ce90f665d883d88faf2ec43eb432f97620cba1cfcbb1073d1eb65d887ac87bb2ec41ee4adf95be2c02609cb0100f22b7e54885ea85c72b7c161406985c60b22032c06900ca0662608c0c3009600c20eac03b03aa2d2a607c1ed04ee2d8242bc08b10ad172642d85c8981b2a444648a7898170c6c604c4cd0ae512c646884b0980f07cc1b2808700dd3016581813708c6111a579c6bd1d1926fe6cb86ab0d8a26fa558c2670ae22bca47ac73115a22ac453d48f188e218fc2c888788443088447a88f1052d2e162d28b84937b26f45cc89b88e3734ec38d8d3c8c3716b43f5861a979f27dc5e789f89807112c78546239e323c6c50d88ce819b394c72a80cd06a516563118b4d0b292e3637986f100a6133c19d46d9854a12e236bc6d9171a1b5a600c0a904d20a945ffc6850de12ff62d286fb0dd92fee00282c491772b5439488ba965301fc224424795aa2c6a120c24704822c3a17fcaff068a2ca417f4bf99ca617c472a469d8cce1dbc37b869c97ef0a943f284aa97032be40848b8097eb1a0c32c4bf381160f941c84bf1903224ac3ad4bb19b6e0a246da40ad976202b45aa8d30815b02b46a44b559a7634f45aa8d2897df39ac1b08e68919f3c644678f1a97db2c0c336881f17d70ed45e785de97d309d406281710e7d078e267848e829b078c20c814c927f2bec02082830335203e407887c91c70f2c1e883cd161d1d0642d89008c47105449f41c382ea238a051cb030f022ef43a0405f8c46189c160405b838606fc587405780b6017c02b80a297cf05f41374be5816e09e42b8c57104cd2f8e13a89a104c92f8640980ed0f0d2f7e55a8723117e24443b34bdd8b5a2f5a030c06117b73aac75686bd1d1a1ef2493c27701660992295c9270a552f6613b80b704c92f5e3f9832c97ab02dc5364aa596062a2c4268a97164219a455247d591a21f525e3c0c514852f166c482531b152d861328b3904d51f565458a7e8f9f1f543e78d891b1636045b08d7497872c0c54685de9783258c468895c977f09dc5dbc1ed04dd29fe53b8bb714fd2ece56a8264829704c40a547ff86b62b5a208ce53118239521fbc4110ffd0ece1d983f6871b0e346a44bb1815a352a56dcadb1e09100617a8ea71d7d0fee1fd898f080238ea5c7c3fb1c6d2b761fd8e3485eb0bd456e44059d861012063c0c7171d0a261448af88b6b2c044b1881310b20a5c2da40b9967a02e414f82669113222457f441b82a2106a176c01505d926460a2899096af07bc5754ac584ee26841344aa98842103455e8b02952f2aa4581489984ee02dc0be889894bf1a8c52f4a4785062a5a471c0a7148d20d64288ac49017238c40547278e4e179c41a48379516266453b4315862a20da431c31110c52c262678498886310c4581435780960d5a578c58d16ad233e23d8b088eaf1d5c58045e38e42178c2fa83a08c1307dc063835f0c111e4e467879285ab208416a42d390422bc416946898f861a225aec72116b903f60818b3901f92ebe06283c4975b2a4453d4bab956e29ea20bc41708320afa5d4c50115792e9e4068a789743232455989f2973f0c3c5cec4a509212e6e76084048cd716b4374441b8cd62c0a176c41b05d92e3e06482be97172a4453c466b909a19ac3c04b898cca19625c3c28b05892e1637d86ee970701340814b2f8e462cba5aec5e716b92c9e1f383ca93bb031c3a540c1817a030415f40bb81762be23fec101164e040a1eac7fd0ffd0d5e053816714890d561aa8357161d04161ea83f10b722774694405982022ca4082405780ae016410c4b8195f201dc34742d790420b5a031ceab00c32b7475e82f480bf017c031821880b7016c030821893d71bec4f54b7f8e5e1cb416041159976045465c494f929e10121abce5306ae39521aace551ca60d545bdc6a515fd2dd67298b751ca90d5e455835715fd171e42d85c696e31d945d2876290af0a6c080431f863e215c57f405d842a017410d4b6f9aea1b146be8d9296db031c41143b195f232541d84b6b807607040ce45dd848617725b4c67b14722d963758baf0ddd2d8e58186690bbd2d7e37b86790de112e630087370971238646e88e105812d764708601074100de0c2800d062a00dc5ac49ed894627b2355cd990d5635d46be41c7838e0b125adc84d13fd0bbe20b82ee96b30afc059803093cb27944da82c496af1a8c2c44b4f817a2d125a5cafb04f21d1a5a2c0870e952d0e05280a7057d2c2623c82c314322c2259fcadb1e052cf6317862d05812cde03c8806966b03ec59a80fc96631bfc22d4b2f956e2a02595c2e5058526ee41889ba8ab701442ad4b1d963a2c0a4fdca01174e27ea592c4a708812c865818a8b13322c7258fcb011366178203cc07915f12c763c08ba10b252c6e3988ab515012c6649c884d162f000c1d382c2962b10ec589c049020516d658089630b692c36046808b0c9d2c2e09882149613000c1624b07811a)))) (q (q (ReplayFast.packedGroup 6 0x141e39786010fca141a67dc0750f192a2628785050dbe2c0a170c2e105912436300890c8ceb2a2433a4b4196823c62549cabf0fca2a4a67cc35d0501253e6c987a090573a6c4a745b388be213441582c4876716cc1d9469783f20a6c34b473f818a1cfa67bc27503da09aa67ac2110ead33ce45485a5114108e611c89f88e5720043954cf18b721a32415c82b103a1d72591cabf0c061fcc549c68515250b8e084810b05c51d160cc8b230e8931be72f8c6e99df222c46d828099db10ec3fe4ceb8d8a364a1b2c3ef06c9009e0458cad00a62bfc1c8802705e60ba4238842899d30a7c13747278bfa1c9a2e5c5a50b952e5e40c88a310f527ee5cb80f491670ba4066464d9e323c6c2b7847b08f2193243fc47113f5066e459819b15422c0a0cdc8b3033604ec2ef461f90fe187a616c08b054e2cd2140c3e5185906fe0df8280995f2b6c7884b8987c20c24657427184e209ba31ac96112f218d238fc71f17112dd60dd8964869b02cc1a64aed98de2dd45764ce7816e0d32672ce4719b5338e4d0826e89672c0c09c84b30a1a11025b7cb6f0492364a668c3e519a10eae7508ea307470e8c1d58b0e896b2bec01f84b48e4b1c941ee4c039b5a0f62228cc0308a21122670cd4513b927964e089e499bf268463b4cdd89fe13ea1b2c36519a1299e2bc8d3c86c7179c53342ed86c60bb415f4cdb9cba31ba3e2c3090f89336655a85010c2d305e0468c168beb1dfc3b445e18bea17824e6c9cd087632c266bc65f0b7133560f881f3057d334e1ae8a1294cf1c845334cd1810e0e425a0ccb91e3508663928b44842f085c5a08218999f16e46b54ccd8256066a665c5b90d6510467298e55082222f45884cc99d423a8c4eb82e2998f38cc72342e392720b8a662c6b30f51330e74a8cc19cba31bc7404117822e046c0cc4c7d951631f265fc985138d317e63c800513c92dbe6b58d7516de35f462f4cbd9b520eca65dc5b91ad635f2389c08b0e252e1e17582c8938f271c5c34929817e021c07d472b92521caa644c27503da322265cc47908f60b0a520c0c5148132de3f289fc996b207c54589aa996702ac53647478556163a140c2810e8d2e263418b88996302043fe43158096029c18a46e38dc60afa211c5e7084532be1ae83cf016e0f2a656c08b166932ae0908ae299530a143de4ca7815209dc39f47418b3a1d023ddc895058117fe2ff87268be717cc16047ad8f5a0e7c3dd8ca386a238a2632cc651605047e08f8b0e99430f4417d42858f561eea139c28504e6163a64fc5bb12621d7264ec71f0e420b0264dc9230ead30661eb8c18993325dc1624c97974a1bb25abc1ed16ad2096098874c902320944084c9386ba0f3c44d4c918cfe1962224c4491605323e06283dc991b207c30e4a5d9a522972645c1ef0e62099413a4c89853e1a5a52ec66f14b9202640b8808990f03244d04c8593ae0b0c641cea1074e3a8a640c1f118ed29762dc8a5d020931fe4d58470962f3a8475189d7162e175263ec81f0bd52276581881d11392da640b882f0f0d1c163828b6898f71c1438682c4829b04ac0a64c799b1231346c54a01909a28042bd88290cfa0b1263bc12b0e9931d617382c498e70f946284c7182722fba117c237045d31461ba83be95af0d844688ad697232e441624c4b922e141a618ca19058906b60d686ea8dc70d8c32545598dc615625f7c50f151611025d8c35d1439182e1f2860a820b312c618810485eb2fbc6258c3105e92a7e6258c31153d1cae628872a8f772fbc3dd4331989630c45d883308b6730c462585b28fe32fbc3f8456597de159217ecc3105f91eb66188c4b0f591ad66188c4b0d6916666188c4b0b31170e5f78c4b18622ec42e1466f986219ba544cc3118962a221f8cc3118960fc2182cc31060916e662585b88afb312c618857c8f93312c3e4400b9896002c6af8d7287ff2fbc6258c3117620ffa292cc510a491566628855898df2fbc7394c6d989635724eecc4b1ab501f65f78e7480e701f403989dc98d709f40df819897232bfc4148889172210a2634caff1312168c41345a995fe26242d48544967720cc50043c187822cec1e44c6787ce03141df49118ede2442632c1390a0a1102631c725077d0f761f285608233111408c811d88820474222439f98962fbc618839f0f76314c1ee483d83ea20f2630c2491ae9317e6ca8d610d6531765458b0098b719945e14901849e2c3a2cdc59b12011e863d083b2896b12d40c94c598a1e10d440f859287db0fb41a44c57903e308a62ac8d11759314e71e8b751c7d31467b38ac11ed11aae6c186aa989f11c42f88aff09860c6c17883e10689156e2ad8afe989b095c12982c2989735440f78d52989302dc1e783c0889311245a38444988f177436d4c3f95fe20a461f4c458a4e30aa4a8caf10a2d25064a889410b1d310e59f8f10913b2c0c504859282eb05d444e47a98f5219d2620c70b15b2124261fc5ab08512cce5818a09163927ee414842887370e64599839a855309fc15489fa987b0a6c0b88279015209ba61dc4090a0a26ba61cc3e701560f0a61bca27092530d604680fa986704c409243b1876230c663f80bb190130be56e8e4a935f2c0c25389ae985b02ac1e24c2b88120d744db4c29960218745e48758984f2c041e183bf12de0d842c74c25881223f2611cb0112c6) (q (ReplayFast.packedGroup 6 0x38f4352828497af2ad434285091556261408ec20b0239212e13a817110952dfe09c8198909703145b0884b06fd2da61888c9287b70f341ed83c4968b208c64749ff819a0b9c5fc497f822e23244ff873106c21f941f2897e965b01d46914a5995f6129c09c8ac693ff045c57d8171018a0dfc1918325137923fe1ba8b4486a32bfc71f835119c91c1615285528dc31cc453c448b85062962145c3e501560f1208bc11715f104764ff828b11fe0b1208bc72515f62cb43988abd1606129c5b28ad509162bec3928b2d0e622af458184a716ca2b541418a5b022e174450e835f0e15045e0558725165a1cc455a86570fca1a1426c820b15f62af458184a716ca0a0c52d808d022e121c385835f07ca1c5a08bcaff15f61c943988abd160604e41418117094e2ad4267849118e212cc08e85f514f20f944d3870500a616b407d8cab0205122e24586e107ca1a625b2c731157a2c0c55a873314f6103c6384b2d95f605c439280b719162af458184a714a22a4e57d827902e2296c5f14a518646102c2484a4d9342249a4dec27513422d824bfc4590a1211544bf470d901a29fa1efc50d19410ebe1ef83ae83b3000c38681d8911b020408141b9837230d4549487f86823422171c32305c502e64d389a901711d3e23982468e4b2bec0138b030812129c63246eb879a294230dc70d0dd510a623884288beb0c7c24840279a22009c2438421083e1c92013c0271a222be41ae85f515f60a0c0b4847f115e0eb405288228beb0f9434c43ad95f634740b142e38682339a013cd11004e121c210841f0e4908be550827c83431b143d0402795f208bc0d08d1106ba186c267848b08fe17d41f2835d1332287457f85271516009c02985ad0b4a32b44268b2d19f202ac1fe83970da60b8c2b4402791862bec5f2874f06ba149c50e8aff063e2da4545853d19f202ac67786d30bce227c1d6859b09ce293448582a5004d1d3e1418179104632040958687048a06642bc8b648c370f9434c45f59516207c4d5882d19f1166e179883317e50eb602f8aff113e0b0430d859b08e22e42117caf9034234441ae8afb029a05e441182ef0e4907fe03c86de8343344457c81ff15f234440d041ff903e07fc67c896f151626aa0ffc35d143a2bfc2678afb03fe2e641d68b690fca0a0c342881f10fe08bc2d585a516fe222467c80ab014a25bc1ee88af10462a2c16e812b0dbe039459d81c90bea0872117c7e515fe22b43a786af08e22dfc1178aaa90ff133c50e8aff075a2bec141868507ea1a64245847f0e0a1694446884d0a8d1c163f28aff0d0a2bec45686eb113e0b44411812b03321c1443f8c7a83ff0d7450e8aff03fe0eb429e8b691676179c22bc8db19f107fe0b880b719ce07fc100882307b909f62f48c9a8343133c2618afb17320d741d68a8b0a42207c62c848b115e13ec281827d0e622a2c1ae87e515fe207c55b81a1137a115c5eb427d84fa20b467c427d8b1e039413e4c5986ba0f9434c4bd79a263164485858e88af17ec4918cf50ec90eb618f83e50d310e9e4d582970b1d068616884b91a16208a0c7c18f03422f5a13ec35d0a4222bc23f848b098212ec57d83e5075a348c0958c8108ae0e541d383a304fa00ac0a182c29a470c8c10c8822937b1f94398880b113e26f2690c0a506ae181a2d1caff08e222242d1847c9a3f3aac2024d1d8256069c0cc4d098152342250fca1f140a164a593c0ab164d2f960b88be49a372e3c7254d199d5a1012459c1e70842181c2348cfa8f1b22cc5fc41fd83fa1e32214c5a50851344e57f8471104e16944cb4d1195f62be467f8b9982e21fc23b4cb990ed131de0b68c7690d721b443582c09a1f19e43b34d0d944e12bc25385930bbe08d414b4d01800e2c4267fca8b1a011c0634289850de21c04162498f931e19620a6c16d029933de160886d0cca177a59cc17106062ce467b4b3b913e0b042d587e506591d4e38e89110ea50ff65598b3a878f0f1c1fe4ce98d0a33fa381c67b13f103060608ce88e031c043818b109a171a1c6404d0984f205946744d07860a197a682ce4b1a0739846354c8982ca3222371c0a50dc501863df80609a0326641234cff957e20cc5e74b6f80a61baa033c04900cd1a366b08d690d1a2dba65ace9b1d5d31f64cb81a310f1308e04587fc83a334ec0e88d3c8ceb35842cc87a918c219d25cac96318462e543ad49019b12362c32a890094cf299c69d4bf19a7631ec69e456187c215825f0c859028e2f823f8c1ed17b11f5e580896b17e1052e20381e9029500de008800f006d0fee3eb83fa865f0cbc1fd47d98fae1f62292c32f0fb10f7e29283de878f14941e3407d80fa1fc2636c07d1d0d31ae03e8e84871b0e3463640ad815a31b21eccdaf07b127766a389dc971b0dec5c64c5992c60fd44b783c501562be2422c1ef1089311663e8b0096d3266c5b448c7996a2c02404c8c7101130f66358afa987707e461e4c07944e31624cec1e7188907560ea8afa8ac712bc51384a70ac614ba45dc62b1175106e0aa841a922705140a38912932304bc4c8489983c22262212c40f08490d8e46983628e3f267438f445188a23c2a570cc3b160502960528c068e5b215457045778e5a26743418576870b014c1c2438782760e1a0e0c03b02160704023806699fb16ac1964a9992c62a62397cae31575) (ReplayFast.packedGroup 6 0x197c2dc868d1ac216641d98c610f412ca656c8ca6809f0c6c0274af595221d3a04dc09b160522de4b088b7060d29de512897e942704dc231844293b30fbc1b848c180ea039a05fc8531531013e05f804f1292103c39943df917a230202bc24300ad0a1e251828707bd248609c8af486b311cc693435386b20d4a027c04f15f101ee21d82c300f60162371cb2908810a862398bf4809f0a84266857305421024027817f02f61b8a32cc13704a6084a19fc9a90cb1028619f80a1067523be05380308f8301dc3e047d188d22efa3cfcb03103a2cca392ca27092d0a8658182a1017e11fa33bc51714ed0c5e1ad831685430a8457c464991a233fa2e6c5650fed0a861508649083e10842e646498542013c1f0835d079e0f2c5c380b1187917361f0835d1a21119e009801708cd17261e78469164d0ab615683488a9710c416242a185422be2233c421187910960e182be85432c0c512846712c6207c1b380bf0a96173420783e108ce258c5818a25103e107c2128cf700a2029415082550c0e25644298c110ab61e7c43985f10aee17242f085c68a97150c2a545cd960628942338963103e0d9c05f85cd009e0d745c380a5187917362a1854b9606207c3248837164226644ec8be10a2d119e58180bf19a6284c1b08a8b08ce103c53f446794260d6c1af8c3c884f1f442a542a188122c0c210841f12fe2be43cf80a51686181c12a803085230a4415044259606207c5e443ed98f21ea21e4c9eb0de90c9e4f58612817f0c9c1e480bf17720fb4605840d02fe0dd21f6c361157a2c0a1e4c3270636133455c848f02f60dd21a3c6fb0da90cae47788f312e10c9e57c8ad50636284a16cca9108cd0b5e40f8a8b12fe0a5c2c6880d16c502fe1ae8af905ae10245818a2505ae108420f8409160602fc4a1895706360f84688881f10ea1e7c05282551822181a16bcaf90636133424782d7014a30f216bcc1b009e0c5a061c9210b9902fe18d804f06ba158405f80c30c0e0c5c61e42d5944e126204dcaa107d9013e18d89490e4a30cc26683ef00a219dc4a4809b0e4a2b545dc8bed1606013c19382d5068e0b641788427084a05ec249832b07920d8455e404f90421c944a4809b07de013c2a18af8809f2ee456a84cd00a219dc16b82d9084e2be4554804f084930ce207873297db10346058c33177d1f163948ad509610fb65818a2517d90ca629683ec864f0ca419384931a420f22027c3e1099a02d450987c509f20d7c1ba83d304aa013c018849506e21e7c2974d2b8e522a4424340578bba015c1614d279566185a692c3a30eb530ce0bf83748c1f0afc3078c328e1b2a2c3864d2186be0952331cb03144a198c4d184e497571cc45d5491d82fa126a2a5c96d0a95173648e845f0b2217325d6c7291759152e5658a870a950d9e42d83669a3b01fc109425184a2084a689c0d700d9344605a83cf07952d763168b5c8ef71dec5884d0b8b8e0a5a5b6ca27093109560bf8b6c84a3095412882c28ca33ca432848c191822c422e6c5cd0c252ed63b08bb50ec5341603b80e6924b0c6c4924cf7960619a450587428bd731342e9405780ee015a0e7c5df039e17aa67ac51d161d2f265818a250aee2f2446980ed0b8e0d9a677cb63074d307e0b48c1e83e707c40f9873a99572a8467b439d895e0e72425c0a910952d9658181370ba602442234677813e03741a3424384862d9232dc6770cb5318e1f78cac987b133455c8b6d091d1c963928af8977f0f9c6314b6d82f60afa235c46b13552d9609b85d28e4b0c6c2a1872516ca102418d84cd091e05f25b2ccff16052d461f083ca909705f414f8bbe8e4b0c6c669454391a20d8450944b3934e20d2243ca7b17a629da23fc9990e6510fe6c983d886db1dfc5fd8c4c841b2b7468241a9853e24a20d3c08d10b9045e3ed8766818303043928117034e030439288d0834f2be423f836d07ca1a620b2c5431585045e060811715f205942438d2115f505965a8849115f222bc5a88afb05060eb40528822823f0f341eb83c48183047c1b088d1018211fc1f2869915f1030657c8117023e02dc060848706fd030657d828316a21244191832513420eb4060411f822e2bec55a81650e6227cc58184a716a22d9456a8a51034e04e461e84cb097e047c08b8afb156a059439889f31606129c5a88a51081e10b40d4411f94f2143c5f7843f090e2be42068afb02720a0c52d80b518321c2c27c807507a2047c10941a9864a2bec2538b51109609d44d081a9075a2db413741a782ca2bec08b8ab50e6227cc58184a716ca2b545a88139187a132c5488af914f20a0c52d840f033212cc2208119034e08341eb83cd18ee02d41ba83c4994326845f34c9b95aa3152649c27919ce02dc0f78ab085c70c941714c818352212a0b2cafb022e05945204c7b9cc201f2638c7a90d8a19d235ac6750d6a1b143d44c35903e31925bfcafb094e212e57d827516fd045e08b884b0e6128f651384af12ff207c43a484b822e07bc57d817104ea2d8208bc11711b22bec4bf8a3d10961f9461a8c7116060cb45eb840f08e616ac47e8afe98e325fc51e884b0fca30d462cc99917ad30d642586af022e1ab45614905881223ea214c42915fd220e3428985023b1d7c08e8766862f0c5c5c3484b822e212c57d420190a6220c43e40bd840202f44824bf395fe))) (q (ReplayFast.packedGroup 6 0x29d45408b011516009c5418a87160628cc57d8b5704ee12ac60082a5091214da2d8c963160113ae2758a74868b217c56a862f068a2c022a6c6a9112913d6060849689c72bec44b86d089bb09d45db448d86422ae2241c4c5082a125a1cbc82118690cde60f8301809e2bea16fc419091d0b6e580858f19ee16c2169c5ad1472127a0edca3503b509164c18d2683bb0c4460f41db931a15320ecc51319e9073e57d8135037a1d120cac2f3134e2f820c9cd4f1a9505961d88a5c820b078413b8244816b2a7c0828afa81472c0c6028b671425024e28281ed0f29010e581881f144a065429740278842107c05a80a307ba010c05180270126108420f80b508122c0c40f8a8b09d613a4207896310b2214c4ab8aff111601e4697842515f628940e78ab51501028e04980430842107c05a840916062a2c27584e3081e0c7c192831b10462bfc16887870582198c57d8791048e10844118043083e02d42048b03151613ac274828103fe23fa04ac92515fd024e04982c70c0e108420f80b509d623fa049c2c700ea181a038c47108f9010e210841f016a13ac02182c70c0e01d447f40438842107c05a804310460dfa021c8c909d213ac210841f016a01c42048ac30cc6234450e8aff1606207c20a84e306fe123424183e5078a20b40b28d2300f2036402180db0c622b9458c8396804f13a42758421083e02d401384091606103c0498afb0f2207744168c4500f21d2c04680890c9d024e581881f151628945b185c903b9009e210841f016a13a40138421083e02d41bf402783ba108420f82bf058e0f3c41680b508122c0c40f809508122c0c54586d3079e108420f80b509d6103c020882d103e26ac56c8b59004e13d4677402795f620b440f827904de06dc6868041103e064c5a58ae50276024c2ef80a3086221bc43884931416009c08d89ab05a60b1416d81db03b1025653b887510f62bec5138a2302ea00d4522849309d6108420f80b515f61e442048b03105a311403c881f151626ac36983cf07a2103c4b484dd09c613a404a841b0a7a179c394847105822bfc4c88337097a132438b89bb15022abc49b41dd87ca0f2a0cacb03144a1644552409595f62c0c10b8301032a025404180a3035e124c42680270236076416982df03b9219615a85c7143a2bfa3c3c8170f0d0e361c68d3b015a0ccc68b8d1516a634f21c1caf900820e0a11ac1b3046917261e78cd28187030c57d41b9837606e2193c8651032219c193448b816e122a1d9c5c71a2106860d083b28afb0c242e443f187e215f2150c12705412fb612a8bec8853054421448ff801a23fa5dfc853063e0efa582c97b1aa1139625384e48e730aec5df433f8e720cfa50fc99b16091e861b087a093b3276457f4a1394262c0a05fc8c5017d0e76185839c921b232c4864969943e2c0a49ec969160509f613e8b00845f08bc580478398ae2c0222ec6ad08b91da63b487668c870a9432144279456109a18ec31d12790db63c1836c8967235c25941e583ca33ea0e1c321038517fe46585fe97c304bc5f043eb87a60faa6adc01d003207326acc023003e073201fc03f10752e5602080de95332be41918179165106665ca8b008057111c0158198868b231454c4029868a00a419d4d57891e2d3424c484390862bea6aacb0313322a344404cd78a0214525edc4a5188110165ed840494bb297466b4d539aa605a418f84cd091d354e4298afe91ef102447b4d5187ea02ac1e24a978cd22a5a53ec16915f5023e3948a8d14f900ae015808e9a9f0c6c57f41f583ea1cf26a6c2a515cd328618d8c66975720844b84b49853607d4131448b84ee3282126c43b049a2b8a0c8cafb050604e42458b4903212ab656a88df17562f4455646e1956a1b826a5caff07c20dc2276cb6309da164a6a4c9610e3a2172514c169092512a651484a89a8f289c2484d4582e612421a6c41f084213ac1a64cd79a522bec68a871119ad350e25d84c115c52c1640a8b049a83297c25b82c09a7f1c8c55a8476867f1a9c19f4d3994722f3a22ec73908b90b5e580896316062a2c5128c57118e0b5a69bcb43057e012c0754d35814a10925e1c66d1785109639d84249a672c0c253865c8adb15b4162465d8cba2c0a446c109111934be043874a9a5b1fa42444d2790a62f0245bc85311e10c1e45b88b5060d34866b48d83137d33a651c8ce89a230b0452488949a032bec2538139108205a43a24ceb80ee094628582508afb0ec43e18d3119c235ac2be8ceb076506fe0df8afa89cb289c2724cff82d2129c5284cf78412083c3ab4cd392de0e9a668c4c5082a125a49bc92f074624dc6804cb187ca31861ba869892cf19944b3478790121e1c179837519a108d62ef8593046a18fa619c31f10f5306e0bc860e834316640d04c11821232c22fcc9890bf2246a3a2c74515f52fce207840914f1248603a892097db0afc4118c108cdf3294525866e97932c0c2018461135d052e201814b104623aa307c70b0c1d2efe3bc877696e738a45f948d395fe0cf45b98342911f2c04469888e87a70f4c57c41cd839a1c4457d4643811a190c07d4aeb8e622baa5c3c73114e92cce0f781968917122c57d4a5b95f60a0c52d4aa3956a17dc3b5477b8d2a1dea3d0c8d107ca0f12346c27703c22a8a2dccc9515f23294525867487670ec43e18d3119c2) (q (ReplayFast.packedGroup 6 0x2be4239850f081204e425380a50506070c5f780f706e2000466a817515710dc657f87e5113e2cf416e873b152e0cb4441805306e1079e0218731156a02ec0ff81bd15fe12cc22e8af903fe02ec1f2835d15f60a0c01380a502d206f41ee8c4915fe22bc16e84b3075a129c2b18b0302ba079c160445d8cae193c3a481d308ba0532015cc7d00550eb61d6849689bf28e43f2856083ff18b43178af483cf179c1028c44829b28e459d4043808626644ce8b02808702ec02188d106fe235c46c86930f4206f418f832307a626741928aff160605340528af8829b079c15f860705ba0b040ae897f14ee289c57d817502922c6459d404383ce149c39880bb03fe079c2938ab50176143c26f8505048e2c0c0de83dd07ca2bfc18883c50b360f4c54488c700f2010c6918afb029a34e20ffcd51155210242748b030a7e19241ee83e51a4607fc1e24d5183ce149c1ae84fa8a7f143c545853f09f5323625982c098fb03dc2204bbd95fe13c42d7875495db008400c82770bba01dc0f086da94872a84646413f8c562b541224129825204fc210874c8793054c0a787e50d0a0f224cdc4a702d2125a43eca27094a21f241ac0a9148520265818a8d133235541628bbd0835092e4cd8809049620d2430c71d0fce21821a8c35115da336a483c907074d2af657f88a918f9157e51c864f15562ad43428985041626e42af8a0293ef0b0433089f685031c8c1408abc9a731a1469c4c6f882a13ea3d5ccdb18de314c3d54d4f879e2c9a6a6c7a91a97356c38d8c5e9a5f1cb433182c09a230c7c18d888995fe11c423e8a390b4a222267dc1690905045e2df811709e130260b48c0899ef0c4424d4219802a004c10c4c9b8e1623ea57ac8d115e92f4e3e28bd319352e965fe8ba51709138e57d812f024628942c684e299eb0a243e6826899df0c4454e4ce587ca0402497cea1125e3a8a308c31b0c212eb64648bac99c7129c1cb4cd39c7e2bfc24687ef19462b7226bc4d70a2933464d0806e998b0a7c2454ca787ca0d6c1df4c918182126a19dcaff05d60cea63ac1710ae12b060ba8492872b0e641ca808d15821d7a19dc3190675316e69487111869315e6908c0282371814587849702361d124dfc9bf1b022f766538d748bf3248c2fc4271852609c2504c4bb09822c3a1cbc409072d1fb61fa8983166905960b286b28fbf162c43b477798b62c0a246c7df0fda314c725440794121234203801519a91ce651c8bdc880f1334203465f8762197a2dfc8a7114a1ce42df87769413003c00b8cd49037089414b47439606206c50487429437286c35c4c4990461a6261acd3119c11d0e3a18b029173133c52245cf8fca22e22c7cb010b1e25bc2e7459b86ba166a60fc0790bdd30060b880c519150a76147829d161d2fae5f58b0283af075c37f8afa979f078413b826897870f9442b4bb79b02365a34ec6790d392e8e0b28cc48e1f2bfc71e86a519c91c2669d8d3d0e121c3c58843c98d420f225b1c40f09210bee38d82fa8ce713341858c1e87f319cc1fc8382827b216c09e4b578e222bea5a9c4c30636123a3b5c2c5122217ec3b541638fce180c4d641498292058a599caff1c7e03343f747438b262e8c3a144b595f604e425a4913934e20bc4894b1d8a1e14142434b19899e125a170c2cb05c101a61658068957301740154a9f950624c254bc4cf1aad297651283b4948b05cc2474a3586a6234a514c361124a2be250dcbbd10ed27de34f8c90855f1514157875093770fd44c183c490872bec60a887d144e210a498c9ab0b1e24c4162403f807e2bea4d2c76704161d7a4c8c2c513d606ac377498d818a0dfa140caf9144a207c468828107a60d8450e83cf15fe14bc2c684b715850a06468836105022be24a3c9a117b124de2c68a7691ff143c2828b0111a2121a47ec1230b8e1532474c31f0a99237e37d859d0ddd22c60a9814f15f627ac2c886129143168437d845a8e07286c38144458bf6248c48d44078e76123a17dc71518ea073213dc27b05f504b6581812d080e1112445c593163a289c5148afa90e30a6c6564267854a1f94133486f944e133c24b4867921211c242fca270ba1011e02380ea86af0c941ab4795862231222c3c31f0b0d1e1e5138cd0870328941c043f387e61c1a3acc27519c51d2e25f84cb161d1b4e2418497099e27da368c42108d1158634283c8837b0c6c2b0419d837a04d40ce46a986c22af458046a392c625fa2cac31b0b29173e3ac807901bd0e76027839d15f516c615a89a48a572a5c16244eb83de13aa1c0cbc3160509b613b89a104d90d162fd852b1235067e05487910d462bea0c4c40f133223f45814187830e067c4ad834503120d140be8a40831316ac57888ad15f6353457c41879472067c4ad897b10be20cc5598189030e151418d85b1070215cc2e78b03141619f450145b19472062446f897b10be20cc45088a311522acc16285b10bf6246a1c0c8330a8a2acc4588af10cf62bec1c08bcf081e23ec58145b192462c020cfc34511be25ec2d8885f12ba06040cf8af9147225ec46f895d017620cc55988a10a8a229445488a30d52103c4cc8949160623f457d8647058a2c0422f85fb12351aa618d8ab311be1aa44a388e9166613aa354c31b1566237c354883312f62acc46f81ef0f222bec32382c51602248c2fd891a8d53) (ReplayFast.packedGroup 6 0xc1434443ad944e133c24c41b9964606e21cac6a109bd0e061cd839486831df45a84327864e2bea197cc9d13ed0c264988b00828f051c2d841a187e20682181c6a10fba1f2c3e342a194862c02094c17b02510a461848d4e85130a8c1f9425986ba1aa211ec381160508d609388fc8453053c214421986be086210dc40f09d5073e390890c837f216446e8a1e837b2664370415f87ca30b20aecac30dc103ee3e780fa82931f14580411b84f231d207dcc57065d033e18287c281970d6c44d40bd9aea1b145db40b18e3a050435386610541000e56a87cd0e3a173c25b80cf15aa1cc455a8b3d0006269c53a405b809e29f2003c11b115e02c446880cb000e016c08d80bd11ae23645148aff15f21f9444f80fb14e6032c02d811b017a2be43f28c3b004e299404680870ebe208c3438c7681f702ac1f280fb00a622b205ec0bd018a11b4411411b91a20f941b0869915f102c646883e506c2046c06580b115f1046e34c8af881630c94191887e80b7032c062830304be0974468836107ca03141e282a30526032c57c811f07a2009c02d88d106c20f9406283c511ae23645398a7114ca0a9414d829f15f20f4408f889f04ba0a4c26788830a42282427f8c6e80b7125c250860503b213fc27d400780b62b0c144815d019629945388a7314de23445e588d911ae0d8400380b102d22be40138491050622bc1d680a5104502c6058814d15fd001e0588aff095e289c2538af9056a05240a68aff02be2c0c40f8593140e25a401381db115e001c3f381bd18ee1a1c4d28767023608d20dec0a51045057e1f2869882932be45a680030292057c0e58562829309e405b88450bd9046e11e863c800f052400340b1837a031202dc361119223445398a7114ca032c0ae828900b62be43f3868309b202343b382dd024e073c13c8aff05a605a405884e5095a129c250813b04522c0c05b8637023e07b426e821b052102c60138169039e2bfc4d284830922125c2fa8b190da604742bf8823097e03042d183e505e622a4058882107d626ec1c8811f182a0f440df81d880b70d8446b88d911a22f2c53880cb02ba0a2416e825905a62be4003c99d160605a40ed8179103e208c0138c4912d212446a3853107ae0f8c2568c07183a13fc503805b0236001c31e42d38d5a0b4a12ccaff037a031210dc4ff04b2086a169c7eb05a50a260658b9915f1057657c88d106c2057416e83e5014a31220aec0cb14e629bc46c88d715860b1c0ae88d11586032c22e828882bb132c57c80b704f205c419182e30682225c0ae85ec89972344647428985120b1c0b88c8f16c20c8c1a0445d8d961adc3cd8af9016e06f42c48afe80bf13f402f40cb81960b74468845d07ba208c0528af888bb02ac57c43978a263372065caf9072e032a1fec59918e10e5e0c188d106c20f940528c4881972b0c1cb80cb04ee07b40018264872f2bec1cb8af115fd0e5e46881cf15f10e3e36b8afa871720b40714379899e13142704371895e2b021b6ca39170908c611883fc8693127c34086f1034a271a19fc6a10d6223ec57d42538d021502102c3cf06220f0a0ffca3917fa0dcc16241f38876034c68941e78fb635220e7c35d1439016e013835d133a14c469784ff15f6016c0b481c5927e158c3a241b5827605a40e286bf094e1d120cac0910ba5064610482110ec9000e0018b0082bb000c580405f8e9627b424b404392e2210a001c00316d22be2001c0430e622ad405d81cb0322109c57c802700be0f741bf862d0c5e1d3c2398a83000612cc6968853167a225c341833f0cb6045c09d897110422fbc51388b70fca2692001c0bb00be0dfc1ee862f0c5a1d3c287847303fe18ac57c81cb0322010c3988ab515fe0fbc0278b0d0cae1f9434286a1134a057419f865b027607b42e9825704a606d44f582c5171a000c595415d809e1a84316862f08e62cf42e38195102205720e3c4cb069106d61298153000a2c541b6415d93d62e3202fcaf9014a072c0c880430e622ad405d831f038e2be4052805f05ba208a02fc31f15f2029419188af104612cc59e8af919f20f441e6835d0396064401380a50086017c086815d03a6193a0aec14d058209540ae8a770369017e57c84b30396064401380a5084e010c3988ab500be074c32741c795fe013c0de873b03e61924316862f11a21d3c0ff82dd0cae1f9434286a1160611cc160850f134a04c440988110ba625c43bf81c6836b2c0c61584fd0a3a1d2c4f6849680bf0f941ae805f0176053416087fd04aa05740468a77160630ac412838f07160de434383950ec60a943f485bf01d621e40da8724839725bc4b18cf915f1064657d80bb03ce0dc40e782d10c5a072c10283dd15f222bc4118cf91512311457b8b0301b2129c0c841cf95f2010c0f38371039e0e5c05d83dd115e0f941ae84b315f605a405280270506312416e82c102ba158c1d6439789662bec3988ab50c9218bc468874f1a5a214c59e8b0315f22a1c54186830272129c1cb8283022e210a0e7cafb02d202ec57f83ef037a0144266862b0c9218b431788d10e9e0cec5818ae115f2143c69a8409094e073c141865d01ee27321b8cafb00861cc455a80bb0c9e074c1b887310d0a1f944d284b31472053444f89b9135226142af82c5109a2864570437195fe0fbc0de86490c5e23443a78b0315c2))))) (q (q (q (ReplayFast.packedGroup 6 0x2bfc2d6815e87072c041c18af902b6014c0af813e87072c0457c8aff070a0e0c0134385809e2bec02d85688707016c40f8aa110be24f40278afb00b6258c40f88d1073a354c42f83a682b72c0440f8af90e3a056c1c181ab0346072c12c80ab16d20f941c243838b2a056c580881f1542072c55a8a3907050e165df887a8707001c4cc89ab1401098e5d88007028e115c160415b9602207c5508af915fe1334027805b15f62ec44b185d7111e056c2078409083e1084131884d0636222a131cbb10e3a207c550853f09d621745a1826282b7207c57f84cd00b6013c57d89630bae2a8442f85d302b60e0c436859707120e1443089051101175e0d581a30bae19cc43945d78ce630cc61b45d3809e2bec02d839d1aa6217c35145938e3a17ec3b885928aab23842aa45958b2a2bec33687cd09c62894580881f15422be4290800708ae203461585de8b2b2c0440f84c519f6289c20a8d57063e165457f899b15f2001c22b85d3101a1ddc25982c08ba7056c0e58a3c8b63179c2d1891f0ea5168e2f388cb0ead115e58085e7111e115a06fc16901bd16665598c0c8aeb016c6054301860215a648288fb081e1f122aac5e3058115064d282c48a471eac740451b9046120a28ccabf117d0de64b08768847328843094231933628e4239823106f108b61168238824b04ac0924517863623da288c31b063913fe66d84d885b32c0446482d887d32c0c40f8caa855b146c1f482ac89fb346c21540579c62015a272cccf19e106960d281a30d9d0cde266833680af132c02b44df958634aa26ec4730e6513560128b02892728541624483881228b2047c999011d0ae60a8815502b22022074c09f01d20ae207cc85101f1120657d82bf02ea296a224cb0308c21122233c9990a8211fa22fc617000e2a02215cd03152a1372124c2490f110e961f28cac87472be40848d0487371af47468e94872715a4583810282db004c007816d19350b6616c8b0086ef2be434780e7071601044bf4329817a3584690431d899a355a17dc31b08cd0b96718848280a3014c02842cf94ba2c0a15cc39316f20e62131c2a50fca098a147c3e519d909863508cb684b70f4c1e1424d9c661a2a120c4a718c9051e57f89a7105e05145808007028d087e55a852283ef2ad469c41498a2213fc6374113809e0c7457d40918122347207cc8151015037e2578cf681b70c6c2618498819b03345bd40d98762316c68b40c78e22341c665408b9a52137a044c2fb1995015e68184dd18a6391a01cc4cf093100ce0b8827504dd00960128be915f5009657c80250d1900c61678316804b0224012831b018a00c41a085d080632be4018829b011607dc0628bc316020c6c56b8089004a0f841e880d301ae18243c58375057e01a424c8491099212f4130872f049a13f410f4031811200942e88af9079a0f44044802501f21a843f588a107a62c0418d80c515ae0f843be825b04be09841df87171176297c09f8499133a05e426784c9097a2b641b9824100020bac18b80690db6087c1968517104201e402983770c62234c02b845f00720e6c15c83a2804b0f8418d840b081a031c06c860915b21c2c012804d065200c406a8af8804b102c20680c716020c6c56b848101b2182456c870b006613e41f08af90112124c264840903c20a1c4278277124e0a3c0718bb301be036c695813f004a044c62382e511a5036606c827715f10366205840d018e0c6c06c834103c21cf206cc1e10536036206dc40b081a031c2b88409081e022418d814915da124c0bc84bd0e1613945878241006604dc5a3842b0a3213541d282c281b3102c20680c70aaa2be406d80d904de166456c455581a62be2240c40b081a031c0fb83e106360dd41e58bc30e1618240698af88653022c14d804d020d07de1f0808b009a239207cc31b099a2472044c0c5094612741f0831b01122f0c14d81f709021df41a0832901f22c0456b899d04822be410fc1e104ee2f3c06986db0e2e34aa0fbc29b109e2be2044caf904ee1cfc5be894907c20c6c240877d06820f4c2aa821f0efa02240fb806f15f1087e56c82eb062e01a45808029104210dc2198ad715f207842ee82770ba6304c10f4555894e2bec1f0831b0efa0efc1a083d302e616b451c87e30c8e168c25288531472289c5be831b062e2c044108ad710fa0e9c45388a5150e2a0c2aa85748b472b640bc8af88aeb15d45884033830a00ca2cdc5d70eb9166657c82771181164e3b286e5176916264118a32808f042c023426b84d6321c2a944499606100c224458188e21f7c31f457f93f21c0c61843b1876233844ee8b550cbd158e12484e88ac327444ed86f08abf22dc4b983ad1749150654580071635014602886e886cb148417883648a7f17a410781cb054114c641083668a4f13c419545138cbe332a275c211044a30a2274cd751995139658782410b0113862238b670885015e13b81e10f9a1e5c58e8056860b0c1467089dd16aa341a26fc0cf1a62277462d8d171a0d03ee3e480fa85fb033c17e44dd9cc631aa26cce6318d901f6731807c891b2e3c24644cb971e393225fcadd0919120e56e8e4c87b336541ec446d9b2a32f21c6c38d1ad911761c68d6e80170e3400540ad815a35b2214c0ad1add0fce056800a816b02d435943f1816a35aa1d8c3b10d110f5e1d887c2860b) (q (ReplayFast.packedGroup 6 0x168c58041a984822c0a0d2c2bd057622f43bc85c10be1066e2708b02825307c409441678c5e08d20b1c4fd0709049655f81aa82270bf467040ed8aca1fe2047ce290ad10216406877680e32bfc4c484e680ab00d458080550e522e8202ac07106ae01544598071010a023c01a805500e203b4042835702d202ac4198125147611a41f28699177e25ec18e8544811f0c7457f408580e201541ab82a7015600d418d8aff01da20cc092882308d202140fe808f1472139a047c3f513122c14069810080e32c0401a80710e522e82038cb0100aa2bec4ce809a80ab2c04047804f15f6207c02a811300b6133418d803500e2037c55080ab07ce2afc2c981630e32070c0b3855b186e2fac49e86650be216cc439858b085e23b42f389670b8e000417d87d082cf0c6c5df86d10639058e089839d084215f2047c03500e22c0404780df956e2eb2047caff160200d4076808f19d205a457f883301562664262841501be161c3c38a390a8a2af40b1822f124617a446683eb0541058e4cd853e811f00d457f8b0115f61f3433685770496138c04782c1085e179c46d8cf882bb0c7c42983c080e300d4038871d16022e840ae831b124a044c1b583690da230f20aec15d15fe33a401a415d806a01c4580871d174203b40558b690fca0f7438e8abf1212146457f815f0b66207c18f815d132e261c4ba8a2f13de066c511896d0365057e55f851910cd057655f851912123442038c03512b6252c569894312a62b344ab807106361334580822f00b6057c18081c280e300d455680ed157e1c7457f883302c611f427382af114a059c0ae81a5081e15ec33e80710bf6079c1a241a5806a2ab40768aff106623540ee816904c6266c5808833157e06fc550881f16ba11141f4893d0b01058e57f8833157e06fc556871d15f61f343368a250aee138c0b1886b0aaa18045b480f513e9057601a847d15fe20cc157815d11aa1054156858519f60ee425084ad15fe20cc55f871d08fa139c18389ef022e1da43b182f9054a0234397419b8e3a0de20b3ca0713aa045a038caff12f6214c038416395fe22a40d2875082bb2afc38e87e70c0621840b186331a9104960fd8124811f1e4c5ae82c080ab0c6c6044035811e015401a84031606103c11e881f160100d60ae8af9011e015420c8afb04aa05f4047840f00aa131420c8af915f609e458084031606207c01a8823010e02dc0f5806e806b2bec1af8375104600d44238c37035e066a0aec08f00aa10543948ad5081e12c4580405583622be4580805501362bec05b81a706ae331202acb0100aa15b41f28055048e2bfc0478af91602009c207815d0e660b1c42a87b90e16153402981a880ab091c57f808f16022a440d88af900aa076c57d827908162df40138729081e2ad43f3848f0e661b843db8acb14721a142d681670dea20f40da82b10cae2fd415a853c80ab2bec2068b7d02fa0a7c1f2825506ae3424411837500aa13ac55d80d50a5a2d2a0aeca9101620572123c17d181506c65808a91011e103c4688246811f023c0d8809b1601098e5138496834f0c8c653408f811e0f94062829f034e1ca457d817d04b20efc19283230eb1023e0d38ad5011e322457d41b195f205f40d88299109d06c61f887b7034e2c0457c80c502fa1c7c2ba8aff0c9229b40d8828104c6072c42a893683632bec253899b0362030421e874487e32c0423381a7834e0a640be884f15f10c9e2948706834f2c0457c829f034e23ac19183250915069e06285d715f20f9439480b1009e2bfc3e685d30bba1edc3dc85df034e0c7c15a898d0e32179c2f0832715bd069e2cb85d715f22c0c0628a6d0ada39e40278aff0d4a38f46ba86c5194a033c1f987d31c5205f42ef8d15060a10a44df87d90fde159477d8eb70ba61ca40d38f0b053e011c5258f291ea63a3464a83f11afa10fc1068e990ff60f5413b872b17ce2cfc0f481eb1736208c7578849132a33222efcb03018a2be414f817d19fe0d5c3ac45dd8162137c69582c706fe0c8c66245d782fa2c0c57d84a7018a266c5198cff064a2bec64087588ba7212c57c45978e522f4c57c884a8b2b1294513847a84ab0f941ab8c60838f2444551405f81560f94580810d054e33e41ae83dd004e071c1e880d311860c8c0fe825500bd08367148aff1c7a1a94106456d8162123c0278aff0e5a323223dc963116d11e664a866e851f28842d7408981121ea20d3c3e50156304478c8f1b1682188c23c847b008e1dc414782a5034d15a6718870e83872c0c40f8aa1186e070c49e856c8a5b0f942538169036206bc2b9849712520c9438541c78a5a071a29fcb0315422274426861e82b71c5438d815a8a7b18d457f44eb87ca2eba1c2ce3d15fe346c1c2428f81560a3a0b3cafb058e059c01a898f1585123e46c872686a338cc723835088af362c3bf8d888043008c01080cc883f053c0a88bf8880f055c0ac8bf88713006400d80cc870b1a9468143838082286a19bc4c50806266a047cab5011d070e2478c370ae6103c3a1415b97f60732076caf902b603b405588af07b903b6076838302b62be4076816903860cda1c1cafb009e2c0219bc407083e33520d5c5190c8603d2076cb0115fe2be43c985ab0a7a03b422b82c0834706ac0d1887282bf0c2c19b40df898a105406f415b82b62be402983831762) (ReplayFast.packedGroup 6 0xf540bf403582fa00d4520424183fa090216bcb0111a2198c2e382d6846b32d41cd8234848f3c2c2b785d5048d061e0c384728aab1fcc55541db875e08f4785846503b5135e52f84d68aa301a421d44d78b06135a123c95f048d090668f82408a83282c34e453d84ea05c45b044e99d423a8c30c892f0d3624e44998a310e01101e207849884830fdc0bfcc43048205fa044c8d911ae0532010c021080e14b404444298f262ea2123c801048d0a8611e82a0848f07745cd853d078d076e123817f89fa076c0bf42a18a820a847858465085112263fa8488875f32bc40281dd09d20eba2a2c4fd03850a8612382a08a8332bc40281dd078e13a60e184fd0a0a13a44e2453d8a7a070a150c1dd09fa0a8229fc7891a96092228fc6850a3d14f662184fc89d3176477d400b871a002a236c45d00150926272824909d211b2296c021071231e228fc771122220a42bf44e1849a148a03ec4e115e601f228cc709126a2fc2047ce3d011d144e2328f0b13890ff635284fe87971a94660433189ca0cda0e3c1a107fa38cc198414f829e071a039c35f03d601ca157c127079506c60978145055d05ae00b816b03611416791865083b73c840ed44fd9e421942265ce330995077679481dc845f31ec117407d80fa08ba275c565045d138e63d87f689c301f43fc44d9999e1aaa269c7ab09b113363d58e82898b336c74144c1881e1242258cad5077d0f7e5ca8af8836f0a940db83de895b2be44b88a85101e289c41d437991220de211cc23915f5010e0218af8893f2d9457c41159ac204541898ba281b3325c377407180e20362249caff045225ca247c3e7018a190a234c46914e9122e26184031aad11a65e88a7a88bf2c0454586cc80530bc4014443d87c2314210fc473043d071e0ab8723038d10be4ab894b111110ae3918ab513f627c20e3c6850fe6071a214c5d916051086322851e883312f424e8498880334f44e086dd02390fd63bf89c282b70c4c0ad430d9ac22f1c18643f39a2a2bec71487ad050a356438a89fe816b358468a8d75016a2bec6a68674870b1a7c36c8384826304c40f4874c87e30c7c42983be82b726d40ad43e99d2a0e2466043e39cf209521efc0530de50f764f586ec8797050439a8514873b2b6439d8572872b1fcc34284f30b42047210fc21f05810e1635081730aa50a562a8829513f10df6581840915f606a457080f7094e04e428281ed02e209d455c43798b5e224c3f089e686df01242db421f9062087a11cc53704722c421b5cd03085600841c48c790f1106960d283de86d30a94028430d9a520c321a8cb0108ae2f1458b43459372150219bc43f0ac60f62193c5bf1a1d0c7651c8c58861b2bec68a87110a25023e0478e80860f39e41c243019472127c64642fd8b4a1a141b682fb02e61c1217dca390d0a13ca0d7c3e3035d0be6504849881930614064855285ef19ec1b742f593322baa15ec53706f50aee3028a09092d0ac639b8501055f20bc23982ad9472087a153c685147216b43f984f284fb35145d24231956e28e4419868508e6280a116c5a50c3503661eb80d8839f26640d941b59cf208320d9ca910e462ad422f417f83860f1a0bdc3e51821023e1a8808e80ab231402a412597f20a1206fcca90495015655f805480bf02a4269405b879e0c341e54055906625ec222403580be2c0402a8b03006a2bfc02d8300806b00d402f8b0101bd044e73c8cc081bf2d744628a91030e1d3a061ce95083e3302038c305151e044a02fc055160600d402f8b010bfe030c57d8337094e1ca455988c915222fcc2ba884913362bfc18f84cf106616a403885f9046231a2061c0351602013c57f805f0bfe030c02a8b030e521cb4239899d0b31017e05580df00be030c02a8b0306be069c389860e81bf00d41be805f81be017c01a8ab316022eb405583e50e2d037e061805516060c941918c1a80bf0d7402a8b030156030c1ed83e500be308a061c0350156030c58080df07ba0c941918cc4818702ac01a8abf0e3a0154581817b18162bfc4198b01024a15cc26784c511922a445688acb17e6218c4248d47094e06cc2598afb02fe1f3405880c309f209f40d5896f08e20ad44cf82d883672bec3e6871d0cce22fc11687a3071d049601a8b0100aa2c0c0bd8c0b15fe20cc0558abf0e3a0c7c0928afb11922a443f28bf302be28e44cd875507ea06ca092c31f16020154581817b18162bfc0558035157e1c743e68a9115a22b2c25980b102fe0f940da81510cce22fc09285b10f4a014c3dd41b586222324548827d0e3a2afc5f980b115fe12cc18f8471039e25d4485891703560b042c68879144221bc4b081b5132e2c443bd859f0925073e57f8471063e20cc51c875482ff1ecc0e7889682f702ac0bf817b18e605a457d8b01009e00d457f817b02fe02ac18f831110460b444648a91016212cc13e82c10b1a0f941ba81b9172e16ac1ca42a183860f1a14cc80504821194785423d9dfe08f2131ce3d15fe1a943f742558b863ab417a424b9d561002123cadb1005090659f8802847b2cfc78942359d363ac2117ce990ff507f674c8eb083f70fcc3e941f18f921f4a0f3c3f30f9d002e00587ce83bb3d4c33841db9ea60bda0e1cf530ab106fe03c83a083730f4c4a183c4836b0aec0f341b3837200d20d8c00f19bd06be26083268357))) (q (ReplayFast.packedGroup 6 0x26e0228b01063600d42a1814f01362ec45c4802706c5026e01a814f008a2c04548831b0a862ad439187f307c21a1405b89f314f22c0c207809b006a053c0228b010636150c05b818503060d0421e83cf06c5026e11584f30e3216842d382c5084611ca042cb01152200d457d84b70d0a011418d80b70e320b641a38a2b14420eb429c856d130a087c3fa86910355019602283e70636130c05b848b0ae6100c0b98b6d068e0b6438c8b00808b01941f2806302e202142538a51008a1dbc34280b704f2099c3918ab513e2324c34b887103ea2c040af85da810b011415c4065806a2bfc153806302e202dc13c8267008a28e42d682f716fe0ae2022c0bd00c605c402284a714a21a1405b827904ce2bfc3918ab5010a0f9404d831f064a07d45558509134a18ec046888900ca0d7420483eb092e2c04003856f018220840748c1515ca114c56f4065806a1c8c05b806304f205c402284a714a2026c19281f5063e02f455a82670d0a2694444842115561dd404283e515fe28e40968b01039e0194548806302e200d405b827904ce1c8c555876d156a1a144d28aff147213cc21384b70ade1a842d58ac312d607fc47a85bc80cb057c4c288ad0de22f7c28f805303aa001444682c30af204d40328160839f011404d806302e2129c52883251379057e3db86ad0d5e137a096c7230a12023457f8aab0c762ad42538a390d0a100c24b845908aa112c1c88b0106c209641ba8a91025a29e441089e9139e08a42cd8bde81372ad43918063008a129c0b880b709061304580837f1715021655a872300c605c402284a714a22bfc51c8685016e09e4133883309a212442fa8325045207d43b58aab0a12269425c815f187e1db4413823108e625d44c38915141e1a542dd8b2f14f22b2c171404595fe00d4581808519d228e4342806302e202dc13c82670e462ad4546899903ee096417983e5070202f41f88b010136207c0e781b9008a2d6c238822d133e1ae45a540bd80c605c45ea8b69098d02160318cef1606266401a8aff14721a140b880b704f2099c3918ab5151a09641f283f1160202f4042809b103e073c0d38325037207d43b389a50c7606b435c8a27158e2d2c09d822d0a95021658180bd016e02141e140d79602258c4688807076e26ac1ef855c810b2c0c580806319de05c457f80b715360dfc5138084817b018c6778b01103e05c413c8aff016e214c2f7896311a217a414b8471144e21ec54d83b707bd018e57f80b7006a2bec0318685054e0d745b483e507e202f43f286a104c20bec1b6805310e22c040e5897302ae2f7a05ec0630fe22bfc0318b6906ba02dc1f283f102e62c040e58b01006a1a1457d836d147202dc3918ab5000e158c4b9864703f20dcc07a80530c8502c6495853680c72bec57f80350e46018c3f286a101622ad43428a39054e0bec4c2853b06f6014c37e83e510e22c0432b8bdf01122a4425984270ee623d40a68b110bce1f5a043cbdd1975018e39180351a5234541998afb0e2230d42368e3d15fe1b1405b8da1017a300c1fd8263156a1a141538ca514960fa468d81fd1d6e018c0fe80b7030a060c1f2877d034e31240438cd080c70c1c5368e29160239e435289df050201f46608efb0ad20f5403180b7034e15c45e18b4901ae0c9430540639aea166457d8b0105023bec73c8d291a2a2bfc1538ca51b421c4435e8cb517360a8403187bf16e6325435a45999d1a3a542c08b9b0542018c17e85d483fb2bec3428ab50e4602dc0fe8599160231542b4842e8b332bec0fe8685156a1c8c05b877104ee2ac2263c3111072131c69f41fd95fe00d42448a390d0a2ad4391817306da14e45808a9111a2315423b8ac91286255c2b1859712e61a745088a1703f9165e1e783110b15158e5808a91156a1c8c3b8868d13662dc21f4cda10f120fa42b1455f92c6214c2af40bd866630d405e42b586222e72042c82d1602207c54888db074e179c42a8085056900c60c282d10bce2b6438580308b270fdc3df87bd1a3205fa1a0c31b0681162e3be883e8b0f16040a8806687d31a346ba43df80f20f7a1cdce791a062c0403e8cc10aea0e6c35e882a86cb303c0528ad8869f013401b40c795f6345406341fd93962ef201ec10b0079019e7468e791602257c0fe83e9199100f601e834f00cd02f622e868d01790bb61b282ec8b0b014c44645819cf2015c4ef80c39cf22c044af81fd018617521a3cafb0b221bec49d834689ef13dc581457f9a0e0922015cb03094e04e401589ae868f0d1c57d441b920a24f442f840f08350d2e5808963118e207c550834b13461dda2bec1ef0f621e422bbc099018115b637d88df0b3a325a27bc88f05ad0d1e2c8834686972c04447878312c6207c68542ff89860bc417f41f9853607e427b8cf502e60d2a02ac97b10a6258c02a8833147233cc4b9436395220d8c4d3857b0aee289c2b6457b92c6216440983a68aef0d8c3f988591022228416241ad88e218fc43c85a503590da6446836915d10a5e14b81988a731f8429c45759d1a13fc117839b173607f473c8cc28adf00d434280a904ce0bec45f89a50b4a25ca2b6c1730ba115a63b78277156115962ca870513490d8e1b18d408ac7022c6948afb1a2a1c446838cba8ab7188c2b78ae9111a1bec1528b6e8ab300d469487111b4235d464a86b48737) (q (ReplayFast.packedGroup 6 0x5745818b01179a02a459c857d13e505762058a328293003400a8a4c81af2c04512857a804333040108044806b071457d403395f22c0401a8b030066289440f8a8b000e052406b859110d226ac55240d783322da41ae80c5029200d4581881f01ae00cc512884b03b207b413b815d15fe0f9c0f287190df6068c09a845a83cb2a2c40f83e7124a1c644a084ef0bdd05760ae882d0a5d06660aa803516062a2c0198a2502b205442954149800e00d45818a8b16d2035c0198a2506ba09dc0628149133206620a4c81f144a087c1e040d796d200d45818033144a212c0ec835d03da031418f832506360c8c57f80d717ee27f405283650c0e1cc418e852109f62c04287881f000e072c1d340d783ca2ca2019c84b006a2c0c0f680c515f62fa40198b99054a035c0a4831b15fe28e4580873118b21edc233414995f600d458183e517320d7434c8b010c91035e1ae8afb01ae07b40a48171018a09c420a803305460f6c30282bb0a060f4413d40d784620c6c57f831f000607b40628033054a2fa45cc8b69006a2c0c13b8195156a1cc460f812b18ba2c0410e881f045a035a118c41503da031401982a302e209c41ae83e5072e238c25d84a1093507660b986a10fe1051e4b9815311e20b1451383ad04f900d61ae81ed018a102414389b7006a12ac149814706362c9c1e6841903b1051e01a8b9915f603144258bf715fe051c11885010b560bea118c99d109600d45cc8afb0fe205cc0628bf715fe27f40c18409156a2da40528195168a2c042af80938d0a269201ac35d000607b4204899d0e622ad4062884b17ee26dc5b483e50a421a144d280930006212c1ae81ed081226dc586899d156a1cc432b83970a3a0f940628bf7050e09dc492831b067e2c9c56a8b01079a119c20c837d03b22b8c149824f020e00d4032409395fe0fc4049822d08e222241f5823106fa0e0c52c40938d0a000c0498b0115f6072c350826106da25ca118ca390d4225c42a481fe845b19e43bf87668453098423d421f966e104c351407f960601fc09b819a83fb03545ac41fb956a2e1a02ec05d005507e621d8049072507de26182de8113060c0f4808917b106f65458ac3174d02563988ab511a22b5423440899602266439980a91516060c0f482dd04ee2b543d8826f053e06f412c8089012907d651288a11549020e0018af880d701ac04141e793422c2c15f41d5860a34a4388857e805f2bfc1f7802f15d20b0a0ccc3d303322c020d7c2a3035d020e0418212839f2b5441a41b388ae26d462f84710b221bec2e541ad88ae26d44b9415b9ac210fc0ad833683570c8c17741a998fe25c20cccb03103e241a0cac32506462684411837500ea2d3a0c9c4270d420af20b0cd61019e02b40458d211a522bec68a87111a0e0cc20afc03f061d03861d8890f1ac2000a01dc1fb03ce1b146b080ac805b0a0c191803b083a03844118175005a33320a7c92b125a2fc2071c0770212038a09ac2a50fca09a203fc07f032903de57080f7035104b6152829b155503d627e85130a0903a616686e2818f058c6298d02818334a406340bd923e1d7204dc4e9199228dc4c2408783ba15141e3408593be3a342c3406585262bba022ccc709c2328c660403580a62cc2018c9a50359000e0228b01000605c40188035184a2c0c550881f083500d6001804516020c6c3918ab50312150c5c54031800605c40228b0107c20c6c05b8723156a06242a18a91036629e41ae8bb1171230942588b0306960d3442f400395f6000c2a08b030cce1a7437b876f008a2c04342831b016e1c8c55a8543152209dc5f980310d4205cc5584031806a08ac1d6818503061b5421e858d0062030201acafb000602f455a8723008a00d45af8647054a014c631848f01e9000e57d80450636021c64780030fe200d40228b01010e2da40e5831b0a862bec64780030ac6009c27b835d096e2a443428173030a060c01888650136021c0228b0116d2009c18d8c8f15f613dc1f080650109026e04d831b189e2eac176409b81360eb407482c5132215b4481897081d32c04548881904e603a40cc409b868e3262043cafb008a2c04548831b0a862ad439183e1006a1a1405b89f3160604b41158719004a021c3f2864f02be109c47a8657134a1bc44c2877313d614dc49582da810f011457d809b16020c6c2a18723156a27cc581812d016e0f845488a7910721c6471480351a5234541998c5b08ba1c446528d0709b211b43628087087e0fec25f854f1e1608ac77d8e790d0a0fa42b182e500ae2fe42ad81351d1a13ac0a780451cf22ad43918b0115220c6c2a18a79025a20e471480351a522bec68a833318b61174388809b194a341c26c86c5010e10fc1f4805708da0fec25f81351d1a13ac4f98b0304561a1405b83e10e32158c2ad8bf9004a153c785840f0ba23bec52585650ab238fc27082850b02164a0a7ceb70aea0f544ef824705fa38fa09ac04506362c042a18723156a27cc581812d0d0a2bec05b83e1152229e4012854f134e103c1c28084825b2ad4391804516022a4418d854314f2103c4f98b0314f62bec1f080350d0a02dc0b9818503060d042cb877d087a0f4c258895712b600c42b184730abe1d0444a82c500a620644bb8273032606641d680e98556151a060c9d313922f8419740bd8a822c0c02280250855) (ReplayFast.packedGroup 6 0x2ad405b8c8b15ce0a940218bc70d0a020c57c817100662ad405b8c8b13e62c02041cb03094e29441158a930982109408e82fd15fd010e4688b00805b00b44688b00805b009c57c817117b207a40f5882300662f9455a80b719162b9c1528cef1536289c2538b0308d2250c4ab8199128e0b1c58085ef08be231c40f8a8b044234344d681c91019009e0198b01004e02545814027894e00cc021802715aa2ad45c3802c80872344580402995fe130c014402d898205c2013c0271532193a013c731004e2a643f2831b15fe28e401682d110460c8c0ba81df028a048c0a08a990d0a1f9418d8aff06220c7c56a8aab1a5a2ad401982f5090e194c28782b7081e34cc4108b01156a258c5438042805b00b455581b1156a082c0a6889f13520d22021c117095900b618d8aff077a0edc1dd831f004e2be454c87e515aa2ad43988043160a17ec48c853308e219e41308767005a0a0c071823706f6227c07c8082808700cc02180951601010e02188d11601010e57c8731156a2b5404683bb077229ec287804281072c0c1d48bc880872c0c2018323064a26840ca80431606100c1918325134206544d7844d18ed010e4d78c77089e0e42013cb010e622ad456a88d1004e11a458181fb081e010c4cd813f15f9010e1f28af90156234456a802703f6103c3988ab514f6143c2348b03094e020c09c8441104205a41418b6b135e02cc0bd82c3108234040ce8091148e013c15789a700f2034457f8b3d0ffa258c4298bc1011a010c44383a102ce1372013c10515f20a0c0528af9004e04fc2888afe814b2da405286070396354c3248b0301ee04e428b8ce300862bfc45581c1015605ec5818169058604a428d410586ae2be2059cb03094e04e463e89ae815f01d410c407395fe1a9471e8e291d1a30bc0da822e800f2be405b800706fd017657c80b706fd001e57c800700ba098c581405d95f201740c1819480bb2344192832315f2251c1b08a1d15fe236446b805d113e01be1928323134209dc05b826f128e28e41528ab50e621a1414f829b034501760ac815315f20d844688a1d15fe1e540ab831f016e017450e8aff0f2a228c40c815702a6056405b83e5078a25bc60a897314b1017657d897307d6222201fc05d15f21c4457d803300de2fc45338b0100e600fc5348a55020a02bc41180890166103458140af95f202bc01f836107ca1a62082c13b027210c201fc71115f601bc53380af00e62c040b88bf115f202dc69d803f0276063409c812b1606208c5458b6309f225bc138403f8e222bec0378a6700ba2be405b857d02e201dc13b8003020a099c01f850f0426095c555403f815e00cc57c80030e222bec0378a67156a01cc5f8803f1602206402e80b70afa05c44c989c114f2103c05988230b1213e46a38b0312de17243c786df1346091c277838702ee0fe2059c71115f605c457c8277016e0174001806f14ce04141338ab50afa01dc0f4816b043a1a1c12b876680df1c4457d8be900ba1c4457d817115f201bc67387a7016e15f455a8685134901be0f581e91046078402e8af9016e1c4457d857d02e202cc581806f0a1e2c0440f811881670b9c0e6871115f62be4580817114b6129c05981e103d207ac4d088230e160b2c64840b395f21c4457d817100ba02dc2be8ce70f4e02cc3888be915f502ce55a8685134901be173806f16061c4457d8af904ee000c0b88a5b0056102c38589a1124101be580881f0166055c0198af9016e1c4457d805d02e215f4044811b00ba2be405b871115f615f40b88b01138209dc0018d3b10460c9419181eb00ea05243ac8215042e1e9c5658ad103160fd40a7858f14c20d84037808d04461d9208dcbe902332c040578af9016e09dc55a8267032213e44b7861d041e262a059ca8b160102be02e8ad5160202bc3888afb02e202cc57c8a5b094e1c2c2488497016e046c2bb8a92815f00cc581899916062a2c57c80b700ba1c4457d8af90afa2ad423b403f95f209dc057803f16061c4425a403f95f22f54057805d15aa00fc0078017128d00fe02e8af917aa2b5405780b3061e0464057805d15f22f5456a80b30e222bec01f84af0afa046c51f819906e22a745b182a5099e2ad4342840118b102ce57c8013029102be0b88b56807f2bec0b88af9095e00fc02e80af0166057c0cc411995f2073c02ecaf900661c4457d817100ba02a4645405d8e222bec08f811902ba05c40018bd915f62c0c09c817104ea07ec10f840f0a1e017208fc119106e2c0208ccab50e222bec0b8827502ba2c0446880b704de0a941b0811f03122bfc0e88d3d1a76075c4c98617081e0464580861713310466581813914b2129c14385f5023211c4173802b0a160a7434289a482332c0c253840f023e0f941e2896f092e305409088210231098e044819482bb1c4458081e903d60574411898c82bb07b455a8231081e07ac0f481ef15f6098c53d8b030272129c2408bef013205720c4c71115f62c0413981ed04620622139c0330e222bec139817117b206240fd427396020c6c2a14271960620743a38780829f053c28c426383da07bc55a8468848f0aac14683b4846307bc55a8616845b03545f641e5956a079210fc731156a29ea02fc27700bd07962808a7a83b3289423d41c582e61a8413240219ac200820d1c9850689066657c8ad5156a)))) (q (q (ReplayFast.packedGroup 6 0x1ee3d7895080df2b5403d83d30f6e1e9c57c80b7003a2bfc51c8acb15a200cc27c8323064a2eec4b58263051606546628b030efa10340378131114620a43438539193e064a03dc01d15fe02ec3db87a70f3a2ee400380df00f6024c062801d15fe1ee4578815902ae228c41483e5013a2bfc51c8b9115f20fc41af88990296171204ecaf902fa031400e8aff14722b5444c82050c9e124c046831f12ca06ec2b9409395f222643278aab04160b144f58233071e33fc1ab8cc480f7007457f800701be28e456a87b70f4e2b2c5688af906e602dc03d8157103220a41f282050926024c2d6845b09ce25e454f853681272b543db87a7016e0c7c1e183f1000a2ee4058407b8f4e007457f8a390f6e0dcc5dc87b915e2001c25982c5013a0f9400387a7003a2bfc51c87b706e60b1456a8af9016e1ee45788bb900f6038c3d3801d15fe28e43db8373058a2b5457c80b71772293c0d3835f1652024a071c3bf161a069c192806f19a22b6205dca390b4a0f22058c27700062c340d3835f16522aac456805307262cd408580d304ba313436d409d85a617ca03dcb1f13620c04555812d00a60e9200ecad50f6e1e9c062804f06362b5c57c809d00960f9c6338c39003a0f4c058815102aa056403d80de81632b5457c831b009e30e41e98c67018a2b5c3db87a7177202ec37d80df0162293c529831b0efa00942a7822b110502c656a80c506362b5c57c8c3907a602ec37d80df07ce2b2c56880b10f4e2ee44d88025155502c61628819184e0c24058407b83fe01ea06fcb0313322a2c51288c70f3e14aa05dc04f0636031456b87b70f4e2ee401980df15aa0c6c63387b70f4e02ea06fcb0313e6207c2b08b2081771df41158bfe813b013c05d8af880f7031417483730dee19ec267822b08b62e340c1825f00a602741ce80a100f502ee56a831b018a0b1c21e818303ee13e41e987b70f4e1e745dc803314da0224581858d004a10340b6822b1a8e22c455a868501570a541a2404b809e00cc02580250b062ad439884dd08e62be456a8a1d0efa0c6c2a7822b0729012e06287eb0d42013c4508b0304a62b0c57c80ab15aa28745bb831b0e32012a055cb03133200cc5458567154e2abc062804f063619dc40b8b21109a28144ed89d10a7611ac05540b9809e1a8452f85a70c4e22544748af916060f840c786990efa08aa055cb0107c20f0c56b882d1355007600e801b015607e2059ca2509da020e5128082814b1f9426d822881071644297402b95f22bec141802a80c706fc36d404b918e07d2023c1cf178e011c2338b00808f2264059803316062ad4021802715f602ac0e78bc7053e1cc413b817d17ce07a40f581951602234430b8a7b043610b44298a27094a26545e08963008e073c0218bc11302258c5438a83004e2bec5e3804f0e620a7c55a835b06ea34dc5f6804b022201043f6887510ee023447988f9110e045c2df88850c4219f43cc4047907e011c03185e1014a00040418cd68167073c4c180431a4e2c02052c22d1a6d020e2a6858d110e21da031c5951091011e055817b07ca0ba402380d5087601a45f640478ffa02344d682a5008e34dc03482c28087010c398804303de2f6404180bb008607bc13b8269054a065c5ec818502e6018c4a2802715f6060417d832d15fe0c6c3be80af0b2e2b64385864b075a14c2041c50100022b6403a821880c7009c57d80430406018c39881ef17b2060c3be81951135018e1e782d680872ad44ad808312aa29d4031804316060f3c20782b50622162a041cb690085018e021895512b62da4234404392aa256c0198a75008609dc0be80b88087256c4aa803308d23bec5818a7512b22514013804300c62c0473c808312b6255453a862d0c5e11ca041c0830c4a18a423940839b4238f457f86a51c522bec68a833318b634a4236845d1ac234843ec87ef0106277c32f871109ca056c1068c2f00fa330411a83f701763294525868d1aea0bf464a80a5035a076c1ff85c307c62bcc12540a5994a358457f86a51c7a38a464a85b916e61efc68f8d1906a2170a04ac7bf0809020e57d87111a5234540418da10c56329464a8a4b0341010e01380031ac2010c6d080831cf22c04714802715f634541998c5b1a5211b422e80031ac234843ec80431b42300c25f831b0e22256c4aa803308d23bec5818a75081e29ec4ac894505ca015c4d489a7192a292465285b914961a3412684e11aea01f411a83f7012a009c68a895b1c5234a457d8711000635844d38c951352292465285b9149635d434283e716022a1c5418e79081e25544ac894d01761af41c280a516021af41f38e7906361064714802715f636246c584570a5a195418989b5049e01544678e3f050a1efc68f817f1e162d4c0d7877d11c502961cf87bf1a3e076c12580a50712107c326817f1e1627a44f1844506d21e32052c5c31c7e061c4198a390912074c29c8527123502567468e95012a115c29689b506a2051c68f8e3f01be076a04ac68516022a1c5418e7915f61c44694840f1c5234541cf87bd1a32076c1258ea11d46275c49c832b0c461e340bf82551e1638fc26189e3091213c4522853881072bec3888d150666316c694865f049100864ef80208087256c4aa803314ea18b43178472805b042c5894027805a009c57c817117b207a40f5882317ca) (q (ReplayFast.packedGroup 6 0x2bfc325858d00a625f448b82eb10420d0c5b881a510f500664d080af00b9002673c814301ee2c044b183e515f22ad40a1812b02be2c0c02b88210262103c00483e515f2208401d850f003200ac581800304ee01dc085804b0046301409b84a3093a09445718d430a520a2203bcaf90a1e006401580a904ee0e2c1b384a902a22bfc261831b09310026342850f024e048c2e3809f00122be42c680a9024e048c2e3827705ce01dc0848c1115d222341c582a5025a014c0db897106ce1ba411f82b70d8e1b0c4f58a2b01590026163800304ee25c41b382b3095228ac075810f021a042c02582e9093e04dc4d08447013211d4048846f19722c04203803900f2034c4fc863102ea09fc571874b1322002429c86e681d72be40a18ab502be04c4207812b0a1e049c09185c71606015c04f858d015203ac5158685156a0a9414f812d0a12269415b808d01fa014c0db86e90df21b1c36180ad13d503ae07580530086225207bc17b156a057c098840f0256143c0bf8afb058e026c061caf900860c5c5788afe81372be455a812b0a1e057c58189a1013601d402e409b95f2268413b8219013502b651b88b50471027e57c80a91606000c13b8afb005604e408480810f820f94096810080af2be40978123024e169c1d9813d00822962025caf902f602a458182c704ee054421d809f059603bc4d0826880772be4287801900562c0c09381230b8e0b1c03a8b0112c625c41b384a902a22bfc06184c3009212642308c2080332be4714817b1b4235d465280cf007614940018d61015a02a45258e8d024e048c2e38efb160609dc01f8019003e0b9c4eb831300ee04245db838b180612fc2e683e518222ba44468d2901160a94029890f0f12325402b8115009625c45068c4e809703dc2708afb1a2e2c041fb80df073e012a0bfcb0302722c920a8caf900862bc2015cafb02e200aa0a1c8d11601030e57f83ef082e130c17889d906760cf439d8ad91342050c1a9406780ce0544061417b804e2bec580802482ef131473c809482eb2be4286827a82df0f2c26580c701b901f627f807c809700cc0254089806602220b6c033037905ae01981e482d300cc1cd40938066024a0b3c03304810596019817e82bf00cc234415d80660aba0adc03309b9055e019835882ab00cc3864153806633620a7c03314fd053601987d4829700cc28a4149806627ca0a0c0330c1904fe0198616827700cc53c4131806629d2095c03314f504a60f781e10ebd048604c84f480fb01f4580411f88f22be208ec3190331046e62d83330a7a345208ccc2f1ac21394124836b0109029e0538b82822f0bfc57f40dd846a2c0204ecd75016a0272010cd61121e14fc010409d9c523584142852d013902e668a83b115f6197c05c86c50f121c4465d40b99ac202e204fc09f01ba234a030c06115f503d66ba8d2906522edc4f28c34809f3bec581823d053203d402741139ac20924010410580820e8a07ccc95016903de7468c8512bd030e74680c281db008c00d875f0ec207bc2f540e389d62bcc07640df804e3ada05ccd1515f60ec432f80b8818b1a1465f40bf929e00fc66540bb95f605c425a40b9921e14fa058c013029102ae0f68230809f013c01981dc814b258c12d409d87e62dca04dc00303cd024e468842880ff01fc57c406584ee0192047c35b0355021e13b816e808b0114047407b81e63292038c0031ac20f5c056406f808602fa030cd1503a9013e02783c680bb2b645ec400380062be2027c1c30065012e3df8061046a347c1d7823d1e160a642328086804b02ec01e804b004a2bfa025c06f0096011c3158244808f00f40f0804b013a02ec0628af9000601bc14d802515fe01ec1f288ff10ae090c21d884f01261df42058068807b012c57c803d009e011c57f403d80963254327808d0e6201bc0198733134e027405d805d055e2cf4058821f150e2a0c2078ab515f200f42838071079e162c15a40719d1a2be40018d61194a033c0568a4b00e234846ba803b121e05941ec83fb1a521f9434289a50b9e0c0c350847f1df61ccc20780c5007e38a4052896307ca12fc57f8e3f005a30bc04d80ab146e278c4e4803908223c2c78d84a709c634540d089df09fe09040898e9481572bfc4c286f1068a014436086c313b20a5201ec64f011a012c34287e50d4202c403780330e66269c04e80bb00ba0abc59e840f0e6223fc23f8ab515f213740a68aff01561a143f286a1018a000c13b84a5170200e44c286f1068a014437f800507ce00f2055c9630e8216340b383ef00a62cd412f854f0456351c055403d807a0b0c59a825d00fd02c60378033013a0174157873109ae012e0628af9009605e40d38b288097012c57f873101760274037803315f202c42c1872d09b902c6327808d018a13e41f286990efa15cc5ba83e5156a1f9434289a50d4203140ff80050161012e350806f013a02ec02e8731163a037c0628af90006013c27c8025143a0f84327877d156a1f94342808d0456261419683450096014c0028393166a09740f9404b8172012a03dc4b300f5037e0378466817701bc2338b02813b031418f806f00662be413b831b06460c441928aff1342331425986a100f6027457f84b3024e048c0a6409d8126193c55a868509ba074c09a82610b9e0dec26d89a50d822782049c1791651) (ReplayFast.packedGroup 6 0x14c57f89710053223451a400b802201ec0c1808115f22c040038963008600a44ae885b00c22be4054801116062ad4580813f081e05ec52580a1016a01ec0b980670636001c0958a83150e010c037804903060dd40398e8d12c600a44ae885b00063584694800b1c520e3468a833318b60ca43ec8da1180612fc73c8d75121e38fc617836b01c60f9c77d803f194a0304683807d0226046437d86f71d2a0fdc2ea89ff1a3e013c125850902961ef404682d1050a00b407583ec81032be405483e5034e0dd40408c4913422cb2040ccb115f10186003806080e72be415287f3158a0b84175802e80932be45258b010022028405a806706360f9c0bd8ab5027e103c58180a900e60a943f98ac506b60b8421d856b0202012404082c280e72be40038b0112c6010c014895d10b61a1425c815680532be45808011014202d4525806706362ad409f840f160601cc6258af900222c040508b03016a2ad4003812b15062a1c09f840f00f605cc5258067063601cc0018d611a52002c714838d1a2a0ccc62d83290fb205ec6d08c03097e39e46ba890f008601bc71f8c2f06d6038c1f38efb007e3a342108ca50182341c08981191d2a0fdc03e86fb0dee17544ff8d1f009e092c3de82850f520c4c4da8c5f119e00a4785816680fb01ec0b9807d15f22c0400880a1016a05ec525807b02e6019c55a800702562a0c543804300de0f9c267845b00a60cec04d407d8d0a1bc2039caf907ce05ec05482a50fe62b141ad82e1087615ac080804901020b0a037cd2706f2224444986fd01b1019e57c80031ac234a40058e29071a34541998c5b06521f640bd8da1180612fc0218d75121e3bec01f8aff1c7a01bc3528d27048a197c03e8c2f1d1a01cc65280bf01f2277c2698b7300ce13140bb83f71d2a013c64a83e280f72be45818011017205ec4a38a5115f22c046948011014202d468a8d75000635841998c5b121e02e40bd80ad071a0ca46d08c030162004c41180a90aa60a4c0058e290fb212fc0648e3f160612744a3835b15fe0f9c47186551cf230bc1b580eb156a04fc207828704ee0eac18b8437019a021430a807b19d60b0a042ce2902f636846ba80031ac234541998c5b121e1e244ef8cc11a52002c1c683290fb2300c25f80e31df63a3404283f71d2a347c027824b0f7a0a1418687a8819b2be40018277071233ac06640c995f22c0c24e817b1b42010c00182871df638a45258d61007e35d403786a51a4e091432f8e8d00fa329466580bf07561ea41728e79049a148c0b784e31d2a347c1fb804f04961ef464a839e81732be405481a71602004457c80a1004a251a05acaf91602004405080a9004e05c405a802517c502d657c80a9034d028657c80a9000e000c13b8ab515f605c4600826701422be4054827715f605c41338c01004e001c55a83e5034e26845f180af0f6e0afc0448aa918ee2c0c34384a716fe326c4d2849715fe133c1bd866b0dd216142bc40a182be04ac09f8b030a1e103c09c802b0f822aaa028c08d0d0a0cb402886410205027657c817b15f62a4c0b884a70332102c090407d9b12362c22b89b50d761e1423d8a2b051d01ee57c810b01522bfc1f78049005a15ac046850880c3160c0a54011825e033c57c812f087603c47148b011906001408480cd0216043c0c28011001a292c00380031ac200fc55a8d751a52002c1c6807b025e050c0bd806101de0322030caf9028604bc21d8109019a0184580407b95fe38fc190804d14c623bc68a80d50666325407a80e10cbe1f6419b8b33185e01741f38c39014205ec26484c3097a36840648f0b017201ec0a489df016a02745818efb00fa13fc26682871682037448083f707fe347c0b240cf95f20044007800d064a2f1c5f6817b01aa182a030caf900063584694800b01e238a40bd8da10a4a00141c681850152154c03d80cf01ea300c25f827704ca07bc079826710a6258c088810b0212292c01f8d75064a010c01388ef15f634540308041036616e41728a77192a0e7c0e383fd16063bec266807d168203741fb82fb01fa2e4c4298ab5110e155c5e08ac90b7e04b207ec97110ee208407e817702c9050e57c812f030a0c940a18af90152061413b8267025e014c07780c9028a1edc456414595f204bc0c280ef01920034008805d1602001c55a815f1606009452d414391de035430540f195f20614054803701e203bc0a1817b0409050e57c80a90aa504f657c827704ce0bea098ca8b000e05540a2816a825f2c041f280a702462bfa083caf90152023408181070bfa17dc2d6829f0d3e0f72091caf9001a004402e81850152001c13b8ab502922c0c52d8025178e09ac15382a50a12305c17d40a795f20f94006801100ba0c940c2800704ee2ad45318afb004a05245e3826b16060a9411586850a1213cc0468641014d04760038ab5151605b44d1813a822b2be413b81e90306099202ecaf903de1cc402e40fd944e3c2c228849481ef2be408e842481d71c2c15f873b05c1004e57c8013002e07a402e40ad95f202a41518552813f07bc5d94099994a030203bc1ef1555001e0038b008097287457c403b99662be200cc68309660b02004cb0115f205ec163801915f2005c00a8143024e048c2e3896307ca2ad40958a8715060024098840f058e009c021882300de0dd457d88951782))) (q (ReplayFast.packedGroup 6 0x2b3c0018005026e2bfc342806907de001c55a87f30b0603b42fb864109e6133c5188a5f08e600fc03c80750e760e74115800105d605cc2808b8d0aaa04ec4f586f9056e1f5c588403f95f209dc001806d0cb201da004caf90006001409b86851602001c55a815d00121fcc2c180ed0c7219142e38bc080132be40018005026e2bfc34283ef0152001c13b8ab50012086c206840b00da04d403a80ed0e161cec56c808d009a23bc068810280132be40bd8da1000600145e28d751ac201a4652808b121e1e24580801f000e09dc01580730d9207bc05589a7001234a40018d61007e35d408f8cca80131ea40048af904ee000c00286c903de118c7858b011aea35845e281f100d234a41c68bb702f6368460183fb19a639e471f816301c63bec00d801f16822bfc1748007008a03741fb8165012a010c03385e11c520492004c14b0d3e0b1c004806f134101ce57c8005003e00ac5808d75000635845e281f100d234a41c68bb702f6368460183fb19a639e471f808b121e1e240b180e31df6006c5a0813715fe1a1417480a9000e09dc55a819b088e110c4d78e29144e208468a896306ce341c01080dd07ee01cc0f7850100da04d403c80ed0eb6083c2da407395f205ec6d08003000a2f146ba8d611a520e345db8c030116243c3c481631c523454683802101ba03043d4896306ce3bec1748007156a04fc0a580430bc22fe4142809502ca3c2c4f489cf189e00141748bf912c62f1443985910baa0b1405e808480df1294074406995f205ec41a406795f21294185834f000a000c13b829106b631044d0804080c3305c279405b95f207ac0f780a90e1606140968552809f0ba4003881b0eb5012657c8ca106b60c6c040877d06be029c02681fc808301d4036403b95f202a41f28375005a005402d401d956a00743428a3905fa0d12008c2fb0b5611ca002caf9000a0c441e780110076010406589a080832be40bd858b17b100a60038ab5029207bc57c817b005202a413b8135012628e40cf8cfc805f2be4545800704ee2ad409d809f029900a657c80a902fa0a7c2a9402592ae04c200ec2b10b560bea00bcaf904ee02ea002caf9002200146628835002e05ec040400b804a2be2002caf9008200a400e8aff160200440508007156a002c0af811d005e17840248af9000e00a455a8b0100162a2c09d840f02be007457f8011014228941f280a904ee0a943d38267158a1df419181a707e206e460f80050aa20dda024c025000e2ad40af8a25103e214c0ec8acf15920c9c407402581120202005caf907ca00a400e8aff160200440548ab51606002c012817b12c6214c5678ac91296004c1ba802d00020c8c20580690876012415287f30ad63394029808d16e216fc23e404987ca00a400e8aff160200440508ab50092056433c89fd0a6a26b445c8053020d012655a81470d0a2692012c0a101020094009402f95f2010c3dc802e80832be4014801d15fe2c0400880a115e2010c0208af901422bc40218007156a057c3dc80130101010600587b9005f004c0404029803a2bfc580801101422be43988013009d007657c8b0100220284014801d0e62004c027401d95f200740f580750431007657c804116022a2c0058a530022028405483e7063602940148005003a1c2c017843b0092289c16a83ad1a8a036c19c856b17ad012657c80291602004405080a907ce0c6c05280051516002c00e82bf06b632841f8802f0e16294c13b8317104214bc4b88201020a22ac02482ac809f0204016804300022bc4280404986de0b0a020caf91602004405080a907ce0c6c0528029000a001c55a8bf30256010457c8b010022028418d8029003a289c16a8d4506720cd402481eb00ea0862024caf900220c6c58080a101520f9c0528029000a001c15f802f06b60b2421d83f1104215ac4fe81a880832be45808011014202a41f3831b014a00a40028ab5000e2fcc095801d008220840248af903d601d410c4049862e0afa020caf91602004405080a907ce0c6c0528029000a2ad4003812b003a09dc072852f0082039c21d802f03d60862017c2bf06b603aa002caf9160202a40038277156a2c0c545881f144a020c072852f00821634073858f0262231c622843b01660014535880d058a07243348b7104760b3a014c011160200a401780a10e621cdc00982d7010100be58080291606001c55a814880532c0400880a1004a2be405483e716020c6c05280110142001c13b8ab500520044009840b005900a60148a8b103e231c072802f03de04d40e2804902820c6c55a8a6b1612036c062404995f209dc0018439086a0852017c007156a0522014caf900220c6c58080a11606002c00e80a907ce02941438375010200b42588957081601a4175831700e6239c410802915f21cdc05480070d0a160c28484b9005e02340e4839905260a8c692402995f202a41f38b010636029400880a1005a102c18b882112e20bac0008ab500521a7c09387350cfe26945c686f713d6313c23982a880532be41f380a9010200b4000869f15f2010c000840b05d60c5c160882114be22544b8805300510076009801c805b2be44d080af057d002e57c8b031602004405080a904ee002c0f787310e6a1cdc0e2801307ca0dd44328081015e258c021805d0e16000416080c314be22545788821012e) (q (ReplayFast.packedGroup 6 0x439881e104ee000c55a8ac30292056c58185fd00c500160008af9000e226439c8aff000a2be4000831b016e05e402587ff00ba096426a400795f200043468be915f6011c580400580022be40bd868c80030044000800515fe1844580800f0091001657c80010152069c1f280050016001c0198262800f003434c805d04b1001657c800100122c04581801114b6001c57c800116020f945818011064a182c0018005026e008c00d827704a2034c0914007800e00f4056400795f2004458083e5000e0434091400795f200040048011064a02a460c860b034e003402e8b0107ca00140038277156a27b42488bf304ce048c28780d3007d004657c8001001202a458081a7198a251c01e80a08013060c0c2808080032be4002801f00360ba4054800704ee05ec000850f0012005413482a5053e0a4c151801701be2f6457d81731602258c0108b030a16006400981a91042206400e8449090a00444f6401395f2000400282e90012005c06f8afb00422c0c0bd80a904ee005413482930546142c5ec801315fe2be418d83e7030a02a43be802d11c6102c4734019800e216c42c801880432c044b180070bde117c512881f04420d9c0124017804e2bec00480010a1e001417480071602258c00b85ef08be207c51280d704420d9c00c401795f200247148d75000635840028bc503e205ec6d08525015200540388bb7180612fc13b8269053e009c57d811b121e1e241728bd900260a8c1498001003e006c5818b410a1614341aa801715f23bec581850d0a16061405481691e16100c3be802d011e0c8c21986eb05f100664ab816a802b2be455a80070002143c0f7812b002a2bfc0138afb00862bc409d800505d210bc23985e1160100561f78af9000e00042878ab503de04ec20781eb03d21cec4cc8b030832143428589a70256073c34280f715f605ec0548277002a05cc45c869f015a099c2c18ae300c204a200acaf902f62ad400380010a1e07bc09581cf03d607a407b813b13322c0c57d840f0e761064286850b0d0a081c0548019002a0004003850f156a07bc09d8999160605ec0f581e90e76103c05684c915b212642198316802b2b8c00a829300ca154c07f86ff15b2014c377803908660c5a00acaf9000e00042878ab503de04ec20781eb03d21cec4cc8b0308321434285812b039e1a14054827715c6008457c8001000e143c55a81ef0276266458181eb03d2142c286840f0e76106458780a9002900860f1826700a204a200cc9991606160c02b8472802f35d40018d6115f634541998c5b121e1e244ef824d1c7e1ea41538098802b2be4008c77d0dd5002657c817b0152045457c800915fe0d3c01d4009960200042878007156a00a458180170012060c0c2803a8013002457c80010a1e05ec054800704ee003400a82d103d609b45d9805f054a00440a74009801207bc5f981e9173d002657c817b00be2be4000850f0152001c13b8ab5176604d40a7812b0e6e0042000c005160200240008029160600840178ad900de2be4580802f02e2000c0be800100320014010802b054e32940b0817b1b42358468a81d51a520e3418280fb091a00a45818e79178a35d406087a90996031c07182e901520bf42ea801b003e2d0477d8f0b1c5201542708e8d1d2a059a017c17b178e00140bd802f0002214c58089630042002451c868515f2001417480a904ee2ad4009882317b2351c13381ef006100be0108003000a2c0400080291606002403f81e9173d008657c8005160200040148b03026e00240548b7d08161c2c0438ad9004200dc18a80530279008657c8b01000200a4581800500121c2c163840b15b204dc5be8087081e05ec17480a904ee258c42984b30a02054c0e78bb30aa60bf402d82a512e6082c284401995f200140048b01015200642078403082e0084581401980022c0400282e9000e2ad401580291606028c6028a13144e1654410891312c60d9c280802f0bca082410880190ec500be0028b01000200ac01480a3000e284c4898963180a289c41083670a022c0c42982e90b2a2ad4027875b041e2dc2015caf9003e000c13b802b12c6307c0358af915f604cc0b8803480430614017400995f2000c13b81eb0081000657c8b010152001c55a806715f22c040028007000609dc55a8001029207bc60f806c80032be40018005026e35d46b08bc503e201a4694838d176e05ec6d08c0307f6334c57f8e3f160202a40038277156a3bec73c8009013a04540008ca50116243c3c4816301c6008457c8b011aea000c6b08005178a07c40348d29071a2edc0bd8da118060fec6698e791c7e0004652808b121e1e240b180e30152002408a8efb026e2bfc342800704ee2ad403c807501ee1cec06087a9008a03741fb804d15f20d3c2528bdb0e1603a2026c04d12c601cc152813504ce07bc0c28ad90e1601dc57c808d00b2034c06540778ec608943ad8821062d01ce57c800700062ad407689b314ae2692010c06d012219640f781eb16e2016c07b873b0336110c68a80c11c52208468387a912c6008406e83f7009a0824107875a80cf2c0c4cc8149028200bc39b857d0306061457d803b05ad01361748bf91df6006c00f8b411c7e2bfc7148285012a059478584c3022e100c50985f105aa20844ab880e80032be4054817b00120454580809d1592) (ReplayFast.packedGroup 0 0x8af903c2001c002817317b2213c3db86ad0f6a1abc1138b0115f2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8048000002000008080001000000004000800089000000820000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8048000002000008080001000000004000800089000000820000080000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8048000002000008080001000000004000800089000000820000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 53, 59, 84, 87, 91, 107, 122, 156, 175, 183, 205, 231, 234, 243] 0x8048000002000008080001000000004000800089000000820000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
    exact (j8.mp hpred)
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
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
