import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1576a7290)) (leaf 0x14227c4b81f)) (.fork (leaf 0xba14426845) (leaf 0x18620c21803))) (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1e6354698c3)) (.fork (leaf 0x1d61ec3686b) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xf21642a819) (leaf 0x11d80a))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1021fc3b86f) (leaf 0x125643274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x17a6ed2a4)) (leaf 0x1622a453889)) (.fork (leaf 0xe616c2b853) (leaf 0xd219c32863))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0xd619c31823) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1aa2744a893) (leaf 0x13ee76282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1656c3584)) (leaf 0x14227c48821)) (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfe1bc3384f) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x17a2ec5583b)) (.fork (leaf 0xfa1742681d) (leaf 0xcd593242))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x15a2744688b) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3b05e0b015a2a85202c)) (.fork (leaf 0xbe15c29817) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1e639c718c3)) (.fork (leaf 0xee1cc2b837) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1b232462889)) (.fork (leaf 0x390360680ca18822024) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x10ea1b)) (.fork (leaf 0x17627c4d893) (leaf 0x149e8c288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 47 6 (by decide))⟩,(up h 79 [80, 75, 15] (by decide))⟩,⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(inc h 57 6 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(prev h 51 6 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x15e6b5568)) (leaf 0x1be2fc4f81f)) (.fork (leaf 0xde14427847) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xe21b43284d) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1722dc5a839)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x11f88e))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1de3b4758ab)) (.fork (leaf 0x13224444809) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1568fc)) (leaf 0x1622b45588d)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x2023846f8dd)) (.fork (leaf 0xf21d432835) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ca354648c5)) (.fork (leaf 0xca18c22825) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1141f5)) (.fork (leaf 0x1422644b889) (leaf 0x144e82502)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x16f6d729e)) (leaf 0x15a2a4528a3)) (.fork (leaf 0xe214426849) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1be36c6589b)) (.fork (leaf 0xf61dc39863) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1822f45a8ad)) (.fork (leaf 0x1be17c2781f) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023c4778b1)) (.fork (leaf 0x10d18f) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1762d459893)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xb5563234))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1da39452865)) (.fork (leaf 0xfa1ec3583b) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1be33c6388f)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x87)) (.fork (leaf 0x1ba2844e81d) (leaf 0x14f69752c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 49 6 (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩,⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(inc h 54 5 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 89 [90, 93, 73] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x15aeae292)) (leaf 0x17e27c4b88f)) (.fork (leaf 0x3303605c0a01342500c) (leaf 0xda1341680d))) (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e636c69893)) (.fork (leaf 0x1d61ac2582b) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x1b617c2d853) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1d239c728c9)) (.fork (leaf 0x2022043c871) (leaf 0x128649276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1816fb2a8)) (leaf 0x1d62b4558a3)) (.fork (leaf 0xba1642a815) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1be36c6b89f)) (.fork (leaf 0xf21d439835) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1c631461883)) (.fork (leaf 0xd219431825) (leaf 0x12689c))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1ae2644b893) (leaf 0x141e7c4f6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1696cb594)) (leaf 0x14227448821)) (.fork (leaf 0xe21442784d) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1c23646a899)) (.fork (leaf 0x1021c434851) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1822f45d8ad)) (.fork (leaf 0xfe17c2d84f) (leaf 0xd159b244))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x10f1ed)) (.fork (leaf 0x19e2444788b) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3603c0600b115c2a048030)) (.fork (leaf 0x1ae1dc2b847) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1da3a472865)) (.fork (leaf 0x1021e43a859) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1d636c658c3)) (.fork (leaf 0x1ce1bc33863) (leaf 0x129822))) (.fork (.fork (leaf 0xd212422809) (leaf 0x2023f470881)) (.fork (leaf 0x1422744d895) (leaf 0x14ce9228a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 48 6 (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩,⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(inc h 59 6 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(prev h 52 7 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩,⟨(up h 43 [35, 59, 107] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x161ebc576)) (leaf 0x14227c4e899)) (.fork (leaf 0x19e13c25847) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xe21bc3582f) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1f22e45b839)) (.fork (leaf 0xfa1742d81d) (leaf 0x120890))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1d638c5586b)) (.fork (leaf 0x15623445883) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x2b3)) (leaf 0x1da2c45688d)) (.fork (leaf 0xbe1642b817) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1d6394718c3)) (.fork (leaf 0xf21dc39857) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1ca1b432845) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1448d8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x151872)) (leaf 0x1ca2d4568a5)) (.fork (leaf 0xae15429813) (leaf 0xda1ac2684b))) (.fork (.fork (leaf 0x1660d419823) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1e61ec39863) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xce19431823) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x16228448889) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1e62dc598a3)) (.fork (leaf 0xc21642b819) (leaf 0xb956b236))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1de3a4738a7)) (.fork (leaf 0xf61cc3585b) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1d21c434865) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x610a212422843084)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x15369f28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(prev h 50 6 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 55] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(start h 1 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 89] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1596ab292)) (leaf 0x1be2fc5089f)) (.fork (leaf 0xba1442680d) (leaf 0x19222424809))) (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1b635c69893)) (.fork (leaf 0x1d61ac3184b) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x16e29c4b837)) (.fork (leaf 0x1b61742d84b) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x2022043f879) (leaf 0x126e46274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x17def42a6)) (leaf 0x1722c454889)) (.fork (leaf 0x1a61cc2b853) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1c237c6d89f)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x2023045e8a1)) (.fork (leaf 0xe61ac31823) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x140e7a284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1686c929a)) (leaf 0x1c22844e899)) (.fork (leaf 0x3383705e0a013c25046) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f23646b8c9)) (.fork (leaf 0x108a0f) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1762cc5583b)) (.fork (leaf 0xc217c2781f) (leaf 0xcf597242))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1622b454831)) (.fork (leaf 0x1ae15c29817) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1d633c658c3)) (.fork (leaf 0x1ce1a433863) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023fc778bf)) (.fork (leaf 0x17627c4d81b) (leaf 0x14be9028a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 48 3 (by decide))⟩,(up h 79 [80, 95, 111] (by decide))⟩,⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(inc h 58 6 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(inc h 52 5 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x160eba296)) (leaf 0x3785f0a013e2684b01e)) (.fork (leaf 0xde1442780f) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1ba35462855)) (.fork (leaf 0xda1942682d) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xfa1742d855) (leaf 0xc758730c))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1de3ac658ab)) (.fork (leaf 0x19226444809) (leaf 0x13d84a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1578fe)) (leaf 0x17a2b45582d)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1e639c728e3)) (.fork (leaf 0xfa1d42a835) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1131c5)) (.fork (leaf 0x1ca1b434865) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x145e84506)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1508f0)) (leaf 0x1ca2b4528a3)) (.fork (leaf 0x1a214426811) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1e61dc39863) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1ee3cc69873)) (.fork (leaf 0x14224447889) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1e62d459893)) (.fork (leaf 0xf21642b855) (leaf 0x11b806))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xfe1ec3983b) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1be33c4784f)) (.fork (leaf 0xd219c32829) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x5702e)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14785e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(inc h 50 4 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(bitC h 33 1 3 (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x15d6b3564)) (leaf 0x1be27c4b81f)) (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x7a0d40e815))) (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1ea35469895)) (.fork (leaf 0xda1ac3282d) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1b61ec2d853) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1f23a473869)) (.fork (leaf 0x18622c41803) (leaf 0x12a64d276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x184f022aa)) (leaf 0x1d62ec558a3)) (.fork (leaf 0x1aa1742a815) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1be35c6789f)) (.fork (leaf 0xea1cc32855) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1aa324628c3)) (.fork (leaf 0xda19431825) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x142e7e4fa)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x16c6d129c)) (leaf 0x15629451883)) (.fork (leaf 0xc214427811) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1ba36c6985b)) (.fork (leaf 0xf61d439863) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1be17c2b84f) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1de3ac738cf)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x16e2d4598a3)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x19e32c6388f)) (.fork (leaf 0x1ce1dc37867) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x20238460881)) (.fork (leaf 0x1ba2844e895) (leaf 0x14685c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(prev h 49 4 (by decide))⟩,(up h 79 [75, 111, 15] (by decide))⟩,⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 60 6 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 53 6 (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩,⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 89 [90, 91, 81] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340680b) (leaf 0x14c8e8)) (leaf 0x14227c4e821)) (.fork (leaf 0xde13c2580f) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1be35c4b857)) (.fork (leaf 0xde1ac3382f) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1722d44c839)) (.fork (leaf 0xfa1742a84d) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x15626c45883) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x2bb)) (leaf 0x1da2b44682d)) (.fork (leaf 0x1ae1642b847) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1e63ac738e3)) (.fork (leaf 0xfe1dc39857) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1ca19422825) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1762744d88b) (leaf 0x148e8a288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1776e72a2)) (leaf 0x1ce2dc538a3)) (.fork (leaf 0xb615429813) (leaf 0xbe16c2b853))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1e61cc31853) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1c61ac32863) (leaf 0x12581a))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x17a2d459835)) (.fork (leaf 0x1b21642b819) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1de39c638a7)) (.fork (leaf 0x1021f43d875) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1b6354698c3)) (.fork (leaf 0x1d21a432849) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xda13425845) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x14227c4d897) (leaf 0x1488e0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 38, 70] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(start h 5 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(inc h 56 7 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(up h 90 [89, 94, 26] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x149862)) (leaf 0x1be2844f88f)) (.fork (leaf 0xa21342280d) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1b635c698c3)) (.fork (leaf 0x1d61ec3786b) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x16e2cc53837)) (.fork (leaf 0x1b617c2e85b) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x125e44274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x153876)) (leaf 0x1d22a453889)) (.fork (leaf 0xe615c29843) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x2023045f8b1)) (.fork (leaf 0xe619c31823) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x16a2744c895) (leaf 0x13f6774ec)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x165ec4586)) (leaf 0x1c22844f821)) (.fork (leaf 0x3383705009e1282300e) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1b235c6a859)) (.fork (leaf 0xfe1bc2782f) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x17e2ec5983b)) (.fork (leaf 0xc217c2b84f) (leaf 0xce595242))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1e23b4758ad)) (.fork (leaf 0x15a2744680d) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0xae14c23817) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1e639c71863)) (.fork (leaf 0xee19c2b837) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14585a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 48 0 (by decide))⟩,(up h 79 [80, 71, 111] (by decide))⟩,⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(prev h 51 7 (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩,⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 113 [115, 121, 49] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x15eeb656a)) (leaf 0x3785f0a013e2584701e)) (.fork (leaf 0xde17c2884f) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1ea3646a855)) (.fork (leaf 0xe21b42682d) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1822e45b899)) (.fork (leaf 0xc21742d84d) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1da3ac658ab)) (.fork (leaf 0x19224444809) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x188f0a2ac)) (leaf 0x1622b45582d)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xfa1d432855) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x10e1c5)) (.fork (leaf 0x1ca19431825) (leaf 0x12781e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1422644a889) (leaf 0x145683504)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1706d929e)) (leaf 0x1ca2a4528a3)) (.fork (leaf 0xc214426811) (leaf 0xba15426845))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1b634c6589b)) (.fork (leaf 0x1e61ec3b873) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1822f45689d)) (.fork (leaf 0x1021842c851) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x11318f) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1762d459833)) (.fork (leaf 0xc21642b855) (leaf 0xb6565234))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ea39462865)) (.fork (leaf 0xfe1ec3986b) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1de37c6788f)) (.fork (leaf 0xf21a433865) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xd613425843) (leaf 0x4f01e)) (.fork (leaf 0x1ba2744a81d) (leaf 0x15069928c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(prev h 49 7 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 61 7 (by decide))⟩,(up h 86 [85, 88, 22] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(inc h 54 7 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x14a8e4)) (leaf 0x1be2fc4f897)) (.fork (leaf 0x3302e05009a1282200c) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1b235469855)) (.fork (leaf 0xe21b43584d) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1d239c72869)) (.fork (leaf 0x12622c41803) (leaf 0x12964b276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x15587a)) (leaf 0x1d62ec568ab)) (.fork (leaf 0xb215422815) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1be36c6789f)) (.fork (leaf 0xfa1d439855) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1c634c61883)) (.fork (leaf 0xea1b432863) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14267d4f8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x14e8ec)) (leaf 0x1c22844e821)) (.fork (leaf 0x1a21442784d) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1b23544c859)) (.fork (leaf 0xee1d439863) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xfe17c2b84f) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x17a1f41e835) (leaf 0x1e23bc758cf)) (.fork (leaf 0x19e27c4788b) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1101b1)) (.fork (leaf 0x1ae1dc2b817) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ea3a472865)) (.fork (leaf 0x1021e434839) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1d636c6584b)) (.fork (leaf 0x1ce19c31847) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2023c470881)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x14d69328a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 79 [75, 95, 111] (by decide))⟩,⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 62, 94] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(bitC h 23 1 1 (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1626bd578)) (leaf 0x1822844f89d)) (.fork (leaf 0xbe13c2580f) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1be35c63857)) (.fork (leaf 0xe21bc2782f) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1722d454839)) (.fork (leaf 0xc21742a81d) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x15623c45883) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x2b7)) (leaf 0x15a2944682d)) (.fork (leaf 0xee1642b847) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1e6394718c3)) (.fork (leaf 0xf21dc33857) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1ca1d432845) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1762744d893) (leaf 0x148689288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x176ee62a2)) (leaf 0x1ce2a4538a3)) (.fork (leaf 0xb615429843) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1e61ec39853) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1822fc5b89f)) (.fork (leaf 0xd619431843) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x16625c49883) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1e62ec598a3)) (.fork (leaf 0x1b21642b849) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ee3bc738a7)) (.fork (leaf 0xf61cc2d83b) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xf21a432829) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x640a813024043084)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1546a128e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(prev h 50 7 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨(up h 39 [37, 47, 7] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(start h 3 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(inc h 56 6 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x159eac556)) (leaf 0x1be2844f81f)) (.fork (leaf 0x3303605c0a01342200c) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e635c69893)) (.fork (leaf 0x1d61ec3584b) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1b61742d81b) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1e23a4738e5)) (.fork (leaf 0x2022043f841) (leaf 0x13b846))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x154878)) (leaf 0x3a05c0b015229852028)) (.fork (leaf 0xe616c29813) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xf21d439865) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xea1a432863) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x13e2644b893) (leaf 0x14167b4f4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x168eca592)) (leaf 0x1822844e891)) (.fork (leaf 0xa213c26849) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1f23646b899)) (.fork (leaf 0x1021c437851) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xfe17c2d857) (leaf 0x122894))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1da3ac5686d)) (.fork (leaf 0x10f18d) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1622b448831)) (.fork (leaf 0x1ae1dc2f857) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1021e43b875) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1b633c6588b)) (.fork (leaf 0x1ce1dc34867) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xa212422809) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14c69128a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(prev h 48 4 (by decide))⟩,(up h 79 [80, 111, 15] (by decide))⟩,⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(pinD h 59 0 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(prev h 52 6 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1616bb574)) (leaf 0x2f85009f1342584701e)) (.fork (leaf 0xde13c25847) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1ea3746a855)) (.fork (leaf 0xfa1b42682d) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1f22e45b899)) (.fork (leaf 0xfa1742d84d) (leaf 0xc8589310))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1de3ac5586b)) (.fork (leaf 0x11e23445883) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x18c7112ae)) (leaf 0x1622b45288d)) (.fork (leaf 0xbe1642b847) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ce394718a3)) (.fork (leaf 0x1ea1d432855) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1ca1a432825) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x13e2744d88b) (leaf 0x146685508)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1736df2a0)) (leaf 0x1ca2b4548a5)) (.fork (leaf 0xae15429843) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xf61cc31853) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1fa2f45689d)) (.fork (leaf 0xe619c32863) (leaf 0x124898))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1e638c69873)) (.fork (leaf 0x14224446889) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1762dc59893)) (.fork (leaf 0x1b21642b855) (leaf 0xb8569236))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ee3bc748e7)) (.fork (leaf 0xfe1ec3583b) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1a233c64851)) (.fork (leaf 0xe21a432849) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x79072)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x15269d28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(prev h 50 5 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨(up h 39 [37, 35, 55] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(inc h 62 7 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 55 6 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x15deb4566)) (leaf 0x17e27c4781f)) (.fork (leaf 0xa213c2580f) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0xde0c417827) (leaf 0x1aa34c4a855)) (.fork (leaf 0xfa1b43582d) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1722dc5a899)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1d239c54869)) (.fork (leaf 0x18624c41803) (leaf 0x13c8c8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x185703604)) (leaf 0x1622b4558a5)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0xea1cc2a835) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ca354628c3)) (.fork (leaf 0xea19431845) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x144681286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x14f86e)) (leaf 0x1662ac51883)) (.fork (leaf 0x1a214427811) (leaf 0x1722d41c835))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1e61ec3a873) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1be17c2b81f) (leaf 0x123896))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xb4561234))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ea3b472865)) (.fork (leaf 0xfa1ec3983b) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1de33c6588f)) (.fork (leaf 0x1ce1dc33827) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x85)) (.fork (leaf 0x1422744681d) (leaf 0x14ee9628c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 49 5 (by decide))⟩,(up h 79 [71, 95, 15] (by decide))⟩,⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(prev h 60 7 (by decide))⟩,(up h 86 [85, 88, 82] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩,⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 89 [90, 91, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x164ec2582)) (leaf 0x1c22844f899)) (.fork (leaf 0x19e1bc27847) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfe1bc3582f) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x17a2ec598ab)) (.fork (leaf 0x1ba1742a84d) (leaf 0x121812))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x13a2444688b) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x2bf)) (leaf 0x3b05e0b015a2a84602c)) (.fork (leaf 0x1ae1dc2c857) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1d639c718a3)) (.fork (leaf 0xee1cc33857) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1101c7)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1288a0))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14968b288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x152874)) (leaf 0x34c2d8570a814e28843026)) (.fork (leaf 0xe615429813) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1e61cc29833) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xe619431823) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16a2644a893) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1ea2d452895)) (.fork (leaf 0xf21642a849) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1de39c53867)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1b635469893)) (.fork (leaf 0x1d61bc3686b) (leaf 0x12c828))) (.fork (.fork (leaf 0xda1742684b) (leaf 0x12620c09803)) (.fork (leaf 0x17e2844f897) (leaf 0x1566a5290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(prev h 51 5 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 93 [94, 89, 85] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(start h 7 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(pinD h 57 0 (by decide))⟩,(low h 83 [84, 81, 87, 91, 67, 19] (by decide))⟩,⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 90 [82, 74, 122] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x157ea8290)) (leaf 0x17e2844f88f)) (.fork (leaf 0xda14426845) (leaf 0x12222408809))) (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1e635469893)) (.fork (leaf 0x1d61bc35863) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x17e2dc598a7)) (.fork (leaf 0x1b21642a819) (leaf 0x11d88a))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1021fc3783f) (leaf 0x125643484))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x17aeee2a4)) (leaf 0x1722a453889)) (.fork (leaf 0xb615c29813) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1fa3746d89d)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x10d1bf)) (.fork (leaf 0xe619c31843) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13f677282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x165ec4298)) (leaf 0x1822844f821)) (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1b235c6a899)) (.fork (leaf 0xde19c2782f) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x17e2ec598ab)) (.fork (leaf 0xc217c2d81f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1e23b4758e5)) (.fork (leaf 0x15a2744888d) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x2f0580ad1542904602c)) (.fork (leaf 0xee15c29847) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1e639c718a3)) (.fork (leaf 0xfe1dc2b837) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1d232462889)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x110a1f)) (.fork (leaf 0x1b627c4d893) (leaf 0x149e8c516)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 47 7 (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩,⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 91 [89, 95, 83] (by decide))⟩,⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(inc h 57 7 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(bitC h 30 1 0 (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(inc h 51 7 (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩,⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨(up h 43 [41, 35, 59] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x15eeb6294)) (leaf 0x3785f09f1342584701e)) (.fork (leaf 0xa213c2380f) (leaf 0xbe15c0f817))) (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ba3646a855)) (.fork (leaf 0xe21b43282d) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1822e45b8a9)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1da3ac718cb)) (.fork (leaf 0x15224444809) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1887092ac)) (leaf 0x1da2c4568ab)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x2023846f8a1)) (.fork (leaf 0xf21d42a835) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x3883906a0cc19031442044)) (.fork (leaf 0x1ca19431845) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1722644b889) (leaf 0x145683286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x16fed829e)) (leaf 0x16a2a4528a3)) (.fork (leaf 0x1a214426849) (leaf 0x20230440841))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1be36c6585b)) (.fork (leaf 0xf61dc39853) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1822f45a89d)) (.fork (leaf 0x1021842e851) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2023c4768e9)) (.fork (leaf 0x11018f) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ea394628a5)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1be33c6384f)) (.fork (leaf 0xe21a433865) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xb613425843) (leaf 0x4e01c)) (.fork (leaf 0x17a2744a81d) (leaf 0x14fe9828c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 49 7 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(inc h 61 6 (by decide))⟩,(up h 86 [85, 88, 118] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 54 6 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 89 [90, 93, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x15b6af292)) (leaf 0x1be27c4b88f)) (.fork (leaf 0x3303605009a1282200c) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0x620bc15827) (leaf 0x1b235469895)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1b617c2d84b) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1d239c728a9)) (.fork (leaf 0x2022043c861) (leaf 0x128e4a276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x181efc2a8)) (leaf 0x1762b45588b)) (.fork (leaf 0xea1642a845) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xfa1d439865) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1a632c61883)) (.fork (leaf 0x1ca1a432863) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1f23d4728b5)) (.fork (leaf 0x16e27c4c897) (leaf 0x14267d284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x14e86c)) (leaf 0x1822844e821)) (.fork (leaf 0xa213c26811) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1b235464859)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1822f45d89d)) (.fork (leaf 0xbe16c2781f) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1e23bc758e7)) (.fork (leaf 0x19e27c4888f) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x10e1b1)) (.fork (leaf 0x1ae15c23817) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1021e434859) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1d636c6588b)) (.fork (leaf 0x1ce1dc33863) (leaf 0x1298a2))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2023e470881)) (.fork (leaf 0x1ba2744d895) (leaf 0x14ce92522)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 48 7 (by decide))⟩,(up h 79 [75, 71, 111] (by decide))⟩,⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(inc h 59 7 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(bitC h 23 1 0 (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1626bd296)) (leaf 0x14227c4e891)) (.fork (leaf 0xde17c2784b) (leaf 0xf616c1d81b))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ae34c63857)) (.fork (leaf 0xe21bc3384f) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1822e45a899)) (.fork (leaf 0xc21742a84d) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1d632c5586b)) (.fork (leaf 0x13623c45883) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x2b5)) (leaf 0x1da2f4568a5)) (.fork (leaf 0x1ae17c2c857) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1d6394718a3)) (.fork (leaf 0xf21dc39837) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1ca1b432825) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x13e2744d81b) (leaf 0x147e88288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1518f2)) (leaf 0x16e2a4538a3)) (.fork (leaf 0x1a615c2a853) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xf61cc29833) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1822fc5d89f)) (.fork (leaf 0xe61ac32863) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1a625449883) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1e62dc59893)) (.fork (leaf 0xf21642b849) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ee3bc738c7)) (.fork (leaf 0xf61cc3583b) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1ae354698c3)) (.fork (leaf 0xf21a432849) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x2402803004003004)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x153ea028e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 50 7 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(start h 2 (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x159eac292)) (leaf 0x17e2844f81f)) (.fork (leaf 0xda1742680d) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e635c698c3)) (.fork (leaf 0x1d61ac3182b) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x2022043f861) (leaf 0x126e4648a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x17e6f52a6)) (leaf 0x1d22e454889)) (.fork (leaf 0xe616c29843) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x202304588a1)) (.fork (leaf 0xda1a432863) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14167b284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x168eca29a)) (leaf 0x1422744c821)) (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xde1ac1782b))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1b235c64859)) (.fork (leaf 0x1021c437869) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1762cc4d83b)) (.fork (leaf 0xbe16c2b84f) (leaf 0x122814))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x10e18d) (leaf 0x13f8ce))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1822c456831)) (.fork (leaf 0x1ae17c2b847) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1da39471865)) (.fork (leaf 0x106a0b) (leaf 0x118629450)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1d636c678cb)) (.fork (leaf 0x1ce1bc34867) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1b627c4d81b) (leaf 0x14be9051e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 48 4 (by decide))⟩,(up h 79 [80, 95, 15] (by decide))⟩,⟨(up h 38 [46, 54, 6] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(inc h 58 7 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 52 6 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 88 [86, 96, 24] (by decide))⟩,⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1616bb296)) (leaf 0x3785009f1342584701e)) (.fork (leaf 0x19e1bc2884f) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1ea3746a895)) (.fork (leaf 0x1da1b43284d) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1722dc54839)) (.fork (leaf 0xba16c2a81d) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1922a444809) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x18bf102ae)) (leaf 0x15a2ac4682d)) (.fork (leaf 0xb215c29817) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ce394718c3)) (.fork (leaf 0xea1942a835) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ce324638c3)) (.fork (leaf 0x1ca1d434865) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x13e2744d893) (leaf 0x146685286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x172ede2a0)) (leaf 0x1ca2d4528a3)) (.fork (leaf 0xb615c2a853) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1e61dc39833) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xd619c32863) (leaf 0x124818))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1ee3cc59873)) (.fork (leaf 0x16224447889) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1762dc598a3)) (.fork (leaf 0xb215c2a819) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1d239c718a7)) (.fork (leaf 0xfe1ec3585b) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1d21a433865) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x5b036)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1478de)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(inc h 50 5 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(inc h 62 6 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(inc h 55 5 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x15deb4294)) (leaf 0x1be2fc4f88f)) (.fork (leaf 0xde1442784b) (leaf 0xba1540e815))) (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ea35469855)) (.fork (leaf 0xfa1b43584d) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1b616c2981b) (leaf 0xc4581300))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1d239c64869)) (.fork (leaf 0x14624c41803) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1857032aa)) (leaf 0x1d62ec5588b)) (.fork (leaf 0x1aa15422815) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xea1cc32835) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ca324628c3)) (.fork (leaf 0x1ca1b432863) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1438d6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x16ced229c)) (leaf 0x16629c51883)) (.fork (leaf 0xe214427811) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1ba36c6589b)) (.fork (leaf 0xf61d439853) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x17a2ec5689d)) (.fork (leaf 0xfe17c2b81f) (leaf 0x123816))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1de3ac7386f)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x16e2d459893)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x11a804))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ea3b4728a5)) (.fork (leaf 0xfa1ec3985b) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1be33c6584f)) (.fork (leaf 0x1ce1bc33847) (leaf 0xeadce252))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x5)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1468dc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 49 5 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(inc h 60 7 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 53 7 (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩,⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 89 [90, 91, 73] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x164ec2298)) (leaf 0x1822844f899)) (.fork (leaf 0x19e1bc2784b) (leaf 0xda19416825))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfe1bc3584f) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x17e2f45d83b)) (.fork (leaf 0xba1542681d) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x2bd)) (leaf 0x3b05e0ad1542904602c)) (.fork (leaf 0xee1642b817) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1d639c718c3)) (.fork (leaf 0xfe1dc39837) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x128820))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1b62744d88b) (leaf 0x148e8a512)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1776e75cc)) (leaf 0x1ce2dc53827)) (.fork (leaf 0xe615429843) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1c23746d89d)) (.fork (leaf 0x1e61cc31833) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xe619431843) (leaf 0x12589a))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x13a2644a893) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ea2e45a895)) (.fork (leaf 0xc21642a849) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1de39c63867)) (.fork (leaf 0x1021f42e83d) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1d21a432829) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x11620c05803)) (.fork (leaf 0x14227c4b88f) (leaf 0x155ea4290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 51 5 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(start h 6 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(prev h 56 7 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 90 [92, 74, 122] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1498e2)) (leaf 0x14227c4781f)) (.fork (leaf 0xda1742884d) (leaf 0x15222414809))) (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1d61ec35863) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1ee2fc5b897)) (.fork (leaf 0x1b61742d853) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x2022043f87d) (leaf 0x126645274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1538f6)) (leaf 0x1622a452889)) (.fork (leaf 0xe615c29813) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x2023045f8a1)) (.fork (leaf 0xe61ac31843) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1aa2744c895) (leaf 0x1428d4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x14d86a)) (leaf 0x1822844e899)) (.fork (leaf 0x3382f05009e1282300e) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1c23646b899)) (.fork (leaf 0x1de1bc2782f) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x17e2ec5583b)) (.fork (leaf 0xc217c2b81f) (leaf 0xced96242))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1822c4568a9)) (.fork (leaf 0x1ae15c29847) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1ee1dc33857) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1b633c658c3)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14b68f28a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 48 1 (by decide))⟩,(up h 79 [80, 71, 15] (by decide))⟩,⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 88 [86, 84, 96] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x14b866)) (leaf 0x3785f0a013e2684701e)) (.fork (leaf 0xbe1442780f) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0xde0bc15827) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xfa1b43284d) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1822e45b839)) (.fork (leaf 0xba16c2a84d) (leaf 0xc758723e))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1da3ac6586b)) (.fork (leaf 0x15226444809) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x15787e)) (leaf 0x17a2b4558a5)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1d639c728e3)) (.fork (leaf 0xfa1d432835) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x10f1c5)) (.fork (leaf 0xda1a432825) (leaf 0x12789e))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1b22844c889) (leaf 0x145e84286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x150870)) (leaf 0x16a2b4528a3)) (.fork (leaf 0xe214426811) (leaf 0xda19426845))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1b634c6585b)) (.fork (leaf 0xee1cc31833) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x17a2d45689d)) (.fork (leaf 0x1021842c821) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x12223c46889) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1e62d4598a3)) (.fork (leaf 0xb215c2a849) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1ea39452865)) (.fork (leaf 0xfe1ec3985b) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x1de37c6784f)) (.fork (leaf 0xd219c32849) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x5602c)) (.fork (leaf 0x1ba2744681d) (leaf 0x150e9a28c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(pinD h 50 0 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 55] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 86 [85, 82, 94] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x15d6b3294)) (leaf 0x17e27c4b81f)) (.fork (leaf 0x3303605c0a013425044) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1aa34c62855)) (.fork (leaf 0xda1ac3284d) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1b617c2d81b) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1e23a473869)) (.fork (leaf 0x14622c41803) (leaf 0x129e4c276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1558fa)) (leaf 0x1d62b45588b)) (.fork (leaf 0x1aa1642a815) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xfa1d439835) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xda19431845) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x16e27c4b893) (leaf 0x142e7e284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x16bed029c)) (leaf 0x14e29451883)) (.fork (leaf 0x1a214427849) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ba36c698cb)) (.fork (leaf 0x1e61dc3a873) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xbe15c2781f) (leaf 0xd259d338))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x13e23c4580f) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1762dc5a8b3)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1d239462865)) (.fork (leaf 0x1021e42c839) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1a233c4784f)) (.fork (leaf 0x1ce19c31827) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023c460881)) (.fork (leaf 0x17a2744d81d) (leaf 0x14d693524)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 49 4 (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩,⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 53 5 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 89 [90, 91, 93] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x14c868)) (leaf 0x1c22844f89d)) (.fork (leaf 0x19e17c2784b) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ee37c6b857)) (.fork (leaf 0xde1ac3384f) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f22e45a899)) (.fork (leaf 0xc21742681d) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x19623c45883) (leaf 0x13e8cc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x2b9)) (leaf 0x1da2f45682d)) (.fork (leaf 0xb215c23817) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1e6394718a3)) (.fork (leaf 0xf21dc2b837) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1ca1d432825) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1b62744d893) (leaf 0x148689510)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x176ee65ca)) (leaf 0x1ce2dc548a7)) (.fork (leaf 0xe616c2a853) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1e61ec39833) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xd619431823) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x16626c49883) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x10611b) (leaf 0x1e62ec59893)) (.fork (leaf 0xf21642b819) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1ee3bc73867)) (.fork (leaf 0xf61ac2d83b) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ae35469893)) (.fork (leaf 0x1d21e434865) (leaf 0xf15db256))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x148860)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(start h 4 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(prev h 56 6 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 2 (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x15a6ad292)) (leaf 0x13e26c4b88f)) (.fork (leaf 0x3303605c09a1282200c) (leaf 0x13a2340e80d))) (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e636c698c3)) (.fork (leaf 0x1d61ec3582b) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xbe16c2981b) (leaf 0x11e80c))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1f23a4738e5)) (.fork (leaf 0x2022043e879) (leaf 0x13b8c6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1548f8)) (leaf 0x1762b4558a3)) (.fork (leaf 0xba15429815) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xf21d439855) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x18e31461883)) (.fork (leaf 0xd219431845) (leaf 0x12681c))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16e2644b893) (leaf 0x141e7c284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1696cb29a)) (leaf 0x1c22844e891)) (.fork (leaf 0xc21442784d) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1b235c4c859)) (.fork (leaf 0x1021c436869) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1822f45d8b5)) (.fork (leaf 0xbe16c2b81f) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x13e2444788b) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e22c456831)) (.fork (leaf 0xee15c23817) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1021e43b869) (leaf 0x118e2a452)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1d633c6588b)) (.fork (leaf 0x1ce1a433827) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023fc60881)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14c691520)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 48 5 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨(up h 42 [41, 46, 10] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 52 7 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 88 [86, 120, 24] (by decide))⟩,⟨(up h 43 [35, 59, 11] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x161ebc296)) (leaf 0x3785f0a013e2684b08e)) (.fork (leaf 0x9e12c2380f) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1ea3544a855)) (.fork (leaf 0x1da1b42682d) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1722dc4c839)) (.fork (leaf 0xba16c2681d) (leaf 0x120810))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1d638c6586b)) (.fork (leaf 0x13623445883) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x18ff1862e)) (leaf 0x1da2f4588ad)) (.fork (leaf 0xee17c2c857) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1ea1d432835) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1ca1d436865) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17627c4e89b) (leaf 0x144858)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x173ee02a0)) (leaf 0x1ca2d4548a5)) (.fork (leaf 0xe615c2a853) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xf61cc31833) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x17a2b44e83d)) (.fork (leaf 0xce19431843) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1e634c59873)) (.fork (leaf 0x16224446889) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xc21642b849) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1de3a4738c7)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1a233c48851)) (.fork (leaf 0xe21a432829) (leaf 0x12b826))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x2102202402803004)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x152e9e28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 50 6 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(prev h 63 7 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(inc h 55 7 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x15e6b5294)) (leaf 0x1be27c4781f)) (.fork (leaf 0xbe14427847) (leaf 0xea1541a815))) (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xda1ac2682d) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1b616c2581b) (leaf 0x11f80e))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1de3b4758cb)) (.fork (leaf 0x18628c41803) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x15687c)) (leaf 0x17a2c4568ab)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1141df)) (.fork (leaf 0xf21d432855) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ca31461845)) (.fork (leaf 0x1ca1d432863) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x16e27c4b817) (leaf 0x144e82286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x14f8ee)) (leaf 0x388590aa14c29051822)) (.fork (leaf 0xc214426849) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1be36c698cb)) (.fork (leaf 0x1e61d439863) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xfe17c2781f) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x114a27)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1762d4598a3)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1da39462865)) (.fork (leaf 0xfa1ec3585b) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1de33c6584f)) (.fork (leaf 0x1ce19c23827) (leaf 0x12a824))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x7)) (.fork (leaf 0x1ba2f45089d) (leaf 0x14f69728c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 49 6 (by decide))⟩,(up h 79 [71, 111, 15] (by decide))⟩,⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 86 [85, 88, 94] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(pinD h 54 1 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 89 [90, 93, 81] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1656c3298)) (leaf 0x14227c4c821)) (.fork (leaf 0x3383705e09e1282300e) (leaf 0xea1941a825))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xde1ac2782f) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x17a2ec5983b)) (.fork (leaf 0xfa1742a81d) (leaf 0x121892))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x15a2444688b) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x63e)) (leaf 0x3b0580ad1542904602c)) (.fork (leaf 0x1ae1642b817) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1d639c71863)) (.fork (leaf 0xee1cc33837) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1d232463889)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1b62744d81b) (leaf 0x14968b514)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1528f4)) (leaf 0x1101a7)) (.fork (leaf 0xb615c29843) (leaf 0x20238440861))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xd619c31843) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1f23d4798e5)) (.fork (leaf 0x16a2744a893) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ea2d44a835)) (.fork (leaf 0x1b21642a849) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1021fc3d86f) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1b635469853)) (.fork (leaf 0x1d61b435863) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x14620c11803)) (.fork (leaf 0x1be2844f897) (leaf 0x156ea6290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 51 6 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(finish h)⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(pinD h 57 1 (by decide))⟩,(bitC h 18 1 1 (by decide))⟩,⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 90 [74, 122, 26] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2b0c10143d38ada1a2a1e8c7f117c50f3e5428a8f17f10f2651f83c8879b29f453c8bf88797122c24681f28793290c10943c78fea2f8a1e2c3e503e50efe0a2814704090e565f586c1015e0b0a1c9cc5d12010e46243848503e50e3e23c847503e5026e5f1853b0136046a1c6c47d08f607ca17cc9f105f10e2e2a98561071327c45384387889a114c1024385a15e42fa162c2c51df10e0e1628ef687030b1477a437f858a3bca1bec2c51de108b61168e0886f708b47034379845a38121bbc22d1c050dd61168e0084f709ec6fd437184f637e21b4c27b1bed0d9613d8df486bf09ec6f94285850a37721aec2851bb50d5e1428dd886ab0a146eb4351850a37521a4c00b1b990d161508d74865f0a846b94325854235c2191c2a11add0c861458d5285230a446a1431b8522350214ac2951a690a8e14a8d32850f349415182871a2d0c661518d12862f2f744d1431197c21d7a187cbe10eb90c365ee8748860b2f743a3430394da32e4538430181620bf62ab813685f32a3453542f78f8e2532172c48303e50b8610b878313fa1de216ecf0d07863c3a162ceed00023bba160c23317d10ae6029844700c604ea15bc137005204f2159c05d17d10a665638ac9040501262078049082d0a3e5f388c1192622fa146c46d09ce0ec426f42899a9602746a642859ba208646e9427b9bde37c40d1cbe9034621ec5f542719bbe30f46f0422d9bfa087c6ff41359b7a36ec6c78c351b2104ae0958da68017002c6db8da70366002c14d82a11b6e04d46b28d751b0e002c150828b1b6e04d46dc8d9d1b3e363c6c88d831ae60acc6b141b39af230c46bd41359b4e356c6128d5c80170adc09a82a11aee0a6c6b482991ab20a446a481b304e209ec1428289045a002c85e90bb19b1002e0058ce6845b08b467a4289851a33fa142c2891a1909ee1428d1c84e309c469641b3851e34ea09ac2a105360a2c14882951b1636346bc8d7b1aea35946b38d5b1aaa350c69a8135050e09ec68a8d171a2234140d98d02826b349468f8134856f0a8414d828b1b42368c6c78d91054a361c6ba8d670567354c6a58c1d1a990a966c88d8f1af230b46bd42a38546340410a8d02854709ec68242a19ad6086c6b6429b85160a646ab428b85360a84145828704f6349c6948d211a2a345c6888d050362340a150c2951a6d0a6e1488d4485330a6414a828f1a710a661488d46852b34bc0018d30852334f410b8d3e851f09c41458d2a84e30a141388d1a850b0a241428d0a85130a341448cfc851b0a3414790bb2172335a147c00b19c90a361168cf2851709c41438d1884e30a141388d08850b0a241428cfa85130a2414590b9216e3352145c00b19c50a261168cf0850f09c413d8d0684e30a141388cf8850b0a1414390b7216a334a143c00b19c10a161168cee84f709c467b827b050a42cc8588cce850b002c66e427b845a33aa138c27104f642d48598cd084f7002c66f427199da08b65ef8ce880172f6c66d400980123244005422b8012323c00542298012323400542278012322c0054225801231fc00540078012318c0054005800a3024003421f800a301c003421b800a30140034003800a300c003400180023004001421980022ffc001421780022ff4001421580022fec001421397c22f745fa420597be2f6c5f9420397ba2f845f841f397b62f7c5f741e780162f5c00441e580162f3c00441e39796002a0f0cbbd0015077e551800a83bb2a8400541db937e001a0ecc9950005075e4c9800283ab262400541d1930e002a0e6c9850015072e42c80028393215c00141c78f4e001a0e2c7730005070e3b7800683831db400341bf8ed6001a0dec769000d06ee3b38006836f1cdc00141b58e6a000a0d9c72f000506c63968002835f001c3958004835b001c39480048357001c39380048353001c3928004834f001c3908004834b000c38f8000833f000c38e80008333000c38d80008323000c38c800082eb000c38b800082e7000c38a800082e30024388800a82df0024386800a82db0024385800a82d70024384800a82d30024383800a82cf1c0c00441658e0200220b1c6ff0011058637d800882bf1b5c00441338daa0022098c6cf001104be3668008825b193400441298c96002208ec3d70009045e1ea800482230f4c002410d879e0012085c3cd000904161e5800482070f240024101878e001207fc391000103f61c7800081f30e3400040f78716000207ac381001103861bf800881bb0de400440cd86ee0022065c1b7000903260da8004818f06cc00240c583620012061c1af000903060d68004817f06ac00240bd8352001205dc1a7000902e60d28004816f05c400040b582d20002050c0cd0009020e065800481030324002407f818e001203ec0c5000901ee061800480f303040024077817e0012039c0bd000901c605d800480df020c000406d80fa0002035c07b000101a603c800080cf01dc000406580e60012031c071000901860378004809301b4002404780d60012016c069000900ae03280048053018c002402780c20012012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x8345f347178432217a163c2c717d50b261648bea85970b2c5f5471591822f9a382c8bb17cd1bfe1158bc686af00245e64295842e1de20d9c0090e0903661ab80d91b8a36f46dd81b301b2371409a8dbb1b7a371c41c8da71b56365414a83259af203bc6bd41b397c6053206cc6ff064a369c0d987150dfe036414a8d971afa0c8c326828906360a8c33e83191a1e303c68847158dfe2f8c6c88d9501b20a520d9cd8f1b2a06cc14a40d99af203646bd458b9f5e162c7d84207840e2f9a389ca7f0f7a0c0a388c0eb01ce07ca387cbe312ae1e2c1e8470d8a162f9a385cbe9032a090411e47098aee07ca383c43f08860ecc381c063040919f633e8d22864b0c946d744ad895a420a380c4ad21011bfe1928db085130a246a7464d8c9a357a37dcb5316791be601f806508211bbe5f580b106de0b0a320c2ab187e0aba319c6410c662fda376d05d16b6417a372c1890dc91bae2038387080206242dd86e581960ab2371cf5f08aa3d82370ce9312423a5236fcfaf148a3ec236cce93124e3a522aec36d0aba208409c410b881e042c20846d7800a081236aced306da3b42369cea11d463a4c74a8e8718be39fa368c90b17d51b3e5f1811b18520462366c417181a104a05ac0b505811b2e1d5849e8d8f2d2431b46b587ca1ab62358527094d1aa607686f5066908ee11d8be88d4f2e245c18bf88d472e441d585bc8d430f34538469f87561aac2de4693948228f45fc412397c6048c606811e87eb0eac34c85bc86932fac3ce83f4865f18fc30943219122225c10142a597821d2a150c283050207ca14dc8991136080a145c5730c2e16f2142c2150e7509ee5f588771236243a138c9fd13f2080a116c13b18460502095c4e909ca2fda07dca6f197a29aa005c2710d2608b413d82911bda0a14197832100160a2c14d82a11b9a36ec6e78d79054a04ac6bd8d791b7a36ec6a58d4d01f61f445f1412b9aa6359c0958d791b76356c093412b9aea358c6b98d891b3a04ac6d943218642360c1a481351b310cbe1a48135065e36746da800b1b9d1a4e7058e1684e338ac71486931c3209c470d4693852237a41b8837b06bb382c70a429186ba1a4c1928db505220cbc6cf46939b960c946d78da71b9236f461b8dba864b0a446cd8d99054a0a561438d7e85230a1c1908d84850f0c94349869f05220a5433e82868d3f0a246a846938c9a358233ecbe91a42017c68f46739dbe001c770466f9e36001478e466b9e522754795465f9fd215647f54659a0a618ac82a4655a13e08ac8504345a14e0024854432f864236241a2864d05363592190c32f0caa0a2419046558c9a358a161c2c317d5194e0cb8241047519465f4824500a20f5a327ce9305ea3a52326cd5b01663572325cdbb1b7a214442582128c930244042463b88da0e7c25342378e821fb2119cbe9046602ec11b46398436081231bcb3d19762cda317c785120117c681b85f1207118763d687410e75186e50187810ef118660d180b312120b0a234c7ab0f5a080a231c46908c6081230acbeb0b5a11fe054820485cb11fc17242cd859a2faa308c07100ee0aa2307c0a100fe0aa2306c4d702061372305c2b305f918265588ab30405181e45e8be68c0320cc109426184c2098c0f945ef882e01242e285bd022e031410245eb820208122f4c7f317c5179e60f82ac8bcb2f9c0c282410419178e1698185055d175e1df8205007a04922eac6a305ae0aaa2e9c263010917464e489cf0405173630c85750b7917262f385e9040916e606d80df03e516de2ac844882bf00140af813307b116d61248be88b670cac19a8c61129916c634c85730d1516be16982ca8b5b0b0c16480bd0b570b5410245a98132046a2d3c84d109e2fe22d1cb13161e2c345888213108e21245fc45a1a06e2c5481c459f957e2cd22cec2a918320ab22cbc36707d913de23784f689331b0424c459590a621545fc45918f021fb22c7c8cb119e2fe220eca110839163684286c9210d162e5278a4b0425161e355849e8b03310411c457f957a2aec10145799c8e39722b7ce9305b23a522b5c77b085d159e2fb8bf68acb2fa411e8c4307ad158e5818cb5160d15861b381408ab721a442f4551a0ce089c834445d86c211722a6cfaf09da3ec22a0d03720722c6c58e82128a7f0dbc0a0453788de1a0a29ac46f0d0914c67c18f968a533fdc1128ff88a2b422428a45218d361a0a28ec3670275146e63b86868a3324545f545178ae61a02249c4932125145624990908a232c3c5868bf88a1f2ea45d18bf8865b0cb462983288a172f8c4ad87af0fdd140e5d4897b179914063d5877889ef1a6434144f58d3a13c6132868489971a7434244c58f7a29c2261c4a318d21292260cbe90c7e0f5a258d0370bd640e2256d07d0d5a41fa24cc2650d15124e8468229211d122e47b88f50405115e5068456891323cc4788202886b10d45f1447597c6256c3d787ec88cf225459e44618f6e1fb222ec2790651115e5058202847b08f45f4443d8f622a5453744358fda327c3f544318b8231a42e1442f942223cc3db877883af075c101441d941e080a20cc2290db110161b3833288070f841ed81f2878b0fac1e243f597d62ec448543f38432239c433885e87e30864433889110bd0fbe12f833287db0ccc62d832c87cb13ac273820487af08dc5f443d59582) (ReplayFast.packedGroup 6 0x2fac1698195108d21b62a780d70a4521961b0833484c307cc130817f0ad1217e2088c67082921765f582d510b702a4163455b911e156a42ccbe30f0e20c41e8485792aa215644a894c8a33146465487368ff7038c3fd4853849609441f2484f96222c4c109484d97ce091401f82089093307c252484797d60b2c61382cc8b032fa42c083d68e1322545a48b408aeb15d438445a997c60d2c2d44845975e2faa421c39f0e4521060c3820c907f1a74048849e907b253413c897717d520ee01b880e905f0e8c391482d848209141f2482b833615a2414c5850b0607ca413cbe70c52062c10348258482091410248238132127a40ac0ed0a9e148a407c3ab0c52103a3fec57d0d321a2a3fdc36106820cd22d7c0af011a16ba3fccbe7007e091438c46c7912a1b1a3e0c7c105291fd62a68fbc8fe7405c814437fa0163f7c1bf47f19f6a3f2218dc31b1f491fbe7c58fa48f1f3e2c7cf47899eca3dea3becf3b1e9d19ce79d8f548cd719cc33547799d323ab23bbce991d651dbe3b78e828eeb39b4741476d9cda3a2236ac76d1cb90d461a88e388cdf387c71c437d86a238ca1b2ce1f1c650c6e18d87891f190c6e18d877d1ef90c6e18d86d51ecd0c6e16e866f1ea10b7616e831b06ca0df478142dd85ba3cf218dc77506361de476247758ee61ddc75747738ee21dd474d47718ede1dcc742476f8ede1dc4737476f8eda1dbc72f476d86ea1db4724437586a20dd471a435186be0d44710402f801e003410a8059080600ba042c21701b6023c13b80848a0328343bf821711d21e64280456b842e1e3c2b547a3978623523b1cbc310fd19665e187628cab2f044d245519782234a143c2870f450a8e1438dab054619646e1435f850e0d7c32a8dac895b1544256467d8cfa12b23cfc5510f3d1fb633e879e8fd740cc82247e9a06a410a3f1d03320851f7e80990248fbb404c81147db9faa0e0a3eccfad1f811f5e7d58fc08fab3e0c7cc47d39eb63dc23e8cf5d1ee11f2e7ae8f728f930de47a342c59d720b123dfcebb05891eb67488ea48f573a3c75247a99d223a9a3d3ce651cf1002e0058e548f4b002c72947a39b560d7a143c7a3050e36023d1cd7d1b2d0d1684b834486f742541a24371a12e426a1aed0952135036606c8e3c8633036471d400b81b2002c71f42918632388a06cc7a306ba0dec1b880d9052237aa3d1c3191c4d1e8618c8e24868b42641a24493a116124a256d07b09591e7e83c84ac8e0341dc380478da0ea1c022a8d0510aa119f682785508cbf412c33e464da09219321c1cfe707050e067f283808a533f8c294865f1fe114a62948ffe8f133de43becf630dab3d34337c2dd1e710de6784837886ef3c1c1bb43699e0a0da2335cf0106c90b761be866b0cde3bfc16e8f108cdf19bc78f466b8cd63cb2162cecd05890d56764835486473b1c19146739d860c6a1bec77906fa19cc76086d51da919ce3398ee28ef33aac3bbce970eeb3a043b9ce6b0ee3396c3b7ce450edb38c41bac3511c390d7e6e082a286a319643b6837506be378c6df83508edb382c70746599b5219566be8d928513344414443859a1e0a221a2c385068a19548524345868a42b21c2c3850cb219548514659868a42aa2a8c55120ca196482d45518aa241ba33ec67d20c6196482c467d8aa241b2326c64d20c2196482b464d8aa241aa1c1c3830cbe3fd21c1c52920050e061c0865f1fe50e06294900086ff0dfc32f8fee86ff14a47fe437986f20dfc16e8f1886ff19bc79343798cd63cd21bbc37706f20b7478b43798cde3c921bbc66b1e650da61b4837705ba3c521bbc66f1e450da63358f3086cb0d941b482dd1e250da63378f2086cb19ac79742c5858a0d9436a8edc86cb19cc775435587060d5436a8eda86ab19cc774432387020c8c36a8ed8864719cc773431b86fe0c6c36a8ed6863719cc772431986320de406c8de706d10c667058e1285470a8c1bb836506aa3792151ce0b1c210a26191864d05120c6c15183190cf91d163a2804317c51dae55b886b11ce1c5a2f5cfd90a7a3f6a1cbc001082e01242f583968e1b00b40a3806302b22f8c2088a810fe116b62d68bea8ba7085c05585d2807300d401b80390e191da619d818b05591d9e10b808d01091a8e10b80d10156021230dcb8d0d45179e10b87ab0c35178e16981850bce178a3b2c46f0d3213dc62d86888c3b085430e455b8432156a3afc217015e02122d7c2170ba5169e5f581950b5d168e5868b0f0b4e168a3aec217011e11c40424177843206740bb4503842e1402217c217085d002600485028eb70db44c0475789ba31b426f464981ca085c056847104d219223a9c7cd11c20b823a7c4e11846136a3a5cbe30fde32641e3420b94da329453a420997ce082461c820a8e931a1c63e86828e8f1a2462d8682819f086c067473b92262faa39cc90f17d51cde4888bea8e6b24345f54733800e2632398c001132d1cbe1138b648e5b08a45df46fd800a2712115c22b0df9047e08f8be28e571fb45f147298fde2f8a393c21b0f511c960d18be110f91c8e00083968ad308640bb4225844a15a2390c21f11191c7e10b8084823304645f1411b82362f8a090c12117c51c7610a802e847308e45f443d9800a0f620dcc21f037108d611a8be8841f083c5f3471b84122f9a03ac00300e91c661058be6841b))) (q (ReplayFast.packedGroup 6 0x22544ad8b1b12992cbe4bb894c965b2754595c969082d2c9e29e8a7f0756127258dc8ed11d6080a585cdbd1b76054a57ec9cb152a29aa576c07b15d92bee4e58ab095ef18244ce87308fe33d7c6398f6086ff1fc41bf4af597ee18d412383d695e7274414d4aef80ba04e2576c08105512b963408c7b0d0d2b8e3e787cd0afd2b6e44c8abd16692b4e54a8acd94fe29da107cbe7041e30441064ac9954a080c4e88a6a958f236c3cd888a958b1edc3bf88db1261047e08f8be2958704441024ac1854e01f41564ab797d639f43708e871d3924b65f18d911259229632f899f1149194e3298be8807700ec55ac24504212ace1d38824956329d46508a6a955f0a644e887308b570b4c2d54aa5940a28241014aa393a22814536493194121e6c14a46d99d263a5436c893117f10eee23d839f07b60eea550c035081d1b4e75186d31cfa3a1a54fcaa9109e2c1a54ec44518d6110a54dc0e90e392a663a082849517240c13b821294fb27ec53cca7f14d9159e81b90390be2159a365c41318ca104212ec53d14fe1b2a12dc25b04ba2fda533c0ad0e3d27d62fc8205163627d237cc10b0df20812532c53d14e1298e7e8902f0702296e4cf901e94b30f043a74a55816228b2529c3b309c129461d28204949b027415444a398ca128a525c5f9040929263e787cd0405291e1d48a2a948b04dc6148138948323bc51fcbb116f928f61e1874e945b137463584da9457129c60d84a08da325dc3684a2781621372512c3870825288e4ab878b0e55288653883030b6d28564718b8f16f928364778baf16f9282e02082069403060c15349f58006084a4f5c3ab0bdd27964db873084732fa411c8c130475277e1a582a693bb060c2de445b88b62fda4edc36f058127665548bad16f9275e030802d0e3127360c68718938f02c409c49c5873e07ca307c60f012e128a4e1c13b00e604da443c7cf08391f0e3e188869383155c05884d6909311b41cf88490c751806418860081870a9c06182aa937f0e9420b49bd823a08124ddcbe710e22d24382475d815e1d7228bc6990a2d1ece5f187b307a126ce30b869e935f0e9c2dd49ad97ce26a60c589a7806e081a496c35f125926162068c7108291f6e3ed849c928702644c286ab0fb731d424f47a1952a1f1c53546ed97d2065c12082388cfb087c109466b8dda19f22f5c5eb0fb50dfe4a185eb06fd1936376864c8a5317ac2944385870a1e8216ec8bb0cd50a261c288bb05120b747aa436991760da23b9c38505121dcc759437791760dda3e4c8bb0f910d46144838506a103661c280d88edf0e14144876e8ee30e14144877086fb0a241c2837c934b0a241c287731d590dd61c2828906e90d7e1c2828906bd04d61c2828902691e9e00587a686370e1445d828906351fb637687ec895b1bb4256479f8dda1e7a32fc6ed0cbd1f7e4a187de8fbb250c3ee43818bd60e021c1c5eb1fae0e0a4d1c943201d267e4a1901093371ed43dc82029333081c023820c932f0cc46198332932b2f9c31482070082011421a49938ade3a824c8cb43168e2fe24c7c213109e26bc582498d92d208945fb411f8242302c08f498b97ce01041a5882693133a4c1798e94930f114c01e841487c70f8c1f481f2930b0264355849c93030cf419544f18d8213c24bfcdbd107236ea47ecf870a9a23f236ac289070a38bc36a4969889e11445fb4961951a29da4afc387076a11224acc18b12b116a65f180410a7616a2485c6ab121525660208629042124e6249878d0a2a24e23d2c735195a1b42143c97711da0a1a18cc0e3067a1bd419542918ab22a5421f400b870a1e9418c8e2d12960a4400543198632002a4a5c8d51c31250e8028abf200d0e166ef818d1bc10a264a182890e8a0e124a1cbe7070a01141444939a13a0d12148c29101b124de3e187970529013e02780310e392106120884091470354451487d898621f41024935975e2ae45be43b7876e139c3a7492d9b7a05346dd41db83b62c1a295c52b0a4524a6101857f10f20fc2492caaf16f9248e64b8728924320d441b8bf8809b00c4026871c8a071e5c281491f86ce0cb248ecbe900b62fa432181a105810eee1dd8722922b00dc38e40878146021a0edc1db15fd244e358868d0d15244681f90410962409c815490f93321cc2486c6210255242e04c88c09213390412b8e4292073a4c4958e9491ff189c352822a91fb3e3c151cfa31f710a1e3cb86d0826b0a1c09a82a291f73da447ccf3f1ea5232672088c91c85046e08f802d0235130e04a84eb0985235672082491c8513e67d784f91f61234e5f38205104a00ec43f48cfa03640aa463c0b1026d230e7348e709183062c15348bf8d361a2a430c32110c109de749892f1d2909d613a827703e522f6133826903e522ee77d83ad1df9218643087169167246445948b786ce04da459c91f17f122c67d38fbc810f021c38f43bd877a1c8a0e1c70503861c52457cb4516962fe2453c321166d229680f902f207d13fe27f820491470d042cb489f923a084a44ec91d0e4d22367388e8691171dfc14a488984d61a7434048878f320a52442cbe30f16259c39546c58dde1b140d18afe8d8b2fac36281a10ddd220e5f188310f0a0f42163c2c718820b22440c8770e751fee13c87fa90ff2f9c38d8c3b041d21f61d484e7094d13d636084f490f7) (q (ReplayFast.packedGroup 6 0x2fac73f8e8b1325336e34c84770d013236646867e99b3171461f85c099af068c4234cd582b204e2669c0610409334636181b2999f00fc22986ca999b296c8174cc98d8213da550c53b154133161f284a099870eac1454ca38bc6328a65fca7f146132ee3bc82dc996b0eac65a47458e8a01145f34085815e11c40424cb786c62dbc1944cb58d321712659c0450e5532be1a1812a995b0eac20b4ca78346076a652c78f06fd328e2d58205012e0aba613c4df184e1382650c3e508de12a242dc6c110b5327e34d82ac823f2f8c04a853b023d250e29d8942993b209464dc1870e3132661018aa50e6124b636086ee86bf0c941af892c8a6b1b0429a4c9784e2082a616c0b1185932564b78f5699271a642b9851718b21a22648cbab1149323e04e82a6991b32143424c8b91be23841014c878ae6229a4bfc38705d225a21afc35f026a25fc6d34c838c8e152c62e460f88de1a7404b860f09d631942504c8191321c5a232cb05196e2c1a112c15708ca0892031c02d00c6104a4a1c3ab128531fe2f483d1166601141a7820697a714945e9442f816602c42178bea8eaf13ac053875688c73d7c2318f6098fb0c8c74e8eb08cfb3d7c33e8f6098f711b40f94c6d88de31b263cc26b0dea2e4263bc5292035136626b8c7509b10fbe19d83ee98e723f4294415182a20892638c56d07e931b61f283b709ba029c1024c6b84be265a4d7cbe70676062c3b48999041a2b0406385c9135e0812634c1810b79318e24f807f094d0c8e609832285bb304c16e435598260d523dfcc130f7d0b1660982c495a71ec456943b188da0ec4391443d8a7a272c21e853b17c5151e2a38157028502ee05d80b90419318607580570e391a563478695180108ae34a822a947f281c51f4c5f89c201e426b4c5d8a4e11ac2914865867621924e6c8671399315e02e88b698ab062c19d88bd01220a9a629c7af12ae2532628c273090e02b43b348c39d421b4c37088c2989f0174116412f826204bc2e14c4d8d560a9a565c62b15962afc2de48cd9c82233472146978d2e08aa625caff198a2c02624d03b207a168480a87f2981b40dc81c8b1d181925764a8895d17f1311e0028212988b2cec0914c4397d60d8c16480bd058530f61458617186130de16982ac986b02743954c31818a1712617cb61167604fa616c363058530ae19d8ac098530b5c1688bf6984b02940a047c593a61f12611c1a307e130562248c150889308647388e90405307e321805d087d307656086e50409306e43c87169833237449a47c58f8a2f222fec3530bfa2cf217cc9cb05f12f465f18bd119262162609cebf069e3af206cc0d91c5e38da607cf7708e63dd2606d03713ea40e2604c7b705c1301e1d984e10222111a602c3a90b75300e5f3895513751b3e5f1853b00821b3a600c24704862fda5ffc78105292ff610285ab012e2cec5a68b61019d2fee59f8cab16692fd629383ab00912fce1508b750ad129e61388a7886af2ed41ab4bf1975e23745f7cb8d12492fb65dc86bd15fd219612f886490ab25dc3d7885497cb0a6c4bb8bdf8f5e25325eec2ad1582031c1c34bdb813a0f1a5ecc04505092f5e15982c097ab0264153461d832218725e9c52d17ed2f465f18787106217a25e7c2ad183e0aba5e6c3e509492f2e076891e849b093412a83e49793281c5488a6a8c3b0c8430e4bc79d260bbc74a44a5894a307c2534bc580d209725e1c9d113a612225c8c32b185e0cc2453c69b15c91eb65a488a68f531eb43d48e931d2a3a2c73f8c5f1cf92bde5ba86990e8d267e4e98b3691770cf43efc26b06691f760c181768bd717ac3ef438387061f7a1b4c3830fb90c8e191836881b3036472847df933e1f7a1bcc99f20410dde1bb88bb06f23d2250ac3771e8925be1bb8f4287033f4c1c0464781e22e421a9c64717d10d3e1a78be706a625bc5f148e591ca22544aa883c93df27ec50a49ed833e2bda411c6ab104521064208be692b30d2c4ac47fb8dea1fea494c8e10f061f022c1c1a512510eee2c183ba8f8728243e1467d93da118c4f7867c93eb17ec4fa4287850e2faa47fc53911fd223e46f8867111e1c5a18bc3ad062d19be1c2866e97831e045dfc79b085d2eee53f87b114e104f6052813c965b2eec5964b7391b62dca4b1c5110b46258c1e847a58f4a2faa5dec9d313a2080a09fc13f185e04e2577c36715dd2eee313862117ed2ece10c8b6e97573f441c04ba5957e2ae43404ba180b61c725cfc33f066e2fda5cec0ed01aa03bc1c48be2972f20bc0f94b9181e607ca5c2c745081d2e0e5f38741137521ae435871696232c444d88b0295ef06444f989b715ed2dfe37a868496f72e6c37f4b798b7e17140c6862b0e092dde37a8ab0824324a41014119824230ac08c4b758af615f40f94b738f0624c25b8c5530a4509665f4805d0c8e0f5c12c825317ed24a60cc817511b224a21c4ca7f07112dbe07280e903e52dae09e8c13027d2da62f587dc96cf14cc5fb405f80be2fa25b2c17f07192d8e53f8a70828304f460a814096c301c403b82aa82472f8c049812296bf274c4e88b1a8e132a9c5ac870893473ee4294c9a31f9a14a2163c02100322fac2d580a5058d2d76720858f1c852d6e72082591c852d4602e851c969f0b1c5f54b4d80fe02841554b3b80f602041554b3397c60f4464985e89663) (ReplayFast.packedGroup 6 0x236c170474f87661d3a1ecc44d07b1275e4eb81429b2b02b426b4d9383361bba48dcd5d207121be08288248e4321dc589886f12361c82533c71114cd36461548c39055536360d1823c9b1705fc6b64d898af239ca6c3c82504792b2e5658b389b0b2d3c6c1c60d0b5536061e18afe8a8f151c6144d7f8af21dd223fc3e508fd35f63268a8b8e02145247dcf691a423e3a43ac50f16f9028e5f18be714fe23ec5f480a304ca1b0454587bd0e26344453889d50ab221d40c58d6c9af700dc1044d6d97ce0cec1074d6b8d8209946b58195125935ae5f3836f01621854164813905af213416882d702ae18b45fb4875844221d2624c3b3089a111a545c0a30d8209945f488fb17c629fc5f3833b06c20fb40778d7b1af229c44ea855910ea062c1074875982e091410e82411ada0b3c0548a8a81472fa45f380a31ad6028c5f38d7f17d62fa443a833b04d60d9c19a80e5189135ae19d8be70316209c01b8d6704e6083c110833501c92a2e1c38d6b0409028e5f58be311f635fc688871317d229fc3de80a314e1254e69480051515028e5f38d6313a6274458d8c170ab227541a9833b04d60c9c18a89151b0225dc28189530536314c0c5869b1afa18a43fc85bd19f619840514d8197ce275448a833b13a21ef462b89c3016602b45ff829b177a2cf410c862b03e617941c38447072203f469d495393a6274458d87bd12ee2a5c544850305362ef459e894d10f2254c5d34d7f97d235f447d8be904d62f9c19d8be314fe062c413820f006e088410e83ed01de29b44ea80e516ea34ec2b48b6e9afb12142438be70676062c413820f006e08745f983909af329b46bc4d7b94fe0c0c6bcc0ef0b2d31265f3833b031633845ba859b18912ade7398ab6935b2f9c19d89ac99f30014325493994b641cc49c49a7934e2f9a55bce7d156e3a1c67c447f89c213741d9847e9aef3ac41914d758af239cc74340a39ace1a6c2dd8d750766028c102408981121c7a6bac4e118be26f26b9c3b909ad35c601f8453082535be0588c42927340bc81f865f127135b616a85ab070e35ae1d984469ad305745fb40a38112028c38f4521957e2ae42904d3b87721c8a5dac6b10d221a12595c3dd16551a5e5538ca9176a2e9a1a6c34d0d2d2f4e286840e91f72fa45f38d3082cf23ec69040dd84d62f9c19d8d010d36062c4d68b750b7608340788129066a34ec291816701ba1da40998bd29823105c6088414974f2d1c4c88511174e2c1a6b3c69b031618a45ba85bc9acb1ac462f4d63957e2a9c6b0c6291a01357e55f8ab919c134c619d826b1a6135762fc85fb040931e619d8c789ab72dd44534d599f223e8c6abc54d1f71353e43c886a9903029c5b54875954e353a431c86310ea32026aac27d19bd354e32c874c9aa32e3c60c402f806a00ba6a7cb8b14193536240852f01c6148a5cdc0b114892e563c4878e93bb1a6c4ee492997362e545fc47998f3224a23c4c77d0f11352e0dd82129a93236446d82029a8f270c1024d4590f618526a1c63f17d135060c18568985b2ef453e49ab985a2faa3a1c74310661d2a487c9ab121d21b6240852f10d934f616b82d11a79215647788549a7f041c2074d3d97a634621acc359066e0cc2699c8ed1a6534ee4ab8c8b067616ca69cca9514e507060e083d09a6f18342d648fb9e963cdc37188fa9a6b29fc3954d338f362ffa698c3670d511f063c087990f8134be041820492c327c44b045038f02140a696c17f03e534ae1a7895b19f534a674982ef1d29349e05282cc9a4b2ef45488a769a4721dc1094ad393962b4a683c74b0e8a337668383d0809700c40254c49804a081a58bcb1716322fe2346c68d0405304e3db8ac6981f236c2814429806e1c742148412934b409c8158c488f1b1e3428a46d593e22a445dd432599ba0c9436a4789981e1e22144ccdd064a304c1444773864a33743b947d5981e1f52298cc0f0a610d4619283508edf0c9466e876e8ee30c9466e877086fb0c941be47a7864a33744d24375864a0dd209ac325026915e666e85788b1b33743d3400b99ba002c7328e7a8637303c66e832518260c6a249c58d092514562c685149a43303c7bf4d1f99ba398a68eccdd1cc1346e6078f809a33105c02481170b55345e1a38243041932ce659841692c3272c4b04d1583161a6c2e34d138f16255c68481c10e5534264ab870f1a121d2a346c57f10f22bfa344c68d0d621a22025c04b0e3931663448c590d0132ce29e8cb296572f4c595489f9236227a688ca7f1a1f1ef45364d0d806e00ba685c0a5027134263a28d078a7a103a682c1810ad1340e01b80eb005d318601b8c609a03062c34d85bc92c329fc3de896099ff1ef44a649398b1a1e7c49c4cfd8ade39f267dcbe7030a083c06382ac99f33a7c734877499ef2d2444a8b36941718ac5a48a0b17cd33d654a8cf3939629ba678c2eb17ed2576544895c8eef1ddc1914cef97ce01046744ced8c562cda675cc6f08190e66102838707321052674cbe7030218a41034c4d83063132673c11d01960812672c9770aab235c42b4029805201842b241938aaa06ca0bcc19302f215a2671c6290819214e0c58c4c8da71fc47a5458d8b1a42145dc90868b1b16345f542f39d1a1b4a126c853049a04aa177c2f305de0812670c26b114d337e0c0882a99bb395c1368e589327)))) (q (q (ReplayFast.packedGroup 6 0x255c68485e3084a01141ee8be306a62edc563829b136e243c57f887714fe0502022cbeb025a067c4878be707ba2f8c4ab878b0bc629fc692872b0282011410f836f0a3e304a0a0cbe717c6255c3c585e3089a1cac68980450426086c64e838682672f8c04087bd17d2191431a8a3506a6020406e8b3f0c562f9c05189ed07ba2cd414d813317c634cc5f582650f020d341ee8d710f8224f42f18d0708aa117c4198831109e1bf4232821f0346216c1c341338aa632ca096cb3505361e641b0870b025314141c340dd97c602043de80dd146a2fa431a864517ce028c1a9812d019b0334314869b031616ec1a683dd1ae218d43228beb04ca04a469e8c9f169e0d1c3088b2b01eb17d42f98204819b2f9c314869b031616ec1a683dd1ae22f8c5db833b104e1d1401b8d6704e6292c3728c9f15820a9c0998205070e02740338069165600142fc8c1101ea03342328b091502050443b89b708d104b621480dd17ce2fa43228a3511462fac52e812c8853028c5f48a351146020444d889917d6099431a864507ba305c1a98a5d177a10a45f1878117ce1f0c49e83d1086a21644198045109e0c14232874d0ec61c9410f86291a4d10a62a9842891472f8c04080a306a6228c5678b3c91472f8c6998af281bb037451a450d923640da283c6b3180114160a98d0a81bb2f8c04089570f160f745f48c1701462f9c1a98a6914ba27444e983d10e56011406e83dd05361e643a98b7301662fac2a9836f0e1604dc09c850d02a6366206ecb3d0c521bd4451851f0a0a141c06e8acf17d6219251acbe70102028c5f186d50f7a34444ea89d113a6366c5f4838906a618d43228c1717c628d451b8cdb0851292e0c5833b10f21b945608a4b08c9349e5f5836f17ce35c42098209089a0e1c10e85ab1a4d2b3e4e989d10f7a34cc58d8bbd183621e4567846499b734cc3464cb397c62fa431a8645182e0204051829b1a6610a62148bea98d7272c59a4c3991ae2532617cd8b17cd178e659841282cb3a743bb4129825218a41a6826507ba05943598d3d16560d1c64f445f88be16aa096c629069a09941ee8d710a4e1a744518c110e8a04b4227844d1852178c1a78c39149a1caa37ec3c9109e1bf4109477382a60e1a191c7730645288e5118be29827270c1c34bd3952229c25cec69b13432dd4340492d867631aa28fc51f17a5186630c8a3a91470d4c59a862913aa103a040c08117ce31e2331cbe71182062c1108d6c81032f9c0408be91145178e2f1869d17f9196e3608d4481032f9c6b18be901462f8c5f38c2f06c202044608ddb182e1b541f780e901ca359c19d8a7f1af227545ce855904f20d4c4d04429989235aa040cc2f17d20d845f388c101462f8c5f48c170daa30bc0408da0877b1edc3dd820281032f9c0518be30daa2fa457d8d0d0c8a305c617827914fe0d4c07780e514da2a8c4ea842913a627545f18a7f01de0e2c07286dd17ce34341b08bb718261a345de83c3043221e422381f308ca1134229870b040a02945ba8aef077a0204041814f0cc6196c66d8968885324b45ba8cdf085207ca4b5c387040a0ebc2234429885234ea496c0a317c629fc0778b9d151e2a145f4878b185e09e41a9896b08ca068c4964c2f93162fa41b38be7185e23026f1c69915c92bee5468afa985f2fa40518be30daa29fc5f3835318b6376c60b8d0d1bc60cec2cb8d7901de03945ce89d50716359c4d0c33b06ce268462481a3047a209434e8c2e9bc7378c6f2c33b0b2d378e5f58be3182629fc5db80ef173a2a8c53689d3146a1a32460c33b04d60cc221cc69b118110ce2198439026d37865ba8c589bbf2dd46804ddd8af21db26edca8d13962dda5bdc7b717791de63b7856f0ef125ae5f18963168e25ac5bd496392c62f8a6ecc14d0459349653f87b11a49372632f8514989702345ba44298c523724074842898170f6c69d49a1946e28d462546fd9362268437e42c3862a0c7c16142a385460e0238cc20d18161c62690cf6b1a41353637a8d4c9baf1f345de4c5f98be1382234c60108d217a26ccc38718211c066de81591b751456256864d09261c041b88515068936562ab8d94987706646cc45c58b8a30ec2df4d0d81d234326eac3670669374e12280749ba336ec6b4c15b1ad1373e5ff820285c302cc1704639890232322fdd037207215042fd85f90c71373621d8d3a9b9703940748b6f03022fca6e4c66d0cb631a41c84dc7807e338a6e2c4211821370e1b781369b8309e437a8c8c9b7f02c41b78a44931f00dc20941af835e06a40d6898e9b7317e42e24db7939636a26dac379205d35362a583dd1a99353e3a2872a8623017c1884cdb8bee1062642cb7519b5236646c8d4e8b83170464285ba9b673cdc7a58b1d8dc61e220e0c1c10e5527d658e89f49b633d4c6d14daf917a0cd255bcab70ade3a721adc35b066536b675a83548db725a4223434d8db614b41a64c9f8316327a62fcc5f00cb01945614dab9c96347220dc41b081d36a659c8cc71669028e0518da58c862fa26cac4871b2914de34e853691b718a468a47838f06236a6d1cf691a4136861b783008147028c4c5441b883610326cfc2650d82148222fc45f18513676137827303e535964128d65180110a61f084289b3715642128a710a7a30426ccc7b714f1365e315853d0819236e46d893685c3) (q (ReplayFast.packedGroup 6 0x341c6890981221c7a40bce411c862fa44848c3a8eef02cc40b81368ddf2fac0ca86ee8ee3091402a85808d9f2f9c1f2882d193515e65f1809906961b3a191c35f070a38dc6d583650af225fc7348771064633f43bb4d018c3e184a678cb8f162d339e3e38c38997b0f7c65e4aab820a11024e6c87b155627324efc18b13bd33964ff89fb15d1336e4ff8a20997b15cc31f86f31967185c3094cb1817e02e42e04c31986216f2654c26517d50f561ea8c1a8203110c080843e8bc30ed42f04c9f86da106261cc9771871320e3e38ce4955711345554c618a621f5a62ac265169d1e063c08b328c9f16ac5f942e7889a114c173445b832a081222cce931d2a193c69482eb08b2116a176c95510e21c52173c2ed05cd2aae1d9844886f72aac1bd4c51813a11d215dc3b50409064e3618192856b0ad415d82ac97bf256c5ef4c3b849e0812612c055088530762ac8553098905f60be818f10c5303e1e1873085b70b6c4b44b738f9a2dca2fac0bf019208e220cc1a305810bc62fa841885db0bc4176820497e706541674b9b929636aa4f6c05d06de27b24f1c9e713c6151239ac7350e7232c45f543c98f3a0f244d88bb714751c264e5870896db1ae45fb4b25997636ca574c2650d821a0a50dc6b90325285e0578a2c888b0f0c4dc84448cb7196c5f5432f8c3e0cba099c23302651a5e37980d50d2d27f60a28c248edf0b4c3b749ed8aae2e6a4e6c615117701542298a9c8edf06242ce45238a96148a34bc3671175198e74e83548bcb24ac62382ee81eb36f46dd8159161603d45214545961232a458243e997d62edc1f4441b9aa60c42022c0450c522f9a0b0c9411669057e4fc89fd0536167a022cbeb008a350c1a9815f13f227f414d81611b522a9c4e98bbd167a2c6c5708c1a82c32fa460b835302be01144fc89fd05362fac5f3854513aa272c4e98bbd1ae215fc58d8c1b031a17042ab8c490bca15144e58be9182e275402289f117d60d4c0af898b17c627e44fe829b13a62c6c2bf8bbd183606342ab8c490c8a1ef465e89ff17ce255c3c58a230bc61d1422784210836273410381611ac9179619d869b104e00dc6b38273183915161a9815f008a27e46a189fd05362f9c2cf8d008a330a6c6db42b18a322faa0e5cb4d0409057e5f4864317ce2fa45f581cb0cc6058c37989ed0dba27fc4f889fd0c52358c1588b3d166a1a5c4ea89cb177a21e460b8be706761794135869b031608345688c9f15822c1441283870786057c624854518011a5e2fe8bbd1b51137e5b68b3484473db43ea42218ada1af434141d592361dbc5f941cb97d2198c4f689f113fe32f41588be713fa1bd436e833b0c0a058c5f58629031626b44c588270bca083442687590e8a0874110822310c60fb407781cb16de15ec6e641cb8c86358c50d8a17143a0f942f4872b03aa137c5928bbd03962ba458a88db0af62dba26fc0fb167e15640ef8ad10d2e2c241e184e109be1ac403689690806111a158cc5b17ce0cec6b0862903161a6c4d6866116ea083442685c104420fb4034806d0562147c51646638cc62fa25f9c6e1197508365f3833b04192b2e5658b3497c30a0c0728328841b062c106486d87ce21b24c7c3e1131d2ee67a586e31b612ec604481f296f30cec45e8b9086e3000c694434586e20d125b8c95719fd2cae36083910d152c5e1ea8a0c959f29fc56747878f0e213a469c84111a5290e6e88dbc87033ee41c0488988de2222496c3611259240e481864a946328547ab46a39f760e0213fc27f0d451e1e3c38a431461126634e846f0931289e3608a26959f1ec469c40459a86011213ecbeb0d8209f46c9437b933a27921aec35d06f52b1e1b780b10a9e34da55bc26b06762dbc6ea44cb88de132a557c3dd16e12a2e68683bb054129a609a836494bb3db43e04a4b81561c7a51fc8d718a5193680e902b2082197c2568371068a2a2c32684b1207528de237812b09b928d602581f293db1814022497f9cd239c43b68ab6927b3ea47de4515a076145248dce6901bb1dc465d8cfd01b90b9e4bf82e712d11ed63da8d3291b33a4c74a864f19e101160228da491472ec44924877978628fa431c01700262fca42dc015001a315242ac95b10a921660c8819f155d1f760b98c3a8f7f2af446f88628ae315c413387dc86ef1efc1bb42c5858a0dda3e4c7bf0f91124e16287c886e3124c1b8435d89260d723eacd1b0fa920f668d8f948f83346c7c940d981b2347a1aaceb706a91e9e7268d1c8d932ee43648bea8f070f7464145c58b8a2de23bcc26d10791d0e3a18be28ec727ec56947599a2e2f9a392ca8d0ab20174221461d82e6187237ec9fd0f051b462be8d548bfb2ab446c434d8c5a0d32069c77f181d00be069802e81a3034462843b187360ec22f9c62b0bf9156e4758aad10f2156a187c05f061d174e02f8be10eb1147e0508ce685bb1de416e43e990f20fa2234c34b0871117e58b90388853014c0ac813a87d32fac3ce86d084371a6c3404141875e1c8a099c3bf027501165f380451ac504b61f48c60814702442e940818a1a40fa022c98b0102028c022896117c5022604f808881bb1e9c16e4045808a262a066c9ed053501160408be30f7a04cc51a8be90c6a19140518be706a60334040835301ba2cd45f38adb146a0f7459f862b17c62fa460b80a30f16) (ReplayFast.packedGroup 6 0x21545f584988e47225455c8e271682185c1a986128d531dfc3e145b79caa039407485b7030638c22dbc31d064e03545f1831306121aa434d8e2d1c9e2fac53f80e501d203bc56082a7013a2fa4391895b0e561d047188a7f043235042b88a7904e2068c4e589d1177a29c45988b1b17fe15641c3805d120e110c2db8d5f06a63602391c31d06260c2435483271c5a393c06a8be314fe03bc5f38827041e1c8c6e58745104a087439583a71a02250446d8105022e358c60a8e5796b231aa72ac3271c9e2fac18e869b15ca394e4fd8d5099b715fc60d472397ce18a41d088db008a26641028105022e336c3914e2d9c5a39460be8be89c5b03a40728e2c9c9f0c7419380e90d362cac4158be8873b0e740a0488197d624ac4404e4d843238c255ac03f1569392e4b982f69bdf272c6f74e498d320fd41d58b150b8d391e5f4832f1c8b22545f3428593a60a1271fc35316b22a726dcc3df0de632ce5f484318c7e32ca0c3c6991aba36e42188187040936e61d48db89c7b1a6443e4e3b8756370a71cc3a5082926a65f3861f0aea26a271acbe9105a08ea719c183002e367434d8ac089c711bc1f284e29c632dd4716c1f3072238ae1d08d3a87a71af41e943eb87d62452714c5df204d037e12f8846806b037c01a8ba084772fa411d8c170479389e44a8d1c9c4b157c49b4e219c460c8471089d31a39388e55d89d1167d3886190857f16791a1e35d86e904f21a1a70fc82b10890c661358318965f23bc5974e1d957217ca70bca0f14221074190899e82df1ba450d416d82de05b43198a1a8b1722545f483610665047e5f18145023d13e62c5800309f1371e1408d049b5f086420e4cc58186331238fc0991b8d027e35e846f076d022e045809f0e3d1b6619d8dae844f236411386d89c2b18c431e8bf69c2707cc2ba8d04842309040c3821092bf257c10247518c56185c68e473f8e7e1d441424a658a4e29926e2cab91b332d6459a4d578a52355a3b7c25f0edd32a62b986f319c11f7e19d87de8cb732a432d410d821a04742dd4d858efe080a695c745078d2db63588b6c8e332f9c0c382410e31349e02681f284ef15bc13b8bea9a1f129c515853d0a4e343c5f145b18de616c2692c54f18b90c163a28304861b2f8c021830c998f255c6cc4be587b6371207bc0fd01ed2b1e5638bea974f36145f54a3f998e2e9a22dc45b17d127de4f88d24934b23bc5f24861833221821eac17507a925fe4ab8d2a9147281c45147718ee22fa2139c27312fd24de5ac8d2682fb003c0be432f87be0cba326c64d1349218e4bb8a3e8cff003c431451b8a3619fa13fc47d04fd021e243828301b6021a497ca11126d1dde1b687768bcb24bc2f247b593ee1ed23ccc9f70f312166507885889f313e47d74e11812e128a707c01d0032205a706c023003e205a705c3a509ce1292704ca111115002654b8b570011360e5f48051047a01840a142cf9b060b3a361c6c30d6e300243ac6a710e9381e0c58e069b8b0e7c6e288428f231dec3c84e078c521a7a45fc69b117e0cec15a4cd199a204aa702c12b0949380e0c482ac9c030d4c59e4dff86a6110a6fec3870893111c60b844892db25b437f4c0593aa0cba2e6c6ab074617320dcc2d3048206e227fcd5d180a081227ccfb109f213fa6ccc95b1a5636624dfcbe712b62e143824111874a26fc08884a490470eac4114dfb80aa0f5a6fccbe906ce19426fbc2d9055121ce2a9805d13852186439886084af08144128257051d37d62268415081a27546f9c62b1a39116e2c0823b00aa116a1cbcb59154e2fea07bc3a301ee0e5a6f8cab91ba100ae11d802b058137be3e38a9501f537b65ac8ae318d5347668e8b389bd72d240208be68b5303bc3de85a8983f190c02e8d1f183d01966318065094d37a623989fb094909fe047827e995b185c6564dc1890237026f3c38705ce364604b8d909bb72fac45988d7056137565048afa9ba32d646e6c9cb17f5135e00b801107221b0426b45b78ab216dc60b84469057097c0c1882a9b9315642a78a6e97ab0cf434e826b17a9371e135869d0185370e2298dc6920707544818cba926f23cc49b4db78a7a105a26dc3c31372136a352c5390d4a0eac2534db1832a08ec6d2c0c7108d2fce1698bf2804f00b401381388bc71b342f1423997d2081441280bd0471345e04b8d171b212eee4fd8bba94a314f41f284a3094e025c5284d9b889a0ecc6cd8a950b6d366e537853d137d065e5f48825040a065c11c40bb81760f926ccc84d0409364e4fd871280fb01f468b4d8b883a2fc26bcc49f081e353e04e8d4e9ad7318c2f74d65971a276650389d89aab2fa431f8770868f0d1c15645cd831617324d2d027203a40ac4d290411b9134f61d28ca09a7305fc699c2e70559270636089c09a4f0d4c159843f1a3f31bc2204d1d99962cda414c6bd10521d1a03fc39f080634ea038c07f00e21372039c08300e6137264bcbbd192d346e0f984031741128e25184a09a2f02842518d08918739c44c98e8d118504fe00f8019014e0f9426e407b9a2604fc041807b0941344e03880790941342e5f1878b14fe0f42684c0a100fa12825e9c7b117a512a61d584a89a0f238414a4cfd96922cda64dc55301da315a640c1451901117e22f9036987702ac6e147198e322f9a4efc08d13bd1e463c8829492ff))) (q (q (ReplayFast.packedGroup 6 0x2cc3a28aef0ee6104a1e9cbe3065e255c1d58be907a61d14395809d08de1a2c24f84a10812155c25a844887a72fa4218832f17c6107c247877f08de155c5f4805d0756131403d83d2898b110c20983530c563882247cbe900ba2f8c4ab83ab0e561d0431d8a710ab2123c237807a891f0f4c22184130be62ae4572441f80ba0eac5f38ce910fe18a40f9838d0482104c4218387083e01ea1e9c3871ca208cc0f9838d0842210a197c32f128222545f388271a9e214a197c8ff17c6131424786810d160cbc4e98a6d0aae36e426f8353056638c435c8443030634ca197c48f0d0218ec53689d1091618ec53285590d161b2447f83ab144238c41e986b917d608647198183177a0ab455c89350ad60b9c19783530ca513165f185ab13a611bc34084c513a6274424583ab17c6129c631868b0d92297c2ac83ab144238c41e984b517d6086449b8935177a2ae42b5832e898b17bc26245ab94de11bc2ac85ab0d01123e1c6848f18991c8e45784668ca70acc221463b88de1a042f7ce4d083917561d58417195a37ca2d5c3ab157216ac1a982b304660f5c221838700ca38cc1c645ab966a32ca0c9c53d11fe0eac5f18ae5144211bc2ab8e3117d61a2c2538c63043223bc35c84b5083a2ae449b893508ea105c0c989eb1a722b7457389be88eb18ac30b8b3c865f35040c181a3160e2b544fa85be83271a043458c6311c61b245f789ea82ef16dc1d58309112a2fa45f38c110c5221041c3810788de318a012c327063a378c0128be30b6e250a037c53b0082203a012c31d061200940378107128222545f3890b10a602743d9853d065d041e0378025020e01bc3558025063a03bc184890b10a6062c04e8097075618a423a897f0191041e5f3885517d6256c3558327063a0c4c0778309075623fc0bb83ab0d560c74184853b020e261c3b7885f089a2ff20bbc177013a190415380c30baa0b54168818d070e038c31586210e0a1d1442f853317ee38740c9417792b62ccc29e817688eb02741d58629070e36dc63f41778d562cbc6958beb10be113422985ab1c062ff2037c0ed0756255c01280ef02ee11d444a8af317ce1dfc314806f019111d618e832710c62ffa149c24d08b5083653d890682ef05dc5f48957004a0c9c18480ef08620eac68e8723113622645f38699083a18a46b8820b108201bc1f280c9013a2c9a0bbc62b12ae009418980ef075601bc064809d01c6114c0bb80b9187e16dc1d583e5094211ba060ca0717a502e606080b9047505de31580ef004a255c2db83ab01c601bc064809d06120eac315869907ea2d2410384090fb5038e20b853d00d903266958cdc817f032405f823a80df14ec69f406d88261d143668728804b0834315806d17ce2d2434f820d00da2f9c44a830901de0c743158b4902ee2f7c0128be9101221544ad818d0b6e0eac5f586ab052620ac14f806f0a7a1f6a037c62b063a0c4c077806f01e6038c1c785271af101be5378a7114222c8c5de8cd70e2d00960368be710aa2fac1068309063a18ac5a48be907560c9c355869f10560624037864105aa0e1c2098025165505de1d5885517d6225447188f711ea1aac34f8cd9031201bc32082d51a320e1c29e852708261d145de8a6d14de1074402828480df027404c80970bde0e1c29e84130e8a11d2036c20d0c560c9c18e830900da194c5f485b70d320834315831301de0eac03781770756238c29e85271682314c4048d3b08e629920bbc417089a12144218c6317ca108c31d406f81de0c744198831041a01b44ab85b71572238c34c8be902ee0eac037862b1a0a337c63481a317d62a7c5908b2e80df18ac66783270626191c03783ab11c61a644ab80ef165e2d0429e883b0fb601a4718406f97d601bc4718699168214f441d8b2a80df314c40487bf17d201bc03484a307ca065471a47bf83e6085402d883b131e1c2c29e8a65070e29bc239841d00fa2c7c3df8847194e1802329c8530d56062c04e80690ed2194c1d58e07127e23bc2e38b49132a2fac29e8d188ca72ae43298853012e062c355862b074612140a085c70dca333c10246538d561da44298097013a062c3158ccf0756381c2e38b4915ba1b944d68b7d070e08140f9847318220014682853d0c0222fc4ca893b110118ee41283d682ef2fa42db8699041a18ac18e8ccf077605dc1898be90c86194c4ab88e301de191c31d806f00d21ab61f284a28c7707cc48e883b17d614f45a08b2e82ef06040bb406d80da0e8c2368d3a80db0c745f48499041a20dc41a83090d9218ac5d68ba9174622bc420818b1332081c1f2802503e601bc0368a2c8933337c422420d841a03b21d8c3ab0d590cbe0c586ab075635b45ee8c10841b12642db8327063a0c241d58629065e25244a088951c8e2fa44208699041a226c44c841d15721a645f483ab0c5235c40048837106a03bc5a0853d1506105c41d8875070e2d4c6318b3f00de2bcc46d8beb19be0f9431d81f2841b214c0c5820d013a2f746db8994865f0c2419380ef09320c7455c83b1065e2fa21d8c99f167a0d4c1d8895718722ffe5f58a218d3211bc360868a87630eac3148d7110a61aac0c58069012e171c3728387040a0ec44c78db7020a07cc6d78a209683226c44c841d098a082c3ff888b15e5241e5418a5710e9236e49780d3013a214a24cc32717ce) (ReplayFast.packedGroup 6 0x221e02e8c3a90b300540068d9d13bd1bee5a286fa8f9b25c46ed45a98f7a16a45f18be914920864068867b880600d471845a98cf622542d48be68daf2c2c38086d70c951a5e03a82048cf72fa44e483530f9a01740cf81a50aae1a5c55c8bb901de24741e183b30f8e1ef44438bbd141a21645f18b370d5e0eb456c8c810c5619ec491846f1a1e12dc45b467b81a22f7c61881890cf6032c2dd4bdf840a22ec2cec3e108062dd44ee40cb819616724e4c19f034a2ef434b8ab917bd1f3634b8ab916b21f344e48bdf99ba335a3e6c69715722d643e689cb17bd33765fd898a8e331c641df46978d2e335e3de8be2948f139c52346978d2e2fa2491c7cd0f9e248a5dcc7c7177133561a984409873008c61c4bb981de25965f58be90b1301746d0456988d6382a0c7c9650e6505ee0bd818f0b1215a20ebc04300821c120e2c1c503ad279e46b894f13cd2ec646a8be88fe32ee43f88da285cb0b945d84cc181de1ef41944b7f89022dfa3becda31a421b4c3be4cad889a114c32d48238a76208a595cbe900ba190c59548298d3a20a2653c1f3006e346a586c0150742359a281c8f30a05220654288808e5f2c3439745878122161a36cc3670db1326627e84fb1801148e1f386f10c2510c6012852287bf0f7c2184a67802a004c5334c8997c61ef4511492393f633c22f4c9230bd124ae07280a285b324ac16c8bea949709d4525428f97ce2d241474c6d8a7a149c67a4c3f9e961b8c3e94c39803a0ecc2714c37874e0812612c35307ad1d9e45e876697971bdc5e54c19918636b260acbe30f7a2bba2fec68519121a0a0b9c19102e617f25ffc9d507ba29f25fec3e51c220812285c8050a1521164228bef8d822fba50dc645143501de5f580a900ee0b225f7c46f08fd2f964228be8908321045f34bdf85362cd25ebcbe91b622faa316c9b719310d0e3148e4484570d0c36e862d045520fe23e883e96bf1a0455f85731b311f4637e8a7f192d1f2e3e587d10da63d5a5a6c6bd18d90e460f983911ae5135e2ab80b10772135a1b2c35f06c9043e087822c96830514053814296572fa40d089da959b27c45664b279c6e36aa3c0cbe314fe1edc3c04b219ade2faa58fc46f00e12c064e9861c861300840118308917f008c00e88be95df34d45f14ae79606332c5804aab8d7a15b43b24aa98c4a103254fca830ac5297e2018a65107527fe7458ea092a71c044a949f58ac629c45048bbc905311bc41440a193aa333a03bc077014213720cbcdf9032d279e4b8894c937f11bc34e84a28613152c18449ab904a30ba4d2c18f0479265653f897f8f161fda4afc69d003e16f4528494192ae269449fc77f125d24ee67b8b5f043524762ab8936921703ec53f89d304e229c2483cbeb0d8226aa2adccf70ab62ef2427c84f0a8923de5ac89cb167d23d65a4846691b7333c23f407187ca081403884a2917f0f941d283d8914f27ec5b1488194f629c2429c9d507be36a2423c3530c7e119a15fc94f1c950a1e36481a3057e0a1a421c3b9108521160ca8241047516ae6f5862b0b55210601f82450e351dbe3b78be8906b256c44a8cfe8f7f2b1414d8b708f6b2c4c5538b028f6729fc3da8bbd0ac51dce5f4805d17d206743b7c643058116ae67585aa87371dbc5de4141873605023b7cc8b0d5117fe55f85ff19d91da61c38643184a257a32cc0651821194e5b08b3b15dd18ee4bb8b30803f008c00f8be7030a20946b6461b9ada09145f341b38c8a06ca2fec29b1cad17be5a6809700fa033a222cb0306a611122e3c659061d16f63158b49109916de2268e38855f02e415780bd817a031c11d45ab8c5637ac2074571966a0d4c160456394de3304536451f90e2231228bc3a51be9131654886a9159112665528afa891f22642fe442b86a6388220fc89b159110661d28c108813106443543f786a62f5a012c0250af615f45b743d380d2127a197c44d08a62ff218ec9d113a6322c58d8beb0627062461b430987ba37f210ec9cb1b89086e44a8bde81ff2f9c314832f17cd009607f80e5004a2754193831d06260f7c2018de304320eac2ab8ab917d2017410e8353126e0b0405a83c30bbe068c0cd8beb175e1a6458183091136225420e8be704363062184cd1d0c562b442de421d91c6086459f8bfb166a18ac5f3889b0302126420e861b16f9086e314861a81ff039401283d308120c24077831d064e009407689d501aa2f8c10d88a70d560eac5f386291c0e214c0c587690b8e26645548097040e2c5428f83ff07ee37a42528a6b01fe15645b78d4117d2068c70f856304390f4e4ea83df0806060c1e94409804a0394201857117d108765f3805d185e209410e8aaa87a7389c5a4862b0d3d086e53f8a7d14da27fc10d432f908220b41f2803f10fd064e0288cd482ef11bc28b40258d560092083cb0b119233e440b402581da03940748327063a03bc01281070a7a05dc23789cb0d0237142ea87510856184a083c9cb060629bc237863b13ce1a0444d8db909bd009601280ed01aa039407485b7064e0c7418980ef06120cbc184831d064e16dc06a80e901ca14f40bb819313a617541e983ab020d0f4e1c38e511c610cbe19783d3004a03545f18957075603b407280e9064e0c7407783091136252444a817717d218ec5f38a6d14ca18a4579855910821dfc44583d10e56)) (q (ReplayFast.packedGroup 6 0x1043a28c1482c711bc2da8527035e20b42da853d0f7a0db44ab805f0a6614ec0f18163139627541b689770aae312441280251385058e5f5816318a2078c4e585b50a72319429981af105a14f43de836d00be2fac3618a55018213d45f586c3036e2754416824304820db402f826b14360b2434a8a9d1ada1a2c1a98abf08cd058e21984f510060f4404e84a30d2a058c0b744f5864e0c02219c36d14361a5446241e38b6a14e429981af105a090c123853d0f7a0db402f856314de156440d8b6d09c201cc1d9882483bf06ec20d410f8212043a0d7c5b50a7a1ef41b6895700be149c632853b08660f5c2b2823d06a6068c0d7805f06da13d430283d6835f2a9c47a81df154e1ef44ab8cf3035e23dc0f189e1150e2d1c58285a31626258c39487851a95077e0ef805f06da0f5c3de870b0c521a6446d44f5886616d429d85270a7a1ef41b6895700be13041eb8565047a0d4c0d18aa711ea13d455385270a7a1ef467988f713c22b4458244f58ed613d40efcbeb12ee25c44bc848f03be06dc5de85d30efe1d840e08b850e55077e5538da914de2cfc0da8a3f0ba6077c3b08729054a06ec182476b954e1ef44ab8d95036e2744233872b0efe1dac5de44338b6a14ec63285270a7a1ef41b6805f0c520f5c11e8699196210cc293853d0f7a27a4679443391b62fac4bb8daf18d2100c0568025086531a62be8c689b5f155c6d748db86da255c02f86c111b6275466786ad07ca02746b683d10e8a200c3658387084a141246dc56314de156446d842d138136be6678c4900f608126a9c3e51ad9119e0dd8467061e354c1824d95957229b459a8adb036a10722e3c5c70e9916d62da8d948ed70a6c3b54613878a184a6ccc3ab0d32129a5c2c2a5060916d62da84c10e8a18a41d5820911722e14657c9d51c4d119e45c8466955b0ce465744c186da017c260441b88360c124a3c3c10aae307a31bc62b0be618dc54e484181aa08b205dc841017521ae556886a918b09e429a45b5928e16d41d580250afa15ec41f8ca68b6b366402f89571c0e2a9c2da8da0893f0eac34c849e8b6b0db447a887116920d4c46285b507ad3686314884d1c16007c34e8bfc9b330db402f84c11b2b20b41d584a48bb7176c2ef82c09b2302cc45b4d878346361a494c97912e224a26bcc279188535de6b885091b851fde30b862b06862cda11bc7b912b61d043fb417582ea064411b4b7d93f62df2557c4770a4e2aba0a6c14d132935ce3718a5c8adf3a1c2b78c7c9adf39a46724d6d894e28ac2508be3013a14f44ab872a9abf2c2c40b451393aa15642898a6a8a13275429e850914d91a3e358868f0e8d356656c8e69118534060128b508edb3cfc3b6497f92ae25fa1efc57307bd306e101829b183531ee1b38c4e85932fac1c382c912d116c623785b094531bd4680455f8d32149c2af46739e8219ca18bca29062d11c62388c7a94e714f42938a729a9f190c66f435796ae0d5a044c0e504d2022269fcbe70c3e213269dc61f0a4534e67cd8d5885ab0b546c847c194ba1f04369c6d31ea534d601a81f2856f02c415b405980b20c025ecc9d317b12ace2268ab298a32fa465e49098d5a1ade5288c5085c702bc2388908859302a435b82e3059134ce22683a70825348602c81429a331b046e04a81950214bc1054cdb93a6336c5de470786a608cc38342f192d20b9c17847a78ba22fea1afc35f0f4e341671783649a0303b4678c3670651326664c88248d7f1b2435f8b0899db1acc35d896885270a4c5f44ce59bba2ee663e866f0ade2ee266fcbe900ba0d9c1194cdd86ca3864273c33b08090a4e27584e70525335e6bf894b0801271e1b789c689e70d4c31f8b3c89df209427784f318010b7616e878898cf1af41e08d94846f266c4ad823685db0bb45f34993880e264a5efc2710e250bf602e82fc977339f46bf45c38b86319c2df44ab895612ec34149bd996a30c44de4bb18d36339209ac1350f4e29a67178a6894970e146c48bb11c3116362c68bb8858b002c20387a915b20b1250ac00b080e1ea44c982c492bf11bc4af492392462fa2422c84517d11026556840886a32f7c1a847c19ede1f0241ecf6f10791f567b787d492df3db441e47cb942a1f2a3dfca151eb11dd64b787ca8edb25bc7ac43559d3e0d52337ce9f1aed036606c8e74880f036473b400b81b2002a192c3250ed910061928774870b0c94739435f86be19ba18ec35f070904d609a866e85cb1c44172426d84da0c7207cc8d70f7d03de07c80f682db1004203400d801a292a03fc01500fd05a60b4816c9903100c71849df8506277a533c3db1c55280e2be8dc6806b0f8401a4861834a21821eac8f107a9028e07380a2823304645f144838906299a281ca030a0517a62f48be2961b0044586422b8a7208aa45fc3b3117d25b65a58a8312d927ce0078e3286f727cc1bd4c1995222a9453b486d8de221b25dcc7a917710b166d682c49773306416249cf939e2ee25efc13507092ee63aa861c95b32fac73e86e113fd2ace1d386cc92b32acc4ac47b38f7a1eca421c46d108501ce0538073027128360cd823c93bf068c43c8be917d60d841ca40a388f2028a139c01304e5276e0458204880f0e1c2038c308abf0eac23b8d6a86e732641eb41b386e6157c0d949c98afa2772491c18d18361c5c5f581a313b5) (ReplayFast.packedGroup 6 0x1c2c316820515be040c49b8e22862f10dc23387bd0d760c5c54889f50a7a3664297865500be2ef456481b50d850c5e1d586990c521b443de843712ae0c5c10b88e10efe100c41a806f1a1a06dc5ba872b0a7a35aa18bc6bb07561a6421b84670f7a017c5de85630a7a38ec6318d990a5e2afc18b86c38b3e10ee11586e906a610ea35dc3ab0d32050421b84670f7a1aec54889f50a7a38ec6318d990caa174a35dc1410da210dc233805f0d76085c3618403006e2a6a35dc6990282316455f83ab0f7a017c5de85630a7a38ec6318d99062e0dca32ac8e10d51174e02f8bbd159206d41b9446791be22645b84317836a0a6c2e9870b0c5a1d841028655000a0c5a1b9c69918b209e42cf822b17ca32341a982050d760dca0a0c7bd086e017c1b088e3140e2dc441a8699036a00945f383430da20eac3858d7708ce085c280888b194e100c0db80b3090a15ec0a085611a5e35b2233c02511322ef4564829b179215640008c3b194d10ee23383d6886f251401c4027870e10ec21b83db081a02d40f980ab004d1dae10f824f11a11d7e29784a68e3b149c23345dd9932129a2ecc5dd0bb20b02317c62f04251c3e6d1883c8df31d146b646c38d32378234ac5270756168c6cc8bf51586304228ccafb1baa281428c430f813a0c3a344cbdb04b90b0e55c87bd112a2fac10c819b058615c40598e091779187e11985f3186118165c688a28a232edc28889b7161217fe57381a307ed16d61d2840c8b470eac34c8c628abf07c4612455d893e019c09b452f8c521a641d58dc318c626f2292c57d0af6148e69a808f8a76023c24f44f593aa100c0cd8570895f12bc74344df9e7e0452260cb590f4d12be6c48107070912ae2b9861707ce157a233c3ab0d3236646318c98886736242b7441b9b123772187c0411a550a662a78beb04fa1c4446342418ff20f920efc0a702a604e20dbc1b103bd04563df87c0821309044d2403986da017c0848be7022a27540db89d1061e200c4bb8039022a04245f3805f06da06dc18789771022200c3de889513a227547048299040608641f9841a807311bc3de88e517d610cc10b80390afa3322219c57f04060864447841b83461ef4472846f072a00e601287bd12ae320401a8ba10072342c695853d013a127a187c9cb12ae1ef401289d113aa31ec18082fd0aae2fac05980ad189204843bf888b181211cc52b869d12861cac599874502b22e845fe830582fa320201cc0390e390a7e5aa8b451671045608a810917ce1ef41b6805f08de225418786f50de60c9c374831f0dba0a7c4bb881b17d62ddc537853d1b3209341eb83530b3e137c664429f86da08b43de8895075634743158b49060a106c1d5869908de0db45ac859f15961d940b1829f0945106e2ab82fd138602b4219855707561a64237868f0eca30c425584cf070e36642518a2b08820c4629e8310861f04244ab8be70f7a2254237836d00be0f7c34c83ab0836200c4bb881b11ca2fac51085ff0af615f43c18a6f0a7a097404e830f1a5633ac064441b97ce2254012841b1692347220dcbe7112a08b468e862b07560c1420d8be7112a1a64237826b16bd106e2ab82fd138602b420d84338afa167c2018706883702b42ab89c307561a6461887651bc60e1c2678281080611245f44311813a18d46b48b32861f021469a4305912a3474315822d15722fec2b8855706a6247465889c305930f5c1d98cd282c712bc25d8136822b1ef453f811512ee206c5f580fb14ee27ec68c411586da04245f381150f7a29fc6e4805f004a08b446381370eee270c0a68beb015a30240d88745037a058c37a858314f1058e0a681b10f7a29fc6e4889500be058c2bf8e5717f60f7438341bd8af615f468d416394fa338208ac9570f7a1bcc2378a7f1b92017c2b98617004a08b4463814d17d606c408a86170ae629f46a18522822b1a242c18a7910da0f9c40a85231a161494296815b1c29043e5f580b10d823152085cb5915b50426237816314fe1ef44ab805f0216043c4018977103620444bf870f17d630240d881090a5e04540de89d5192e2bcc48a82190ef21d7c64041bd8a5e29fc3de8a6e821f119c4ab81630f16017c1b6810b021e30540d887bd14fe06f41888761054a0c1420d8e270de60db40f1c0250fbd042e4ab81630f1606bc3de8a7f037a042c4018977103620444bf870f17d630240d8843313aa272c5de830f043200945d08761054a15fc18284c1111d042e233810b07ba078c3de816314fe06f41b6805f0fba34444fc829b1a3a106c644814d1081042e08586f51029042e0b18a7f0f7a078c6e489570f1606bc1b6805f0fba03ec68882c913f20a6c68e862b021620941eb835315b629e40d88025191237644ca44c193be3202233c7bd02c629fc0de805f036e0c443b082a508ce155c1b683051156009445a88c70eee2fac6048cda88cf155c0a68d00883706c445c841a829b29fc3de8957029a32220f1c16314fe1ef40f1880312ee206c3878beb086615cc3798c04886729fc3de87fb14dd06f60de81bb12fd078e21989d50c3e255c0b1878b035e1ef41b6805f0aae130412086f9014e29140f18138886710cc1f386f1102910ce0b18a7f0f7a37244ab878b035e017c07d84c10592209430f8573074e261408b8d1485930db40538a450aba078e0a98d0a835f))))) (q (q (q (ReplayFast.packedGroup 6 0x14ec17b4049912a114c55c88e3004a2dc43de83ab009214f42ab80b11042050c6c1815914de29c40d181c51665012644a804913aa2cd43fb8353081a011c2c040498c6e01220e2c3f103890c265f1819f00222f9c4f680d712850bee01a853b08de32040be8e3c85ef015401e845309ea18dc20840d7912a238c4aa82f712f6035c3e38b8f15721bec4f7852b079a2e8c544850f115e1bfa008c2fb033e0d84008854b10890bee0cf82fb1572028217dc2fb0a3d00460cf8309157202841b0802517ca1b0427b80af002102863b883530be6028459a43098a3e067c1b086c105f6226444d841d17ca1ef4471884509ee15640598ab11c122bca17dc899113610743de803f08a638ec1d583430a12104a13dc3b30611067e5f5819f03b7076c729869919060d9c2ab805d08de291452380ad1a020efc0be80171a69076e5f18e531572238c34c8c830aae017423785830f7a00946c88c571c120eac5de8bfb126e12dc6878d6d0e8210720cfc1b511c62fac729846f0c3e2f9c3de81db12ee314c4a084671136067c4e88a0f1b1610ec58b853d0d5e18a41d58d0f01ee03fc65882fb1c69076e5f58baf11c6187c3de80250aae01746c8827b06ce270c45b8c7b17ce076c23783b683b72ae4729846f12ae1a6403780bb0756133c0b18937094e128c29e809d07a207044258213000a361c0ed40bb86ce155c5f3862907561c2c3228635085a2f9c71a8aad017510b62708d6d085a10842ec470b8aae37e466f83e514a601c22ecc7450d950ede02e83670bb2190c1db85570eae065a30fcbe317ce0d0402088268073003c5f180391a990afe5f581951b4a08f201cc2bf00721f1c4718857112a035c40d897b15721bec295894317c514ae4fd83cd14e10afe5f3851e81af238c15f403991c6035c5078a11053600e45f189fb128500e601c8b7081af1c2c44a8ab900be155c0078be301ae14ac6df832717d62d4429d836717e2051c32e86710cea21f41d5861e8e172f9c2ab800f17c6035c29586650cba19d43148341148e04fc469452b9aa21b0a292c8fd18ed0b6674a82d91d2506c600c801b08c5035e0d88be301ae153c24083dd0a5506c64718be303621f1c385889510ae25cc4bd881b14e22ae437d8943079b2e3c5be8ba3079906c60d88be300be1c2c44a80250a4a394c361452588de1a645238ab906ce313c29283ab0c3e0efa385c98b17c51b0e4f68bea8d773cdc26f465597360d7a317cc47102d14a669c85288ba73e1c2a68ca489ef11bc1f28a2c85232d4c5a1872e837f33a464041bb8ab2347c14840cd95e603320d8cbe3036206ec0df84f70b8f01bc5f344f7969213da0d8c51f17ce21c44aa8be716921c2444a87050362171c186451f97c601be020853b075601bc6378ce28a3b322c14d820306c2102228cc94f12e2246439944f792aa225428f443b883a29b2219c367004a08b214ccbeb05310e4e66f89da86e71df47c7431792923472187c2290b290c06124858081bf0e4c0d180de85330dbc14c42879cfe10cc5f54241870a252c6c442378da230ec0f941bd913e18ba0dbc9491669003e00781b58dea149c23b83dd0861020e3c581ae804f238c6b2400f997a10dc23387bd00be003c4e58027121608dc53c855903620534012851c80ff272c5ac821d0b3e3322013c00f0f7a27a4679853d004e11bc21b808317d6155403f40f79b3238ec1f240838a7a11bc21b80f700ff2f9c6d040278f7a11bc4e58b59086e119c02f8a8d1baa2bec28c85631592281429e8215036a1d5407c86990756168c6cc859f0ea22b2c5f58c311ad626f41b38026801f01fc1b3843701062fac3de8555004a005c5f3846f036e085c0cf81bd194e25040078a03050e2bda0dbc43708ce020c5f588d716e21ef42aa8957177a0a6c1208001037901fe21b8467046e009403f8c7b036e053211bc7bd121629fc402881312fe1d4c0d88c9680ff009421b84670f7a242c53f878b00be155442b8beb11c20d841808c97100a08da00bc46f002e15ec03f42418f7a1a645f3862908de207c4038a6f0a7a09746cc8e3b061e1b3a0decbe7004a017c17e81b71a1a02b40f9810917ce11bc3148699075606041208d6c81070d8421b808301ee2f9c0de8217004a00463688c810022329a0dec43708ce020c07b8be70f7a255c0de83ab17ce18a45de814111c60bdc0da841d14d635dc2ac8844837b1b442c484d716dd050613c8be7004a1a6436886c108de3234341830b0af603fc50b8ca681ef1b0423784670f7a215c135889511c623845de8361004a1a641d584f7191a167c37486dd06a60a4c5168d6d015e1d140de408388de10dc23387bd01ee10dc1b0814101061b0423784670f7a215c135889511c22ef42b1853d1b3213dc646859f0dd21b741a982928107020c5f340f797d62b1407c8bbd004a2a8c5028a6b0a7a15645488c57097e3662041c36100be1b44041847d071a100c012891481070eac34c86290da21ef421b895700be0c5c10b88e10efe282420188350d52222c037802517ca06dc0598915194e1cac6b6856116ea20bc29e808301ed0c5e18b8aa707561a643148141086e119c3de805f177a158c29e8e3b18c636641b9843b036a0a6c552870b0c5a0e1c1028adf082e040c711851319a910ee21d8b3486e72a9c5de805f06e6174c0da829b0ab2) (q (ReplayFast.packedGroup 6 0xd04020853b0136051404a80250249026e020853b0b6e09fc553802f00ba0dbc4128a0d013607cc2d5898707322cf40ca83f6823301fc5f581190f8e27b208cccbd00fe047c5f38b4905da25544e889d3191625340e68011004a300c0218aa711ea2d5c27986fb10e2070c02e8beb06de14ec28b81e702320bfc20441198a76010c02e89d113a6322c008830d0e9a1e8c3b583bf023202743e1851c83cf0734021805d17d60dbc4fe875b13060a942a8830d0ed6095c1df83870d2d047e65e8aa719fa171a04dc27f138901fe03f8cbd0022026c44c889b154a047c04d889b113201fc00881e70f7a2b1418884991592156402e8643183e1bb41da83bf1a01079e2bc807e823f2a9c29d85790f7a2b14188888115e60a6c5648a9f0ac618b42ac8a8f00ba1f841d68367004a16ac2888d91167e079c28c831f06a60c0204dc07f11ae32f4008848f01361ef44ab800f158a2dc44f38341177a25e41a1409b891e01fc02088d70022047c5de8dd712620d04012809a823f32f468e8aa719fa01fc31580410a76047c2d583a5104a0d0438d4343958a2a7c2b187e714f61f941428609166e2d0c5058991116606345c98900823f009408f407f997a2f9c03f431f8f9a2faa188ca910f7a25dc4318ac508ce107a0cfcbe70c5234cc0cf43098a4e106217fc9d107350b6e25d84a2858702144df405780ae0faa008c01118a10afe4498a988527155c02e8b4084eb14cc6cc4241815a0bf20dfcda714d1067e64e820481af0c7471b865506fa09042b7406383260812024c9e300672c5445f4011809200cc0088b491c4e274444a8aa7133e322c4ea802512aa21c40eb8ba100c601fe0cf8b491c4e275444a8aa709e622ec01285830ab6375c10b855500ba155c17d87770ea5018e5f5836104f205b45ba882b1901004600880330092018c5f5802504f21d74664803516e9018e0128583190631ec02e855706ce051c52280b3015a00d417d8c810ea605f45de83bf1c4e0e9c02ac62b139101262378011006601245f5807f04f20d840df862b00aa27544e889d31646322c0b68beb04f21b04012836117c61ef434c83ab15ee035c02d8ba1009a0afc3a28d5280ab00445f582790d820d84019889505ee3324031859f00b60f841a98055153906fe00880330092225471389d517d609e43608c8d0dba1ba41b082f719922afc2798b3d05262f5c5168387015e38fc02d8af682db085c1ca8c231779035e5f187bd14fe288c3a28cad0825018e13c86c1191a1b743748cc915ee167c0578353052628b2024cbe30f7a009444a88630aaa31ec1b6805d0aae270c0248b49154e067c71388f513aa1c1a024c46f17c6225443180250f7a15541b682fd015a160c0da88d70aae01744e1877701ae01241d586991a3a18ac63d806307561a6417e80ad00ba31ec1f0840315ee2dd435886b902c60fd435284a7094602d4188406380c605b455f859f1cae1c1a0b6cd6b02da26f437c841281af155c02e8be30f7a00944aa89d513962ef4624877f1116295c00b872b16661d1406b8d1b02fa08120a6c2db070d050646488cd0c5d00ce00881410065052e7cd814c8067262c0128033002e2f9c68686d8806700cc0df869908de1f1c5f380250dba0c2c00b83ab01fe129c6b684a30a661d14674887f194e091c1218067029508362a583dd18b906fe5f58be310c6226c4bb846712ae1f1c46b86fd1a1609c453f8af3053615fc4198a77121e227c3ff82b0829b1fd40a68fa682e33e6c2a687d6829b25bc369883c82972db451641498dce286a05dc1710d6228da019cbe7004a0d9c3ef8011029a1a64237855700ba009445b80ad06ce270c5f38d010dba0c2c0198be30f7a02ec25d8d0d19020eac6b6874519d100ce34c846f17ce05240a58a47104a1c6443f862300662db457b414d8aae017401288b7015a05345f18be7068234346778c80829b2f9c01283670fbe155c680814d0e8a017401288b7015a2f9c1858d0d037d076e6de88511b7501fe44a827900fd07161ee8814833f2a9c36341798b0a05e2089c8951696347206bc05102b210ca042c3e500a2058a024cbe30f1629fc0ba8a78807301442b240118092067c0088be712aa225455c86fb07ba076c6a6808508d62f8c1b0803911c600945b8858912f625cc29383ab16020d0c0e283b70225021655c88e3171e2df45d48be3112a255401287bd16e227ec685896d0b1225cc41b887480930c240cf801117ce00942c480d708de0124042805c838b0eac55c8be70baa217c20b89d1041a1d143158705086a219c6c24113982e1134213842308a20e1c22d8c2717ae092c18f82ff11fe3342042c01117ce067c44a80250b12218c55c895506c20f340088be7033e2254012858910c60eac55c8361010a00d427a81c508221b0429d83ab112a238c3de895506c211b463a84710d3209d424e82c3022616ca208c53b098601521e6c3cd00222f9c55c819f06c222544ea84f50ae202bc0ca83e50d8228b21e6c3430a7a0f3402a86370d961d1421a82790d32027415f86ac879b0bdc360434387560edc02a8342876f318c32b82f6868718dc20b42f7815213ac51641c58c6e1b3202ac451070e065411982bf047619142128421063e0bfc1258c2711fe04aa024c01117ce067c44a8309004a162455c803916020d8402a8049010a) (ReplayFast.packedGroup 6 0x2f9c02e8be304d60d9c1ef85190b52009444a82fd0cf219a42be81b30a2a281c4408ab9148223bc41a897912e2225437d802506ce2ebc02e8335067e0cdc15e89d501c514562ab824113862dd4201804d0a22301c2f98205017e062429542fd97d21464012836704d62ae41208335067e0cdc17e89d508061fdc0c1869e85fb2fa42ab82fd14361a6c23785148a570eac2dd45158d16244c26785148a47062437285c2857b155c7138571026e1ddc45781a3057a078439c40e381c6152460e8a830a7a2fe41d582291659038e44a802512b60d9c02e8d01138614441a986350be61c8c11489691ad20eac071451997d20d9c28c851f8af615f420f451d8482320228ccbe917c614642ab8be707be2ae45fd893706a60d9c135869b00ba0cb4660833104660f5c07280e914fa0cfc1d5846f14360ecc1268c8117fa36644ee83fd117514665f48be706ce2ae45d78241065a14642ab89d517d20d9c135805d065a03940748c81043205f40c18d41177a068c28b83870c1e077c3c0451981d22dd2120c36701ca090228bce3f1b02112228ac969089114461198387088513d6314869b0756216c6ef405981d20162191cda71b1e2f8c0b284270645138606c83928793369c1e44081a02a1aec79f88b11ea62eac0178ccd20361fac4d183851f460d147c783431b46197c0d8808088531e6c14a44118a4e10421b8ccbb06e2108a09ec13d0852081226ccbe7067626a21e4c0dd1639084e1e4821289870d3c647413d82a604f225bcbc113ed12b60768aae88f3055c5fb42b797d60d8c13286c10aae02c400b8c390b5a2dbc15b4471970228bc4908b3288db03b4106446789b20ecc2d644239cd217ec2a08e0f08451146371822281bb39a46c783651afe03745f1444d8d82099434d846f0bf910d65c08b7c8867168481d442d934e22f44d7442783b6254a212c0ef1866229c65c8a7c83533f144d140dd920606a406e44239afe09dc65d44218a66089220fcb6f065910563258400878b0eac30b89c90ae61aac2b1846f0a7a35ac41f83c4882311e42c344098e0234a21f8c7eb0c9903767348cbb12a603721f4c36710e500e6122836700710f661b3877287ab39047218b5b102e094c08c43cf8cce19841954087810e32021bccccd207e197c3ec89a316d2406c1bc902b0a290f365ba882a87932a444f883c8877f2d2470b8bf086af25f454b8356873309346fd83e4872b0354202435d93f2303a047c08f06bd0b7e823865e829b0b7c0a642fb8d322682152c97512fa2fe2149cd7f1abe335a009c01301aa0d9c19e83ec849f0e1c67682a483cb05f41df41d794623cfc0b88f5316d2368c3f1814b06b9070e08c83d882db217c4ea8bfa823313ec27e8bf68027004c65e40958cfa30341ea402fa02a0252009c98b002600440178a910f8e353407d89d113a6322c3cc8bbd07d20d842bf82191906239401a816d190100be017814500ba029c208407f8d3212a2017c02f004a0d9c17e402f823201fc01780ad038504664f68118828f225472b8ded0e7e15fa08cc05d17ce004c0088beb11ae2dcc5db8583004a04640898e27168a35340a38559150a2a3c45b88b301661cd439b81e512520f3c349872d15e22bac5fd4147804a2edc02e89f101f629d43e78ae314920c344db8a1f1476155c6c840138026171a021c7350562068c1b6823a8027004c2bd857d03ad004e0088043028e1f1c29d83ab006a35345e489d5130e093c00982fa849f0e3460581d7806a0e3429140438086051c0eb86f308de324a0ebcc8317d5051e1b38147004a0a4a0a3c46f06ce075c012814683af010c02e863f0d3208cc5238204812b0e54488865f06860f341a2408f92962c9a03cc343068901be1e28d6a808711bc03f8043075614ec6418beb112a2554008849f1b32168c047809d081201bc3158d1d13aa274c4e88361130e322c3e18bbd0afe086443383f11a6a075c38a81a30732093c11d40438d3214ec1d58043012a051424e807900ba1042021c0430d851046012856088130eac29d8699083d010e03f83ab0a76225434c89550022235c2c1882308fa11ec208862b1a3a27542048987013a34d424e857d02fa010a208c07f0a761a6420889eb07ea060c2014043870e081420a811d0086171220fc411137a106601e8453081910461d5857d16ea100c55044099bae24c45de411f826a252c08f43d58fc629741ea43eb8fae29745b488b10fc62eac49c435d870a2eac1f5835c87ab0e1445883d506890fae452834287ab32441a143cd895a0ede3f5839b0962409a1dad01b07290eb63f9903c86f30de43f4439b94b61fa21caca5b2061002e00587aa8727002c3d44385a0e61fb21a8d0730f3d0d0e839878c83bb29ac0ee8a6c852b027414a43419692257a192c0e507250c7e57a8be881433554050431191be10220f2c1e5063d0c363168202860315fc60d42ff8f762f62176cb61167617ba171ca0d17d106ee54a81ba857f237430242a59af22faa13fc46f0d1d05ae6a78be8801b0394006416982d605a2137c7b9057d05d60ba8be284c7098c171417b84de05ea12bc1e7064908d61ed8842833306641ea41e786be0e120a3c14700a208b20e1cd6712b104960d18234823f0d446d5411996e62ef204dc5310fb101fe6a6807f112a171a03fccbd00fe2fac08f811913aa))) (q (q (ReplayFast.packedGroup 6 0xc7473480d9118627fc204811e80e709dc606402d97d2155c039802d0751055e6bf8322829300dc6ef4135807e0cec4134073805a2fa4120833b0b2e03a4027c33b031618a455a82f0805b00b45f4804f09ae01560758588809f01cc5f4804f04e60f7423585570d3601741b38025193609ac37a843116fe052419a8bb50a5a133c19b86da809f38640d98e7d1b1e00b42ab8f9b00e62fa402e8f4b1f8a055c65e8f3706ce009468089c303ae1b743748171192a1b8c7a5831d1cd203646d38e19026a230c2708be71e6e1f243e982230482411c8139015075615343eb8b690fc60e141a283430cbe40fc6668bab116225bc0b3804f13aa100c7138054809f11bc02e855706ce009409b82411892059402782b9099e2bda0b2ce691b4e386409a8e711cfa3a1c6948165037e0a4a0ebc6e31e96363c18e8e6901b2369c70c81351186138473e815717d201cc5f58cbd1e6e1f243e9805d005a155c1b380251386090413590471f8a39c47439027202a356c71783e1009a0d94624850d1a520a4c40b86630646325422881d684e71bd428c426d9f0e15341f541b39cd2369c09a8e711cfa3a1c5f58d8f063a03644618be30cc60d54213840082e340dc81c85f10a1a17dc0aa847882af3f143718d8f063a39a406c8da71c3204d4461802d00e6409c7a58be9202a3aa428c8cbd0dba1ba42c68dad208e1f4c79b8c95044604740b38f3f02e2052c5b48bab199a00bc3f5901b070a14a41a28db30686197c81f9037207217c42fc80f506ea10041b8411d9cd2369c09a8e711d0e363c20a8c7d0cde001469487010801041613a8b6c81d703a429540e781ce03ac6ce8b9c81033e1c2a68080805b00b4039869b17d2326c13586f5036500b62ab802c818f0e341398b9c808711bc5fe402d97d204745f187bd197a0ea45f3802d13aa158c7138a7f0a7a18ac1d584d4805b2f8c5f4811d07522f9c4ad802500ba0d9c09b80b3138609ac68087bd0d3615441f6830b0dba1ba44e989d1018e114c0ac802d02aa055c030844310be18d429e8bf707a202741558c2905ea2fac5db8b1b0085031e02e8367004a270c08083a917ce0fb444a895b197a04dc059826b1a021ef434d84c913e229fc5b18105074e08140c4831304da0ab45f582ef018e2edc021410588162a3c5f3805d070e04144b580e30c6a127455f86fb0be613cc0368b4b061e35a224ecbe719b2170c315818d0306388438282170939132602e869b09a612fc26484470dd636622a8cbe900e6017408e8367004a1a6c13581b3026d135641f859c893b1d1468d440b8312148c37285bb157e11d21f6c895197a1ef434d85631c4e14f431589eb0b3e040215ec3ab070e081408284490b7e33640818183052e12742058d1a836713542648684823b09ac5f483670d36017408e89c3027203940748183190104765f4836700e61a6c02e8be3023a27541f083ed01de03942b18b7514fe14f41d5846f098e1d9208ec11d08a62fa4039851908920af4039869b01ca03a45ba81b2898f12f425241b3898e13443a3411d80e62fa41b3869b00ba15444ea83e107b60fb45f48be301de2dbc0d9856302fa29fc29e8205074e04742aac46f09490fb61f681368aa32fa42a8855505790fb612084d509922dd43a342bd86ce017409b86e90dba1a6c15e833707d91556135869b00ba0394074830716ea148c4b58105036515465f480730a3114ae07283cd16dd105609a8e711b1e2f8c7438c7d0cde0b6420a451984d60d9c120832d9ab603a419641b384d61a6c07280e916de2dd40d98d408a2f1bcc48f451189a2131c34242b7878613443624105870e0814082844884d3312443d820480e701cc5f4827d056d01ce5f4807304d2155c1d4442980ce01a409b43a98d3618a40c58025067609ac62b8d0d156a0a9c03382f08743155c193cc4917f90bf608683a9094d04e63088aed027109a65f48073031618a419d8ab51a1a0d9c02e826917d201cc0c5862906762ad468680e505e109a620286ab0aae09a413388bd1386100c1d0896b017e16ea178c33b03161a6c1358b751ace2b04164c523186d0af626a82f08367060c05b85c282030d4c28840e38e4a0404381407397ce2fa402e8be30d36038c33286710cee19d43798ab903660d9c37a8327061601cc477895b0b5222544a6897912e20d9c55c8baf00ba281c5208881057a1a6c29183670aae017409b89c3070e0bf2039c5570482313c039842913aa100c3fb818307e906ce5f18be917ce1a6c07186710cea1bcc55c8665175e01741b382c90aae06ca164c557048201cc16486710cea299c2ab86f506ce1b7437486f3157219dc34d805d060e03bc5b78523030635041c381a30a2e27545fd8a7d06a60e641fa83fd1b310b265a8842913aa100c5fd817d06a624dc1644515840a01841eb4429980e10a40c480bf0b8510a655c8baf070e081428b80611b1906ce5f4836700ba06cc09b80e317ce19dc3798ab9080a0cdc214836700ba04dc4e186dd0dd21a6c33289d505e110a65fd84d3126d0bf64ea84d3088d0bc626984bf08920bc41c341b381c61bd45f483670dba1ba45f18be70cea1bcc55c805d01de0bf434d80e30cee0c1c50380ef01d203945e181b319010bf65fd856314fa0d4c29e83d7049a36620d9c21903062ef421482a681c712b45f48ab90d36) (ReplayFast.packedGroup 6 0x1ebc5f3895b17d2012c44a877900621bd418a86d5052601b45f586c1004a11bc17b8cc904c601cc5ba805b009a09a42ab406d97c60a4c5f586c1195a29fc3d7895b112a1de455c8a7d17762ffc4e989d10ab2122c4e688350be620241d5806c80ef01dc0258be3005a00c437a86d5019e1b045f486e31e96363c18e8e6901b238641af8ea90b1a1f4c4618dad17ce32f43d88f37192a088c53f8bd11f363f148238e71204e4054237854d05ee1f5c606814116d21f8c1c283450686197c81f8ccd175622c44b7816719ca341203bc04b17c600b401886f50daa033c3608be906c22f9c65e87b10dd21b74135869b0ce219d453e8bbb17fe299c2ac8a971512075c03b89cd182e18d413480b101d6151c08740cf9cd2363c70c835f1ce239f47438beb1d522f8c5f38be900621bd465e804b005a1ec453f8bd10daa3e6c7e290470dd21b7434d902708de033c1ab8be314fe1ec455c8a7d0a0627ec4e88bc3064224d437d8b8708e1033e08090151f361b8c7a5831d1cd203641af858d0fa6230c6d68f37192a088c2a687d716d239c4743898909d6025c63e84a902ce3cfc299814b175633343f58385068a0d0c32f903f0ace029c17480ce820304044ea80fb04162874599880c820340543718f4b1b1e0c7473480d91c320d7c2c687d3118636b479b8c95044615343eb8b69204e2fa460687e3070a0d141a1865f207e33345d588b112de059c63e8e931d2a2f1c17382eb00ba155c54e8c490c6a081446c812b0841033e0a780ce810339047218b5b07aa094c5b38d988097005c237804b075600c45f3869b005a2fa4135802506160404131831300e602040f98d1b009a1d1435b8cc482032f9c0258be9197a00c418a83ab0d3605c400b8be3005a2fac4bb821b11da23ac5de83170c56272402e85570c92100c0f98101042a15fc0db40818afa20aa039c3e1079a100a025cbe90d3611bc03981b108de2fa403986c10d3600c437a86e904d62f8c01687b10ce2020441583610d820eac34d8171002e09ac2ab80b10c9203ac5f9839108060ccc02582bc83632ba42be83610d82005c237826b0d360174058864901d62fcc20181f300960e82040c3610756281c5488bc914ca27542528d6b09d2139425c84b3097e18845cf844917e60cba039c3ab0d3605c42a68f870dc63d2c6c7831d1cd2036470c835f1d5216343e9853100621bd47e28be9197a411c4618dad0dd21b745f1802d0f6239c481390151cfa3a1c0398e7d07561a6c0b8846f1f0e1b8c7a58d8f063a39a406c8e1906be3aa42c687d30a6200c437a8fc517d232f482388c31b5a39c45f3802d17c6072479b8c9514ba06c2039c07317d211bc7e283ab1b1e192404089d507c2158c57b853d098d02062ab805d202a3e1c3718f4b063a39a406c835f0b1a1f4c298854d118636b479b8c9514ba1f645b48e711d0e0eac34d8171197a411c6248817010211bc69484591176112431a84b904ea2362040cc7d02ce3e3c49e8bab005e406c4d187ef1b6632ec6bf8d0480e73e6c3eb8b691e6e3254040826d00e631f2063c69b18b215ec13d403180621a6c063846f09e1031e5f1802d17ce084c80a8be91cd2363c70c835f1ce20c7406c88c300621b8c7a584e11e6e1f243e980c717d611b4149cbe312ee086c47588ed14fe1ec44858c970e82142c58040c78f6222544ad8779190e411c34d8ae50afa2afc8138f870756132c29a846f0a6205c45f58e7d12ee3a1c10d802508da23b44758bbd17f61fdc14983531f360a541f08403018e024416d42959f8a3cdc3718f4b1176366c694850d0cc632541364213806233842be857b17d20ae2018c46d005a2fa4109800917c62f9c44a885517d60d843d7895b0ef22ae40188cbd14fa2eec37d89d513a627442ac8a8909161b044e6883506a6211c4b9872316960a52018cbe3005a2f9c5f4821310aa22545f583610f5e256c3bc887b0d8211bc51087fd00610a562878434806311bc00b869b004a098c68d8b750e8a00c4484427b81d61172109cbe904261b04135801708de1ff415c41d793a22f8c53f87b115722ebc2818bc306422df466d86fb170e2e040c68921054a2fe40eb8b33115a02746fb818e842711b45f4802d17ce084c5f58357175e39f45f187b104d632f455c869b1f8a09ec53f8a7d0a062eec4e88bc3185a2a241908b7d033221e437d8b8717020634152892117f21cec5998927149909ee3718f4b1b1e0c7473480d91c320d7c46184e11e6e1f243e98ea91b5a32541118be9197a411c7388be70d363e1c1d58a5d02e206c66828e871e6e3d2c0d882ab02cd084e5f58be30f6209ac65e8ab90d3611bc0e4827b14fe12dc5e888f101da2184195834f0e86084a13dc27b0a960f7434d83b105de12e40f0c453089107265f5879d140e2ebc3d88ab917922f4c3e2888113a22f0c43b8a8304ba0a5419082030df6336c0e487390692078415242ef8d362ff400b817d0f050b4663e898905550ae61b3841e855739a46728c7d04ee0502149c6c90d3611bc2788beb0a222a4426684bd137e36640488a731902100c5028a091466085402d868d06a610fa139c2d1068d06c680a90270a9a3e6c4588f871f1e3e8c1c08ccd0fae0da41bc8c73181a14341f881a703620dfc2118b9483af1d2c2618b32837f0094432417188de025c27584a082cb)) (q (ReplayFast.packedGroup 6 0x20946ef8d7a809f2f9c586862903161a6c13589ad003e0cec30d82f1158210e421680dd00d2019c102806b157e0f3c19983a7021a2d641b085c109b62fac2fc8544805f09ac0038be7161a2fa45f1804f010a04541a6812d0902153c063802f0dce01bc2be866116ea0b9424180ad013a137430684ef00a101be0038be7026a015e19d80dc80a32f9c314869b0412331c0d7402f80ae2fa408a802d010a001c5f3812d16b2120402880c70a9e013c586862903161a6c5f180950f7a18e40738ba51ab600bc0b98217090602b444c8a7f04e20a6c04e8b6b00de26d463f884b10a2348c5f64115810a2fa402b8007009e2f9c314869b005a2f8c3de81b1139611bc0898115009e272c2378b5917ce04d408e87130fba27e414d833b01ba15cc2cf411d96b2013c5f3862903161a6c30783ab1c0e330c2e08d63159619846ae8545136a28f414d86cf042e052208acbeb021e0dbc22686c11b3e02c4169810b02e6213453c821b1a6d044e5f48057000e2f9c586869b15ca15f455b40dd83161a6c56082c91ac102165f18be9000e00b45f3804f1a620212063c62903ae0eac6ef409597ce04b41a68b0d0c52062c34d8d3f0ae60a2c69d87490d020e9c3ac86310c7a04bc24683cb17ee384c0bd8543045e08c409c8204810b062c34d8afb0f7a272c4b08a0514120f1414d83ab16b22b2a027cbe70c52139c4d680e5009d001e1358057000e06c2028cbeb0d361b045748ac70af6014414c406f84061744487402f96b21a6c3408ba50ae631aa003c02d00ae001c5ac869b0dea32a42408ba51b99001e0168b591396001c5f5805708de01bc3798176800f015c34d802d17c600bc00389770f62272c4e7889508de20d43d0863b16be23ac47681d90de61302003cbe3005e1ec4016800714fe33d2003c3ab005a2f8c01780570f6211bc63684a519ea2a0c53d835716b2273c4e58f871b1e0c7473484e11d523cdc2498fc5204e1a6c80a80d919521534272904717f62af45d28d631b3e126436e86e91c3239f47cd835f1ce2230c7438dad0eea14c43eb8b69000e1f8c1c283450686197c81f8ccd175622c426f822718f9001e2b3800708bd00be02b869b005a2fa45f189cb16b200bc3de895b112a11bc5af8367004a1bcc1858adb02262fec14f859f0a421b240428a7f1a2203ec3ee8bdf1762156454981470e8209bc0ba872900be02745098a19045a04dc32081590b2a02cc2f2872d15d61cd2042c02d00ae00bc23789cb16b21a6c44a8b5f0de62fec2908abb1e6e167c185852302262b6c82386e90dba1d445f482ed1c0e32d42318e19026202046c7831d1cd2138406c835f11861f241d58f8717c61ef40128be906ce00b402b846f1f8a409c80a86c1043a021473e81b31f3626fc2528775013a14f42988175166633cc59881d1150e2a4c717845f02ae1db4136402f805e39f40168b591396015c5f4846f018e1bcc037cd9f17f500be0168b5913962f8c0178a7f00de1bcc3ee8bfb1c4215fc65587bb0e820a144f48a6e80df2fa402b8518805f015c5f1802d17d211bc1d58ea916b2272c7e2869b195205c4037904717f61b743748abf1ac62af4290827f1c32020410e8f9b1c5e40547c38be902ca36b46c7831d1cd213841bb811d0f9614c42a687d716d2015c1d5869b02e2369c813802d17c603747a087bf022a025445881ab035a09dc5d5864b051200bc3f88524843b272c24c8a8d097a1eec537853d094901be1b38ce10a3d015e0168be300ae1d8c03741c997ce097c19d861b194501be0e4806f005a2fa41d586ab1be22f9c00f81350d69072603784aa82572fac1b0825f10f501be5f1806f00ae1d8c016406f80de2afc5f180570f6200b45f486ab025637c447b8cf515fa2f9c3158473003e062c3fc8a50825715cc037c057005a2f8c3b18be300ae1ec401686ab0756381c5f38df10c2e26cc0c1843d15fa1f6c239809100dd015e5f481c91a62015c5f1802d0256095c0e486291b261aac0c583ab0b761ef455f8be9026a11bc10e813508de1aac30185f504c6136210ec21d02e6272c44c843b083a14f468785870d9e00dc6b3426381221ab202bc02d03922fa402b8df084af381c0e4c02d17ce07242b98df083932f8c016812b03922f9c6c98df10dee0f9c65941c997ce0722110c3e50942294461a421b94a237220e4cbe9005a04ac0128df104d60eac35583670de6330c2b98c3d066a0a5c16185b082572fa4095862903160d9c460867107e904ae5f1812b005a07242128be717d237c428b41c982562f9c5f4802d17c607245e58df08393272c0e48a7c82572fa40168be71be20d9c324861707561aac2b9826b0de6272466185b10c260cc401882970d7218c419b812b137d06664488198842717b410241d78756104202bc6ab1c0e216c2e685770aea2dbc02b41c981de247a0dfc6f5037d06de02889d682af363c1b28e6906be39c4743815682cb369c6c7831d1cd203645f188c313fe059408f82d919f106c634d846f0441059e00c801b0ed1052e2018d268203100c51a402d805a033e5f4894680ef0ff441f40738b921784102406d80ba307c4e182ba80b70f7402d80f31229012e7348e1906be39c45f3825706ea0b42018c33f11fd00b6016862907561a6c0c585bb04d60cec27a8ac10dca0f8401b83870d9500b603b8be3005a) (ReplayFast.packedGroup 6 0x2c3407541b797ce34345f586d10c5209e41b08193016233242ab82d916de16940db419b97d600ac5f48be70da234343148699075602bc37a80df0a3902965f580a5027734245a740df97c61b543d88a91140e19d43388bc90f8a29944ea89d1184235946b540c78aae03945b78403077207842714079975601e2035c9d508062fec03540af97d62fa422e8beb01d20394170407386c2066c05a867e80573aa46c7831d03a238641af8a151e6e264c6d6877517c62fa4156826917d6031c37189670a9a3e6c1728f4b192a088c0158d1915563f148138e2f054623e414a8147175617ac14489a31f4623ec7c38a7f032e342c41c880d00e500ae7548d8f063a074470c835f132636b45f18be904d22fac36082790dc63cdc71782e71f8a0a8c14a814717563aa46c7831d03a238641af8a151e6e264c6d68775055a1b8c7cd854d17d60b947a58c95044609e436082e71f8a17ac5f18be904d20eac71782a311f20d8406380df1f0e23ec7d189a308de0bdc4b3802b02762fa41568beb0d820eac13c8b49015e1bba09dd027202a36d44678231207640dc2868c0d017e114c3c28831110602bc6958d9681bf2f8c53f819701bd02be5f58361027611bc36082f7070e085c0578e2109ee28b41a9801d02de116c0b480470a72068209dc193022a09f409d42a386ca0d7c1438e0f02290686313840c81bf2ae45f1896714fe037c1518d0a80572fac360827906c2190c0d0856d17ae00aa173c19308de1bd410687fd0c8d07465f481d085cb272c5ac82df17f50ab65f48be703a308ac5f586c108de09e426b827d1a1a045452a8b6f055a07cc01f845309ca13a40e886e9001a2fdc24a8491155109a65f5858909ae09f45b74079999a01e209cc54d134604e414f8269202a10cc11842db8a4e0b6a155d0150a9a3e6c06e82aa85c309e45ba8a20822b2fac13c846f0d82045216fcabf157209e466442db8a7a27d216ccbeb04f211bc36080b10aae2c8457b8c3901ca276a0fcc1f90b810b265d58fa30706268c144c28905910b4e136814714c50b4633983728593405413a410797d62caa06bce7f17d6363c0478be3050e041c06b42c38dea29e2053cbe906ce2fec1a9860b0566247462780a70766337c28a41938af61214533413182620b845de413193aa272c2ab8241032501ce1b38d19016229c4138821900ba155c26b8130805700ac03942a3914e325c3ff82a284071af41e08be90c860d9c02e85570405037e4b38b8f17d61e2c448886707e6239c06f42bd8b062f8c53f83bd032e0482147c871051d064e1b3805d18ae064c62481df01d20c1410242bb8dea2ddc5bd8b6285573e8c15542b985020a0c64042ad89ae32da155c9a304eb0ed41db8257068a0d0c13682750962409c46742a584e22b3a151c8e90bcd0a7e2a689a3119e3e6c7c381390d761e3c1d681470d463334118c7eb04ea08c2137c70f11f60a5c02b826e845f153411741e79732079a12dc9d50ac508c612d823106890a663d88503185904d609a8be2852f153404d42958f621db426f870f1f0e23e453f8cf51e950a4e4bb893a84df2da45d5826e85172eac03382899b6a1fac12b834506861684136426f999a0e6c03cc26f04da01e2071c559151a038a13dcbe907b1023e18e808f17d109d682082de84df40fc1a8426da07e0b7a134d01d2055098e7a087be84b7411c6be4257a08e0e12118d0470cd5088e11187d6845f1f543ec42279b120bca10ecda31f2105a61cc8be8822b04545f5404b82d2012a0dfc1bf1259086e58d830081f303e400840758dd201d20bcc6f5095904260848be8801b00540064169823e292a0aac6f501f5027e686862918d207ca03ac36b02d100e601c8be880a734341dd809f18ce29642ab83c103e613ac27284e902f20e1c102825b00a600fc03a844102aa18ca044c33b011234b45604209867633ea101ccdf0aca317c225417b877605ea0f3ca83168e1bfa0ecc3ab0d3218a46348d0d0719075e324882883a30ce41ad41c385ce379c0c282ac80db11f4495402997d21564548802900d906e63dd8a98832f065c5f1401180222fa20d9c99b1b9d00ae5f48643005506c62b48bfc83330e940e1417597ce259c0ba413b96de0402014c0290275065e3a08884823f047c5f441518a6605420bdcbe907b22dbc653417786760d9c09689970a4e212445e4175912e2e0a07fc3ab067603fc252410d8f2604320b2c46f05060a845ba83b9105d057e5f4864307d2065a04acac5012a069456287bd012a064460c415781de1ef42cb414997c61ec42f4880110161e920a3cf9b0a9a22c20a1c3c30891012e6b788d5009504e67cd85d2826f17fc2a24051832a0142027c04f040504d63c58aee82632dbc0a1412f83ce3a1a08ec28711f104562ab8b2108fd044e1b38cc0821b1e14418889c81cf2dbc67840dd9f36153415140c781de1ec42c440ad87ca1d3a04ac29b10c502165f1877f08c101be6128bfa80d7066c1fb40678fde355a02bc54d127901460c281b8805b0064016404f8912115c3c8402f90d20662003c26b000d00b65f5802110ba31046a24007800e2f8c5f4802d005e01440898be7009e11bc373813500ae2d6437880671396057c569406797ce0d3431480c70e3a35ea028c04f0f5e2f9c314818b0d3637bc67a853d08de0eac307883f05fa)))) (q (q (ReplayFast.packedGroup 6 0x95c64a834514ba047203cc1050afe085c3bf809f021a3cdc70c853d09260d7c63187d3080e35646068c611b5a2da464a87e314ba01e208ec2d306850196015805302f202bc34c80fb023e0d4c159806517d20d9c48e83b306a6155c2c18be30f6227545de88bb01a61e5c3bf8a5707ee337c59981a317de2c7c40586c90f4901965f4836702de1a640bc846f07562f8c3d88cdf07ae047404e810d0a7a366403283e502d2011c0d0411f80562f8c0298967020e05e405780f11f0e3f1455590270d32064c23780fb1e960eac2ab86e30b061ec42a68f9b1d52363c18e8bfb13aa274c4e88bbd1e6e352410b80d30f2e1dfc52b8b330e56070441b88391016150408f8053020e11bc55580fb0aae2f8c4b3802b06ae2d240f3884f17d22cf41e188a1138211241588455052222ca08fd015013e38641af84070726124c3e98c6116d21f8c12b8345068609b46668bab028e297464a8dad1ab20d8c05886c115ee03a4690411d8d3211bc24f84a30a7205a2086cb33101a29ba083c02b0b060d5c5f187b1157224fc2378699177a2fa45fd836700ba0d4c5a98105083a05e45d788dd17c624d455881dd1712203441088190d4e22cc0c788cb024a245a082cbe312ce1ec430e8741100e035a07fcbe1013d03ee0158be300a6259c6f889cb139e160c0bc82a501e23e1c7e28aab204e1a6423783ab0f6215347cd86e11d52363c18e83971ba20b946369015157e39f46cc8c631e6e002c2978141181a124c70c835f080e35646d6877518c22da43f18257068a0d0c1368ccd1756051c26f8c7d1aea3412079c353109d03c62378be30f62043444184ed01db14f46cc40eb85720bea029c69917ce014c1d581930c92027a029cd8f063a386c1af840707262f9c01586e11d5211bc1158be906ce235407680eb1e96014c2ab805d1c5e0d941138dad06ee30fc0788be717d223546c78e1b06be0c74203802b01d6014c2ab8d0d1c5e0d9411383931d5236b41bb8c3f03260a8481386e31e9603b47e283670c520eac2a68f9b0dc22f8c4ea89d31ae23cdc4228c951cfa088c6ba8c7d11f20a540a38bab070603cc5f38629075627546b889d31a1a064c150846f175e2fc420e8a57043221e40a48c8116de1d14045819e81e70a244d18fa311f63e1c3e88bb309cd03c607880f306a624746fc8cdf07ae05bc1d983e5040a090c123813f0d622db44b4815081e7363c70d835f063a101c1138dad204e1b8c7e2846f154e0eac5f187b10a9a3e6c59f8f3715a232542a282230786270473e8d7518fa23e414a814717560e0c14489a31f4623ec7c380fb008a06ea078c02b1a1a064c150805d0aae0d9c34c822b08de2a9c7298baf01e20d4c48e8df919be0f5c1d983e5163e090c123810481e311bc59f8ad10a8a2c1c0d18dcb1c6a0ca43328a3c81d72f9c2378be30f6231b407580fe80a71af4029407580ba34342ab8367045611bc35e864318ce01d41dd8a590eae13bc0f9819d047d03b61b386f501da34945148be105020f8a029c22b08de2a2c03a805281d72f8c53f87b119ea31e2071ca9117c61ec423e8473071a100c539883a81bf2a445f187b108fa11cc52f838c81531bd405440d78d1217a2057c58317c61ec453f81970fa101e60a380788157051c47d82c881530f7410680f101e6059464240a58806038a037c52708ee1bd40e2402b88de2fac16f8e2f1b1e2fa401580af01d60534052806f1c320d9480a8ea9063a023c50a8f37132636b43ba8107204e037c5f1896707561bd47e286dd0dd21b8c5f582791ba23d2c64a813b1f0e02a40d581ad0f0a02ac6d387b1110618043ca8a7b0a7a2a0c6958d9907aa293c143872711f224cc137850d08be114c5ab816c81573aa45f48f3717d609e437180af0dea3f141d580eb01be363c717808f020e409c18e8a15132636b43ba814d202a02940378e1906ca3d2c64a813b015206ac5f181ad0c963e1c52e80d7023d02a60a0811d015101be02e869907562fac1b086290da2066c55f857b0cc22dbc2cb80ab03e22754037414d81be2fac13c80a5029a166c664414d97d22fac1b0802b04f202bc37486dd01d60174553814d17c607440758b49154e2fa402e83ab17d609e41b086d117ca0e1c0f089d507b633f45fd8b6f0abe162a0f0cccf040a2f8c4b38c111a6614f43a281f5010a10ac1eb41d182ea07444ea83db19fa2fec4488353154a01cc5bb840316de06da0e8cbe302ea03ac5a48967075602bc0158be90d96105c3a2853d137602144488e21177a2a941a9872516ed06de2ac8a91110d05365f58387029a0654676824b0475069e12d85e2814b1a641d58beb04f22fa409d86c1014904ee0158be3015e1bd45f486d5027505365f58387032a053416540ab97d609e404f8597015608046218a2483371a641d582790c521b4461883f5070e07ec0fe840508260f6c5b740df97d203ac01580af0dea2fac13c836101be04ee5f5836104fa016428e411f9b1e0c7408f89931b5a1db450a87751f0e0eac73f8beb11f223ec14b80a904de015c5b481a7175617ec13a8e0f05ba019a054cf870d322fac1378c0d015211bc360813a81bf2f8c36a87b115221a641d58ab9175a281c33a866501be14045e48a650c5627445de8d991c420c841f984ed15f21862075cbeb17d22f9c0758be9033606da075c36107de) (q (ReplayFast.packedGroup 6 0xeac34c84a706ce08cc0b440af8a920962056cbe3001601640158ac500a6160c5de83bd00f204841a982b3042a0af419081790d320eac68e85630c5614f42d184a70d320eac5f4836704660f5c5f0838716ea103402389bc810b035c5f1405f96ea100c6b5405597d20d9c31483d703da07c41fa859701ca2dd2029c00b00b20d4c03c8699075600ac5f386291bf234340ec8c6900a6316c02a405397d22f9c01883531bf20d9c15983d717c62b1402f808500a5027e31482b317c629fc4f886d514da29d407781570ab207a449b89c310de1702042c36707ee068c0ec862902f20acc34c83ab176e2f8c7298a070aae2ac449b8a91078601ec5738825030e0ebc33880fe80bf0eac5f386990c5231a45f4836706a60acc1eb81d91a1a37e466589d513a62ef45948d4912460fd42bd8b7505422dbc045859703de067a02cc05913a22aec02f8bfb17cd020628e84bd152229cc6cc405f97d2002c02c800100562edc55d805f136e2bfc0d18dcb1bc901665f1800b005601645f38583077a2b145de817901020af42b1846f0a7a2ae455f800b0d320eac3a384bd094d02065f1802b00162b1402c8be70b062ef45fd40598756358c02c40658ac629fc29e875e80b301e41d5800b0c522fa402f8be300562b1468681d900ca02045f483ab0d3218a46348d0d0786016414180e509cd02065f4805d03b205e4115836717c62edc34687bb0d320eac2b18a7f0a7a168c5f4868d15fe1eec0d18563058208f429e86450bb901965db89d513a62ef40328ccf024221e414180e50116067c23284051aba07e202fc00b17c600ac562803117ce160c5de805f15762fea02fcbe30056002c562807900622f9c2c18bbd12ce15b434c83ab17d20d9c19081210e8206e42e2805f0b9e172c160407997d2002c5f1802b158a2edc553807917ce05d42c18121177a2a944db89e5010202145ac80ce810b2a9c1b383f703462b5c581408197c600ac0058ac500f22f9c0ba81211692388a03cc00b00560afc5538be904d6139c072836700f101c61c1828880b32dd4201805880cb2dd44ea89d3177a1a3410c83c300b30e345cb405586a624741dc83b3064a07ca01cc91d0772134415081f3016e146a018cbe900ba3434115836715160eec13d817b02d600e42ed876f0aca039c5b7838d011608142e78243048e1ba40cc400b805601942c18be312ce002c6d3854d1f361b847548d8f063a11bc37181791f8a00c455f8aa715722aec13f8235202a0ef41d5869905be1d9473e86b917d238bc120808f013e101c1628e1915b236b402a824100ba0d9c02c405595ca1b7402a812f18fa1f2c040858317c6259c03840819f0e05c40408c6103aa2da41318a5d028e0aac47d8f370ce501c653f819701d5015634c83ab00a9016614082b916de100c10a8ba102c615fc3a2813501da021202aca430c4230c40388cb4806301940058da700561b847548d8f17c600c463e8be91c5e090404780550062363c717808f04d6002c754802b0dc231f40328da717c602bc05d869d17d2090402e83670aae11bc05886c115d2271c02c80ad0722018405b823a817739f40798d8f1c5e023c5f4805d06ce155c11588c111aa139c3748d7506fa36f46dd815b02ba049c05d831e81e738641b284ae80ab0eac34c8193013e38641b280551cfa12ba078c0f319bd00c60bc8fc50dc60194005854d1f363aa46c7831d0d3a192401880fb202a0eac0c9809f1c320d7c2038be900aa37441628ad91e9636b43e98a3104462da407a864904d600c45f48367065a01945f18a7f020a03c207acf870d76051c15580f4820b1eec0cb40fb806209ac32481791f8a1b8c015806517c6002c2a68f9b1d52363c18e8be91c5e0d9c04784071556064c03c902700aa37440ba82c515b23d2c3e98dad1462088c19680f11f0e1aec0a38bab07060a244d18fa301eb23ec79b88f881e32fa40bc802b00ca160c5f18967001609c415d80eb01de298405340eb97c629e40988d0a8063192434e81791f8a1b8c032800b1b4e15347cd802b1d52363c18e8e53075637c40578f8702e23d2c80a8193013e38641af840717d238bc4a3902700aa39f41628ad90fa636b463086bb16d2051c5d58ccd00621ba436e8f3711f223ec7d189a3053e233c6d98231207640dc2f8850d01ea383c0ea403183260d9c135869d08de00c41ac8a1b19e22e445b7829d1392243425140d381de270a03ccaab08de18a46868af716ea32043648a03030201e2057c583077d01c658587010426290a032cbe71a1a0194237864903ae0eac314818b19022dd457b8d631c92280c36481a3160e01c458140ad88de14dc1c880b7059d01e60d18e49026e2c1c038c3c3123901965f38d0d0056394c237800b17d20d9c02e824100e219743388665046a07cc0848065048a30ba038cbe717d20d9c46040658aae02b4038405388de34345f080ea8017014c08381791f8a2aac8138699032611bc07d8f4b07561b8c5f189670f6215347cd802b0dc23aa46c7831d015e3e1c0788065154e0b7c80a8e7d001601e46c7831d00561b8403282df1cfa002c553901517c6014c4b3810702f202bc0788f871f8a2aac8138699032603ec7a583ab0dc6160c3d8854d1f363aa45de8f37042e034c3bf8493013e295c0e087d31c321504630835f16d2101c6ac87e31b5a) (ReplayFast.packedGroup 6 0x340078be30f7a29fc2b183dd012a2b342ac89570f1606bc5f48629004a0fa4680870d033d003e5f18be9158a2edc4ea89d313a22ef4090857f01f2086c012887917ce0db40c686290ff2343402e83ab0d3231c41fa81d90b8215ec5ba80bf0542022c1c384ff088a1192006cbeb00522f8c0058011001a2f9c01888df11c2003c5f48589004a002a007c7bd15222b245f4800f160100c6005802512ca00440058be3001a2f9c44a895719fe2fac01487bd04f21aa45f48437160213142bf888f0346241a014c00b0369009e35489f6801b2fac008800b17c61ef4006889911362fa4368802917d62fa41ee852707560d845f280268053018c0148c8b154614f402a836f006e2f941c680f680532fac44c889b00c61a641d58be90da22a945f187bd098a017401483e107b6100c2898509071a0f4c11b402997d22f8c3de889b113213145f5895706c22f9403183ab0da22a9431480530a7a158c579877f1a0e02cc018400d800a18a45f5801100162f8c3de8079001a237c4708bbd0ac629fc29e83ab0d3231a45f48055006e0e3402f825d00d2003c17f81b7159100365f5807900222f8c00589570f7a09e4002802519fe0db45f48be500520eac34c822b1a1a01740ec806f17d601e4002800b00222f8c4ab802519fe0db45f280290f7a2fa42c489d313aa2f8c0ec8d0d07560db413c862910161314064803f013a00345ba406f80ca158c55f859f16ea14f405083531b32160419284fd020613ec7128c0080a720ec1c6805280c72f8c3de8aa517d218a44ab878b14fe342c1c486d514f206bc551855913aa34cc64581b306de01740598be50a0a018a02ccbe312ae1e2c0d78055875618a40524053875601ec608403f957a08ac34c83ab17d218a45f183f51ad60634299853d0e2e03040d186830d0e141c11d402997c61ef453f86d50ac6275403e40278c522f8c4ab803f0106103a002c00b00222f8c5538027176e2b142478be906ce2ef4002889b05362a9418689b715be2b5c09b8e230566176c49b85590aa62ac2002cbe30016009c5f488d7154e0044562848f177a33dc5f38367176e1ef44ab8ce7004a33fc6d48d1d086e0d4c1598ae115be2b741eb8cdf193e0c3412482850e7a1c840de80051622057c0298a8d0051014e3d9846f00a9009e5f1800b12ae079c5538011004e1ef45f5805317ce05d444a86fb11ea33dc147802506c609e46018be906a62d5c15989d513a21d140398c8b174233fc0e6806f0d320e3402c8363062101665528bbd1102085c3bf8d0717f22dd417d877704521a1c36e80ae80a72fac005801117c61ef4029889b17d20dbc5f2807900b2238464580cd154614f423780f680b301e40088beb0016014c5f486d100ba226444d8aa517c61ef4262869900b227541f083db0806144c2b1838d178a08da02ccbe30016255c00887bd17d618a40298be900ba0dbc5f280791132226c26283ab00b21b44042800b00222fac0298be917c61ef403c889b11320dbc5f28629154a0eac4ab805d098a01643bf8d0708de03dc51c82da810b0a6c551853d107630441c6807b8b460e1a018c05d17c61ef401288b7045615842ac82db006101665f1878b14fe342c0d3838b0251014e3148beb154e002c5f187bd0022016446f88e1177a34745f48adf001e0c3417f80530ac614f41d580a480b3002c0088be312ae2fac3de802519fe34341b1807900f62fa45f2805d0da210dc1c6805913aa0f6c42984030ac608dc1a9821714fe1564188805480b32a9c0058be312ae33fc03c801117d61ef413c802717d2028468686d1071a01741b18be504561a641d5807b004a01f4056808510d60c440d183530c6a191411e805911ea090c0cf88250e8a04646b640ad9b52158c1a9853d0cb20f5a052cceb101d02166868be90da20e3402e836317ca08ac34c8be30f7a274c5de8aa5042e1dfc6838b75194e2bdc05987770d0e0e74359853f0a9208140a7831e80fb18a45f187bd12ae1e2c53f8d0b035e0e2c699813c80f701e45f58be300160d8c4ab8cff154e00443de827915221aa440e880b0daa2fa45f2805d0da20eac34c80df0142021402a874510d60c440d1835300b223d4429819e80f3014c5f540599a2601f4166405587562f8c56482db05fe168c1c38ce280a72fa40df403f88ee1a52018cbeb0192105c0a9815b049d00ae229803f1ba50046008800b88de002c0158bb700f20164029805517c628144e88b770ab224dc548800100622f9c66581790d320eac03d809f81de029a03dcbe313a206440d282c300f50156005805900a605e434c83ab140a27445f18ab10ab224dc54882b306a62fa41b3823317c2027c0778113045a270c02a409f93a22f8c0c881a514f201ee551853d0972129a02ac281014900c60bc82b306a61a641d58be906ce2f8c0188df901fe08cc1eb8b77013e0d9c1fb81a307561a643148c6903b20acc2ac8a91126e01ec1e1882515ce0ebc27f8b6f03d2165a029c00b00b205e41598b5706a601e434c83ab17d20d9c5f1802b158a2edc02989670b060c840908741177a0ef410a8a9f00aa02b423e8473071a2dd4440827b016a17141fb83d707ea068c31586270c0e163c1148b1915ce0f0c49b8e25015d02b602c805317c600ac0058ac5015a0d4c1598be90dba1ba415e8583177a05e41de85630a7a))) (q (q (ReplayFast.packedGroup 6 0x388479b8277034628243c888f904762414387822f008e39f46bf8cbb1b66087402b8bab07060a2c56a8ad710be3e1c29e8786805f00cc0088031006e155c0058005000e00cc017845300062fa402e8b49154e2f8c0b38447088600e41e183531c02213c7118897009d00c66c78005000e00cc717808f063a39a406c8ea90b1a230c6d6802b1c320d940088e0f00a21f2c2298003001605e47e28be900ba1b8c553846f0aae38fc1019027006e3d2c22383c30a8a213c2a68f9b1462088c002800716922a9c59e8891112e002c5f18e211e6e15ac3bd80531f0e09c43c08ad515ae071c65f4011807e00c42ab801117d201740214039800a001c0198be900ba2f8c1b38b4901de1ec401c40438d3a11bc19340398f6e270c71083871bfd00465f18033000a001c0bc86d517d20174135869d06ce2d2432485571892081402681df0022194c4e18781060e388401c83f68063363c18e80051cd203640198e2f011e3aa42c6802b1c320d940bc8be900ba1b8c34e836708de155c1f28b4d17de409c73e803f1e9630fc62482051a52010c04b813f0022363c18e80051cd20364717808f11863aa46d6888d18fa28c47e28be91e6e00a4002864908de15347cd8ea904d60d9c73488f90e1e051c196807f17561b7429983830512268c7d1821d0f1232ec6bf8e411c862d6c1298b6c802300440698030807f00cc01bc005000e0032015c005006609ac34e800717d20d9c5a48aa7067608ac02e802b112a0094700833507ae1ba40fb81f503861b2a015c005000e00cc5f48be306ce017419d815704d61a745a48aa7006e00ac32881591c02333c45488ab03fe323c1e34037800a2f8c019800717d20cec1b3800d00ba34c40ab869d08de155c01f832680670014019869d17d200dc02e8557189211bc5f3833b06ce09ac1158649004a34343ef86e90386111c1dc8049194d00de002800717ce2a9c5ac89cb0c522134237869d17c61ef419d8d3102c200dc5fe83a504421d1441340538a9a3e6c47c86bb0155003e135869d1a2e2d940074033806600145f4855700ba31241b3864917ce343434e826b0456230423786e91bce11241dc81f3009302244d54033800a2f9c19d8007154e2f8c4e5803300922fa447b862b0b7a1a741358d3102ae11bc68b8563040a14f40884049806600145f38007154e2fa447b85bd07ca05dc2ab8005000e2a9c47b85bd13960cec0058be30d3a11bc0ab8341169a2ff40248a6e80672f9c19d8be30066055c5f440339a1a0014003800b02f200c40eb855704d61a745f18a7f13960cec55388f719ea29bc3158be90ca6278c6678033040901361b380e9009a351a028c41b177100fe5f18a7f11821b74374803f112e224445488ab14f216445de403f800a0cec0038b49154e09ac5f48b3d1c0238fc1eb844f03da30043488bdc806f00140038aa717c6272c0b9810b17bd00c60058005000e2f8c5d789fb171624945e18a7c8023002c002800717c600bc14c400f84d630aa005cbe917d601b4005812b17d1002e005827d0805002e5f586c1000a2fa4003800b154e37440078beb04ca0b1c1c3806d00ba0dbc058855704fa312429b8449018e196c07e814a801f2fac002806d000e002c5f4836f154e01ac5f4812b17d61b040058df1006e2eb4002800717d609945f48aa7058e0e1c02e85571c7e0adc224400d954e3742005c00f17d600dc0068be300161ef45f38be913aa158c53f853d007d003e5f586c1001e00345f5826517ce2fa408780108017003c002869d17d609945f38be906de001c553834d0aa60f740188195030a169c1fb8273001633b40a1403187ba2fa45f3812d17d60014051852700ba099434e82d506de0e1c6088309073e209417181f2801f00345f187bd000a2f9c5f5869d006e2fa41b78007154e2d644e58a8d11ee26e4237800f02e6042c2de800b09320b6c0d8400d97ce2fac1328be9006200145f5826517ce2fa41b788c1125a139c01b80ef000e2a9c4e588f7001a0d042b1403f87561b4441f840280632fac1b7887b01621b0413e8030806f2fa40028007154e00dc6e88beb06de099443d864917d602c4360827d09ae04540638100806f155c0028beb17ce2fa4058836f000e097c324833b1a1a1aac0c5861b0392119c45f828d056a164c1304031818e139a014cf9b0a9a1b8c111400b97d609940054027975601c2008c00517d20b1c5f5836f10f60e1c2ab805d000e2a9c54e8c491c7e18d4322861511ea0b5c015400f97c61ef45f5800504ca2fa40038aa7139611bc4b088f702e6042c2de8a790d822b1a006cbeb000a09945f18a7f17d2001c55389cb05f20c0c47b815508e616f42ac86c101622e9a005c5a700a22c5435f400597c6002c0088005001a235c5628be9001e009c6418895004a20d421b81b90afe029a013c00b00220014006800f17c62fa456287bd17ce18a41d5869918d200a444c889b053600040188aa517c62fa446b87bd004e1314071805b07ba059404082e680630d9c02e80310002340c1c785270e22154c0f980590ab900c62b18ac90a7a156402a8037071a07cc214825c80530044002869907562f9c5f1800b001a235c5f48629001e1ef44ab8cff00520db4686805d02f207642b180650a7a15ec2cf8b751c760154150835307ae0c940f582fc80532f9c0058011000a) (ReplayFast.packedGroup 6 0x27ec00480230326000c005833d04d61a6c06182a7030616e4008800b0d3609ac6288003067a0a9c0c68001000e2fac5e18cdb18a2000c005869b04d60cf41538183042e19ec5f440119502082c53f8c45023600ba000c00717d63144001800b067a1a6c5f4898b006a22440008bbd00210006628800b00060cf45f48035000e2fac34d80010023085c497809d03260072000cc510006002c19e8be9131600d434d83210002004406d801e802331444fd80090046000c005833d17d209ac4c5800717d622441908001150200d434d801f0d36314414c8c45000602340618011005f34f4102401f81320072004c02f15723144001898b112a007c3e38b2f11de2ebc4fd8b7d17020022017cbeb000f31440018be9032600d40038d35079900264a888950f8e002437d895d0d41001e06d80068017002c007402b813214ec6504029828a0012013c895067a0e5200fcd4d003d008e18c801f97d2000c37a83de8027004c0c485c2803b22f450081f28037099c62640178d362162009c0c50195004600e85d6801f000c628400b80262fa2003c4870b5d001606a8c7a800705e400280070036000c4ea8017154e2f8c67e889711222a945588a91013e000c4ea8005000e006c5f48b4906ce01745538bfb06a60f5c0078e19002e389c008800b176e0fdc0bc8be319fa224444b8aa51562156449b85df03460f0c3da84f91d52363c18e8e6901b238bc04788c31b5a16346e88c3f00463e1c5488da70dae0df402586bb01362c0c5878e29150a2d5c7e28a9f16ba3cdc48d82d11b66015c033802715aa2b5c4ec88f30619003e0018c6f07c205e4002801b17d2008c014800f03ee07d4412853d0b69006e5f3800313aa001400f8be902f2005c5f187bd0ac609ac34e8209004611bc00d824514a1007e002826b17ce000c1ed802307c2003c0bc822b0676005c4ea8be317d2055c273801f0ac62dbc29e8c2f0486091c4128119074a1552011c005000e008c00189d5002e05e45f18aa706f600aa011c01717c629fc00189d517ce0cec0bc802317d100ae3ee87ac8053005c00189d517c60cec011c1570ac5005e002800700562f9c5f48649000627545a48e27002e0174201855706ce008c135846f0d3a2a9c5fd8353123a0fdc1eb816f076602dc5fe825504a2018401486dd049a00bc0028023000e00ac5f38be90c92000c4ea8b491c4e005c1b3805d154e2fec1a983d702de00a436e824d137e0274201891d07660fdc34e846f17fa094412a81a3078633f444b827b0432155c0058be3175e10743328ae7146e10bc3d68ad70e6100be29b827f16da14cc4c64029800a001c0158be717d2192400189d51692389c00b836700ba2a9c5fd835307ae1a74011846f123a0ecc5fe825104aa100c1fb80b719fa225c10c855704d6222419880290d16107419f8b6d096a1424112402b80460014324826b08de1a7400189d5000e2a9c19d822b1a2e0f841ed840302fe2f3c00f802b17f60d4c48e8df9076608e2015cbcf19f6083c01580e107f20ff43128e04803f0dac374801e8057081c4cc83fb07fe2f32011c02b004611bc2ab800506761a7413586490006100c0bf82a7092e289c24d83db07c2022463789d50016001c5538be3041e01145f4836700ea055c02e8825003e055445f83b3162a278c220402b80462f9a014c0ef19e1008e00189d5000a001c1ee8aa717c61f745fd87ad123a26741ae401f96f2078a00dc01b185e100a00dc69d01221ab442683f900ed000e00d8003000a001c5538be9003e2d2444a8e0119bd006e0018be90023005c7548d8f063a001473480d9000e007c717808f118636b42c6836704d61a745e38e0d154e37447a58c3f0dc605e47e28f37192a02f405c8bcf05520cec04e8e1902d60d94813805111f21c3c117801b0046001400f8007154e37440bc8be30daa369c36f869d04d60d9c05e80b90552027400d8d8f063a39a406c8e2f011e230c6d6858d187e3d2c79b8e0d179e0cec70c836500a223e464a86e30e1e08bc8138fc5178e087c00580111cfa0f2410e8057004e268c18d8dbd1b76076c325884b136203c2011cf8711f6015c01380671b6632ec6bf80111cf9006e002801f000e2d240058be3177e388400d4017800a007c5e38ea91cd2363c0038e2f011e004473e888d18fa1b8c18e80d90b1a230c6d687cb169238340058aa71ba23d2c4a38a31204e00a479b801711f2008c015870f1c32051c1b2802f1afe00c200bcea91b1e0c740028e6901b2023c4618dad178e004473e888d18fa3d2c5188f871ae6051c2c687cb005205e47e28bab0706251c81386e30a9a3e6c1358e0d1e6e23e447d8fa3134636d409c817d002e36cc5b78cbb19ba35fa018cb25043900be2a68f9b01ba3e8c1c18289015206a2015c005000e007c5a4836704d62a9c5f1833b19be055c1578e01013a22a44558aee80472a9c5d789fb171624945e18b3f00370d4c66f40118046006c132836f0d8202c43274003800a001c0198be917c6002c1b38b49154e0174001889505261c240128e010aae304c22140038aae00bc6c7831d000a39a406c8007006638bc04788c31d5236b40158e1906ca00447078051006200dc7a58a3100162edc2c687cb08a6000c5f181791f8a2fa402e86e306ce2d245538167088e110c01c902707860d4c2a2884f15fe)) (q (ReplayFast.packedGroup 4 0x11bc002800f17d214ec04c80130d36001c03f8d35006a12ec00e40058016003c13583ab0a76026400980090d3611ec03f801500090036007800b0132004c13580090d3616e406d857b08f60e8c29d807f000b100c1ce89870009002619e800e8007002400680190006002c00b834b03161a6c5f480410c52084401d8205074e377c2dd8117131d0026001853b17ce007c001803d003200241c3885f13aa389c31583ab0819007e0048019040a0e9c001869b00550026005800d00062fa401a8008801b2fa4010800d003e017400c8a9d070e337a00fc01f169232ba010c353154e23d400f400d801a007e001898a80330064001802917d100660138be70006002c34d8019154e09ac00f833d05262cec0128122803f008c5f4401997d2000c0108019006a007a013c003001609ac049846880472fac13286c10059007e19e800b001208144f9808680270cf4009401d81b600543b3401b867a002c38f40138016006a008cbd5001500060008ca8800f00043a340058186072a000cc510006250c135800118a2000c0038ab90022275400283b31566247423a400598a2000c0688be9000a079433d40118aae2ae400180d5166a0d4c49b82b317d20ecc1b3813280130cf4135869b0026312c061400780062fa4013898a80033144001809918a2) (ReplayFast.packedGroup 1 0x1cbe90c92074c0e78c80800300140008002800b003c04c826b0022006c00689810a760eac00285990cda01fc20c83e4800b))))))
private def done : ReplayFast.Store4 × Nat := ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem outputs_ok : [ReplayFast.get4 done.1 0, ReplayFast.get4 done.1 1] = [0x40008800800100000004000000000000008002000a0a0000820040080000000, 0x4000000000000008002000a0a0000820080080000000] := by rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem collect (f : Nat → Bool) (c : Claims f s0) : ∀ m ∈ [0x40008800800100000004000000000000008002000a0a0000820040080000000, 0x4000000000000008002000a0a0000820080080000000], Replay.Sat f m := by
  have hs := ReplayFast.good4_fromStore2 (Replay.init c)
  have hg : ReplayFast.Good4 f done.1 := (ReplayFast.runProg_sound (st := (s0_4, ReplayFast.get4 s0_4 0)) 7 13 hs (hs 0) pr).1
  intro m hm
  rw [← outputs_ok] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact hg 0
  · exact hg 1
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch1 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 = (z 0).1) ↔ False) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008800800100000004000000000000008002000a0a0000820040080000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x40008800800100000004000000000000008002000a0a0000820040080000000 (by simp)
  refine peel_all [31, 42, 53, 59, 77, 79, 85, 87, 101, 115, 174, 204, 219, 231, 235, 250] 0x40008800800100000004000000000000008002000a0a0000820040080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 21 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j4.mp hpred)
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch2 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 = (z 0).1) ↔ True) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000000000000008002000a0a0000820080080000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x4000000000000008002000a0a0000820080080000000 (by simp)
  refine peel_all [31, 43, 53, 59, 77, 79, 85, 87, 101, 115, 174] 0x4000000000000008002000a0a0000820080080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 21 ≠ false
    have hv : Q7.OrbitH7.ext p d 21 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j4.mp hpred)

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14
  by_cases e0 : ∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 = (z 0).1
  · exact collectiveBranch2 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 (by simp only [e0, iff_true, iff_false])
  · exact collectiveBranch1 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 (by simp only [e0, iff_true, iff_false])
