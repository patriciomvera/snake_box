import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1d21c434865) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1722a452889) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ea39462865)) (.fork (leaf 0x19224444809) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b634c6585b)) (.fork (leaf 0x1e61cc31853) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x640a813024043084)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1b22e44c889) (leaf 0x12de54278))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xc2d7e23c)) (leaf 0x1d63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xe21bc3384f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1d239464869)) (.fork (leaf 0x1a228448889) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xb1d5c2b6)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x2023846e8d1)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x106605262))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x14227448821) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xd1d9c244)) (leaf 0x1be33c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 5 3 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(prev h 0 4 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 9 5 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1aa34c4a855)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x128820))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x15e2ac5382f) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x19a2744680d) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1a233c668cb)) (leaf 0x2023045c8a1)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1c23746a89d)) (.fork (leaf 0xf21dc33837) (leaf 0x130830))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x13a2540e815)) (.fork (leaf 0x16e29c4b837) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1ba2744d81d) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xe619431823) (leaf 0xc9d8c240)) (leaf 0x1ba3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1021c43786d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x20238460881)) (.fork (leaf 0x1e62d459893) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1aa2d44e895) (leaf 0x125e44274))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xb9d6c236)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e639c718a3)) (.fork (leaf 0x1f61ec3583b) (leaf 0x10c611266))) (.fork (.fork (leaf 0xe214427811) (leaf 0xf61cc2d853)) (.fork (leaf 0x17e2ec5983b) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1f63cc59873)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0xd8daa248)) (leaf 0x1c2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 7 3 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 2 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 11 5 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1b635c698c3)) (.fork (leaf 0x1d61bc3584b) (leaf 0x12789e))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ea3545a875)) (.fork (leaf 0x1762bc5588b) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x15623c45883) (leaf 0x11462126a))) (.fork (.fork (leaf 0xba15422815) (leaf 0x17e2ec5b8b3)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1c23746d89d)) (.fork (leaf 0xea1cc32855) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1322240c809)) (.fork (leaf 0x17e2e45b897) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13e84c))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xc658523e)) (leaf 0x1d636c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1ee37c6b897)) (.fork (leaf 0xfe1bc3582f) (leaf 0x12b826))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x2023f47a8ed)) (.fork (leaf 0x16e2d4598a3) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1da3ac718ab)) (.fork (leaf 0x16a2644a893) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xb5d64234)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1d6394718c3)) (.fork (leaf 0xfe1ec3583b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xda19426845)) (.fork (leaf 0x1722d454839) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1418d2))) (.fork (.fork (leaf 0xee1a433827) (leaf 0xd55a3246)) (leaf 0x378680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 6 3 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 1 5 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(inc h 10 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xe21b43282d) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e23a4738c9)) (.fork (leaf 0x12223c46889) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1d239c728e3)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1021e43b859) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xf616c1d81b)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1de39c678af)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xcdd94242)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1e61d439833) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xca15424845) (leaf 0x5b036)) (.fork (leaf 0x17a2e45a8b3) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1422644b889) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x11d88a)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x12622c41803) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762cc4d83b) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ce2dc53827) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xdc5b124a)) (leaf 0x1c2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 8 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 90 [89, 92, 94] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 12 5 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1d61bc3686b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1d22e454889) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x11e23445883) (leaf 0x1358ba))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x1de3ac578ab)) (.fork (leaf 0x17a2d44e83d) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1f636c4d85b)) (.fork (leaf 0xf21d439865) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xa212423809) (leaf 0x12620c09803)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1762744d88b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xc4581300)) (leaf 0x1b633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0xde1ac3384f) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1e22c457891) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1181e9)) (.fork (leaf 0x13625c49883) (leaf 0x139842))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x11a804)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ce394718c3)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x1328b4))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xf61cc1d833)) (.fork (leaf 0x1822e45a8a9) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1c629451883) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x123816)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 94 [90, 78, 30] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(prev h 5 6 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(bitC h 51 1 5 (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xda1ac3282d) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ee39c6b877)) (.fork (leaf 0x15e29c4782f) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1f23a4738e5)) (.fork (leaf 0x19e2bc4788b) (leaf 0x11862926c))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1b235c6a8d3)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ba3546685d)) (.fork (leaf 0x1ee1dc39867) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xba16c0e81b)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1fe3bc758af)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xcbd9031e)) (leaf 0x19a3144684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1b235c6a899)) (.fork (leaf 0x1e61ec3a873) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xca13422843) (leaf 0x87)) (.fork (leaf 0x1e62dc598a3) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1d638c658ab)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xbcd722e2)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1021f43a83d) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1d239434865)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x12589a)) (leaf 0x1c234467851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 7 7 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 3 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1e635c69893)) (.fork (leaf 0x1d61ac3182b) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1d62ec558a3) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x13a2444688b) (leaf 0x11562326a))) (.fork (.fork (leaf 0xea15422815) (leaf 0x1ea3946a8c5)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xd216424809) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ee2e45b897) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1e23bc738cf)) (.fork (leaf 0x13a26c4a88d) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xd619431843) (leaf 0xc7d8830e)) (leaf 0x1da344668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xde19c2782f) (leaf 0xf15db256))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x2023fc70881)) (.fork (leaf 0x1762d4598a3) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xb7d68236)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e63ac738e3)) (.fork (leaf 0xf61cc2d83b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xbe16c2784b)) (.fork (leaf 0x17e2f45d83b) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1ee3cc69873)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x124818)) (leaf 0x1c2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 6 6 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 2 2 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1b235c698c7)) (.fork (leaf 0xfa1b42682d) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1f23a4738a9)) (.fork (leaf 0x14224446889) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x1ee3cc738e3)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1021e43a839) (leaf 0x1318b2))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xde19c17827)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x2023c4778d1)) (.fork (leaf 0x1c22844e899) (leaf 0x140850))) (.fork (.fork (leaf 0xd219422825) (leaf 0x122814)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1b235c4c859)) (.fork (leaf 0x1e61dc39833) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xce12423843) (leaf 0x73066)) (.fork (leaf 0x1722d452895) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1722644a889) (leaf 0x12be50278))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xc0d7a2f2)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1d239452865)) (.fork (leaf 0x18624c41803) (leaf 0x110619268))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1ba3544e895)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1622a453889) (leaf 0x144681286))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0xdd5b324a)) (leaf 0x1e234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 4 6 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 12 7 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ae35469853)) (.fork (leaf 0x1d21a432849) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1722c454889) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x19226444809) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1de39c578a7)) (.fork (leaf 0x1822f45a89d) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1f636c6585b)) (.fork (leaf 0x1e61cc29833) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x101147) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1762744d893) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xc357f2fc)) (leaf 0x1d633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ee3646b897)) (.fork (leaf 0xe21bc2782f) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f63cc758db)) (.fork (leaf 0x1822c457891) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x340580a012223846010) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xb2d5e2ba)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1d639c728e3)) (.fork (leaf 0xfa1ec3983b) (leaf 0x107607262))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x1622bc1882f)) (.fork (leaf 0x1f22e45b899) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x1c22844e821) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xd259d338)) (leaf 0x1de37c6788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 94 [96, 90, 78] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 5 4 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(prev h 0 6 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 9 6 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1b235462895)) (.fork (leaf 0xe21b43582d) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x15e2ac4782f) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x19e2444788b) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1de3ac678cb)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfe1dc39837) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xb613425843) (leaf 0x4207c0e81b)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1de3ac7386f)) (.fork (leaf 0x13a2544681d) (leaf 0x13f84e))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xcad8e240)) (leaf 0x1da3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xca12422843) (leaf 0x85)) (.fork (leaf 0x1762dc59893) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1aa2d44a815) (leaf 0x126e46274))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xbbd702de)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e63ac718a3)) (.fork (leaf 0x102a03) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xc214426849) (leaf 0xd219c32863)) (.fork (leaf 0x17e2ec5583b) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1e638c69873)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xd9dac248)) (leaf 0x1a233c64851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 7 5 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 3 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 11 7 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1b635c69893)) (.fork (leaf 0x1d61ec35863) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1d62bc5588b) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ee39c53867)) (.fork (leaf 0x19626c45883) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x1ba354668c5)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xfa1d432855) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xb214424809) (leaf 0x19222424809)) (.fork (leaf 0x1722dc53897) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1422744d88d) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xce19431823) (leaf 0xc758723e)) (leaf 0x19a32c6288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xfe1bc3384f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023fc778bf)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f63b4758ab)) (.fork (leaf 0x16a2744a893) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xb6d66234)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e6394718c3)) (.fork (leaf 0xf61cc3585b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xde19c27847)) (.fork (leaf 0x1722d44c839) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1f63dc79873)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0xd5da4346)) (leaf 0x3b86f0d019e3286308e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 6 5 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 1 7 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(prev h 10 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfa1b43282d) (leaf 0x129822))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1fa3ec798db)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e23a473869)) (.fork (leaf 0x16224447889) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1ea3cc728e3)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1021e43a869) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xda19416825)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1de33c5786f)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13866927e))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xced96242)) (leaf 0x3b0680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1f23646b899)) (.fork (leaf 0x1e61dc39863) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x6b056)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xda0f41680d) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1b22644b889) (leaf 0x13c848))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xbfd782ee)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1d2394628a5)) (.fork (leaf 0x18622c41803) (leaf 0x1348b8))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1de33c5788f)) (.fork (leaf 0x1762ac4d83b) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1171a7) (leaf 0x143856))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xdcdb224a)) (leaf 0x1a233464851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 8 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 54] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 4 4 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(bitC h 18 1 5 (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 12 6 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e6354698c3)) (.fork (leaf 0x1d61bc35863) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1762bc558a3) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x15623445883) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1822fc5d8af) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1c23746d8d5)) (.fork (leaf 0xfa1d439865) (leaf 0x12f82e))) (.fork (.fork (leaf 0xd212423809) (leaf 0x18620c21803)) (.fork (leaf 0x17e2e45b8b3) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x11f80e)) (leaf 0x1d633c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ae34c63897)) (.fork (leaf 0x1de1bc35867) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1e22c457831) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1de3b47586b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xb4d62234)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ce39471863)) (.fork (leaf 0xfe1ec3983b) (leaf 0x10960b264))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1822e45a839) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13be704de))) (.fork (.fork (leaf 0xde1a433847) (leaf 0xd45a1246)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 95 [96, 93, 87] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 91 [92, 89, 95] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 1 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 10 3 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xda1ac2682d) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x2023e47a8e9)) (.fork (leaf 0x17e2bc4782f) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1d239c728a9)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x13783e))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1ee3cc6b8d3)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1fa3746689d)) (.fork (leaf 0x1ee1dc33837) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13766727e))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x121892)) (leaf 0x1da3344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1c23646b8c9)) (.fork (leaf 0xea1cc29833) (leaf 0x12d82a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x5702e)) (.fork (leaf 0x1e62ec598a3) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1d638c5586b)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xbdd742e6)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1da3a4728a5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x10de14426))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x2023e440879)) (.fork (leaf 0x1762cc5589b) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x16e2bc53827) (leaf 0x14267d284))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xdbdb024a)) (leaf 0x1e234467851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 3 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 93 [89, 85, 77] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 12 4 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e636c698c3)) (.fork (leaf 0x1d61ec3582b) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17e2c45788f) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x19a2744688b) (leaf 0x13683c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1de39c678c7)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1fa3746d89d)) (.fork (leaf 0xf21dc39867) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xde13c1780f)) (.fork (leaf 0x17e2dc53837) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1e23bc678af)) (.fork (leaf 0x13a26c4a81d) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x120810)) (leaf 0x1a23346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xfe1bc2782f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x2023e470881)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1aa2744c895) (leaf 0x125643274))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xb8d6a236)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1d639c718a3)) (.fork (leaf 0xf61ac2d83b) (leaf 0x133836))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1a233c2884f)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xd7da8248)) (leaf 0x1a233c66891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 2 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 11 3 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xe21bc3584f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1d239c54869)) (.fork (leaf 0x1a224446889) (leaf 0x1388c0))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xb0d5a2b2)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1be35c6785f)) (.fork (leaf 0x1021e434839) (leaf 0x105e04262))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x620bc1682b)) (.fork (leaf 0x1822e45b8a9) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x2023c4768d1)) (.fork (leaf 0x1822844e891) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xd0d9a244)) (leaf 0x1de3446788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1be3746d85b)) (.fork (leaf 0x1e61ec39853) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x610a212422843084)) (.fork (leaf 0x1ea2e45a895) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1722844c889) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x11e80c)) (leaf 0x1d636c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1da394628a5)) (.fork (leaf 0x13224444809) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xb215429845) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1822f45d89d) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1d22a453889) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x12681c)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(prev h 0 2 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 9 3 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ae35469893)) (.fork (leaf 0x1d21e434865) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1d22a452889) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ca31452865)) (.fork (leaf 0x15226444809) (leaf 0x11161b434))) (.fork (.fork (leaf 0xea15429815) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1fa2f45d89d) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1e61cc31833) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e23b4758e5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xc357f23c)) (leaf 0x1b633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b235c63897)) (.fork (leaf 0xe21bc3382f) (leaf 0x12a824))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1622bc54831) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1d239454869)) (.fork (leaf 0x1a22c448889) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0xb255d2b8)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xfa1ec3985b) (leaf 0x106e06262))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xde1ac1782b)) (.fork (leaf 0x1722dc54839) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1822844e821) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xd1d9c336)) (leaf 0x1de33c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 94 [93, 78, 126] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 5 4 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(prev h 0 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 9 5 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ba3646a895)) (.fork (leaf 0xe21b435865) (leaf 0x1288a0))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x17e2bc5588f) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x15e2444788b) (leaf 0x11762726c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1da3ac668cb)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1c23746689d)) (.fork (leaf 0xfe1dc39867) (leaf 0x1308b0))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ee2dc53837) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1de3ac738af)) (.fork (leaf 0x17a2844e88d) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xca58d240)) (leaf 0x1da3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1021c437869) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x5)) (.fork (leaf 0x1762dc598a3) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1de3ac5586b)) (.fork (leaf 0x16a2744a815) (leaf 0x126645274))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xba56d236)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x20238440861)) (.fork (leaf 0x17e2ec5589b) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1e638c698b3)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xd95ab248)) (leaf 0x1e2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 7 4 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 2 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 11 6 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1d61bc3582b) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1d62ec578ab) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1de3a4738a7)) (.fork (leaf 0x15626c45883) (leaf 0x114621440))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1f63cc5d8b3)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xf21d432855) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x15222414809)) (.fork (leaf 0x17e2e45b837) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1422744d895) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xce19431843) (leaf 0xc6d8623e)) (leaf 0x1ba334658c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ee35c63897)) (.fork (leaf 0xde1ac2782f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16e2d459893) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1aa2644a893) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xb6565234)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1d6394718a3)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xea1942a845)) (.fork (leaf 0x1f22e45a899) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0xd5da4246)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 6 4 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 1 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 10 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfa1b43284d) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e23a4738a9)) (.fork (leaf 0x14224447889) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1da3ac728e3)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1021e43b839) (leaf 0x103e00260))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1422741081d)) (.fork (leaf 0x1822e45b8b5) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1de39c6786f)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xda19431845) (leaf 0xce595242)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1b235c64859)) (.fork (leaf 0xee1cc31833) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xca15426845) (leaf 0x6a054)) (.fork (leaf 0x1722d4598a5) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1722644b889) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xbf57723a)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x14622c41803) (leaf 0x134838))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1f62ec5589b) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xdc5b1360)) (leaf 0x1e2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(inc h 8 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 4 3 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 93 [85, 77, 125] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 12 5 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b635469893)) (.fork (leaf 0x1d61b43584b) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x13623445883) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xf21d439855) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x14620c11803)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1b62744d88b) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xc4d82302)) (leaf 0x1d633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1be35c69897)) (.fork (leaf 0xde1ac3382f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1622bc48831) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1de3b4758e3)) (.fork (leaf 0x1a626c49883) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xb4561234)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1ce394718a3)) (.fork (leaf 0xfe1ec3985b) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1722dc1c837)) (.fork (leaf 0x1822e45a899) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1f63d479873)) (.fork (leaf 0x15629c51883) (leaf 0x13be70280))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x123896)) (leaf 0x3b86f0d019e3184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(prev h 5 7 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 1 2 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfa1b43582d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1de2bc5382f) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1d239c728c9)) (.fork (leaf 0x19e2bc4780f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1ea3cc6a8d3)) (leaf 0x1c631461883)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1fa3746a89d)) (.fork (leaf 0xfe1dc33837) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1de3ac678af)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x121812)) (leaf 0x1da3746684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1b235c6a859)) (.fork (leaf 0x1e61d439863) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xca15422843) (leaf 0x5602c)) (.fork (leaf 0x1e62dc59893) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1d638c6586b)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x128649276))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xbd5732e4)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1021f43685d) (leaf 0x10de14266))) (.fork (.fork (leaf 0xb615429843) (leaf 0x2023c440871)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xdb5af24a)) (leaf 0x1e234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 3 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 12 3 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e635c69853)) (.fork (leaf 0x1d61ec3584b) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1d62ec5588b) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x19a2444688b) (leaf 0x115623444))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1be35c678c7)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ba36c6689d)) (.fork (leaf 0x102175) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xbe13c0f80f)) (.fork (leaf 0x17e2dc53897) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1e23bc738af)) (.fork (leaf 0x1ba2744d895) (leaf 0x133e604be))) (.fork (.fork (leaf 0xd619431823) (leaf 0xc8589310)) (leaf 0x1a23346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1de1bc3382f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x2023fc60881)) (.fork (leaf 0x1762d459893) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1da3ac5586b)) (.fork (leaf 0x16a2744c895) (leaf 0x124e42274))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xb8569236)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1d639c718c3)) (.fork (leaf 0x1f61ec3985b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xf61ac2d84b)) (.fork (leaf 0x17a2ec5983b) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1f63cc71873)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x124898)) (leaf 0x1e2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 6 7 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 2 3 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1b235c69897)) (.fork (leaf 0xe21bc35867) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1d239c64869)) (.fork (leaf 0x16224446889) (leaf 0x138840))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0x1f63cc758e3)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1021e434859) (leaf 0x105603262))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xee19c1b827)) (.fork (leaf 0x1722dc5a839) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x2023c4768e9)) (.fork (leaf 0x1422744c821) (leaf 0x1408d0))) (.fork (.fork (leaf 0xea19422825) (leaf 0x122894)) (leaf 0x1de344678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1c23646a899)) (.fork (leaf 0x1e61ec39863) (leaf 0x12e82c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x2102202402803004)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1b22644a889) (leaf 0x12c651278))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xc157b2f4)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ea3b472865)) (.fork (leaf 0x18628c41803) (leaf 0x110619430))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1ea3545a895)) (.fork (leaf 0x1822f45d8b5) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1722a453889) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0xdd5b3364)) (leaf 0x1a233448851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 4 7 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(prev h 12 7 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b6354698c3)) (.fork (leaf 0x1d21a432829) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1d22c454889) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1922a444809) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1fa2f45a89d) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x11620c05803)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1b62744d893) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xc3d802fe)) (leaf 0x1d636c678cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1be35c698c7)) (.fork (leaf 0xfe1bc35867) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1822c457831) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1161e9)) (.fork (leaf 0x13625449883) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0xb355f2bc)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1e639c728e3)) (.fork (leaf 0xfa1ec3585b) (leaf 0x132834))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1722dc4c839) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ee3d479873)) (.fork (leaf 0x14e29451883) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xd2d9e33a)) (leaf 0x1de33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 94 [90, 78, 126] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(prev h 5 5 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(bitC h 51 1 4 (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(prev h 0 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 9 7 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ea3646a895)) (.fork (leaf 0xda1ac3284d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x17e2bc5382f) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1e23a4738e5)) (.fork (leaf 0x19e2bc4888f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1f63ac6d8cb)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ba3546689d)) (.fork (leaf 0xee1cc33837) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1ba2744a81d) (leaf 0x13666527e))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xcb58f240)) (leaf 0x1da3346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1e61dc3a873) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x7)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1ae2644b893) (leaf 0x13b846))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xbc5712e0)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1e63ac71863)) (.fork (leaf 0x1021f43d875) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xea1cc32863)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x12581a)) (leaf 0x1c234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 7 6 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 3 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e635c698c3)) (.fork (leaf 0x1d61ac3184b) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1d62bc5582b) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ce31c53867)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1da394668c5)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1ea1d432855) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1e23bc758af)) (.fork (leaf 0x17a2844e89b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xc758730c)) (leaf 0x1ba344668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xfe1bc3382f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x9611421803) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x16e2d459833) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1f63b47586b)) (.fork (leaf 0x1aa2744a893) (leaf 0x13a844))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x11b806)) (leaf 0x1ae33c63847)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1e6394718a3)) (.fork (leaf 0xf61cc3583b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xba16c2684b)) (.fork (leaf 0x1f22e45a839) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1ca2d452825) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xd65a5348)) (leaf 0x1a233c668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 6 5 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(prev h 10 7 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1be3646b8d3)) (.fork (leaf 0xda1942682d) (leaf 0x1298a2))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1a224447889) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1de3ac738e3)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1021e43a859) (leaf 0x131832))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x7e0dc17827)) (.fork (leaf 0x1722dc5a899) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x2023c4778ed)) (.fork (leaf 0x1822844e899) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xcf597242)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1f23646b859)) (.fork (leaf 0x1e61dc39853) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x72064)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1422644a889) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xc05792f0)) (leaf 0x19e3346584b)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1d239462865)) (.fork (leaf 0x14624c41803) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x17a2d44e895)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1f23d4798b5)) (.fork (leaf 0x15229c52889) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xdcdb2362)) (leaf 0x1c234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 8 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 4 5 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 12 6 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e635469893)) (.fork (leaf 0x1d61ec3786b) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1ea3945a875)) (.fork (leaf 0x1d62bc558a3) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x13623c45883) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x1ea3cc5a8b3)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1c23746d8cd)) (.fork (leaf 0xfa1d439855) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xa212422809) (leaf 0x12222408809)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x11f88e)) (leaf 0x1d636c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1be35c63897)) (.fork (leaf 0xfe1bc3584f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1f63b4758e3)) (.fork (leaf 0x13a2644a893) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xb5563234)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1e63ac728e3)) (.fork (leaf 0xfe1ec3585b) (leaf 0x10960b414))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x20230440841)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1ea3cc71873)) (.fork (leaf 0x16a2a4528a3) (leaf 0x141852))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xd4da2246)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 1 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 10 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xe21b43284d) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x2023e4748d9)) (.fork (leaf 0x1de2fc5782f) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1d239c72869)) (.fork (leaf 0x11518f) (leaf 0x1378be))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1f63cc6d8d3)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1021e43b875) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xbe16c0f81b)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1fe3bc738af)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xcd593242)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1c23646b859)) (.fork (leaf 0x1e61d439853) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xca13424845) (leaf 0x5a034)) (.fork (leaf 0x1e62ec59893) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1f63ac658ab)) (.fork (leaf 0x13225c4a889) (leaf 0x12964b276))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x11d80a)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1da3a472865)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x10e615266))) (.fork (.fork (leaf 0xb615429813) (leaf 0x2023f44087d)) (.fork (leaf 0x1762cc5583b) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ce2bc53827) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xdbdb035e)) (leaf 0x1a233c48851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 8 3 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 12 4 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e636c69893)) (.fork (leaf 0x1d61ac2582b) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x15e2ac5388f) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x19a2744888d) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1ee39c6b8c7)) (leaf 0x2023045e8b9)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1c23746a8cd)) (.fork (leaf 0xf21dc39837) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xba1540e815)) (.fork (leaf 0x17e2dc4b837) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x17a2744d81d) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xe619431843) (leaf 0x120890)) (leaf 0x1da374688cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x108a0f) (leaf 0x12c828))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023c470881)) (.fork (leaf 0x1e62d4598a3) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x125643484))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xb956b236)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e639c718c3)) (.fork (leaf 0x1f61ec3585b) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xba16c2a853)) (.fork (leaf 0x1f62f45d83b) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1f63cc69873)) (.fork (leaf 0x16e2bc548a7) (leaf 0x142854))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0xd85a9248)) (leaf 0x1a233c66851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 2 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(inc h 11 4 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1be3646b897)) (.fork (leaf 0xe21bc3582f) (leaf 0xeadce252))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1822c4578a9) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1f23a472869)) (.fork (leaf 0x16228448889) (leaf 0x11de34270))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0xb155b2b4)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x116a2b)) (.fork (leaf 0x1021e42c839) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1822e45b899) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x2023c4748b1)) (.fork (leaf 0x1c22844e891) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xd159b244)) (leaf 0x1de33c6588f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1f63746d85b)) (.fork (leaf 0x1e61ec39833) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x2402803004003004)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1b22844c889) (leaf 0x12d653278))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x11e88c)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1da39452865)) (.fork (leaf 0x15224444809) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1622a452889) (leaf 0x145683286))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0xdedb624c)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(prev h 0 3 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 9 4 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 13 3 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7e413244f594ea2174596885689e71f2c59087c888eb11d453944f18ee625e2260c291098113ae2b68a7489d3090c11144e78cce12fa042ca750ada0212151c2a3053a096a268c265095e1d243e8407980f21594539408b94ee0efc1e3808b07e60982263c11f0896065225fca1f0d4912f608f83e28977088c564821c896f12dc39144b994de1f643ed86810d1227ec4fb8a85096f1b2c25ac6c9095d12ce3e68b1d0fa112c65008a05063d12be3ee87d704c912a63c689a10f9111be432846e88fb0d9c1a6847785ee0be412d4475889e20bc237c86904c911ae2f385cc88c7129c25486aa88c31ffc401825c889f29cc41581f9105d110617782eb04b50bd615382fe80ab0bd4179825a80870a04037807304c2010c02a80da887b3bf478642fd85fa3552217c2fd1aa5106617e8d5087cb0bf46a743bb85fa3532090c12118d50ea60908c68873b0484633438d824231921c5c12118c50a5614a8c5c87130a5462d4387852a31621bec29518ad0dee14a8c54852f0a5c6204377852e30fa1bac29718790da614b8c3a86cb0a5c61c4347801630c219fc2e517c50cae1728be086370b945ef431785ca2f7218ac2d517810b7616e8bb086270b745d742df85be2e8a173c2df17410b165c982e7058a2e12187c2e717010c1e534852c8507299c141408594ce0212182ca7914360c0e3aa89188603200453a42ff86be0d3217ecd490002352a170c6b30d6a1adc35c82650fee1fe4542412794ce048c09342d981a200d406b42d780ea01ba167ca4512e90b065dc8bbb0533158c5374297986a0a1c61b429598a2314c091c1230be229e20a7cc6d18de053c535412198be0a2c63040cd984630845598bfc8017002c6088c1e80170bf406682e517ca0b8c5eb82e1178e0b745db8121052e0a6416082cf052a002c7858f09168d002e0058b54852b0a545b142cf85ae2db2160c2cf16f50a661608b8a852f0a5c5cd412185b22ea2066c2e505c60b5416e82df17f22fec5f38be917c62f4c5ea8bc917862ec45d180cd058a0a645c18b8516fe2dcc0908b70819b2e4c0668b8c85fb0b9417182d5181a303c5fe82e917ea2f8c5ea8bc117722a845dd42e997fa2f9c5558be885cf0b9c5b7827916e10b9e14c8b7285cb2f641448bda85c70b541708bc485ab0b8c17282d5058a0a645ca8b97171e2e0c5c28b7f16e6045c5b842e585be2e92171c2dd17650b8617082df05b22e9a170c2dd17690b7e5ce8003173d0b765d5828117590b6614b82d517310a5e160829717110b0616782c116f10b3e16b82cf16d50b5e16b82d91e123c1c5a242d980162d4a16bc29516c10b5614b82c5170d0a5e160829716ed0b0616782c116d10b3e16782d51e0e3c145a142d580162d42167c29516bd0b1614b829916e90a5e160829716cd0b0616082c51e0a3c0c5a042c580162d3a160c29516b90a6614b8b6505320b047808eff16790b060058b4a85330a545ac4297852e0a647818f01167d0a660058b4c852f2d6c14aca6716ad002e5318b4880130024578800a85270024577800a85230024576800a851f0024575800a851b0024571800a800f0024567800a800b001454a8006851700145498006851300145488006800700145478006800300045468002850f0004545800285030004544800284f30004543800284cb29a45328a8084c3299c5318a7e84bb29945348a7c84b7298c5338a7a84b3002c530800884af002c52f800884ab002c52e800884a7002c52c800884a329440054241945a002a11ac9bb001508be3b4800684531d9c00341fb8eca001a0fcc763000d07de3b0800683eb1d7c00341f18eb6001a0f7c759000d07b6394800283d71c7400541e98c12001a0f3c607000d0776301800683b3180400341d58bfa001a0e8c5fb000d07162fc8006837b17dc00341b98b96000a0dbc5c7000506ce2c08006836315fc00341af8afa001a0d6c57b000d063e2bc8006831b15dc00341898aea001a0c3c571000d06162b7800682ef152c00141678a92000a0b2c541000d052629e8006827314e400341378a6e001a09ac535000d04ce2998006826314c4003412f8a26000a096c511000504ae2878002824b143400141218a16000a08bc5090005044600385070009043e00385050009042600385030009041600385010009040600384ff000903fe00384fd000903f600184fb000103ee00184f9000103e600184f5000103d600184f30001039e00184f100010396273800881c712dc00440e1896a0022067c4b1001103261c58008817f0e2400440bd870e002204ec2990009026e14b800481330a5400240978526001204ac2910009024e147800481230a34002408f850e0012046c1370009022e0998004811304bc002408382560012038c101000101b607d800080d703e4000406981320012033c0970009019604a800480c702440024061811e001202fc08b00090176044800480b701ac000405980d2000202bc06300090156030800480a7017c002404b80ba0012021c059000900fe02b8004806b0154002402780a60012012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1a1453746838d0629ba3b5c68914dd1c8e0038722863f0c7c539476980021cba3b3c90914ed1d964918a788ec7247453c4761852228c23afc0050ed91d7648c8a788eb7248453c44ed852613b22c1c2890b051d664188a728e9b215c53a474590be29d23a1c82d14e5097e000825e8e7b20bc539454580061512146c28d11850efe1df8a768e5b0a1c081431d863a29ca190c32114e50c8e1918a72864f0c9c5394325864a29ca305c28b0c151cae140806e8e5309e4014429b800a0a6a232c3c714ed0ef61de8a7687870f0c53b43c1878229da1e2c3c514ed0fb61f68a7887d70fac53c43e987d229e2147c28f08c906060c08a6a82f705ec535417d82fa29aa0bfc17f14d5173614385cc8e4f242c53b4725921a29da390c90f14ed1c7e1498a528e3b216c53a471b90aa29d2340c00914ad15363408a6e89df241453b43758502153218dc00909dd00e601c8a6a85bf0dd418d8c2b019a30b46088c1518020b7c5f380b717d10c6e608831a8b0308fc11242b79c161604706417982f229aa158c2b1056e096a38cc0b3015e096a1b6c36d11260d3a38ac1130346067a1cdc39b04b51c364d186fd92fa2c8c4ba46718ce22e4218dc31b1831148e2918ed08ddf148c76742c185822ef231fc63f17990aae15382ab135625d2375ca730e7e22a441546d794de1adc34246d394e60db439f88328d9f3ab44d28eae85b736e416d8dba8d9b33cc35d8cf48d97382c4358e0c8d9311041b183528c97192c0dd82650d8b001413046a39a5e092469646a19a0233cc67a8aca8d3f36e43ef8dba8d330d2c5548354889b26cc2268a788d2f047c1f5469584e60c7a349c477090d1a2e1398a728c6b12bc31a82648cff02d426c82248cfb09243888459009e065233cc9fb13ee2a1233bca77140228145398273077d19d61a88ad7069519ce4d585ed12e9164e43388631509145e229814308410f9e0e681cb04b50d1e198886b14e50cae30c861b04b90c561f38a7885d309e428b42e58c2a183c12e42e394ee0fc427d42d58ee626243dc429794de1a245808684852b29bc4ff81218ba61a02063c5e30d6a1aa2005c6730cea048414a82dd189e0a5c195831500160b5417182e5186230cc17480c717d2308c2c98bba818f2f045ea834717ce30840638bc8868f2f8c5e88be117ee30246088c1a862b0c545f88347019a3012195c347019a0cac6048c1d001630ca33ac14f18f119ce63e8c8a86ef053c63b42dd86ee19cc18d8c1d05ba0cac6054673985e0c6c6088c1886370b746038c0505d20b7e1628bec85bb0b1418a8bf2858b0c6c339867505ba0b7c33882c48ceb0b045df46738c7e2f3a338cb8d00a22e3a335cd3b000e34f2334cd75000a35da332cd830eee3612331ce3f0706390232dcea3131a3a92291c5231d9a17cc76545238a4629da326ceed05263bba19fcef500123bda195c31517ee0cfc31f82e317a50c56195864d05820c52326c63f17a1192653a8d670eae35a2323ca77071e022a322c11503460672320c1a70082066231fcbc909d62f2a31ecc21184617042dd82648c7736cc6e38dc91b7236ec6d68add1b4918e63bf889b0a3a1ec2041c1950106066231bc9ff0caa27ba31ac7390f7118ce35b86b5095d18263f086088c4725f459289768c3f156c345461d8d0e29ba30bce8708023a22304c7e704c9181e3b9898912f518163c3878d06990fe674383f91d11180e53781d1037a1a0a300c5fb0d9607e22ffc82914e517f633f8a6e8bf71b3c36984ae8bf3279c59589ee8bef25dc584897e8beb286c4f345f3941e29ba2f8c0b506fe0d3a2f7c1bf02c2137411f82188bdb1e143c5825c8b9729dc2148399077d17261f983f504c110ae1d883af04b51096212842b1505171e4158a728b8b12441cb84868b73241c53b45a79d0e24bc74445a5821613ea2d0ca7707ea042c1e2459f848604fc25d459d87da2ae41f345978b861714542402b805629aa291cecb1d9a148c5018a728b0321e443982648aff2adc0cd457d89fe279a2bdc85914e915e63bd87b08aef329c65e457594de15845394573906629ca2b8c755136213ca27bc85f15fa21720d8c4f7036216a22b7c403150515b60cf8ab90331159e48e8b1d1241159612180da8ac73adc1478eb88aaf2b1c10d45539d0e3a2449d893d04c9154612580da8a9f099439c88328a970d3c56f834a8a9337746f845479c960a3472645439356260229fced70a7d150612180d48a2b1454770453f8a2a3b7a298c53114e514e650b8a13150914d648f8a78839f073c29c8a6e84eb09d429a453d94f214ee50e85e3123114e635a86ae8a6f1efc3de87b28a6b1d0c53b44f7835a13dc1324533915e226c1a644f789ee08a43d7450f8cb2173222fca270a1d04a622f81288a630c8c569832489ef06b427b452d88a60662211c28f084514ae74383f71d11108e21183ef08761192291cecb092e3b3228dc7d315ea1f4228cc7b116421eba28acedb05223b72289c5eb12311446337866d04b9143e2f586a489ff206427f450d947a295a285c1d104c914260d982648a0f19ac334825c8a0b29e448c8a1b14e9140e524897e8a03070c10c44f9913613e227fc81704b906be0d781d904c907e63ec87db150906c60d884af04ca07e43d744fd8e9e1f2227dc3c315a60f1227cc8a7115e29cc176834c89ef) (ReplayFast.packedGroup 6 0xad415783e691a70d4456c834c919f233c58d852713561f3a468c7b3162a1ed2467c52713561f3216ac4af04ca1cec16a48cd8abe20d2465c6b70ad21aaa464c51f0f6622840b28af70b61231e2aa8374918b02ac1b18350843f086455f821e9187177c35a86ac918307a40ea86ac917f262439f88bd8f6205243dc454f94e611d4237855f0a9d22e623782650e721d6245bca771312227a458c4290a2d22ae539873f141a171a0e7c5df039d229605a824301ad125e508849714e522860b281490b59063e2a6818f0c39227e53b885f10e51bae5398a0d0dd5113622684530f9107260e481c70f8122762f186ac912b269c3404891838617ca447c99510b726144bf46c18922216a0c0ca6b02f62ad40c046bd895e1b0435e42e98a3a0ba2446c6110c1a09722b3c56714f1221e1ca839304b521f630989ab12e921ee13284af0e961f4a439ca770e421c9439d85d504c921ae2ea868290cf1cd43b4486594e6157c34281b30e79218e3578b070d55218624b849113d917ce05585f290bf24ac496826490bb0e3c1d18a7713fe27a22bfc57f0331216e24b89e887370e641cd40a9805a02a40a0872890b3042c0bf485784d6097a08cc1190e590eb61d683ab04b521560d181a704c11fb624884868d2b29cc24b89ff14ee29cc220835f0d2917ce11e822b027e08922cec59d14f1125e2f9849714ed00be017815d0e511f0615c82bb04b51af60fc86bd095d1efe3a787688f5f399c73e47ad9cce39e21f2ce5b1c6e0f923d5ce111c450c4e1898e008f53379470047a79bca37ea3d0cdbf1ba91e766ca8da88cd736546d746658cd619923caccf91a191e4e67c8d128e5f0e2c67146a3999a338a334cccd19d10d961b28cbc814b029464c465b99023262326c0a5192519266408c9287770eec3e08e2487770df43df8e1286fb0c4c3d78dfc86270c4c3d68de686270c4c3d58dd686270c4c3518dc086270c4c3348daa86271924189837d0776357a324c6491b2d0c4e32583130f523492325c6430f4e343a321c5630f4233ea2b1c38b0f3a33921c5c38b0f2a333a1c5c3650f2632fa1bdc0010ea21f4c3cc872e86cb0b5c1c58ca885af02941bd8c94829f0a04009805505ad02961b2814f190500a6007800d04f20124151802880df0a040528075038201ba297c643036a192a287c60d050e179c2e9850e89cb22fc297449b89ca126a162c2c50fd90b9e1628c1505ce196c6144365858a0d943268c168a47158c29147e98ac61fa23eac7d50fd1214e7428e9490a33a0c74a484f9d0a3a4a424ce831d2521167308e729087398473848419c5e10ba41fce091c3d20ce7038e1e9063382470e482f9c0e3872416cddd1be520ae6da8dca905336dc6e548239b6a373240fcdb71b9920761ce8da085fb346417e480b9a360bf2403ccf11a09200e6778d048ff733c468347f9998a3362005c00b19691fd60058cb28fdb30541b242c58fda0b145f747ed97d6300a19fcee5067d0ea6771833e87133b9477443779dc63ba216ec2dd19390c3e16e8c9a80170b740058c9e85bf0c3c64242dd8fda0ddc1d4838905be0b7462647ed861e32223f5c30f190d0cfe773833e8a2b3b6428a45239d92148a3f4cec70a451bbe76286ee8fcf3b0c37745639d42158a3eace9f0ac519c674e86708cc73a6c338463f9d3218fa217ce3d085d106671d84188a8f38e42a386631c89151e2a38e508f83383c3dfcdf90f5f378c3d6cdd30f5736f4351cda70cd319246c9439d9aca0e721c6cd6307190e1e6b083868ccb35741be4649877619943348d5b0c9235aa334c6691af119963328d8685fb34ac17e43699a520da218bcd27062d19ae691831287771ea41dd866b1a421a8c698466b8cd634fa3d4cd0b0f4f33dc3d0cce10f3b332c3caccbb0f2732941c5cc9106f7053c63f4365984e0b9a0a7c65b029e0e2c1bd8c47184a0d920a7c14f18e1196e609864d97d62ffa160cb7f058110f65be82c0867f10f419f864d1de50cfe19f8efa887b10f432d864d1de1196e19f8ef88ac7158c75a865b1d55158e2b18ebe8ce319c4759865b1d5119c62b18ebc8c7f18fc758865b1d4d18fe2b18eba885f10bc3318e48885f151c72a44198832198c72344198a8e394a1f2c3e50cc6390a1f2c5471c9d0e761ce83e50c9235ca1f2c6691b010e763328d8e871b0e341ce86491ae10e763348d7e871b19946c64387870e0e343248d6e871b19a46be43878cca362a1bec37d070e19246b643878cd235ea1bec6651b110bf617e837d0d4634e21bec66b1a8d0da621783690d4634da1b4c66b1a890c5e20c83170d4634d218bc66b1a850c4e1f283130d4634ca189c66b1a810c3e187839d05be312c1c3430f829e31d2173c2e7071a0df41b48c4885cf053c63942c1862e18fc160831305ce0c3c33845d78bae29ba3c6c5d30cbe1732369c8bd14e907be25782650f6e07bc3e744b7800e12da081c28702aa0464081468b86c61b4a149c2931466294a1e3c9ff14ee2814500868b078d0e0e1c1887d06a11e0e1438395020e040a33bc9ff0ced1dfe05a81bf047e13740b082248b4b29dc1fa85a48a1b22d445e80a306a50026004850c839f070c0e7446b850e11aa3b6c053007e036a344c5ad15f216ca343ca6f0d122bec343413b85160fd408a81a3021604ea27dc4fb14ed0f8e1f18a788d0b))) (q (ReplayFast.packedGroup 6 0x2a9c10c4a5d81621ca2363c4950d8e09921fdc3fb150515be7438e890c2e15ba4c8ca6b045605ea284c9290d5614242bd410d821a29aa49dc3f7080a29e4130893b14b91c7e3a08e6c8e031c044c8871e94f729e422583e2925f29e422583ea87fb0ff44978a7894e329cc1388a6494db13ac38d4a698cce299e50f89f294cb29cc1938a9f064125565398a6504e6255453b4a6594e60dc41934a638dfe15842d549419282000c1304a618cba28044f94a5f9402153252ec00304c9296e3a9876894b3010450b4a5793fe27ca52ac19b15320672529c9b1060929463bc87689043092435645d78496065202fc0d500be0342086c10d0bae29da03cc82100f20c8a17ac4d505e9292650d84ff13e5290e34f8dc2895b129c25689ee94830d8c17888d284531ee445e822904c925be50e89e683771374055896e836b328465181b50376098251fc9ff096209cc53b4a399cee21243ea8515087a39fc74786630fce14fc52489d6946f11044744a35822a068c0cd48d78a3e16642ca88d704c9276645188ad150926de5398a01136d267613a89df0ed123864ce87db12350b7e3678c8f14d631f44a782df192e32aa21ec43d11c121064ec884087cb39644ec83e48c7f10f431f454793b2151a3f5c6cf0fd519961f88664870f0fc41c346438d9e0b043218d12871b0fc41c6481d87e22072187c6cf061d28c636782de814b0b0436780a485bb1b3c16e472f8d9e0b0439745638d9e0b042b1437d85820fc4367837c8c9b0b04367864c8c971b3c160864a945f0b0436786431a190d9636782c106c90b5e36782c105ad033636782c101990e2e36782c1071633a23fcc00b0ff10c4e36783f105820c4a3eac43d0fa9148e21e85228fd310f43f44671887a19c2331c43d0cc5211672c884490873964421441993b21062217c9d91c6210ba407ce591cb91d0672c8e5e899f16142c4825c895722b438f42758e8209d4539424d8956111c1c0824d099e0c6a36aca7704c2172413883c0809705e4025817e82af054c0ab825a895b12b453a422384422ac4111416394e6097440787330b8d05860b0816304b51b4636a86d104c928b620f8e96945329bc3278a238d6e0a5a3a1c751124d1cf63a18b150e79203e406880f04b92886225811b032928664fe89ea942f065c561819e80f301e45374a15854a0aa412d4a138cce287c4f34a118ad215ea43eca4710f9283e53983630a61282e26e82f4940f22d44454a05847a280e08f819c85b70b6c6d68d911b3127d64a78a6a93cb14543f3853f13ad278e3538b0d0d492786195897493bf1dbc3ba825c8caf195c53749db89c613642fc49d5925e0ffc53c490f931225fa3fac6d3116a152a005c6cf0fea238c4ea800a91c7253c63d46cf98861b3c6218c45021a29aa367ca770bae311221ec6cf14f2238a160c2c10a4210f21f8c3f1121e29ca4ecce35115e38ca4ebceeb067d275616f82dc917322e453949d38142090c48c49cf829a11262248420939b02ac4744943829626fa4a0c943128209924e2ca6f0d6e1b5c0c286aa90b3068c42c48df8142237a4e1ca1d13e51d1e22d844b12fd1cc639887470ed107d60fa875a83e308a40f8874c938329144f949bf805a1ca24deca1f13d526ee14c8561064926e657b85ac936f29cc3a085610b8d26d653c89a1143a1d2c3b2822f0fa521ae4d48af710d500f6015803d0e5126ce53b8a6f020204242ea887303d218724d7c44b084121ae53786b510d526a653786b50baa18724d2c75512490a4e4c58292933f09ac4c7499b8f6607dc3d849058a421ca40a58a6a8bb3097417285d91209265e384821d027e29aa0ecc54d03b21a124c7c27d04bd261e018872882cb027419b8260829305940a485a883eb07d43ae49798912121a4b7c22b029a08724b6c19500da1f02473c4af11ce09924b5c4af04ca1cec3dc4969943a22724b3c4a7090d01be040806e8e8b0fbc1f54009943200220c4c71b11da1d140c4826492cb3a3c748852b1cea39ea4aec2a9054a247a361ce7b1d15125667986c319e910ce21982c485cf124c26042c5892a13b2066c2c5019a0b9a4aac9ff14dd254e535813f1295254674389431d11253e65081ab1945252e535826110aa00cc0c0494987de11920d9ca750365233e3ee88ce927f12b425389ea926f0ddc1d4493199923342363ccf30d8e33d2494c6ab03a21a92004c9a7001106b62b981ad0b8d249e3998768924708e412383ee92430ad4157825a923f06fc0e0825a923b08e410e491b8f9a2c6c3e74919845604fc10e49159bc237a2470ca791cee14ac4248e7f1d1e2382487cd5704ea3562256ca1b095a29e2486c26b04b50fc66ab87411ab106ce2b4871d03661aaa1f7c3f107dd242e3a281890e3523f635988fc921313ac47f489d8d6a2272483c5cd04b9115e0ee861c848b091422b831a920b09742e785cc9203110c54148ff8486034247ec6b9150923ee7018e1891f3386471548f38486056410c40a9809a02a213fc27f04bd23b653a87490e8a08a43e94501847e1402475c4af04ca1d243e948e986c60d32473c73b0f691a661bf869891cb1d544d087d2868f0d1c13048e39d5a116c75748e18faa198c28a87e706ee14fc1d443ef87de2a0a46fc22b0b3d23760e188c315fa073a46dc74f0e6a1da246cc6b704c9235e35b858291ab) (q (ReplayFast.packedGroup 6 0x2ea64ff8aee974f01440ca4ba594d6041c5d1c43702f12e864c48976806b00d4029856c973f1df42fb4aa3954636925ceced314563b525cdcdcf1736373c53a88051ba12e6e53982f11ba11a8667686a09733172402f837907020fba5cbca6f0fae1f742578b958ab606be0d78b909727291c4f7450b820204440de8a6f0dfe153430e855b0a152e462d78af30b652e3e05b837f0a95115e0f48456835f15340d786848233041c08c4b8d996e195c65c4b8b81560d9c1a64b8981ea14a45ba49f189c613644f84b878e3e39fa5c2c6130e192e0e3ca8664886708b42194b818e961f3a5bfc27307792df611f80b5043d2b6e1a98adb06a12dee1bf80a3069d2de61bf80a306a52dde12e83750ed12dd62f6891a96e70bec1a54a918d9e204c4008a9106a52dc61478a8296cf2d9c5b7cbe7016e2fa2412ccd319ce20925b6c80f1b612dae53988a70ac217fa528c81114a12da61b180a306a11dee3bd878104b92d9e60880cc8db7268c4bd42218e121b6c1104b6586aa2ac41a94b638c32173258fc535163e1d6a5b0ca7704c209c40454b5f862e33f46884b5196a2279a5aec5eb12492d6e53b810b07ea0ef2421c6d710852d6608383be80cb0c7c0328326823b04743c1431787e20c5a160c3f1058119961f8866486d30fc41b4480b87e2202a17ec3f105f92d5e53b8491072211925aaca1f0caa279a5a9ca731402171a5a8cb0f13e12d3e53b88870b9213ea5a6c9a112fd2d2e3ab87d2969308f410c4b478166011c394448f8916123c58c4b45891e13b253fc9ab14fd299e4098a669687280440089ea9683013c47f49d59496204c4f349319a021a843668930904308742ab88208da31b44537482794ea289c2b5874c8fdf36e43f78dba904b33fc66386a287fb27541fe44ef904e20942774b3f9d163a342d38e650f5925067438e89127a2cc245cc10d077d0416082810f11710ff61fe8940967b116c4d084bc9677197c330825c967317a42e649c38caa270a59bc6cf13cd2cd624b849113dd2cce11e8159098d0fc668f87091a390b761f882dd158a325a16ec2dd195d2b166508ca3191e2b12598ce870e7a3a2222dc45b134229e2597c58905d12cae537865d1402158408686ff0a992c9e26a8b2385da23a2590c2710779119e24b846713dd1d9e3ab827d0f9112f653c84a709791c9653b8767162e1c9258ec14303292c660d481a515051d3653a871b16521d32442c8850eee0d3258ac6d3016a0d2a589c4dd02b20892586ce8f1c0639fc70c8ae30e3d2b2e63e865314d632ac4a74aad815608ac2abc557043921161bf89210a95210e0ec82649037287432a889d11b21ab2403c249047a1aaa3abc75714e91fee53c85eb13461d723a0c75514e91b3e40d8a748443086c55682208a8f201c3fd8cf319ea33ac5658cdc885f29bc4ff818e831b16b40c685aa87cb10bc1f24387885e210a18bc317070d0c3e1878cae87e30b7465843e58e8221121ddc7411cdd0e762a38e111c510b061f283f105821b3c1dd438d871a0fc41ce8da295a70e346cf480f871a36722a3c547101d10667168418817702e405d4a2b94ea28aa384c70914dd2b0e0808ad2875b00541d64a2181fa26724cfc22b14d5237632b88dc90cb2194537469594021a52175c2af05d6267a4dfc80115850c0e1818a7892ab125c4aa485990b229aa3a1c76f0e8505560aa8a2090d721ac53749978726267a4a1c6ff132d24ee3bd892691b71dec46d489189b222423dfc8170f7d00be156802e8d2f29e42538696829f00340a74499892e12621fdc047137d099e1d5826687f33a1c74483f907f51cf6203893a8cb71cf453940a7814e250a004c8bb001110ce1b784328ca71fac32d42f38ca60bca584c249047e278a582ca1b13e12c0e06c8aad01a52be636988b5016a0d4257ac0b511a52bc650089ec874f287c4f643a5874a0e9c12d4aef8cba27a2576c0ad0e551096113842495d7147c3db44f789ee29d250cc80114362862574ca1b14f12b8e715841895a72b4c53b4adf809a1ca256ec25d05ca17943288ad0875b0eb44c74ad99002280456bc65513791c7653a8801143e1c7256ac801158502ee05d825a9337266c13240c581560312569c85f0baa1d9a568c5d30b992b3e4d08304929329dc2768948959b070c4b34ac394022b0632a8a668bfb0e7c1d0825a8ab329bc2fe854c85e715641794abf86fe0d5a55dc0b90e552ae605680b104b52a6606b8a9901b121064208842937f027c0a089be956f169c53c4ab385ae15dc4a74337866e29d43658a729537035c54d80da93af398c53b87af1d221fa428a89d70a7e1f9c3388e8b1d1a169c73b87ac95573854554c80f1c4e151a2a0c04f0a810cde70583371c192a9e61180e9184123e670188f908312a96295855314f11cde39b8768954736e456e8dba8f571eac1f24445950611140d4819895431e3c1954a9f8b4e39ec7328e68952b18644ba4a938eaa12a2548c35f14e52a3e3558b030d51125e24b8a6e951b194c2b588c6951708fc06b430393420c0a544c5870aaa194c1794a87828e052c12d4a81934629fe17289748bfb2c342fe48158132098233eccdd0d9a339c67e43eb81721f02048c3e301220faa1bac811102a0972179c8150ad60dd214ec11b0cf9099e1798267053a263a350cd030d4233746734a7d8442) (ReplayFast.packedGroup 6 0x1bae1b186ea95cf2b9c53b4b1f85da2da23fbc893140d1776176836311a50a363fb828c83bb29e42ee8b1f03ba2d8a13bc27704bd301e48d88e500a21b4c0684bb985522ee2517ca790bd21c120a0c141027a096a332ca2f0cc92ee60a08bb897e3301c7434bbb908238645f840e981d22eea54bca270e222a5a625c7110c9e1be245cc8b914f1312667e8792988f37d46ff464385da0bfa18bc643062d31160e1823f0cfd16e653b89890e7e16e2621c8b511c931062c3858b04b930fe096825c987b179c3c64c3b8ef61ccc12e4c398aee19a22f8c29f0be130de59d8b42986313646184c359d162cfe331863f167d30ce33184ec9863070c5be47fb94f2289c3a987fa952f17ac4f1417d82fe2a5c0be42df85be2f2a565cacb1795306638f843c89130fbc2444ba590aa15b20a3ca6b0456051c5d240e58d9a33f2071c0e501c62a0a432ca6f089e127c0ec8864956b0d7c1a9470798220332255ca3313161c1c2554937905e380c60c47919cd2198c73d85231d161bbe28a8936891312241e0453f984603bc61044ed8a4618fc28a86ef071214fc19f448d8f221e3c56e43c194ee119455a83c0805302c40144233886a1234119436b84860892119c36b046613b208cc13d023130be01b843706ce285415f48b794ee283445b4bef984203c45f74c2d8492250a3cac7950cc91b6e4c486da838f04f40e34c2b84960342614cc111471309e36988fe984b1014232417b834a05ea60fc3bb1cfd3036083825a860f01441834b8d844e08923cacc010f29027e328809e95cf0f0c57383bc8b5736e46dd87ef171904e609c85aa8e7b24f439e4bcf98fa29ac647894f1819290e5218bce983b36b46094ba394d600dc5d14c1b85ca1bf260cce1910822b8c38f882c902b34541b4405780ae205260bccab179530564c6897c8a5f14bc6514c139b862f3a607c037132130363248576981737a46ff42d385a60a6a31ac8a70c6930264bd8b0b12fd08c63b98230980f2fac744460b8bc624b42ea86b50c1530162bb8cd2980721540cf4c018aee1a8a49bc9370c7e2ffe377853e97f7366c6d64bf98d462e0a4fecdc3179e37a22e3c9fd0b8d2fde29c89f297eb37a47348dff15552fce688831697e32b8c424871f1cfe3a3c33189e497df03cc5414bed81760892325c64b0cc92fae202840704c118d62578634921f147c3d9423184622684585890e84632684303417b846205ea04fc5e915a100be023809f005d1e8639f89890f412fa61fd84768bf7173c2ee8b62838f071c08c44b58bf612d24e1ca01138524465238a1b14c122de45b8a768f431754488479d8f3a1e82399c73314b52f9e098826497cb21a432d4aef94022bba5f1ccf30d7633d2432c86504c92f8653c8a1d17892f7e2f285cc976f11941e18497176d284605a88f28bff1cfc2ff45af94ea21a450845018b1a140209cc1390b5d2f7632a8a6e86b70de41ad834e8243158450681208e0b1c1453c4897915e225c1a648bf8c1e179456848b7917e22da45cc75511712efe2c68bbe97b719c44f248ab8ac222aa5ecc8a70e7e1ec259fc5230dde2cfa5ebc9890ee626025cdcc7d147125e66d28d9b0c7636b45e48a431bda25e2559c28910a9171e39f85c68e9729e442f87650ace1d2c2f1826492f3380c5e78e191bd22aca382ca27060518d6468851f0c691a1e5008a6e881310245378ad914e9198638387051509104e32a8a1d13d5058e45381628813112c53c84130cae121405a8a6f081a1024208840f14ea1a1c33089be8827104c05a8b9a8cc329145df449f8cbe19840b1403b893e25e2015c02b00752f5628f8bd3826616a25e2ca79178a09725e8c52504b92e7645c8a788d0f1dcc537856114ea2c5447286330486250c3434b9b881e23ca58ac8b516292e363f28264846f089c11b821c923b089c48e4b6f8d6e1ad447e87e304c92cfe28a853f126d2ba653c8e751cf62cfa559cdff15c6385438f8aa91cfe39a47478e7b0fd23a2c28a8671126e1f9e3f3853e891312242468a82882729bc209880114e9104e53a865d148e280420684090822104c20789af15d227ca51ccb8d16de2aca4ebcb9d13ad0b065cd8b6f171a0b02416cb9d147110f65ce843c8f432e6c3d0464396de2e34321472f973620b22a4cb9b0a9102965b780a48ac72dbc5c6872e87e32dbc5c6856286fb2e6c5c68b6f07e20df2326cb6f0c99192e5b78b8d0c9528be5b78b8d145d0d965b78b8d06c90b5e5b782d6819b2dbc0664577971a15da1c5cb8d16de0e2a3fccb8d0ff1002e5c6800b198a336a189cb9b171a2dbc1f883128a2b2e7428a453f973a14fa5e7cb9b1bb12f365c68cc297972e346604bc99736376a2a1c6131312291c3b98542978f0cac4c048ab914e22aa5e2c5e90eb92f0e257891a8a8b170428f85448d0f0a5c3434149829211bc13281f70eb12f06028891a8e5329e451386018eaa1d9225ac601096a07e201dc03b0e512efe1bf834a88eb076423a4355869a2abc1aa4bbd86fe02d41a548d98d6a2362014c03100512eee03f80d28e5b041c39648b9944e1fea343c6850d0e125c45c4bb980622d1a5dbc10d0a992ed638c834a976729342c686f893cb2e743f489e48be7247c2f94bb1800e2a0a5d7c05102a92eb65c68b6f0c9a15dc471836497571a8c3c9c793062d2e9653580371749)))) (q (q (ReplayFast.packedGroup 6 0x1f6c25786330fb222ec41b884b0ab61b5c2c185b70cf133be124823d097d33b628e8b150a6623943e484af02560632674c4dd05662ef2672ca7913421d92671ca2f09fd3386487826492c33a5c3c0896117c100fe0ce803f0329337e3138abd957a065a3a6ca75144e15a43a64b7986c62de266dc123032933660328057064d333e52588131425333632e8ccb93fe27aa431c3e7157223ca344c8fd0c9e218a2d9cc471c3516b634485b30b5a0a64457831e90ef21bc43b8a8493af39dc1dd8e7f13ad331639a8a5a993302ac2ee466d8cda11aa137ca7704c209bc04547af81ca2fca1b9cbff06e61ebc64c863e94db29b406d44fd916a13f2661ce171551295e32e8a5699830a6418f4a5f94be29ba65fc85504c2045452a4c3380a21f225acc1a302260672574ca7708522b7e5ac8a768fe727fc4f947f182462b421b9ce751cd639ec5748e9118650b861b982c485471fcc3f882e082af096c151815715bd327609f8c9c997b3344676893098db29e44d88c6c96070174581806900c60c8202ec05d00c20c8265dc8b50f0e1d543e44cb98eee1df42a54cb7816e0d2a65ac25b0e32012402f40e596ce1fac64b8c1719a60e2c0728a6e82f705ec5354abf86c62afa659c37f016a2d022aec8a70ab922a6454836303592bae3ee8aea9963014412181948fcb1f941b4479387e21e4a615c081185505f60be8a6a8d7f0e041bc8b1881a713ac06946bd8e161c8c35f86bc995f36443ce4b49824606720dac1b514d525be27580d08ccf199c4b749f98cce279a4eaca45102617d2381ca1b13a910d605d891f16910a4e38189f905250b1621a82c4995b0bb459b4cab8ee626342148b4c995329bc4ff8682994f08fc48f821e976b19e45da4ca58b920fbc020823b01d603525e3c2b3171d275e73b8e6b1cf6275c7488bc6939f10a44e747ad9cee39ac73d8e910fd20ddc3f386710d861eb474647f391fa1fcc17047f78ee21fda651c4eb097d30ee2308c3a8c4f092431345118a2227a2650c36708ee2afa64fc24f0635327658c819c9183050c42a81a083d307a435788c08b271c2c2c9454f9402153a2d7ca75144e16ba04bc80f012d324e32e8a0113d103a60748c928bf3286c2fc43a78cce0e9a5ddc15909ba1082578c65d15e1025e6cc863b1b662f3440f8e030e5e20fc5dd408f812e023c53c811f07d1326e3ab83e8993314ac745458f8496131a179c58f05e52f1e4f286710d8729e473b852b0d852ed63b08a848eb3153c2378758962302240468a548c4f048c31381948d4f1a9c3548b108d330acc34c42d1885a145a049c08f01260b42412c37f1769208e027837f0fbe0b423f7c989178d18066638cd10c0229ba3f2cbcf10491b1e6d2882b104636e46dd87ef1b621f9440786c718c333f41b44b078d462d9c5e745358eca2c1c29a488d911a15da483c80f18c117462ed85d1120d325637a86f712e9298e2c48a62992703bc1304c91948e2b52646c51f0b592dae00d8c8c96532ca45b54c8d803200744a54c8b9b8e1cba644cb830d9a29ba643ca6f0ac61b345c1491981562462607c0b512852dbe6078a6a8e0f1c1c32440ad839a02b410f479d9b4a1a7c3ce47e18fc22dba1aec35d06f20d42642c84b15f91466453851d0a31097e0e681cb07ce285412f4c83849202d410f4c8199a219f231ac7730c6931662208c5898ff1c443098bb285ef0abc17b4bf987ee2d5a1c4ccdd17f10cfe1c4833e97671bfc5d9444d80a2113263dc3e718ed31ae6358a6e98f31c4432785de97df1f7448d81310f6d2f965f78c228453283411447938f261b322bbc529165d08a62af8be4835b06b41148572892b1b4c57e431799ba2ff45b386490aee1a8c3c98495062d106670a841898ef02841b54495892a18f255fc0a3157d31d60a68aac98e72b4c6d84c719c2e1062635c5610dfe07622efc5df0d6a31aa466c86911992bf625788eb0a4e246a357cafd0d5d31be6118597184115762ae88691069012e086804a8c0319a407241f58bd607d21d4ca79143618021bbc377075131b653c85eb18a531ae3578afd118531a633e8bf294c7229c28e8a6296372c6c2d74c67853e2afa632c02904ce0f9a090ca6f0cb21bfc090436b845604fc1b54c63819a1922630cdb118bf371c5e64c5d9bea1e9a62dc2ed18b30d7c1aa4be981462fa41a64c5791b21a0a5fcca6f198e1b345fc47ad9cc61eb262acd910cd5314e53c8a270eaa1d72244c48914ed24ee3a7893a98a3381470c48d1923604c4468466b8cd61a7c60944ed9d1613b21e6c3cd176d2bee1bc8a82944b0de41f74895944a22523accafb0eb12f260b7856c931f2cac1df452f8a5e32821fece8707fa3a22405ca1f13810bde17b898e8bf719642fd438d90160e3217ec2fd07192076405881c8a2b0bf440e43898a2a0e221bbc51506ed1cbe5e4872e989f2f246f74bcd979237b2187c30f17990b7616e8bcc86d3345c1b44bcb995a2f2a0a4c14914e531361e08a6a977f02dc5df449f961e127a2eccb3b0bb1171e2e38a728a0302dc2804b8f8b1a2e3a5c4c0e71711041608881049587042456143ad80220eb2510c0fb1441267607d80fd133922fe1c78143085226ba0e3c3a1038d08ce26182328ca3194445f48ab915629ca110c65704410bae1c982ea9277203449d42838eae0a0a014c14b0051) (q (ReplayFast.packedGroup 6 0x98414484af0f722bcc3da42938c820984144807b095e0a4c48d42e39d2e056414384dd16c617344b182e28d7b05a427d45379d2e291c1958b6315a204342e78a7709f612bc59a83f70fa61f441df894d04ea1ed43af8be685c7086421a805b0d5218cc48d82938fa6014461341f39d2e0a4415981eb09fe0a1c1f587c105760ae43bb81591032205c28384dd118a2cb417285e513562f7c53785cf14d60a4c0f987110c5a08fc48d8633151d07ce12184bf0d62047c653891f01021aec33d8a47095a07ca149c56919090a4674b881903d6205c26e88c5052229ac45f8a7715ba29ba148c0b5100229cc36788131d2e1374462881903d613fc40b8b2d0a960d341b0835904863a5c26e834d115e1b4c0ac844b0a0e2ef41c0877305c63a5c0ac844b0a0e13744b189a70a6e29ac45f8a770ba20a4437f8a6e85230a4c148812315a229ba148ca55032a32740d5805105221f440fc84af0b6e1af229bce9712be258c10e8a6f14d6112c45f89f514ee1fc452a42e38f921f4c02887dd0ada2ccc0ca812305c60874537863314d61aa445f89f50ad229dc4b985d111d513465028b490d5112a62578773121e0b521b5caf30f690b8e74b8a4706562f5c53581ef917e29da0f5c8131d2e1374462880114e6206459686cf102e02d450584d11d2e1b3c4008a73102602d4505878104f213744628b2d0566104420f840b082e0dac28e81eb00a214a4095812d0a4a2ccc1218155032a020c2b687c1024607bc5ee8a6f12860b8c52386f913022f5c389870b14d626144c58641095227dc33c81f911590b8e74b84dd016a090c53789431422087402d80d10da60de41c087d30c661aa42b488eb14d608b40b48b190eda0b8a268c9cd06aa2ef42a588af0da6090c0ac8e9719c6112c4eb851d0f02087410c8a6f0e12195c29b80510fa213cc35987dd12be25342688a6f1d2e27d453544d194aa2814268453794de14743c08e97165e3a5c2258a6f129a26ac3d98537166606543ee863309a12cbe3e4812b0a4a06344758a6b117e1db453b46d78ab61b5a4fac44b117e05bc53b8421074618da268c1230d5215a42688a6b117e29dc4ff89b293af14743c08e97148e0cac35c8a6b117e29dc4c48537130122b645987d28edb27fc4d445f3821a13ea254ca6f095629dc05a8a730df20b04389870b14de016402d80d10da60ce43e985310fb21f6c3198b9710ee115c5da42c194ee02d411282c102d229aa160c4fb0b9201cc03d8aba83df3a5c539894d0f7a14dc3da88af114622b413a8a6f1d2e269c4ca8243057202d426e86cf0caa250c47e86a909d61db416089d107ce07bc34242c18caa3a5c4af89ef196201cc25841ef85322bb20f5c36b17fa1b3c4098b2d100229cc4628c11019a1fac16e800b1d2e02d450582b30d3e369420f841105721e046c8827909ba38846f08819102e17cc6478acb0486335c2a386b91a1228445378cc707ce33447608657047e145465e867d03d620ac40a8bf3107615a44258549101e38346fa87d109e612a441784af12be39dc1458a6b0c6e190453b8e65196214ac4208aa710922eb467441eb9d2e107c20885f3165a1b3c4008a73102602d4505878105660dac28e84dd102e206435c8a6f0d661aa40918a550d56378434f8da51b22231460880cd15961fac16e8cd719ba33ac4988d09102a203c6d88dc7179a002c2a3881d105615246638cd10cfa2fcc6cc8dad182637a4702883f04f20ae450883e71d821b34121821d0e12323c5fe8417081638840f58e97016a282c26e895f129a27bc31b849714d605a411682e3077e1afc13a8b2f06a107ae3e4891b117622cc57c88370fae1f743ed88af1bea38346ff8e191c2a2b8c55483e5077633944e489ff0cf229dc4fa81eb18fa14ac61185a90582213c2ad89d7018e07ba674c38912f1339653788430c3a156c0de81ee965f22bc3d8499f8fa21ecc4578af88d731e041958b2e8d673a5c31986b30d72246c4a68995134e27643d945f39d2e02d4159841f05721e0413c84dd10322cb440b89ab05ca2e242bb87c9109608fc5ee8a8f0c6629ba11fc23f123e08621b5ce9705661b3c4008a7309ba0d8c57c8ce31d2e137446284170816107c20882b9016a09e412185f300a20554041856d0f820dac4008a731d2e02d41218a6f0caa137459683e700b615943b680df12c2291c4cf821c86d70dac53545f39002378474b86cf14e6204c05a8a0b05661a7c6d28d91165a231460880cd0fd60b740058acb19ae151c13c82b9198e32f440e882b0a923344537865509ba0d8c6fa8af90f0238843e884f309521f5c3ec87dd0fb6258c4af89a71cee339415c827909ba17cc5354ce58cfa33941b4883b101e38346d8882f1b8e2f347018e1915c60f9467483e71d8218dc53b8e650a561c7c4248e7f1d1e279433886c31cd22aa470a8dff1bd2304c6d68d9917e62cbc6844ce986d629aa672c27909ba23643558ce50e1619e44f78c7b14d5339612181bb14d5338e29489ab09e532c674b84170816257c4b0c9ef0c6e125c5b048c5918a195453748c58e0a1b3c409880114e63a5c26e8a79173a0564091896106c6231405589cd0da6234c2088cb11525258653c88170d9e204c596881912c2338c67289130bc6048c74b84dd173a056467480b5048629bc4a18ced08220654028891b09e6) (ReplayFast.packedGroup 6 0x271425f863315fa048c3e6824308960792160ca771cca14ac1c788411092029435a81e119ba2a3c35586a919d6323c5658249024634044a78a11089629ec668803f102a0fa423c867d0b92203c7608bf318fa2a9c608866512f1078653c838f09ba2df42f7824d0382076c0f087c1062a28942a540a580ba3a5c3678813009607ac3aa8a7914ee14ac73b8e211bea20e470688011bc21a7c6848a731416364401c8a6b198e1fe41158bfd16ce1fac16e8cd50a8e14546d2882b0a9220bc7328841109210a41c785a50e921dcc3848bdd0c7a0294295869f1a12364466387f904562ff45b387eb05ba33542a385151b4a20ac2a4882f108221245378e9709ba233c6478acb142222fc6688cbd05720aec40a8ca707ce203c33e8ec117e625e41c48c1117590296132828903fa125c4e889c916c23b04608801d014a06d460b8cbd102a203c6d88dc7179a380c70c8ae30e3e39fc74789e50ce21b0c7348aa91c2a37fc6f48c131b5a36645f98b9b0c0107f636b8a6e83cb014458e404b80721c2474b881317ba01744268757100229cc40c8b2d0d9e205c523832b03ca262450581eb0ee629bc4c086370eaa116c3e18a790d720e8c27f84bd00960a5435586f90b321aca0f2ce9714d629dc2148817103200e44098bdd10021b3c596805d0656213453984dd029a282c10081fd03d61dcc53787550e9229e41c781e510322cb440b82e883cb0b8c45f844b0f8205fc16084d10332236402881e485d31c44467888d11b213fc2f286b085c329dc214838f0b4a053426e829905c622fc22587c102fe01cc5b085c906322eda025ca6f0dfe0a4201ccbdd0072012c02e8e971026206440b832b148e2f5c3dd87c30e921b3c4008a7314162f7441c884d0d7213fc17482e10db20a42170ca471d2e1dcc4c48bdd05c2090c26e894314dd0b8637c8a6f052a235c067429194de27fc3c685d30d1e1872067c59b0f65012e74b8a6b09ba0534121821c8073033c025803914ee29ac02e88391c1a37d44268813100237845398819165a1b3c40b8e9709ba0534148855706560b8474b814d09ba092434e8225038206fc3e088bf0e090b8674b814d09ba155c11e822514de07040df86ff0f821be445f8a2f099d0a4674b8a0b1b22053426e8b670fd60b740058a77085239947108cdd0522092410e82250e22323c5658c11129e335c0f5854719d6369449887550d3e1d2440e8a791cee20ac295838f135e152415c82bb105e0f9c4208a6f198e3b044248cd10cfa0da44078db11b8e2f347018e1915c61c7c73f8e8f13ca19c43618e69155238546ff8de9182636b46cc8c7d062d0a4674b8a0b14ee1aac25f892905223a5c53b845f0bca29e43bd81f3119e1d2446c8a6e8523090c14881231d2e053426e84290eae245c1c781f3089626bc1f48b1d0eee1d242e48051051229bc0f2826485231d5453c41e58a3e1aca067ca6b1d2e138c523814d043a090a025ca6b1d2e053453580cf1d2e29dc02e804b08221d5453c88be809729ac0678e9714ee10a402e81e514d6033c5ee80031d2e29dc214805d109a2cb43bb87490522205c40c832b02fe15dc27f804b17bd0a4610e8557049206ec35541e588420e3c3aa8a7883772364537417f84861902067c4dd1d2d00e674b8a6b00ba2134409880114e62cb4367836305222b6c29b87570eaa3a5c20b8a7314ee10a453c841b17ba0b84153841105661ddc1bc838114de06ec01c8a731d2e106c170842907de033c08383b9076e141a067c17f034900e627d83e907da041c09181e50f82278c354807504921c4450780cf0d7e06042b6803900a21aca29bc4dd0699141e18787c0837729e40dd8b091246048c1f4443587ce3b044bc441d843a089452383e70c6d07ae26e81ea87d70dfc027805e85d3206440b85d109fd0b8e143815504ba133c02882e8852729dc1c783ef09f50a4674b841d145a23a20f9c38f09ba0acc4e741eb85662ef206bc9ab1785017653781f31d2e0a4415981eb09fe0a1c1f5877702b2231422588170a0e137459682930246176c0db82e300ba18cc25788071286156c3b5405d9d2e2314225815905221ddc15981f30526048c0f584ff0bb60b8c0db828707d6205c28384dd100229cc596805d05121adc4038195007e014448d894314d6187c32289d1196101760f584ff0526176c09181f31d2e0a4415382b3050e0fac3e0841708161ddc0ac88c50896205c28384dd100229cc59686cf00ba3a5c462844b02b207cc149812300a2090c0ca405d8fa2246c3698af912be253445782430f7212a4535803f04ea29dc3228b3516c2017403980d700d20c82187ca7306c601d418f42e38ad2212c2578243174e1f42149c1f3191e204c74b8291054e0acc34f8d911b4a07ac27f828707d61f0420b840b05760ae43bb81591032205c28384dd118a38844008de114e62cb45358c7d129e28c41878c970016305c66b8547052620ec2b4884b1c1a30446fa8cc70486033465e8bcf103a180441583690a92203c4178db11b8e2f347018e1915c60f9429b8d09043a10d4431838917e63b046cd866b0f3a37a43d487a71c2a1eac5548e6b07763a0442987ad1342239454989250fba12bc028893d10be1af42b6429399de0b8c74b8159089629ac322810d0b9e174c53b84fb07e60a4c4af894d166a0efc13a8a6b0c82))) (q (ReplayFast.packedGroup 6 0xee53b8429072e00ec19c89a1087e28ac25284a716322a0c53a8755180e1f7c14784010ec910fe53785c514e619dc53a4339887e114454140bf86f22b6c05f8a8a86230de41ac8ada831f29bc14383b10206071c267810d14ee1cd44ff818f1586153425785990b361eda0eec07f012a1bd437b81dd038e037453b41dd80fe135c53781dd177e0bec1a38a7683bb1bd437b81dd01ba29da17dc2fb05da22aa0eec07f09ae02dc04a81c30b1216140a6850114ea08f41128227045a29bc3788429072e22fc4d08421087e1144188847705f60bb4023898714e6229c204877304ea2fbc36c81dd18750c461a5803b15f5025e537855b1451025604a807f012e07340e587c100fe135c04b8a750dd2289c3788a6f119622743aa89a1117e28bc1818b9d0eca048c03f80b70dea1bdc1888785099d0c460a684d708520e5c0e581cd06162684121898111de12bc4d08755039623943e786d3162a014402f847708da29740cf873d02d60f12185c2b10a2d025e53a86e9144e1bc405b807f048629bc465889d0b12161404a8097056612bc3bb830b0bd21a9427589a1180d0c2e53a8a270de202dc03f84d7029a29bc3aa8777072e10a411286f704ba1a745398b3505da121c27f8a57133a0efc232816907a62e742088b490605025e1cb842909ae22fc28b8a2f0bda30ec2578a730fea239204ac6f50dee29dc06e407f94ea13744468a770cce01fc3bf80b7029a08f411281c10f8222fc37886f7143615f43aa89a10eba133c2f4407f816e13743338a6f047a223453b84290e063884760894f0de21b7437486f7029a08ac11682270402162453a8df50bf2286c33687f709fe29cc6f08b37166a27ec4fb8039050e2f1c5058d910eaa01fc3bb87c1012a1d541438a7714362cd4608823d1cca1ddc19c87c1010230ac5768a8b05b2014414c806306220c2c5f886471c1639d42e58cc70ff22ff45b387eb05ba33542a389b1133226b46478acb0b2e32f4611881d175a180463e83690e82025a2e5c75d0f921f3c0db88bb097102560408aed15b62be414c807307020de4340845b136219045ac826104e20c9c04a809d065e02640b48b7080ff08f453b8429029a22fc1a589a106ca1d743b280510246179c38a819f034e05b40b48b470b960a441cd807f00e62bb2340c6810fa612e408681b705260c12333ca6f0dea1ba437886f70cce28744f78589115213fc53a439b84b60e6c39648a98bd22ce433d86ac911b1bc437b888b94de27fc3368a748e071bc43818a748307068c08581828b9729dc13585ca88d3125c23489ee90c729e44d083a885a30b44535485b93be249a429c9a112e9211e14f8a92901b03e4073880b93422782403c1d504c91ffe1ec81948fef286c5828b0f13cd1e265548c5d1c2d162e5228813116a226c3c4858b11151fc629485708e3b29d42b48869143e200458d871c8f9b29dc1c882c194ee09842e482c08f77125c4e047b58246047c35242bd8a420af43db400f8022003c0288719130d1ebe1768abe812b025404e83bc8f5b29dc21485a48f47112c501436b86d61ee23d0c40d14a91e7e535810b034605f201ec03d04b51e7627f85f48f27050c4d74781947229aa259c4af09651db638486ff04351d7e16e8c7d14611d661b388a885230a4453b47418f2629ba399c29f19411b663ac8a7286cb0dfc369874109e503961b280e48daf0d943d746bd9026202a35cca0d0f410b8e45a82e28d67039c35c453b8a7629e20f4c1d503d118463fe87f68aef18442bb42d185420b42114c22914e51ac63278c7e8d5f10b460a469d8ffe1cca33bc801122119b64f78b2d13d11836306866c8ccb1abc356463b849225ba054c2b5015112ae4068742875727ec25542f787560bda1c1c8af070507960f28e0a8c3f13541538c5a8afb03e407e8a1b0af917ce00e8019036917be011801f0369174609f8a048a6f125c500867714e62b945bf45079326216a268ca77097f399460c44bd90aa05f206ec9a117ad014e020819f00a6037222fc67917ed10d653b89ff113d105e3658de10f4d0fb614582b687d30fdc2f943b986fe32d21dbc4dd18e90e261598b78868f0e5c4584319837230fa18bc051098d0c561b0835916310ba61b0835907dd0b8e36980a315b50b0613883c0831b1e8c257879f03190a465f58b2104c107967068337068d07860a18a6a814b13744e6405d8cba27fc4f74039816a00e2025ca6f13fe21aa01cc8170d9e2cb440c881300ba3a5c5358bdd00721c24025880114e6282c0f282911cca29dc41c8e0d1bea37846c88d09198e2d9c3f582dd19aa2b2c65e8815101e0b945e7860117e6366431d8bcd1c0638643fc85470a2a36cc40f8549107e388457183e5044e08b426e875703d6284405287550202042453c8e7703c22a9445f838910920ae415d843485233a5c4b9895b14de13744ff863710d607f450881cd039612a43e0853283cb012c6848e970d9e200453988131416364401c8a6b198e1fe41158bfd16ce1fac16e8cd50a8e145453786cd044e08b40a684dd0e122f7402e88391c1a37d442688470eae38846f08819165a205c0f58da50eaa1a7c3a4882b14f239dc2a4882f05823a5c26e877314de2f744c489ff10d607f42548265095e14cc15c82bb194e28441f3863712be07943e6829117a107965378e970d56) (q (ReplayFast.packedGroup 6 0x180630082df019e2d9c5e745d7823e175a300c60105f62d9c56546018cfa29e41d1839114ee1dcc300449994ee1cec49584988cfb19f453b8391117229d233ecc11019a2b2c17d867d074631b453a467d8c261dcc36d42fb9a120bec5f94667992e305a300c989135630221b4c2fb06d1126624c8a76819f29bc66386010386033a0f5c6cf102607aa2b3c71311f900760108023003a29dc24887cc838b07140f385668c8f0e445664641948e2e12318c65514dd17e652389f88bcb29bc32a831c8ae729cc3fe85728b9733ac68045b78b6e09922e2cda50d3e30722d2c17f197d166e38586f888cf291c1958466825315842da41278252049a2ccc3d70ffd163e4d18b5c8b031df43f741138226068c1e14045808a069c0d0443f8dfe10fa2a1c22f06d50cb67058e0d065a2ec443b4535826e1f4a28bca4714d1142e544832b17651406027811b097f11640ca44ad8d962452252ca47174109de537865d0c39098e13182768943382c1968e0c8937014422d8631032912663908b010e4d125630c809e88db21dc70644678bda214a224c751133910fe2ad8b90804f069c0c080270ad910f621389ae88132634213897c863b125c248866c811b29cc24983330639022604680890785074621384090841040e1d18102837b06f40e8410b94ee12445f582ad09f6042c13042ad94ee09c4612403384c22154019899083a3074430e41f583ea29e20aec15d008e163a0a8c151055a261a20ec2ed0fd90fce4008a4114e50f0e0ce8a9d033d0e9e1f38486873714d453c42fb838629bc6638c8085c3179438888d90cc90a8653b8107072a0f0a14aca6b027e2dba147c2b700060792142ca6f14021584342428389ba16043bf81c10f8228da0f7ca7704e20fcc5db418f89fe29a2090c8cb095d040e21682a10891033e66e86cd175501fe15d802a808713ac4f1403b93fe19b200cc6f1016e1ba40a6803b14f2112c021807f09ba22fc3bb8a750566033c00c8a1f14de232c12180410c8204844d58c790929033e01d8a7900fe0e3c0678a730852063c37b8a750206287c52b8a6e831f1bdc53a8103031e06ec509807f007629e426e88bf05760ae40678a73016e053417683e7017e0776039807b0e5502fe15d82b9017e1f020ddc5a50581063e24b8491074d05de4ca89a711f9040e08183371bea29d40678de114e601fc01d8a7909ba22fc0a6804319ba02dc44182a7056638846c88da50d3e090c5378cc70d9a1fe44018589182203343f582dd19aa33ac680881d105615244178acb19a219f41b4880f1b62371c5e68e031c322b8c1f282f1165a0aec15c803909fe0a1c3e0807300f62bb410083e7083a3b0425f4103982203341218df514ea033c6f08a7300fe00ec53c84dd117e1ddc214838f00861bc437486f711060a9c15982b9057638846c88b2d14de331c0bb83e71d8218dc73285a5020600e434f8da519ba1fac16e800b0d9a200c66a8ceb1a0220744158549107638344178841087a1c7c5718e191c062f346e38db1101e0da433e8acb19a1040e081804112c105de0a680b709ba090c03f803b14f222fc0678a7314ea0bc459682b302ee1ddc21480430de21b7437486f50dee08941168227102e162412e82870f82063c26e824300fe00ec53c88bf14de033c5398a7505e22cb415982a70eee0e3c021844b0de21ba402880410b9206ec03f84dd019e29cc53a8b2d007629e445f82b30eee10a40a6838f0086112c37886e90dee15a4425884d0f921f4453789ab095e18cc32286ad12c2274428541bb8f6a326c3558929029a232c31980d70fa21f3c65f8837129a001446b899e831f040c09084eb109621341c0837915da0a6414a868113560b82090c0d109d6040e22587b50d56230458e8005119e06ea067ca7514de1bdc56a40bf82360e6a04acc7b011f0aec1fd407f811e01fc53b88ab14dd02461538bba811f01fc5398a770b1204842308a7480ff29dc03f8a750b1a023c50f82f113a202dc5058773131216240bb80430121023e50f808f13fe29ba048c6f10dba1ba44d489c5095e29bc1b587350e76097413285d30a3e033c2ac408f8de21bdc4f74081962e1eda03fca770dee29bc4ff8ac114e9010e01d8a790086084c0df81c10f8222fc53b81c30de21bdc445404389ba01fc37886f714de040c048803b14f202dc2c6824d029a08f41128227045a29bc04a811f08961bc437b84290f060e3c45f87c1010202fc1f7892f14ea28ac25684a108ce20044ff8b19150616842328a730846023c0214091807629e405b858d049a053411e8225044e08b4537809500fe047c22586f10dee024442e8a770e5a22fc3e0808113ce02fc5158744820729dc4ff866d14e9025603f803b14f2047c37b814d0d9e025453b878309ba22fc5378aef14e6038615d8440812b01fc36780918dee29bc5d4407f807629e437886dd09ae0e8c537807f05da0be453985611402153408681030f820bec0f7407f807629e405b84d7029a1404126823d044a089c116844b0746047c25380910d2e29ec0f58acd01c202541bc80bf196e2b6c04082b905760d64141839b00fd025608f823d08960fbc64e854314ed01fe24c849b050900ee37886dd016e053403f84d7012a08f40e18225045a089c28081dd0eee0aec15382b3031e1f0423b8081017e00ec37a86f701b9) (ReplayFast.packedGroup 6 0x8d436988b3150a0d4400384ab0f3229cc5ba86c106b201440c38945128e13945378307026a16f439b407d8e421bb429a85850b121bcc53a874509fe27cc24b825d0dc614243aa858d016e01f429a872114ea16243a284ff0dda161437989f304ba277c224875510ce07243a489a10c420ea429a85850b12142453a874509fe1c8437686f313e6072405b858d04ba13543a18a7305da277c224875510ce125c53b846102be1bec3a48123013a244c0b386d3117622cc360835106b229ac0f683c10f821cb42008405080629bc33c800706722a0c52a824f0636215423c81dc813b29d43aa89630dbe1bc203ec9a10c2600242f68a2114d61b7403e8b4d028a0f040d884cb09860dec36988b3013a048c1ea8302813b29cc1768a750eaa288453789f30bda2d341288a77092e0f0439580091342141c398879908be2dd40038051013a0d64174818710c502761938065013a2154064824b033d06c653a8755144227cc24b85ed169a26345398a6f04a229dc1e0845102460bb42f68b4d0e562684283837b0f321b4c4598b750d820d4422f805106b2001c0c38863079e0fbc1278194830f100420284031506093c02f8c02830b1e643cd87b30fba12bc0d8857b030e06142d4474994ee125c53a875508a210a453546fb94ee125c3aa86fb03aa26841d446fb88a210a453541c98b1216143a2825d14ea13fc3b184d50e421bb429a85850b121bcc53a874509fe27cc24b825d0dc614243aa858d016e0bb417a89df10ce1cc42308a770df6256c53588bf14de072444e88cb0e911d8e3a18a728e9312bc67046fb94ea1d541c187970df51d1630c87208e7b179c529473791fa1c8a396c999126a0ea2395c78514b51c9e3e5813182622f4a390c9a1148e1dcc4ba801914d507260e489668e0717245f588628a13136438143f58492048c66f40d9838e2482064c09d14ea0fd413080030a1213ac2b480d904ca032465281e90bc61d8a381c6f50e062e3c5398a750cee29ba381c7770566291c42946fb93421f4a0b3c71b02ce0622378ca750eaa1d0c3b78a730fea06220b3c16713bd1b7e3b281d50609062610d81888dbb26845238a750a6a2a5440684ff14ae29ba36dc0d50da629b236cc4d919311b160278c2a8d83130c1b083508bff048c52a45b9954e14fc362863c86e729dc7328e6912ca198c2918373067d166e39888d88b0729bc3b5863311b22f5448d455d885229aa228ca77134224943ae83f708c90fd6588840707ea116c1cd431b88a20c6a29aca1b14e901f64058b4d0e6e28844c6898e80e701cc03e82ef03822aea290c459023e1b44125804f1579138650685fe88c303f427f8a5a83db07b442d873514e629dc3608ae8886b29dc4ff843504ca2c5c561440b8c9e1bec2cd421b8a6a1f220bcc55f0d6e21a42c140bb8fba2342009c2a70e7e255c4b8836b00261c245378a0d054e102c20f82b912ae25c426f87dd0fae2f642b086ff14d614840bc810d0b72041c05d821b0cae315a17fc4610ab9004e153873f12ae25c41b5895714de0a9c51e8a330e7e25c425a8519050a2cec4ee84e10ed10036009800d08820bfa22ac4d50746121a1c2c38508aa0c6a1e3c3cf078d1b4602784590bad1a765398801136d055e12d803102ad1a5e00a801309b22fb2342c8a715d51a0650d8ccc8c930cbc1948b188b6329144e1452d854e1354210444d833e11340ce44e18e9e29d21a9c04f0a59007e0a18023003e006c2258cbe823b247c08e825a864b26e42d8428d86fe02d4176835684b30ddc270833e84af264c4c2898081c70c7c19280c901c509563bb888106a5094e12b825504a609644ec828c8c030444368459390022bc2273c4e709d632ca2bccabd0329159e13a87b089d313744e944c5827e13a2236ccbd1029118e6638cbc822704fc089444793121cd42bc443b915e234a21cc6650e26164a218c8fd0ace22521f6c23917190f8e21d844715050af613a82bc875b1d4c5bb434b87da079217dc46d1c150b8611684c508722d1213fc81f10522a8c6d841d7875a09fc53a8b9c839f1d5c13e8b9c819f331c65e40c1818230440668acb019e2f3c53c85eb0e0a29d20c9c1d703be0342082cb670c9103065b38acb05f608440608acb05f6033c5e7819301822b2c17d80cf179e1c443408213039613ac0e78a7514de31f453581050396016c3bb87c110f904162a5834b16e613e453984770ac20fec0828bfd0c7a30a20c9c7110d02084c0e581cd0326072c23b804711fd064e1a587730f8221f20c8cbe5086206ea060cacb05f6033c5e781c30d0a1b4c55780c109d629d41bf81910e220dfc32b86d3039e1b7c537877315fa232c4e381fc832329d438886130cae073c53786ff05c2312a060cacb05f6081c56580cf18221a140e180c10da62f3c17d87110c02195c54d80db00a2011c0c9819107ce29bc53a8c790ee6035c1b287670d6e15a41f142e18ee62bf435b82e10c521992170ca750ee6233c23184f30e9e0b84267446394ea1d243b987c887c7118c1f140c194de2b2c17d80cf179e184c32b8711176629d463c837f0dfe1b4c63e8a6b0426072c06085bb0b821a5a060cc2314722ff40608be90eee1a7457e46ad8ee62bf234ec1fd138e232a34bc77311d51a164d582df019e2f3c60880cc8d03184c32b8bb314dd19f6257890f12d5))))) (q (q (q (ReplayFast.packedGroup 6 0xbe6409840085b7263427842d9931a10a42fb42bf83f627ca123c2ed06be319a11dc7451cd108e662f82db0dbd061e13982be830b1d4410d41658a9e29ca0b1c9a11975053e30c897682530ce46648cbc81fb02d42a040fb8dfe04a2077c4d9043102fe3e088be817b29d405e8491127629ca05eca7501de02f453a88170e9e02d450f876f00fa29e400082ed06c60b8c38d890b09d603ec15d83e7029e1f040b08a6f048603f426a800105760f9c03e8a7907460bb456680bf18f2090c53e40bf817e29aa07ec4af0a362ebc3e840fb89aa01f453c8a6b117d03be49d8a72817b01f453c84d501de03ec05e8a7500fa29e405f8a6a81f722fc53540ef81f203ec07e8497092215d40b140bf816a000415d83e702b2112c3b785c70e9e205c1d184d5085205fc05f83ed03da288449d82f90d260f040458a7309460ba403240bd94ea059453a80b50ede1d3c40b84d505da02f41c1851b0f2e1da205ec07d14f213541768001017a0aec1d183a709460f9c53a80b5143e03bc2148a6a81df061403e8a7909aa0bb400082bb07460e9c251849107ce02d43a7881701de28843b785c712760efc0868465022229ac05a814d17ba26ac1f6858305d233020c2ca6b05da1dbc53a85c70e9e205c03e8a7909aa05344d583ed03122be41748a2116ad059649d8a7281df03bc0a68a6a81df1db453740bd94ea02d450f876f0e9e205c26a81850fea13dc38d851b121613ac257855d00fa29e405a8a1f09aa13e40c2893b05161dbc3a787f50a36124417685c7102e0e8c4d587c900a21da44ce879b08ca0594077824704720ba41938357017a248c4a4822d14d503be14c846501a21b6c1c0837900c62d8407580ef05d2061c4a44165863e0c841ac836102ca248c16c86db070203ac1f741878e1216a20c2c93b14e501f63c08a77072e135400084ab14e60bb424887b7089201f453584290f260f0415d83d3074d01f605a87b70ea2287426a807d0576268429d86f080fb01f40a18a6a80fb1e0453b807d085229aa03ec00109aa02d43bf807d0f021edc224876f0ea21da450e8a77095629cc24882ed072e11944d084510f061d9428981230a7a06243a486d315b61b042bd8359030a1f3c0288a6b030e08ec0d28a168f6f03e407e84ff14e91dfe1f388f28a7b1bfc537407d8ea21e0453b84d500fa28844d08785054e0e5c0ac843d0efe14f450e87488f07178c49e89248803226c200478181f603f44ef85c714e91d2e0fe874a8e931d2453a477f8c3e0a9c0e88a72830b1e5c0c24513943a144a2bdc0fb163e15ec53943a789220e9a3bcc0a914d51cd622c87428b8f1cd43df452d914e171a216c42d0a591dd640b8a128d8b322c31386c48ecf31f4286476398be1b7c313caa31b5916c61598453177505ae35586270d4d026e42a816b04e2026c1de450d8b62305c5e58ac502090d3e369850d15c20d3a10cc0b504860862137c5a104dd1d865378b5f0d991d7e32488548e9322d40c441b5970606d4600474595520a3c70a4743809e090c0414741982e238c066473789fe1fda29cc6790a7227ba397cc0111c616fa396ccc703611cae3b0887510e20992380c10518011bee3f088d88de71cfc44987b88d4b1c4435246ed99ce31820b1c16314e503360668c1717962b1463146e394e61cfc5068b29115511b63fc846c8903002c31085470672120236fcdc917991b766e48c4e8d8b372439746b39b8e313a13fcad304fd1a8e5698db28d2f203c13f46698ebe3352329c75f19ad0b7616e8cd48c430b7466b400b85ba002a300c7810cd116fe3c086a28b7b1e0466945b196ce194a141cb670fd50336066865281430284141450b8c9e142a019c13f006516065268580817f050c05f411d950e0472146c4d90519009e0138a6a887b0e3c21e400f8552003a2bdc0fd10b514de29b8a7681cb03943a044e189c229ca2bbc1cd0d2d153640485b08a6b282438043f390260fca1b7ca5314f107b609e81ec826b1ddc09a41798ad205e2129c5bf04a50b861b782e080ff02cc03f450981f21aca283c7750aed1396080860088c31de44088cc488031dc4503437b94ea299c30f866c85fb0b7c3af837b08022f3a02bc65508c229ac5dc8367006e08ac09f82fd148e1bfc1838c4509ca29dc0a381811746068c0868b2b14e611040378273185e336424b854d053226ec062806900ad139601d8a74860f1d7c16f8cd7060e337419c84010fca0e3217ec75f05be335c1838d0905fa20546638cbc89a32064546446d8a8e11b2261c77310f9120640a82fc88db11b417e446188c22b2c60880cc88f726ac303446188c2342463e8a3105ba0c1c66b82fd102a331c65e446194d611843098a470dfe00646254461948e184c4d586fc880b03343f54401982203321f8c01918950dee66b8cd30d410ce666e86cd0b950c1e0058cd70a8d060e21b818284a313fc50942418a4229e20fdc80114e907b608d8782839329bc2b08a5e83630fc464441678c9632ba0afce651062210447c84d0826b116c208897a81930acc5bd409d86fe1b1203ec81714e9001e05b853514ea16342c2858915fe14243aa87210dda1bcc371874509fe09744f9807d000e277c4334007890211ec12e8a7509fe1d5453b839707220c0c43189a10c2600242f6872b024607ec12081d514d62d340c4814504a2) (q (ReplayFast.packedGroup 6 0x6bc2ad889e87b7291c01d40978cba025a1a3c8fd0cc9025e04b8a7514f2018c37f83470dfe018c53c8a7314ea29dc04b809d01790d1e5238a6b0afa0cac00c86f8817b291c00380bd068d02765e3809d148e15f41a3c32b0df102760998a6a812f0c5453a8a7900c60144535877306f6027453b80970ee629e44d08a7514e629ac37f83471929027604e8a79144e227446584af0ee6239436989a1181226144c58451058f02d4232409d94f229cc04e82c714ea1d540288b9d0e0a048c121857886f7291c2be880a868f29dc248877314f226843aa8051038602d409f823d1122286c112875d05ce30243b281230c5226340c6819f0e2a23940d381690da6017c148409d85da2ef204bca7514f2018c37f809d14e60c5453581c705da0d1c1578096868f29cc1768315177902765238a1b0afa2cdc19580b50df2133c5df809d050e248218ac65d14ea018c183c58d149a05545d9812d0a9d04de09b890e85cf29e43aa89a10eca0754181427794f228bc3ce4257853e136405a864284a70d7c14f828c844b08f405a8224832b1b3463041558cb218645d94133856613541a340638dc2018a08bc719013a096a031c06309ba1b943168c8f1822101464b87410ca604cc19c8cdd14d6253c53a811715b237843668063148e00ec3b9885314f23a5c0748e211d821a7c6fa824900a208542b681a3034e079463e830718c630146738c610dfa29dc53c852b1cca1f1c6d2882b0a9220bc420882d0e3e2b8c70c8e0318be31cc6248cc7180104ce5358a470ee6214c53c862d0492014408f857908b61bf208bc4d900c503ee539835f09e1037653c87f7060a06e427f40db8c321e72031c6e514ea018c5398c9081b30f7c1ed8578812f1c6406c8824810709ac1e0406786fe2484057868e80c729ac53a862d00a2018c53b80790106287c2c486e700cd020e028862d14ea018c53b807914d6287c041806300f629da041ca7908960fd43c6870b0e2613444ef85c704ba045c292807913fe1bfc52383ab17ae26241bd89950f8a1ef43a88a8506d610c4025872b11ea09da03dca4701b901e63b984a480c71ba403140678fe61c8427f857514f1018e535806300a218b453a8a1f00ce0e3c20683f50605019e028862d00c629ac6478c11080a325c3a08653129e31f46318c050d42050c2148773049229d450f80e91c42253c34f8df50dfe291c1d580b50b623694033844b117e14ac0aa856d098e15e4041809105720aec17781a719ba0c1c6c881e50d9a1c2c3898ce71056331c6308c0116da31246458d99105e36b460986dd1c06386457183e500f2050c2b681a70896020c3b980dd134206542f28257074e0b0429c807b0fb2301a03cce77109201e431b89890096025c18e8577074e12bc0b483d101b501e673b8a7503ca14ac6fa8e650e3e39fc747807909221f340e681dc80f33b042c98bdb1bc201e206dc75f079101e65fa86c280cf10a43b98249143e29e43aa80dd13420c143b2831d02460fd40ea82ad142e104442a87f50512086c43d40638c5a323c6088405192e1d043298a6b129e31f46318c050d4229d40748e210d3e37d412486ff00a23a5c3b98a470756214c05a8ba114f204fc2b681a3034e07940318773148e214c53c8ba11d2e1a7c02883910dfa19b422d87c71402175c6d28de119ba0c1c41585490d9a287c673806718c231cc2ae8c4880c70b9c099851f01f6036c66e83070d9a1c2c3898a1f19ce318431186fd111e0c74656898d08b61f143e187c705820fd46d2882b00c610c434888a304a61c6c28985b510ee0d8c03c42e7948e1dcc4ba8763130a263453580510c5a0924523813f0ee6214c53c856d034e29d40d181e5174202d41d58e97191e30442028c970e82194c4a78c7d18c6301435080e91c421a7c6fa845b0f8a1f0c3e383f50bae369418e8cdd060e06ec3668a1f137e339c4158cad18c213d403140db948e04fc124877310a629e408f849b12e9005e176801680cf3b042c9815f1bc2317a00bc4911599005600b8015142a3162031cde10a92014402f83810f8e36940d481a7034a29e4353848909d609cc06d8d9100ce01a4031853b0a62057c18a82e91d8212741734763948e1dcc4bb44f588622364348886d09e912263668cdd129e1bfc353846507020de4244475f84ea09cc1b5448994f2331c1428c011bc231242a48c7318be057c760849109120d843a2475191461f643d9419588960652347c05b01a103a62c680e882cb29cc400816481d3292c17c40d9813a0362069c0e901a5173634785cc8e8b01940dd4449854e112229dc7bd0f8e14ea392c3d516ad1af64ff86bc8de3128c1c08c9e8dbf09cc248806487c329cc1b8807507c108e663982388db7382c19a8e0c8af736642bd419587be0652278ca7304e6124427880650ebd1b0653b84910ada00d40d187cc8d27019c26045f78b9203b465245a9882225b20aac8bf02aa1f022c1c1450286214a2bdc6a30ec503ee45380fa8aeb1e3422583f48abb331c600454f86ea100229ec9a1152910fe2dd843e8a7736ec6d289068a2704cc64643a187422b7a27bc5d50e4913c6539827309220c9a21ac71305450f86539827309220c7a088c1010212044421a43dd87ba0f842bc446589d623fa228c8bb11661a22224c777134225d21e9ca770bfa1192190c76f0b8d) (ReplayFast.packedGroup 6 0x36942488de11c42399453a8c1106ba0e042028df505aa002c4018033028a184c0be8c7d191e0b7c6c88c630c4230140ad85cb055e3664199881d0d2e31cc36285c51c060eac0048de9107e223c2d98dff10822b8c424871f1cfe3a3c3318523067e2ffc31f86c31cd22aa470a8e0b1c1a0bec43783350e160cb41a384430bfd00ce66e86cd18221014005880314e60d8c6fa82ed01560d441c08b23002629dc53c8391148e3a5c535801d0466253c2958e770d3e1dcc6d284911bc238847328c7d01f603346c886210b96207443e882b0c46323c2a4898d18c61684602815b055e366419985c51c0637a441f85b31bfe210457188490e3e39fc74786630a460cfc5ff863f0d8639a45548e15066e00ca0adc94f060d050621b818681f70a9453982ed09220f8407d814102f9004e4ff801314ea01e409ec5170c32186c27f411b827a046c52a41338da622d458f4103964a1f2a064cd910769004e53a8013064500be3ee84b5094a156c14b401394d6224453a801309aa0c8a009c34f005e29ac09981e108a60acc53a80130176028c1bf804f02b60d3c01781e114d629d400980bb02060e8c15989af131a0d9c1bf80a30e7e04cc3bc8a0d0c9e1dcc0d680c90d322dcc23b87590d161bac14e85d503d213ba0adca79144e056c0e2836d0ee622da0e2c77905a20ec4399402f94ea004c1a7802f0177287c2c9402f81460d3c53a83850eaa1dcc01788690abe0b1c11484e1100a0e0c3a6402f94ea0d3c1c280bd14d607dc39f81c5005e26244d08c530176178c21d42c78eaa0d8c17682e30e99071650687fd1126233451384b30c1607120fbc755014604dc3b9898913421f241b280bb0f9e22d458f81f7045221a42af8805070613820fbc85f0d7212ba0d6ca0d0c9e29d43fe889305e60b1c30881f70de606b42c887db0c6610e42ed8434870b0e143718a74870b1dcc1a78a7914d629d4009873f026e262423e808f06c6028c1c282b918f511f6506864f0ffa224c37988cd10d612ba1b3c2b306c603243d78cce869f29d40098a7306c6028c1a78367070b0d5459182f114250d9e53a82bb057229ac63d8322869f29d432786bc805f29d43aa864f143202f40518367054e00bc23e834f050e209c4d085ed0f910486513809d0241004e53a83230146293426f8a75070a004c59186e2870b137c53580a3149a29cc59382b901290d1e3278346849f128c127838489cb192452a44b3916a1dc4259443586ea236c12e419b83360664091824913c5067e52a819f08b630ca1cac56b0e35017652384d500b904ce53a813306450106020819e823306fc1ca811880131c4c004416b82d61484261416b86fe03f405a824307d632cc275813f009e116432e8a75143e05ac0ad8a47075610d430986a50c561bf221ac6b5009e090c22c813f0b4a15b425f800503561ed41328063086a1512267c29f15690e861d08a76855f337436686ec82571bfc28480630255045e15782b5022d131e48d87d10eae2cf225ecaa70a7e1f32192c51f0649129653b885f09ee12ba0a8c04702a107be0f782608937109c048448f9b22369434f89068913218456f43b59b321712163ca3b058d0ece1da83b3097907d64d181f4890f1acc31386dc88cb308c2e08c2088a3110c2e8443b895e2e041324431808215b2199cda518e60cca0eac7cf0eca1d740ea818c802f136400b43258b820c9201ec921007910b63098c4a881b29e453b852b1cca369474b827f18e60ccc2a4893687b7366c6d68a42830708ac01b818282fb29cc5358437177209cc152817d061e30321d6ccf509ca33ca1b4c0ff020216aa199c69f18bd0c8e32e83da860f1b3466e8c0519ce31246638c0085eb027431d80c685ab29cc58c848f10aa01dc1998322858f226429a40cf8c42033c1b44257970632ba129c5d316c504de22583a3026d07de4498572830b29e44d0872882b7193c2b486b702d504ae096812b0df105561c8841c826f050c21640bd817a19dc53a40bd94ea001c05e8a73026e193c0318306826f055409b86ff0c9e018c05a8a2711960274176807b00a21dcc25788e50da60e0c12182c701aa017c5b48a970a2629ac16a813f0d81055637f864f00c602d451388cb013a0bb42ee843b0a26099437f864f00c6291c27384d10df217a43b9812d065613fc39841378c9e018c05a8a2711960274176815b0c9e05545d98a890a1604b45508753075a094c4d088b5030a04dc3e9415b85ea190c33a82570eee1b4c4d087550312291c406853d09fd04de0fb8264817b29cc32e800700f60bb437f81c3016a02f411e807b094e018c0288155176604b4312815b06ea166450d87bb090d02f600b8a7713fe02f405a82ed0c860bd43bb8a470a7a203452440bd94d6262444889b3017a234c09b40178722005a1faca1b16850dee5008801106901ee53c807b0cee29d218ac4ff0d0108c661c8760812f226c21d407b94f229d403d8a47012e197426e81af8bea1dcc40c837a812f136403dc07b0b0a29d4268407b94ea29e404b807b0cba27fc50d8b92817b22bc1b18513035d0276513889c80f7197453c809714e60c5403d8a7914ea08c403186ff013a02f203dc3f500f504de3b98b97035e23941c1813680f708c403d807d06550fd653c8231178e29e417686ff016a326421d85130dfe26244ff81af8932))) (q (ReplayFast.packedGroup 6 0x31f4518800b0026342402b8d910a2a20ac2a48a7901c63a5c2958e211cee03343108339102a08e46348cc719a1015e0098d0918fa28c466382dd067220546f08a6b00ea1a7c6d2833100ae20ac2a48655086213c4732813f030629e40718e9704562dac2958e211cee29d46fa81e5105e21044248229067e08243318e8f170e2b8c47d833318d20334668443194d6004c27189d28837090c21840e389ba22fa03aca6b0662038c2768a1d0c6e29dc655865513de39942738a73166e2d443bb8013045604fc03a8b6b0f3e29d46fa84b30afa00e440c81e51c420d242748a808693378434f8da51b22004c68486cd19ba31f4518800b0a2a20ac2a4882f10820cc416f86210672205424788fb15c6051c63480c909bd051e16f8cc719a101d61b18a3f00ea051c50a40e38662038c56c8a7481c713b4198865501c629dc01d8a7481c7038c6f080131a1231f45188331019a188419c881509da13bc27a8e650692388434f8da51b221b3466e800b0a2a20ac2a48a790a56106c74b8e77047231a46638cd0819b31f460880cc89eb0cc432a803b14e905ee50f84ff16a1038e53984ef14d608ac09f8037086e09cc0a3818102f606a4539837109a60d0c50a807501c60312278c331007629d2277c01313a629aa196ce7714f229dc732852b065913b60098a6b09c6274a273ca010caa287415f44e1970e0e2210ace691d1e1b0c10a867104120962265ca1f0995137e6f48dff15560fc673482d512ca198c10483f0847336946fa8238808718ac31780431965101e12185008713214418782291d0e3a241bb840707120822265ca4510262d42259c813148a1fda11ccd99066636b411c8de90d3e304a1caca75143e0e52179c22905e51296104833e89372e1c747866310622aac4208e6905b639ec276412b82562d7a1f0c3e10a1911f674b866288c721540cd444391fa2a3a21dc2b1116110e6324818087ff1a7c35943318026237c53542d385a60cbe194832f150508ee73b8a791d1e3a447438e8912a239ec1ff823a836b37845398aab1986382c70683370f4e0cc40da8cae876321041d8426f94ee10dc13740df81be29aa1c4c28f071110d622c8a34881b19245384013802603a453a440b9bea08e2202c83118a20e1c1ae434f90920d3a1a3c229068d0bce179833e87e30e7419f43e191c6199a187c851061d0eee73482db058e259417ac22905e90ed66f4823887670adc2a983b191f60d721cec52307172144168852b1ce90e2655586631cd225921c2ce69058d0db66d2869f10550d9e6c88cbd19a220542478255047221046f488490b8a08a46cc833f046208242f985ef0cc60794586423984aa37fc420823906bb2124571834f84522e1c1a3c33f1d1e0bca19ec8fb066b2104571832d90922e1c187c2291d1e0bd61bb82f38cc60822171ce1507390b6e1dd884e85ab0eec74042d18e3e213a163c71f1d010a767028e1a84ab380c41942399c06386a005c00b100508ce005854684533b043ea42159d821fa2104cec10fcd080e45784e310fe0d42017c02f14ed07de3a28a72813705c404d419f8786067a0f4c4e308d1066e2bf819a81b72c2c06d4183827e060a0f0c6df14e5071632a86bc835b132c378418788520b6a0bec52d14e505ae4ff8536829f023c1c5412b811e1802051c73d14f102862718884812308e4199408f8a1a16f2019ca7300ca01cc48640138066291c32e8a750146004c33b8a1b0bea15f45398b3710320d8c195808f06fe0e2412a89a112e9023e009816a80df29cc443831d05de0c3a009ca79012200cc0098a7714ea2b645398a6b023204fc115806f014611041fd804706860cf40c98c7680df01bc04780a080df02440098a77006619745238a7515b229cc0378a6b0ee608ac09f8a7902320d8c5b5812b10fa0c741288619029e1bf44c6845b0bae011c12d888704d61d12048ca7500662b645398363143e291c32e80a3012217d42be8b3710320cac0b5837f07120954429416b806629d432e8a470afa17d440c832b143e2cdc5c989f713f62b645398363001206bc0b58a6b0032102a0b5ca4703f21dcc0d782e311c9057e1c7844b0935024653c801314ee024453581f302d502466fa8a790d9a337460884050016200c53a803315b237845398ec11c42004c53b87730122137410a8203041229ac4a78c7d16d603340c38621067206b4631887d191d02463b98df51822291c5358c7d0122318c37f8c8f0c260fc443e409194ea00cc56c8a7314f2090c535813f0456004c53b8b6b030e30442028c7d019a1884231894f0d3e36943668cdd0016200c6f08a471d8238846028ce7055e0e34415854902fa0e3c22584290122123c0af8039142506b63668cdd180a339c157838d081a31246638c00830f1dcc7058e0d066e07941a583310346233c3ee8cbf0ada116c5e0417d9d8210346248cc71801056e74786631cd2148c36186ee8067291c0198a75137d04ce51382f481f710a43e0879281bf09c41d940958f2a3152019c0330db229ca030c0a314e6037c03b8a9900c2283a019c03314e6136404a40bd8aa22a640288364812b0bb41b18a75026602f454983548067136453c801314ee00cc53588bf05720252019ca6b11223374539836305da02ac1a88b230d9a004c53b8a79148e3a5c535801d0466253c2958e770ee6) (q (ReplayFast.packedGroup 6 0x140038c9514f2010c01a4005943e1bfc05a837f009e23fc275824300be1504625803514f20c3437e800508b6118a059ca6b0c26051438a837f05da1bfc05780b30e3217f400082630656155446380d3172100d60278a770922116400e8391006a0602198c61b0c3213fc4ff8a68861b193c06a8133087e0c9413242f58f521e2214ecc4705390b366fa825482fb29cc0fd817c84b31e9c6ff829d18e20962165c44704b90b26369837f03110746134839903a108ee337881913cd01be732806f14ed065e1bc823a8083069c020408599660294042407789c6291403b409181220b2a06fc1e501bd06061608855022a090c0cb40239cca09544208e7514ee0b246f488fb1bfe0b32010ce6514ee008c01081e5030109665c38e8f19861e42076cdf514ea39d453c8dff053a0962075ce871d12185c5f8840301d603b2179c0b50b3d0b6e1bf84ce85b30b7411942cd95c62aac5c38e6910a2259417942cb9b3223ec6d68ae31826302c06f42c99cea29e47328a771c16383419b86cb10f225046f083b485870acc12342959cee399453b8deb1bfe0a745718b871d1e2cfc3618e691556105c66142599cca2b8c5c3884114ee0cd41c481091281091e05a837f0a9508ee1ac83568473095419a8061095a23ea115cbf100c1056e168815a842b1064171815b970e056a0c5c0b5048d03b60768a8281bf20c4555884101bd060e4c68b9e83032fc419e40df9cd2037a053cae31cca20c45558387014d03de53b8e650a560852079c4d918b503c66118c21028e03c407988fb005b2b8c01640ab955603dc60f8e6301560c3a07bce6905aa031407b82f4828f14fc232834a81ef3a3c2d3823a81bf0b54066c2db068d031616888510b4e39da061c2db186902ae2958ab681531c5c38781f880d3399453b8a791cee14ac03440a79cca29dc73482d512ca198c104839d04b102666f080611bd21a7c609408d948e17d203bce21066901d61f489a480df20c45558841077501a66f0823880c337d412a8dff053a0cd202bc81316a900de50f80368067287c5a1402d94f239dc1fc834e80270cc40098a7713fe01d432a866d14e9004e0098057047a29ac115813f044600cc054891f000206fc0e08921066200b41db8655015601d453a84b314360fd43fb8b3714e620644cb86c913420c0c16582cd1836336a019c331005a004c02b823d14d608ac09f8223037e1954556807514ea286c1fa8b3708d229cc1b1806100ee00ca030c331005a29ac32a8a7507ea378402b8013027e331c03a87f710320edc2be8a730ee629fc64786691a120b7c236836d0a9232ac3cf822b16d631f401d8e65155a286c2348b37096638846fa823d044607040df8e9709a613244a580c317e209c453880991cea30bc3838366805b004c02b823d14d608ac09f82230662195403a8a79005a02a453a891f05d629cc50f8a01006f20044f6402d866229d40168a7315b100b653a833115b21a7c02b8a6b002604fc6638c7d14620b74198865500ea29d401d8e651bea369453c852b1cee0edc74b8aad09a613246848de1005a0cdc066846d197a20ac40a8549105e018403b8363045604fc01b82730302031404680f71631018624788fb070e2124114833f0412198c7478b8700c22b8a016c05714d6004c09f822b155a1324269877316d60cc432a807514ea00ec53c831d00d20b643cf81bb129601bc06f802d030219240c58a650686029a034c01314d6015c11e822b027e088c55684c909a60cc432a807514ea00ec53c81bf018611041a183fa806708ac507803300d200b406240c3863a04fc1158b6b018626343cf81bb129601bc538802d08710186710834506820182061c13f0e8e0c74502840d10a901d60098057047a29ac271891880af01d402b83310caa29d405581830156015c052833100ae29ac53a8ad914e601d40558a1d028e2d441f9813f0992134c1158655166a2cdc4f78363052a09c453884b10c92030c0c0429594d604fc1158075028e254c655879e830729dc4ff803b0826138c1f9414794d6004c27189d280eb0cc403a8ad914e9029612183ea80df29cc06f806e80eb29d419884cb00ea0cc432a8183028e29d450f8a7306c601d402b8655195a02941668b64830729dc01d8a74828f015c16480a58662195403a8a750076399450f8df514f2015c535801303e63a5c29580ab015202943b98d911c42378473b822b027e34245a88819102e31f45b58a7f14620b7c21a86210902079419c88150d2e15244178841109208a419f82090cc63a3c5c38ae311f615ec0a38c68814b29cc1b18655006e0a7c53a803b143e29dc21b8273028201bc16186c91522122203ac01314d6138c4e940578662015c56c8a7480af01d402b81830ee60cc45358431014a12cc53a40a58662287431b8a771956399432a8b3716a229cc115813f1c42029474b8b6b0f3e29d46fa857d10320794540834883070cc40c18a010a9a139c20984e30d9e2e2a0c1ca6b006e0cc450e865514e60dc421889ef0c6e2cdc24b8955147e29dc1868cab0306050466c8294886329ac00984e313a5015e198805715b229d220dc1a70835015e02b8a750662132a02bca7300ea0cc432a805714ee27fc218803b14e910c627189cd14ea1b3c4de4057866219542188a75007639946f08a6b00ea1a7c6d286cd19ba) (ReplayFast.packedGroup 6 0x143c18a40f19bea03c453a430f943e00e42fc424197fa14340828c0519ce37d412a8a7501220cd462488fb028e158a111c801148e2bc20dac00514ea00cc1918a6e81b7142406d40cd95c606d40664033806629ba066c3e5183e0c3c27180cc82f71e6428d40d189660902019c00514ea00cc265409597fa0252059c0d104c9025606c80b3046100ce0028033012a138c26e89ab0dfa183c30a8a7502f506c6386860f0c2a1cda04cca1f16a2205c40c89ab1835025653580b5043e090a048cde11b3215ec04c403394d60d3c26e80950ee600142718a75191e0d1c7328e21067a04fc019823d04461c241b1869f1a1236445fe8283191e0f8431082330a2a36944158cc7197a20545b68c8b19a2253c26e8e9709c63994710852b069208c406483ff182202446f48de115b102461b887f718fa20046f082cd053a210457182d104520cfc10486631d1e0b1c73482f5195e06c40a38df501210d8e53c8a1b0fee010c3aa89a110a60c0c40b881901ba0c6409781d48067253c6848d9105060f8431082330a2a1a7c6d2882b1d2e0cf40028cdd06721b3432a8033102a378463e8549091e04141668c05108231a40648de9053a2b8c1b18caf06cd0d26647834886e339dc73280690d9610121b3c2f507e10d8e082894f1a1215745c1409594d60d3c26e8e97156200142718a751a1236445fe8283191e0f8431082330a2a0d1c7328e21027e253c04a8cc719a232f440a869718221b441bf8df514f239d42a08a1b0fee31f440081051bc208c42a4857b004636641668c55108206c41738c2308ca16ec1d94095929e0d3c26e8e9709a62ac4264800509c629d46848d910506323c1f08621046614541a38e651c420cf466e83390d9a195450f8033102a11a45398de10d2e152405284c506fe331c2a08cd101d631a46cc857b06ae39d42058c7d1bd2041404a435d8ade0d721abc541009e090c09f84590ada17dc2d2816902de2c821a7ca6b027e08621a4cc7d020903de53c8e770a56212407b43458b560a3c6098344868f29d40028655066227fc33684e304310d166f488fb1bfe2b8c055c3e501550d0e3078c3c86830bac08e4199931206644cd42538642094a19ec00514ea29dc198865513fe19b42718218866304fc53541eb94ee27fc32a866d14e905964ff8ad7102e2b7204ccdad013100160f58a47000904e653981650ac2229c09c42c581fe043c5ca4121934204843aa87ce84a70b9423d41f5919209920f5ca6b000a136c05a821f0485025e04b838313561ab20ccc989033103462b0846f01a106b60fa8a78833322f43d9890303230a8c30e417d94ee21cc132873b0a8504ae1b0822d058903665f18c7d0255034e53c89ff0caa28743a54005800a29aa01ac18d129a256448d4005800a29bc01a81c70ee621f2002ca6f01b229e4002803500f629d43aa80d300fa001c268811b94f226842848be081b329bc01a80d314ea32445398a7501d2112c0d682ed03d60e8c0a184d514ea197405a824316260c44116842516323274210811b0332048c3e0805103ba14242d2801d13fe094c0c740d389b2034c0808a6f000a00d40aa80d902fa29dc1c884a70dfe10745398561114e298c0fd8a0110c9034e5378005006a055406c84d901a5055653a8a7914360cc2069ca6f006a29d400284a701a605f40aa8a7682fb1dcc53a813c81a71dcc37f8a7302fa05942b088a714c607ec5008a770fba04c41c884c701a50366537803514ea00143b9813d01d238846488a731b4a1a7c6c88bfd0506323c1f0862104660ce440e882b1bc215244a780d918220a2c53b8491143e0cc425e864d180a0abc2478cdd19ce37d453a865d02021dcc09e8a770a5639943668cdd1d2e253c0a2834b198e23ec6008ae3189203246f48dff093639dc42986e512d10366537803514ea001450f833109b229bc01a8a75192229cc0028773027a29dc1c8841d094612746fa8c11092239946d2869f1b222ff41418c8f07c218841198339103a20ac6f085490d9a33740748e21129e1bfc0c0813f048605141578ce70cfe331c247822d059a21040c8864d0e5e3124064830d000e010c4d080d9031a2f02198c77314ea1bfc53c807b000e1d5402189a103a90c3653b852b1d2e39dc4248295195e31f4325419194ee2a9c0c8413d93fe04f45d042ff8ad21adc547416594e6229c0b241eb8916127422a4035816a00d20beca730ac205f20e3c6ff003210b20c0c283191e0f846638cd0828b04fc20d41179572090c10f40fd8e7e28342e985d505fe0992069c65b093e20f44f9400594de001453a89be81a31ce41bd40b39846308455385bb0a5d00160028a730165020628f88c911420202059c4d514222f1c53a82b303d6100412340438ee62d32002ca6b000a04fc077403589b2090c10f8a6a800b29d45378a73000a29bc32e8a7305da184c30c861b14d613fc1988a77006a071c08b837f009e092c2908a79000e286c05980d501a2268421f84eb118e1364195877b012e1d4c39883250a0a201c3b2403594de0cc453581450c36186427f86130cba29cc1768a1f06fe136405a86e50dea32cc052824301fa025c3b984d109d600d4192832b0d56166c53c4005800a1dcc5d0400594ee29ac002801714f2268437e4005943e29cc121837f016a013c02f854105da136409f80970ee6)))) (q (q (ReplayFast.packedGroup 6 0x138c105820f040a000474b8a730cae253c0268e21007a29d401d8e6500ce04cc2f28c7d020a30146348d990af60b344208c11014a1504075806b1cea102c6f4866b190e308c23285bb1bea0eca035c04f0e6a05142cc82c080cf00ac0028ac914ea287c2718a6f0cae00ec26484d3007a0dfc027820b041e08145398a79028a1164203856d05d606945a080a500ce2e6402d85a504b6024c324827b053629740f4809a809b00ac0028ac914de29d4265404994f239dc295840a807b29bc0f5402b807a000401584c2808b291c09e403d94e6011401e8005039a072c0354045805600045378a75036900f601580e914e900ae5358005008a072c0e68a7300d629d4002804514de070c32b802b0102011453a803d00560134002865714de070c53c8a2705fe2a2400087fb05ca29cc53b81cd05da235402483e70bfa215c0e7408194f2289c06384eb1965012605a837f14f2226c53780490e1a06b4444826504860c9406a402b808a29d4000803d009a29bc015800480370cdc14782b70036147c036ca77037617244c68567078100ae53b8a73039a23541bf80b505d60f9c543804914ba00ac32b81c314e629dc24882ed143e0bfc17583910efa226c0e581cd148a060c0dd83b91606092415e88dd095d013653781c4807b29ac5398045000a23541468361016a0bb40cb837f14ea29bc0e181cb039a013c121813f0b3e24740268491143e01b41f588ff09d600f4248824f06ad00f601e839f04d6098c04283c110aa021c0448127078500f624880b50b3e04fc46a828d06c2013c12181c30396073432b83e7007a027c5a3817302da066c1e1845b08ba048c222875b0d52100c08586bb15ce11cc18484c080db29d40228a73000a29bc0e581cd038a01aa026ca7714e6001402281cb039a01ac53a81c514dd01165358005008a29bc53981bf038201ac0268a75096629e41bf80b5068201240c9406b9242091a022c08114ea04d4002865714de01340408a75143e0bfc5398a6b016a0dfc65c8171048e025c15a80b5027e090c0278cb307d6019c10e805b00d601b4022413594f217ac1b74097875626244ff803b0ca2012c56b8a3d0d9e205c40c84ff012e04d428e8af70f661ec415189030d0505c653784ca808b11640d0804502de2d3a040ca6b010229bc53a80d1000a29cc0df81c11242091a040c08114ea05c41218de11a1236441418c8f07c2188411985150252205434b854914de1b3466e8e65129e04fc02680011d2e29cc0028657016a32cc1f58cc700b602bc6688c0118d22e0c6cc857b18aa0b346f48841053a2b8c19689d5108a01b428083c31cea069c115417194de388426540af98fa0412040c0050cae29bc53a825113fe2b5c3678081115e2bd2040c0050cae29bc53a808100961ddc4ff8ad71032205c01d8a3d009a0eac0578135931207f40cc851f0a3a099412e873b0ba606441b5408194de001432b8a7504a2091c539404d94d629bc53b89ff0002013453a8ad71032094a026ca6f14ee27fc4c4800514ea05c456b804d0486013c033828700da13fc2bc812f026901365378a7514ee27fc0268171000a2b5c367865700961ddc4c48af5048602d4457894301020b140be4171809a091c53940af8486303a026ca6f14ee001432b825114e9000653581ed000a072c0e68ac900020e5c21d400183da001456481cb039a0ac4000824714e5000653b8a7514de00140f681cd1512013400083a3085629e413c846115b900060f68005039607341588a7514ee01345378a8914e6262444d8651000209e402480b1120a0b2a000c05504b600040eb81f315b9027e52e80b102ea167a026ca7514de00140f68a8914ee05340e581cd056202bc1d183af085629e413c804d08c2097404f8243157229741a9816d0b3e258c2c040af94e607b40028a6f1592072c0e682b1029a29dc229898911361e1c185874302fe090c0278353035605c40b78a5d00aa096c1318261051202bc305827d093207d2057c0af14f109f605b858d0b3d07ce13a863883db13740f682b3048e29ca0f6ca7503da29dc53784b314f207cc53541ed83da29d453780050cae0946522803a83db1374159824714e5078e4a78700806700cc53c40af88b20bdc13e8275068d00ce4d0839a800b00cc00280e914e9001653a80af00661dcc43e8005006602bc5378c11148e02ec6f081e300121b345fe8283191e0f843108233064629dc32e81af14f214ac73b87731cca38841d58e971b2219b444789f714d631f4637894f029e0bf4630881d0d2e123c2a4840b1bd2032466380e483c700cc05784c3000a00cc0578a6f0369075632e8a4714e6280433641b586fe013c5358a1f0cba291c336823b0eea0cac12180b511fe1bf4275845b0af2048c0f186a913c619ec03185090d1a173412840af94ea00cc07480ae81f729cc32e83f4815f00cc5238a6b006602bc53781c681c30a4c1bc831101c20cf2057ca6b006600640198a47000a00cc5378a75015e0d3c03d80dd94f21d5450d86ff0ee6268428480dd03aa2602057c4dd000a00cc53581b514ee291c0f6838f003e29bc53a80fb015e2b6453982ef03ba051416085e486c737a42b18c490191024612a8091066a1b2c47d434f806629bc002834f148e29d44008c92869f0acc1bf833d14e50d1e411836a867b137405a854a862b) (q (ReplayFast.packedGroup 6 0x20ac2a482cd0a56253c03089ab0ee6291417c858718360b3c31284fc80c3388419a80611bd230440648231010a0b5a044c9ab0ee622d452282f90b0e25fc60d874f02f62942042c1471bea23ea03fca77071e06fc0e087c10cae156c033807f123e110413583cd10ad01ae53a8a6f13fe00bc0358a75000a00bc00f81c1037e02d40a685570e1202fc0008a6f000a195c4c489ff0ee6233c4d9817d03f901ae129881915ad00be0008d09000a007c5378ac7016a29d40358085000a195c5378001128629e450d8303005e0b9c4ea8e211d2e37841418cc705ba323c1f08cbd102a123c668894f0d3e36946c882d90a2a20ac2a481df010e0a240448de9019208c463e810481130b34076402f9342286c1d5832113fe00ec303808913d628f40dc8819005e0c645ba40899342286c4ff808913d61b3c048892d037a2692048c9890ee612bc254838311c902262ad8773075600ec4c4842f052e28f448184b506d5021600f8145000a29bc0008a75198e0a0c64783e119a2378468482dd197a2054247869f1b4a364416c851510561524539806b1d2e02d409f8557158e250c4a781c10cae074c0ef84cb1c4202140448e77010e0404025834b0aa637d447d8ae300de37fc6f480c9069208c2044ca6f000229d42658e21003e00140a28cc70506323c1f08de11a120b7465e8815091e1a7c6d28d9105b214544158549059a01ac74b865701120404025834b14ee399429583351bea23ea044ca6f000229d42658e21000a007c0e98145198e0a0c64783e11bc2342416e8cbd102a123c34f8da51b220b6428a882b0a920b340358e970112001432b8a6f14e6007c56381c1027e02d44a18557028a074c042800114ea132c7108cc70506323c1f08cd11bc2342416e8cbd102a123c34f8da51b220b6428a882b0a920b340358e97045a08dc4a789ff0076262456b84a90d9e080c6fa838106f231f41fc8105046236640488dad1cc604ec1a2408994ee3994295813b066a07946fa88fa810f26843b984af180d0216144855b03fa1adc24b89ff0ed629dc086813b0b921b54130888704e2011c5e483bc80d702d409f8557158e250c0e081bf14e61f043fa806b14f226843b987550436218c32b81db143e020417388eb01a60212035c13f02ba1e8c22583a502de2eea00fc00114de29d40028657003e016e50f82ff13561dcc1d580b50486250c01e85df0d6a1c3c38b862d151e238448d87d90cf22b5c22b883b176900f64d5877301ae1ab402886290c5a1b4c65188fe803f29bc0008a750996388401e8e6514ee378434f8da51a12364466e82830d9a002c28a882b0a92287c64783e1198e18840948cd1102a31a424780c9059a37a414e838715c6021c09f80b50486087411b8a6f1286000453a84cb0ee629cc01e8a770256287c00286570852007c1738145071e112c45f806b05761d544d080c70bc61e0c275892509f6301c22b810702d21f7c24b84410ada295421181bb07820c4402883df15260d9418d8af9114a2a0c1848692803f29bc12180b5128604fc0008773007a29d450f8a73000a195c044803d14ee10a45378243016a250c000877314ea29cc0028657028a007c1c788bf00ce12bc035875513421f3c028805b180d022653c87551342218c18181230102021425788e50f9e301c3fa805100b5021e74b808700023a5c4a78c8f14de132c71086cd1bc214ac168822906ee08243318e8f058e39a417a8caf1706300463e8104810f39d417384e11bea37fa042ca7708520a242ad81fd0d6e1c0c3b58497021a0a4427d81a30f4102060d38a5880b7016c20f85a880d729d400f814503ca00f453b80011bc234241418c8f07c218840948815091e29bc6638cd118d203246f4829d09963884571869f1b4a364466e86cd001614544158549059a39941c38e77170e03dc5558df51bfd019e144855b03dd014e32b804a807b29bc4ff8de100021a7c6d28d091b2233745fe82830d9a002c28a882b0a9202d453a80050cae1dcc128803b13122b5c71086cf00722064608803d14ea29bc4ff8ad7103200043b98a1f000a195c029816505fe14a402580d680a7053453a8a6f13fe2b5c01c86cf000a195c1288e21131200043b98de10d3e36946848d9119ba0a0c366800b0a2a20ac2a480b5191e090c4a183e1198e012c0fe86210252334425484af1bea20546348533070623942478d99082229e473b82cd1b5a19141a2403d84a6323c1218331128608dc1f0821d198e012c0fe8621025208b466884a9095e37d440a8c6915e6080c1c188e5091e0324473838106f229e473b82cd1bd211941fc829d1bfe19340664001807a29d45378001000a2b6456488d5090a2ef201ec00114ea29bc5228ad4805728045228a1f057d000601580051592138c01e800114de29d404c403d80560014109803c809b0c8c53b8e65009100f66f08283191e0f8431082331b22342428a8005007a331c65e88150d2e1524668802b04161b4453c81c1037e2b24271820f040a000474b8a7314de195c26484d306fe24845358c7d129e044c08282310af60b3453a80d1007617d47108a771cca1b3c4208b6506b237d43688e7503b6077c02983c303ca069447d835c807b29ac1bf802b09a613246f08bfd0506323c1f086210466364468485150252205434b854914de337402780051592) (ReplayFast.packedGroup 6 0x31f41c3837d0626212410a40499c4231f40118b83195e37ac0178561050a28043848603016a208201eca770a5639945398de1097a37a42df8257005f39dc6f082cd053a0bd44208ae302b5007632b804b14ee287c17381cb039a2b2405f401b94d629d400d8a6f000a007c017801d00d218d44c688a70cae11c4241869d077e04340e4870905e50076000801f000a2b240e681cb14ea012401782ed00da3a5c2488d911b4a342453781c30506331c16e8339102a2db4257801b018203246cc848718fa01a43b98657090600ac00e8003119e1a1401e8275134223941e0891b0da62c5457c870300a2090c19d805e807b29e42958a750d96000434f8da51a1236441418005003e331c16c8515105629bc0e182dd067220545b68c8b1062399471088411cee21243668cdd1592008c5c18caf1bea0a5200ec8a70165006e00f8001000a070c0178a750cae006c05a803c80370004002801f159207340e58a75009200bc53982ed00da3a5c34f8da51a1236441418cc705b214544158a6f03860b7419c881516da322c6f0848f059a01a4732801b1c42210425787730d9a33746478181129e04fc63480c91bd20a7457180b5048601bc4d088e512361b4c028805f015e2cc46008b83195e0bd473482d512ca030c73d8e75003a2e92037c01f00023424537800503860a0c66382dd067220546f0848f053a2b8c74b869f1b4a364416c851510562db464582cd1cca21043668cdd159229e473b852b170e21247478b3f0d8639a417a8caf170631f4011406d895e1dcc3e08b1511ca020a00dc005003e120c000869f1b4a34246c88bfd0506331c16c8515105629bc0e182dd067220545b68c8b14e6378424782cd0092124401784af00d239943b98a750d9a33740e581cd1592226c4098a45188630442008a791cee31f4060852b003603246f48c51070e212405f8e970112323c011894f028a2e0c65787a908322e1c7478b3f0d8639a4171837d18462a9c2ca806c805f001432b8a6f003e00bc35b82850e1201ba041c0bf14f100be024806914ea03fc15b810f0c7a020c74b80010d3e36946848d9117fa0a0c002801f198e0b6428a882b14de070c16e8339102a2db46458a731bc2123c166849114ea15a435b855b1cca1b3466e86570906287c46582ff0d52092464781810246253c09f8c69019237a414e8387182201bc3268709180207f43b58b8313a2272c08681b7195e1ea420c80850ee622d4017874f1442067c0b783be810b388417a8e6905aa0e2c1b987ab18fa0df2041c005003e29bc5398a750ee605342148397038615a435b8289039607345648657090a287c46582ff0d521f041248123162a038c53c88630eaa042c0d3844c80d329d40028a6f0cae262453580690e7e18d428c8a0d0ac203fc08786b701fa1a0a034c001000a007c5378a7500d20122037c0b50b3d01a6371849103862b2432b8479090a120c0378069027d01be1d589890dc61dcc25784a90ebe0dac4578af31146019447b890315f20c7c473818511ca0a6400185c9195216740bb8b4a80d3287c03088cb0e12092405a84ba809329dc53a800514de195c3b98989009228345ec863503fa168c0bc40618ab6288a024ca6b14ea00045378005003e070c53b81c51c42195c238848518fa34241418cc705ba0ce440a8de1091e03040648de9053a2b8c56481cd039601246fa80b50d3e36946c882d90a2a20ac5b68c8b059a398c42089ff13121dcc3668cdd0486250c0fe803d095e19f4048802306d622bc73b8b8304ea01945c38caf07fa031412c404993fe287c4c48e9700721f0458a80b509f212a40d981fd1859008e64781e2803f3424000869f1b4a29bc00286571b220a0c00f820503fe082c2718a7509ba3a5c01d8a771cca331c16e82d90a2a20ac0248a1b036227544ed8043191e0b7c7108de114d631f44c6894f020a32f4668854910b208c440a80c9066637a414e8ae31bea008c6ff852b004e037a024ca7514de2b64000869f1b4a34246c88bfd0506001466382d90a2a20ac16e8a75003e138c537865709ba00ec7328a771d2e134c2648de10a92304403080891c4229ac63e850d197a334440a848f059a01244208de90192025407882d680c3342400f84e314ea000426e8005198e1a7c6d28d9105060b6428a882b1bc21524537865700760b7474b8c8f07c232f4668881514d631f44a78105046201a471084ca805f310417c401f94de007c53a8ad8803f29ac0178a7511720004002801f14e600bc5378a7500c2020c63e865713aa388404281b1147a3a5c50d8773119e26ac1d58ac7016a250c0438a770a5600046f08d0917fa0a0c66382dd0a1a32f440a848f18221a7c6d28d9105b21454415854914ea29bc084810f056e18f406c80c91bd20a74571806f1bea37fa043c0870bc226940f389391266077c60380bd03f2165c38784b6810f0004002808703bd021603580e704a5020e32b89d5038206fc05a814d0f8209342ab891d0fea0cf411687f10ae20de4028806b14ee10a41c783ef01c210840b983e314ba124c041891e80d7286c4ff834309fe27aa030c283198e0b746f08d090002018424788150ece32f2030ce7700d629dc732802f1a12331c53a806100d629dc002801f038206fc05f406197fa000463e850d19a23a5c6f0869f1b4a364414182d90a2a))) (q (q (ReplayFast.packedGroup 6 0x6ba013c00b1342000453a801b005e0014537802700f61ddc00587550dfe195c279891b117612bc2ad84b9148e0c1428481b70f3900be00d8a6f004e01ec0008a750036002c3aa8a6f0dfe001432b89a109e61fd405b8773006a291c06d8980804f009c53b8a7500360004005800914de1bfc0028657023e00bc3bb824b14d600f653b838f08961eb421489a10af202040288067178500be45f8a6a804f29d400d832314dd002e00480050386002a00cc00903860012005c77300360064005887d14d6006c0028213003229bc00d80050016291c53a81d514f20c8c53b838f0f5a184c00089ab030e02d40048a77071e26ac37f820d037e07043e087f5084201fc35640198036291c53a8a6f14c6200449d8a010a21002e535894f00163a5c6f08bfd0506323c1f08621046629d400d800101d23884537832314ee291c53c8009000a364436681d30276304463e85b9029e023c350881d0d8e31842a4848f009a37a40648cc701c9002e5358a79089629bc53a801b064629dc1c780050cae002437f8a47047a047c00081d50ee610a40a187ad0af21e8c01f8051034a019c257891b129a1d7c18e8c4d14ee0c74214838f143e2cdc12682e903ed002653a8a6f0012006c5398c90801300640028ac90036009c004877310f9002653580451cca006401e8491129e000434f8d9114de1b345fe828319ba002c64783e10c4204a440e8005019e1a5c6d28b6d1916009c3b98e9714ea006c32b80e9075600245238c911c4205546f0852b091e010c1458c11097a193418380c91bd2017c38580630a12012463e8069195e00bc29e89a109fe246c3ec845e80bf29d400d8a6f19223784000801917fa0a0c64783e1000a195c608864d060e03246f486cd019e123c52381550a5603a4710869f1b22337400586210252207434b8da516da322c74b809d005e31f40348cae808729d400d802714de32446f08a4700021dcc00c86ff000a017c03180c1019237a403780431342001c0c6891a80df39dc53a802714de0eac00d805f0e160004004806300920bec002828300321b3464783e1019e32446f0848f007a291c0aa852b01d238840228e650d3e364466e800b0c4204a440e86971b4a2db46458e97053a2b8c24d8df51bfd01a6663864a80bf000453a801b14de009c52380090756287c3b98019000a195c46580b5095e030406480690086239409089850da622cc028805e80d300f40008a6f004e006c00c8a4702aa14ac0228e6514ea03a4710869f1b221b345fe828319ba002c64783e10c4204a440e8005019e1a5c6d28b6d191632446f0848f059a210473b88491822253c74b8de9053a2b8c5c38e8f167e1b0c7348df51bfe2aac0a38cc70619017e4848688808b29bc01387730036011453a40498ee61f6c4ca891a807b29bc00d8a75004e1dcc0228a76804f006453a8a6f0036000400280270eaa001c03e84d1009200f403d811a809329bc53a80190036009c000800508fe29dc08882ed0dfe195c10880610121009e002801914f2009c01ec47f039a072c05f8a6a804f006c002801905da29bc53b89890ee611fc37f8657042207340e5804b00c21f0401e401994ea29bc00d81d50036009c00c877310f9006600d8049003229aa024c01b14de009c37f8a470859009e00d80050426000434f8da51b2229bc3668bfd050633740058c8f07c21884094881d105631f40828a6b129e30141578b6d1916339c53a801b01d238840028657004e00642c486f5061e1bdc608827700f202ec0d7877307560024336888f14ee39946f08e7713ee14ac2478c6f06c6102a013c0010d3e36946c88a6f0d9a0a0c66e800b191e0f843108129103a20ac63e810514d6253c60282af16da322c53a801b01d2388450f80050cae088c6f0848f0092006c5238a7500360004537802700f60372024ce970646291c53b8e65035e304453c8e770a560902013c01b000a08041068a6b009210a442c800117fa0a0c64783e10c4204a45378c7d020a253c60282af14ea287c1118de1091e081c34f8da51b221b3466e800b103a20ac5b68c8b19ce03a47108657071e009c1918a4703ca30446638023189203246f4829d061e25840538aa702ce1ea2024ca6f14ea006c1918a76808f173c306403d8a6619f200fc5e3144e24b44d089a4803729ac53a80010036001400f81c3143e0b9c53783ab0ee6195c01e87550bc6268404e80c7134a1e0c12484eb127202d460380a908e2120c32b804b078229dc35a8ac9027e167c4a1828508ae29cc4e5826b19560f9c1e2804702d215b201ec00514de000400f8a750036007474b81c3143e0b9c32b804b08e21ad4145869f1b4a34246c88bfd0506331c16c851510560b7419c881516da322c3668cdd1592012404488c3016a388463e80c1182209246cc80c9090e00f41428942809300145378001003e29d400d801d1d2e195c0e1804b14ee287c173852b1cca1ad434f8da51a1236441418cc705b2145441582dd067220545b68c8b0d9a33745648181027e31a46cc80c9090e01246c880011b4a34245378005003e070c5fe8283198e0b7419c881516da29d40c08c6901923664243894f191e39dc00d801d1d2e195c0258a77143e0b9c2958e6508e20a2c080869f05b214544158c8b0d9a3374564802b182229cc6f08145059a12f46f4834b053a) (ReplayFast.packedGroup 6 0x2a018c1cb039a2854079400584ce001200dc00b09b2006a011c02908ee2ef200dca75001629cc0fd8a6f140215840118485003602d40e58001039a285444b844f136e2c5432a802b177a120c38e8a6b0b3e2ee4384825f03b2210c3ab81490262040c3e8402394e6006c05a8a6b043e090a00dca6f143e07ec5238a608033285444b400b94de29d400581d514ea006c00c84e3001629e4000832314ee085c013401b94d629e453a8001003629dc56c8a7304e610dc0058bb9005e0d7c011801b14ee29e40af800080473a5c5fe8283191e0f84310894f18fa041460286a10466331c61c8195071a3784608852b1cca006427186ff0cba39dc02b866d063a38840b584b116b6043414c82170ed60b6c35a8df506da0a3c2dc8549105e039419983b08037002c1918a748033002c53a81d5001600643098a75064629dc523865d14f20004535801b06be17c421b866d055605ac083800e803729d4074800a803329ac53a800b148e0064539801a803300041af8bb914ea002c1918a7704e610dc523865d14f202d409f81450866006400a80230232047448f844100e60fb41128a1f0cea17242c98381063a2d6c19383bd04c205a4228832e804700041af80191bea2ff41418c8f07c2188453a800b064629e46638cbd0466253c6688c7d020a30e40ca838d0be20db46d28e2114ee057c74b8433016a2ee41398437182214ac7328a471cee33743668ad9005e008c6f08675189215241998381059a08e442083db01e2192a00cca7501d2002e5378a6b0015003e4d5835f18b2052c00780310ee6246c3ef8140801729d405a800b148a138c53c8001048604fc5dc821d043e250c48e8655045a00fc21b8019194e257400a826907260d6c53986871002158449f86e3176e00e41f7401994ea00d400584e30caa016c00c403f94ea00d400584e3148a28f4519801914ee0084371403987020912010c9ff016a19541218943043e00045dc89ab06be00546538053143e19440308ad709fe1b3c00486150f1614a45c48af90f9225ec304884d1306110a00cca7515b20a0c64783e10c423424005813f198e11b401a8cbd102a0db412184e314ea02d410e822d19a224740008bb9148a388453c81451cee29cc6f080150a92329c6fa8c6906660b3401c852b086e057c1398e97004229e40008a75006a39dc00584e3027e02d448e8243043a08b45398bb9148a00546538d0917fa0a0c64783e10c42331c65e88151bc23344634833308da0db42a482cd0072057c74b8273086e1b3450f8cdd06be37d432a8943043238846d2804b005a01843678af90cea02841bc838107de00f42b680cb18223084326872f1706366c1ed8dad1bd20d1414e8dff022a2b8c00c80aa80433994017802100ee19d447d837907020cdc36d8901197d00f653986bf02d2124c1e4831f00b2221a01cca1f148a138c1af8df5016a04fc121814514ee398c01686cf00722be433a80a106f20e041fc807711f6006408a81e4806f09b4169400d8172003201aca75006a2b6453740358016138c5228a7300020a7c123402f94ee1b3c177844115ae221c24b8ade805b1954665400b801629ba00dca010caa00da005ca7515b2000453c8a7514e602d40058a7714de009c5378a75143e2d440008a73016a00bc36782db1b4a38840058a6f0caa0a0c64783e10c4229dc53c815f1d2e006c1398e6506be37846848a75063a01941938a6b18fa10dc0a2894f027e2ee45ad8105198e07940458c050d3e09841188c39197a11b41c98df510560ca40ca891f047e152419984c50992134c41788fb044e2104016402f94de132c53a401b801629bc53a801b14f229dc05a8a730002009e50f8b51001226ac32a8a1f16a219b440b881905ca19cc2048bdf004b04340b5401b9a1202d40058a771cca29bc0008a7902be37841418c8f07c2188409488150902331c6688c6904fe152474b86cd0caa29d450f8cdd000229cc53c852b1cee015c59b8e2105b63694199840b1bd20f6c5838b828033383425086db10722c640cf400b94ea29bc01d863080131b3c4098a0a800f02c40a84005827e101c55c81568003001400d8213001200140e1800714ea29bc00d80050cae00040058507008e13fc046400b803629bc002865714ea00240038001005e286c3b985fb148e29ac173879d0b0608f418b85088003006c00584c30036001c53780050cae00046f08a0118d500061418c8f07c21884119801b000e002c535894f14de29e4084810114ea0c8c53b8aa51cca000474b8e7701d238841d6869f1b4a36440a28cc70696334465e881d1056152463e81051872318424782cd066a37d447d400b803629bc0058a6b148e071a005c00914ea006c53c8a6b14de0c8c53b88bf05720014225811f047a15e4012891e800f002453a801b14de00140058007038603ea003c00b000e006c320801914d6002c53a801b000e29bc28380050cae009c05184ff0119009e283831514ee10a432b838f14ee286c4d88a470c261e7423585e700e9001e0058a7514de006c37f8a1b000e009c00481c30009001e539813914c612ac0038c36804f29ac3b9801b14de001432b80010dfe29d4004800b005e286c013805d148e08f401a807b14ee10a40a189a1060a218c207841512360c7409182ad095e2acc0ce4035823e1dcc01e402f948e)) (q (ReplayFast.packedGroup 6 0x1b4c004865516a227ac4b88049000200142138003071e0f1c210400f94de002c53b89ff000e29d40028003000212cc153835f15ae1b3c1aa400b800e000400e800f000200140058159054e29bc000800514ea000c4d08a89087a000c53a8755000a01f42c58be0801f0014003861f0001002e53a800b14ee0714537400b800e000430f8004800f29bc0038a731402000c53a8a1b0c62002a003c00509ae29bc00082a714d6001c53a800302b229cc00a800f07ce19dc508401594ea000c539800114de29ac002813709ae090c05a89430ac229dc50681850ab223d4400867700322d4a007c00503a20002005c30113d500165378a750016001400786190c360dd4526858d0801003e002800b149a000c3c388528017002c53a80050006286c32e8a47047615f452387731015002e53a80050006000405a84d900160d7c176864311a619d43bb86d313421d5410d87c911ca01ec031864f144e003c00b8a77092a27fc523880d031d003e04e88cb059209940f8822f0ad6003c07a80f908cd003e0018a27124a17a427f400b94ea0014001867714e5001600189a10016000c53a84b3144e008c0008005001e20443c787530eba178c00e8003144e1d22007ca6b0046000400a8a7704e6002c0018a750966124421b800f000a2a2400e813f14ee090c51381630f0e22d43aa82e70e0a310c10d8bc50066048c18c8279045e01044ba8265149e0a240568beb07a5001600a800f0016000c53a84b3004629ac53b8391092200041398243000604fc21b800507821c940b183cf174d005600581c514e900160278001005204fc170824300063194133804d000a1cd40a283dd097e15b408b8ab900aa077413083d5034a06a42668036801f005453a800b00060004259802314d60074007401594d60004001802314ea002c2598a7704e610dc53b85eb1346289c45c8bf91349003e544848d0ca2000c2f589a30966289c0b1875509b22694293852916ee24ac42f88f111ea23642ad813f0ab20884341400b94d629d40188ad91bc2195400180b5144e008c000835f1c423424141801f04e610dc00a800f09c6134c00d87f7007627bc2be8b37064e019440c89fb13ee0b6c6d289a1008a323c4a787670c4208cc3b9850310a631f40828021007e22ec4598815182237d4005802517fa1d9c1418621020a00fc40a8001086e09cc001810101fe0da423289410dae1cb40214025804a04fc0a2808b16b60f5c1ec84e504c1009601c83a9145e0b9c13b8319046a04940978b750a7219842d6822f0b6d008600180010f4a2392007c001004629d4018801f086e09cc00180b5144e0d7c008800f15f21fd417882ef082600b450a8a87092e2b7c0388218801f000c53a802300020d7c2f88755134200c400f8015086e09cc32a8ad9016a289c017800314ea008c000835f0be21d544d08031003e10dc1398655016a289c01285eb1172163c17f802707ee0084150800f142a1ddc15488470502239410d8529045e099440d85d90056205c02c8695082500be121813f1772087c4a18237043a00bc1af87770f0a1e2c3028c5905e20a1c01a402f8f92086c028802f016a090c4a18001177204fc001835f1342005421b827315b2289c01680d305e205142b68351173200f2017c04705e200bc0244047800626843aa87c900a2086c0008bb9086e289c1a68351008e0de41c0856d07de00f2023ca2f05ce01244da84ff04ca04b40fe89c90891011601388b8806b0e5412e401f8caa000c05a8a2700020d7c53b8637005a27fc2718a3d14660bc42f8835506a2028436988e513421d5400f88470436014437d8021048604fc4a180d3006a15b442f82650c1206ac4d2872b03e21f8c275869b150a15942e18722804300041af84e30be228cc51e80208063008c000803114d6136405a821f0485010e732804718be010c4208bfb13fa0a746ff8ae300ae011473a8aab16b60a3a022c045070a39d41c5852b00a501261738188804b000c61889a30046000402484e30fee205c40c82e50ce61abc01240499862000c000801116fa329c32b81bf12ba09e4035800f14ed0096051865f0cda00942354045983e2144022833f0412012454f804a804729cc01180030a99008e5398a7515b229d453988011402000c50d89f100b629ac000829f027e03bc0e5802280b729ac53a8a7315b213640018755134204fc2b080011402200432a8243016a02b40778019128616bc0e5848508ea07640a48a15162a1c9a02bcb8705a2014a00cc0b509b20004056821f090a072c00c4053808a0124252404d82a6101a025ce9108f90126747847c808f366c35140459d2e08a2021c54904a900fe60286a080732b3c53c403580c229ba015c7111905007626c818a802b132409540118022005200dc4e308d1002e1c6836c800700d400d800b0002062c001800b00360bb401a8001016a19d41bc83810062316c15482a50eee187c53c8a6b05c2007400d800b000229ac0018035016a00c45378a7518b61ddc30f8243043e291c09e401d94ee12441398391074e0f0424e83cb07a2248c64e887d043d000e5358035001629e453a8813003629bc32a8a1f0f76071453b82ed005600041af8647072209cc0f088b50f0e10dc13783a1000605144d586b105fe00e40e68089003a01b201ccc8311da230c132403589b2) (ReplayFast.packedGroup 1 0x29bc009800509ba0014000800314ea002c0038a6f09660b0a000c00714ea002c0018a6f0966000400282a7001a268400787551436004419e80b502c2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x808040000a000008010006000000000000000084000000810800080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x808040000a000008010006000000000000000084000000810800080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x808040000a000008010006000000000000000084000000810800080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 47, 52, 59, 86, 91, 157, 158, 172, 183, 205, 207, 226, 235, 243] 0x808040000a000008010006000000000000000084000000810800080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 23 ≠ false
    have hv : Q7.OrbitH7.ext p d 23 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j13.mp hpred)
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
